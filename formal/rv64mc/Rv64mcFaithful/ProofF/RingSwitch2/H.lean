/-
  Rv64mcFaithful.ProofF.RingSwitch2.H

  **Part H of `ring_switch`** (labels 588 to 1202, `Defs.lean`'s map): the product `f_p * pw[b]`, inlined, from
  `MulAt q b` at label 588 to `MulEnd q b` at label 1203.

  The block is `E`'s Karatsuba product: three `clmul`s, each two `clmul_low`s by masked integer products against
  `f_p`'s pieces in the frame (the second on bit-reversed operands) and a reversal of that low product, then `reduce`.
  Its partial sums go through `0x130 .. 0x160`, dead at both cuts, and it reloads the masks it overwrites. The proof
  is one executor run with stops, as `Layout/FormEval/Mul.lean`'s `mulBlock`: between stretches the registers that
  hold `pw[b]`'s reversals (`reverse_net`), the six `clmul_low`s (`Model.clmulLow`, by `ac_rfl`) and the three
  reversed products are renamed to fresh values. No predicate is stated between 588 and 1203, so the part has no
  chunk predicate (and no twin). The memory after the cursor's three stores is made opaque, with the words the block
  reads from it stated, so the executor never compares a heap address with the frame's.

  ## Main definitions

  * `HW`

  ## Main results

  * `hw_at`, `eMul_swap`, `h_post`
  * `partH`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.I
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Layout.FormEval.Mul

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Parameters (E)
open Rv64mc.ProofF.Layout.FormEval (lo128_clmulB hi128_clmulB shr1_shl1 and_fe_shr63 m5_shl1_shr63 clmulLow_shr63)

/-- The frame slots of the products' partial sums (labels 620 to 1006): `sp + 0x130 .. sp + 0x160`. -/
def HW (X : Ctx) (a : Word) : Prop := ∃ c : Word, a = X.sp + c ∧ 0x130 ≤ c.toNat ∧ c.toNat ≤ 0x160

section

variable {X : Ctx} {need : Nat}

/-- A partial sum's slot as a frame slot. -/
theorem hw_at {a : Word} (h : HW X a) : ∃ o, 0x130 ≤ o ∧ o ≤ 0x160 ∧ a = X.at_ o := by
  obtain ⟨c, rfl, h1, h2⟩ := h
  exact ⟨c.toNat, h1, h2, by rw [Ctx.at_, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-- **The product the code computes** (`pw[b]` first) is `f_p * pw[b]`'s limbs. -/
theorem eMul_swap (f g : E) : Model.eMul (Model.limbs g) (Model.limbs f) = Model.limbs (f * g) := by
  rw [Model.eMul_eq, mul_comm]

/-- **Product `b` done** (labels 588 to 1203): `MulEnd q b` from `MulAt q b`'s facts, the cursor's three stores,
any stores to the partial sums' slots (`HW`), and the registers at label 1203. -/
theorem h_post (hX : X.Ok need) {r R' : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {q b : Nat} {chs : List E} {t' : Model.TState} {cb kb pw : Hole}
    (hC : Co X M chs t' cb kb pw) (hRw : Row X M chs kb pw q b) {A P nb : Word}
    (hA : A = BitVec.ofNat 64 (kb.addr + 16 * (8 * q + b) + 8)) (hP : P = BitVec.ofNat 64 (pw.addr + 16 * b + 8))
    (hnb : nb = 0#64 - BitVec.ofNat 64 b)
    (hfw : FrameW (HW X) (((M.setMem (X.at_ 0x168) P).setMem (X.at_ 0x178) A).setMem (X.at_ 0x170) nb) M')
    (hcd : M'.code = M.code)
    (hR : R' .x2 = X.sp ∧ R' .x8 = 0x8888888888888888#64 ∧ R' .x9 = 0x5555555555555555#64 ∧
      R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R' .x22 = 0x2222222222222222#64 ∧
      R' .x23 = 0x1111111111111111#64 ∧ R' .x24 = 0x0000ffff0000ffff#64 ∧ R' .x25 = 0x00000000ffffffff#64 ∧
      R' .x27 = 0x4444444444444444#64 ∧
      R' .x11 = (Model.eMul (Model.limbs ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0))
        (Model.limbs (chs.getD q 0))).1 ∧
      R' .x10 = (Model.eMul (Model.limbs ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0))
        (Model.limbs (chs.getD q 0))).2 ∧
      R' .x7 = 0xfffffffffffffff8#64 ∧ R' .x30 = 0xff00#64) :
    MulEnd X q b R' M' := by
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hst : (X.at_ 0x228).toNat = X.top.toNat - 0x290 + 0x228 := at_toNat hX (by omega)
  have hlay := X.env.layout
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  let S : Word → Prop := fun a => ∃ o, 0x130 ≤ o ∧ o ≤ 0x178 ∧ a = X.at_ o
  have hf3 : FrameW S M (((M.setMem (X.at_ 0x168) P).setMem (X.at_ 0x178) A).setMem (X.at_ 0x170) nb) :=
    (((FrameW.refl _ M).setMem ⟨0x168, by decide, by decide, rfl⟩).setMem
      ⟨0x178, by decide, by decide, rfl⟩).setMem ⟨0x170, by decide, by decide, rfl⟩
  have hfw' : FrameW (fun a => ∃ o, 0x130 ≤ o ∧ o ≤ 0x160 ∧ a = X.at_ o)
      (((M.setMem (X.at_ 0x168) P).setMem (X.at_ 0x178) A).setMem (X.at_ 0x170) nb) M' :=
    hfw.mono fun a h => hw_at h
  have hfS : FrameW S M M' := hf3.trans hfw' fun a ⟨o, h1, h2, h3⟩ => ⟨o, h1, by omega, h3⟩
  have keep : ∀ o, o < 0x228 → (o < 0x130 ∨ 0x178 < o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hno => hfS _ fun ⟨o', h1, h2, h3⟩ => by
      have e := congrArg BitVec.toNat h3
      rw [at_toNat hX (by omega), at_toNat hX (by omega)] at e
      omega
  have sk : ∀ a, S a →
      X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.at_ 0x228).toNat ∧ a.toNat < X.top.toNat := by
    rintro a ⟨o, h1, h2, rfl⟩
    rw [at_toNat hX (by omega), hst]; omega
  have away : ∀ b n : Nat, b + n ≤ X.env.alloc.top → ∀ a : Word, (BitVec.ofNat 64 b).toNat ≤ a.toNat →
      a.toNat < (BitVec.ofNat 64 b).toNat + n → ¬ S a := fun b n hb a h1 h2 h => by
    have := (sk a h).1
    rw [BitVec.toNat_ofNat] at h1 h2
    have : b % 2 ^ 64 ≤ b := Nat.mod_le _ _
    omega
  have hfL : FrameW (LowW X) M M' := hfS.mono fun a h => .inl (StepW.stack (sk a h).1 (sk a h).2.1)
  have cur : ∀ o, (o = 0x168 ∨ o = 0x170 ∨ o = 0x178) → M'.getMem (X.at_ o) =
      (((M.setMem (X.at_ 0x168) P).setMem (X.at_ 0x178) A).setMem (X.at_ 0x170) nb).getMem (X.at_ o) :=
    fun o ho => hfw' _ fun ⟨o', h1, h2, h3⟩ => by
      have e := congrArg BitVec.toNat h3
      rw [at_toNat hX (by omega), at_toNat hX (by omega)] at e
      omega
  obtain ⟨⟨hpre, hT, hcF, hEc⟩, ⟨f0, f8, f10, f18, f20, f48, f40⟩, hkF, hpF, hck, hcp, hkp, hH, hkbt, s1f8,
    s200, s38, s30⟩ := hC
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hlen := pre_length hpre
  obtain ⟨m28, m60, m128, m180, m188, m190, m198, m1a0, m1a8, -⟩ := hMk
  obtain ⟨r2, r8, r9, r18, r19, r22, r23, r24, r25, r27, r11, r10, r7, r30⟩ := hR
  obtain ⟨hq, hb, s50, s58, hPc, hEp, hEk⟩ := hRw
  have hkl := coefAcc_len (chs.take 8) (chs.drop 8) q
  simp only [List.length_take, List.length_drop, hlen] at hkl
  have hk1 := hkF.2.2.2.2.1
  have hp1 := hpF.2.2.2.2.1
  have hc1 := hcF.2.2.2.2.1
  have kp : ∀ o, o < 0x228 → (o < 0x130 ∨ 0x178 < o) → ∀ v, M.getMem (X.at_ o) = v →
      M'.getMem (X.at_ o) = v :=
    fun o ho hno v h => (keep o ho hno).trans h
  refine ⟨Fr.keepL hX hF r2 hfL hcd, Inp.keepL hX hF hI hin hfL, ⟨kp _ (by omega) (by omega) _ m28,
    kp _ (by omega) (by omega) _ m60, kp _ (by omega) (by omega) _ m128,
    kp _ (by omega) (by omega) _ m180, kp _ (by omega) (by omega) _ m188,
    kp _ (by omega) (by omega) _ m190, kp _ (by omega) (by omega) _ m198,
    kp _ (by omega) (by omega) _ m1a0, kp _ (by omega) (by omega) _ m1a8,
    r8, r9, r18, r19, r22, r23, r24, r25, r27⟩, chs, t', cb, kb, pw,
    ⟨⟨hpre, Tr.keep hX hF.1 hF.2.1 hin hT hfS fun a h => StepW.stack (sk a h).1 (sk a h).2.2, hcF,
      elistAtH_keep hEc hfS fun a h1 h2 => away cb.addr 256 hc1 a h1 (by
        simp only [List.length_map, hlen] at h2; omega)⟩,
      ⟨kp _ (by omega) (by omega) _ f0, kp _ (by omega) (by omega) _ f8,
        kp _ (by omega) (by omega) _ f10, kp _ (by omega) (by omega) _ f18,
        kp _ (by omega) (by omega) _ f20, kp _ (by omega) (by omega) _ f48,
        kp _ (by omega) (by omega) _ f40⟩, hkF, hpF, hck, hcp, hkp,
      Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hfS
        (fun a h => .inl ⟨(sk a h).1, (sk a h).2.2⟩), hkbt,
      kp _ (by omega) (by omega) _ s1f8, kp _ (by omega) (by omega) _ s200,
      kp _ (by omega) (by omega) _ s38, kp _ (by omega) (by omega) _ s30⟩,
    ⟨hq, hb, kp _ (by omega) (by omega) _ s50, kp _ (by omega) (by omega) _ s58,
      fun j hj => kp _ (by omega) (by omega) _ (hPc j hj),
      elistAtH_keep hEp hfS fun a h1 h2 => away pw.addr 128 hp1 a h1 (by
        simp only [List.length_map, hkl.2] at h2; omega),
      elistAtH_keep hEk hfS fun a h1 h2 => away kb.addr 1024 hk1 a h1 (by
        simp only [List.length_map, List.length_append, List.length_take, hkl.1, hkl.2] at h2
        have : min q 8 ≤ 7 := by omega
        have : min q 8 * 8 ≤ 56 := by omega
        omega)⟩, ?_, ?_, ?_, ?_, ?_, r7, r30⟩
  · rw [r11, eMul_swap]
  · rw [r10, eMul_swap]
  · rw [cur _ (.inl rfl), slot_set hX (by omega) (by omega) (by omega), slot_set hX (by omega) (by omega) (by omega),
      MachineState.getMem_setMem_eq, hP]
  · rw [cur _ (.inr (.inl rfl)), MachineState.getMem_setMem_eq, hnb]
  · rw [cur _ (.inr (.inr rfl)), slot_set hX (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq, hA]

end

set_option hygiene false in
/-- The words the block reads from the memory after the cursor's stores, by name. -/
local macro "hsimp" : tactic => `(tactic| ((obtain ⟨kL, kH, k180, k188, k190, k198, k1a0, k1a8, k128, q0, q1, q2,
  q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23⟩ := HF trivial) <;>
  simp only [kL, kH, k180, k188, k190, k198, k1a0, k1a8, k128, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12,
    q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23]))

set_option hygiene false in
/-- The window and alignment side goals of the loads of `pw[b]` (`hWM`, `hP8`, `hPn`). -/
local macro "hside" : tactic => `(tactic| first
  | ((with_reducible refine hWM.heap ?_ ?_) <;> first | (rw [hP8]; omega) | (rw [hPn]; omega))
  | (rw [hP8]; omega)
  | (rw [hPn]; omega))

set_option hygiene false in
/-- `reduce64` unfolded, the shifts distributed, the zero terms dropped, then `ac_rfl`. -/
local macro "hfin" : tactic => `(tactic| (
  simp only [reduce64, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_or_distrib, shr1_shl1, and_fe_shr63, shr_shr_zero _ (show 64 ≤ 1 + 63 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 63 by decide), shr_shr_zero _ (show 64 ≤ 63 + 61 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 60 by decide), BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft,
    BitVec.or_zero, BitVec.zero_or]
  ac_rfl))

set_option maxHeartbeats 625000 in -- one executor run: 615 instructions, fifteen stops (the last at the cut), namings
set_option rv_sym.heap true in
/-- **Part H**: from `MulAt q b` at label 588 to `MulEnd q b` at label 1203. -/
theorem partH {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {q b : Nat}
    (hk : ∀ r M, MulEnd X q b r M → At X p i Q rest 2406 r M) {R : Reg → Word} {M : MachineState}
    (hS : MulAt X q b R M) : At X p i Q rest 1176 R M := by
  obtain ⟨hF, hI, hMk, chs, t', cb, kb, pw, hC, hRw, h10, h11, h12, h30⟩ := hS
  obtain ⟨m28, m60, m128, m180, m188, m190, m198, m1a0, m1a8, h8, h9, h18, h19, h22, h23, h24, h25, h27⟩ := id hMk
  obtain ⟨A, hA⟩ : ∃ a, a = BitVec.ofNat 64 (kb.addr + 16 * (8 * q + b) + 8) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ a, a = BitVec.ofNat 64 (pw.addr + 16 * b + 8) := ⟨_, rfl⟩
  obtain ⟨nb, hnb⟩ : ∃ a, a = 0#64 - BitVec.ofNat 64 b := ⟨_, rfl⟩
  rw [← hA] at h11
  rw [← hP] at h12
  rw [← hnb] at h10
  have hR := And.intro hF.2.2.1 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro h12
    (And.intro h18 (And.intro h19 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25
    (And.intro h27 h30))))))))))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hX.win.after hcM
  obtain ⟨hq, hb, -, -, hPc, hEp, -⟩ := id hRw
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hlay := X.env.layout
  have hlen := pre_length hC.1.1
  have hkl := coefAcc_len (chs.take 8) (chs.drop 8) q
  simp only [List.length_take, List.length_drop, hlen] at hkl
  obtain ⟨-, hpsz, hp8, hplo, hphi, -⟩ := id hC.2.2.2.1
  have hPn : P.toNat = pw.addr + 16 * b + 8 := by rw [hP, BitVec.toNat_ofNat]; omega
  have hP8 : (P + 18446744073709551608#64).toNat = pw.addr + 16 * b := by
    rw [BitVec.toNat_add, hPn]; simp only [BitVec.toNat_ofNat]; omega
  -- `f_p` and `pw[b]`, their limbs, reversals and sums, by name
  obtain ⟨fa, hfa⟩ : ∃ x, x = (Model.limbs (chs.getD q 0)).1 := ⟨_, rfl⟩
  obtain ⟨fb, hfb⟩ : ∃ x, x = (Model.limbs (chs.getD q 0)).2 := ⟨_, rfl⟩
  obtain ⟨ra, hra⟩ : ∃ x, x = fa.reverse := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ x, x = fb.reverse := ⟨_, rfl⟩
  obtain ⟨fs, hfs⟩ : ∃ x, x = fa ^^^ fb := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ x, x = fs.reverse := ⟨_, rfl⟩
  obtain ⟨ga, hga⟩ : ∃ x, x = (Model.limbs ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0)).1 := ⟨_, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ x, x = (Model.limbs ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0)).2 := ⟨_, rfl⟩
  have hbl : b < (coefAcc (chs.take 8) (chs.drop 8) q).2.length := by omega
  have eL : M.getMem (P + 18446744073709551608#64) = ga := by
    have h := (hEp.2 b (by simpa using hbl)).1
    have e : P + 18446744073709551608#64 = BitVec.ofNat 64 pw.addr + BitVec.ofNat 64 (16 * b) := by
      apply BitVec.eq_of_toNat_eq; rw [hP8, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [hga, List.getD_eq_getElem _ _ hbl, e]
    simpa [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0] using h
  have eH : M.getMem P = gb := by
    have h := (hEp.2 b (by simpa using hbl)).2
    have e : P = BitVec.ofNat 64 pw.addr + BitVec.ofNat 64 (16 * b) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hPn, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
    rw [hgb, List.getD_eq_getElem _ _ hbl, e]
    simpa [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1] using h
  have p0 : M.getMem (X.sp + 288#64) = fa &&& 0x1111111111111111#64 := by
    rw [hfa]; exact hPc 0 (by omega)
  have p1 : M.getMem (X.sp + 280#64) = fa &&& 0x2222222222222222#64 := by
    rw [hfa]; exact hPc 1 (by omega)
  have p2 : M.getMem (X.sp + 272#64) = fa &&& 0x4444444444444444#64 := by
    rw [hfa]; exact hPc 2 (by omega)
  have p3 : M.getMem (X.sp + 264#64) = fa &&& 0x8888888888888888#64 := by
    rw [hfa]; exact hPc 3 (by omega)
  have p4 : M.getMem (X.sp + 256#64) = ra &&& 0x1111111111111111#64 := by
    rw [hra, hfa]; exact hPc 4 (by omega)
  have p5 : M.getMem (X.sp + 248#64) = ra &&& 0x2222222222222222#64 := by
    rw [hra, hfa]; exact hPc 5 (by omega)
  have p6 : M.getMem (X.sp + 240#64) = ra &&& 0x4444444444444444#64 := by
    rw [hra, hfa]; exact hPc 6 (by omega)
  have p7 : M.getMem (X.sp + 232#64) = ra &&& 0x8888888888888888#64 := by
    rw [hra, hfa]; exact hPc 7 (by omega)
  have p8 : M.getMem (X.sp + 224#64) = fb &&& 0x1111111111111111#64 := by
    rw [hfb]; exact hPc 8 (by omega)
  have p9 : M.getMem (X.sp + 216#64) = fb &&& 0x2222222222222222#64 := by
    rw [hfb]; exact hPc 9 (by omega)
  have p10 : M.getMem (X.sp + 208#64) = fb &&& 0x4444444444444444#64 := by
    rw [hfb]; exact hPc 10 (by omega)
  have p11 : M.getMem (X.sp + 200#64) = fb &&& 0x8888888888888888#64 := by
    rw [hfb]; exact hPc 11 (by omega)
  have p12 : M.getMem (X.sp + 192#64) = rb &&& 0x1111111111111111#64 := by
    rw [hrb, hfb]; exact hPc 12 (by omega)
  have p13 : M.getMem (X.sp + 184#64) = rb &&& 0x2222222222222222#64 := by
    rw [hrb, hfb]; exact hPc 13 (by omega)
  have p14 : M.getMem (X.sp + 176#64) = rb &&& 0x4444444444444444#64 := by
    rw [hrb, hfb]; exact hPc 14 (by omega)
  have p15 : M.getMem (X.sp + 168#64) = rb &&& 0x8888888888888888#64 := by
    rw [hrb, hfb]; exact hPc 15 (by omega)
  have p16 : M.getMem (X.sp + 160#64) = fs &&& 0x1111111111111111#64 := by
    rw [hfs, hfa, hfb]; exact hPc 16 (by omega)
  have p17 : M.getMem (X.sp + 152#64) = fs &&& 0x2222222222222222#64 := by
    rw [hfs, hfa, hfb]; exact hPc 17 (by omega)
  have p18 : M.getMem (X.sp + 144#64) = fs &&& 0x4444444444444444#64 := by
    rw [hfs, hfa, hfb]; exact hPc 18 (by omega)
  have p19 : M.getMem (X.sp + 136#64) = fs &&& 0x8888888888888888#64 := by
    rw [hfs, hfa, hfb]; exact hPc 19 (by omega)
  have p20 : M.getMem (X.sp + 128#64) = rs &&& 0x1111111111111111#64 := by
    rw [hrs, hfs, hfa, hfb]; exact hPc 20 (by omega)
  have p21 : M.getMem (X.sp + 120#64) = rs &&& 0x2222222222222222#64 := by
    rw [hrs, hfs, hfa, hfb]; exact hPc 21 (by omega)
  have p22 : M.getMem (X.sp + 112#64) = rs &&& 0x4444444444444444#64 := by
    rw [hrs, hfs, hfa, hfb]; exact hPc 22 (by omega)
  have p23 : M.getMem (X.sp + 104#64) = rs &&& 0x8888888888888888#64 := by
    rw [hrs, hfs, hfa, hfb]; exact hPc 23 (by omega)
  have g180 : M.getMem (X.sp + 384#64) = 0xff000000#64 := m180
  have g188 : M.getMem (X.sp + 392#64) = 0xff00#64 := m188
  have g190 : M.getMem (X.sp + 400#64) = 0x2222222222222222#64 := m190
  have g198 : M.getMem (X.sp + 408#64) = 0x1111111111111111#64 := m198
  have g1a0 : M.getMem (X.sp + 416#64) = 0x4444444444444444#64 := m1a0
  have g1a8 : M.getMem (X.sp + 424#64) = 0x8888888888888888#64 := m1a8
  have g128 : M.getMem (X.sp + 296#64) = 0x5555555555555555#64 := m128
  have hk' : ∀ (R' : Reg → Word) (M' : MachineState),
      FrameW (HW X) (((M.setMem (X.sp + 360#64) P).setMem (X.sp + 376#64) A).setMem (X.sp + 368#64) nb) M' →
      M'.code = M.code →
      (R' .x2 = X.sp ∧ R' .x8 = 0x8888888888888888#64 ∧ R' .x9 = 0x5555555555555555#64 ∧
      R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R' .x22 = 0x2222222222222222#64 ∧
      R' .x23 = 0x1111111111111111#64 ∧ R' .x24 = 0x0000ffff0000ffff#64 ∧ R' .x25 = 0x00000000ffffffff#64 ∧
      R' .x27 = 0x4444444444444444#64 ∧ R' .x11 = (Model.eMul (ga, gb) (fa, fb)).1 ∧
      R' .x10 = (Model.eMul (ga, gb) (fa, fb)).2 ∧ R' .x7 = 0xfffffffffffffff8#64 ∧ R' .x30 = 0xff00#64) →
      At X p i Q rest 2406 R' M' :=
    fun R' M' hfw hcd h => by
    obtain ⟨r2, r8, r9, r18, r19, r22, r23, r24, r25, r27, r11, r10, r7, r30⟩ := h
    subst hga hgb hfa hfb
    exact hk _ _ (h_post hX hF hI hMk hC hRw hA hP hnb hfw hcd ⟨r2, r8, r9, r18, r19, r22, r23, r24, r25, r27,
      r11, r10, r7, r30⟩)
  clear hk hF hI hMk hC hRw hEp hPc m28 m60 m128 m180 m188 m190 m198 m1a0 m1a8 h8 h9 h18 h19 h22 h23 h24 h25 h27
    h10 h11 h12 h30
  unfold At
  rv_introT hR
  rv_symTH hp stop [1182] with [hn]
  have eo : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have rdM : ∀ o : Nat, o < 0x228 → o ≠ 0x168 → o ≠ 0x170 → o ≠ 0x178 →
      (((M.setMem (X.sp + 360#64) P).setMem (X.sp + 376#64) A).setMem (X.sp + 368#64) nb).getMem
        (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o) := fun o ho h1 h2 h3 => by
    rw [get_ne (by rw [eo o ho, eo 368 (by omega)]; omega), get_ne (by rw [eo o ho, eo 376 (by omega)]; omega),
      get_ne (by rw [eo o ho, eo 360 (by omega)]; omega)]
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have rdH : ∀ a : Word, pw.addr ≤ a.toNat → a.toNat < pw.addr + 128 →
      (((M.setMem (X.sp + 360#64) P).setMem (X.sp + 376#64) A).setMem (X.sp + 368#64) nb).getMem a =
        M.getMem a := fun a h1 h2 => by
    rw [get_ne (by rw [eo 368 (by omega)]; omega), get_ne (by rw [eo 376 (by omega)]; omega),
      get_ne (by rw [eo 360 (by omega)]; omega)]
  set M3 := ((M.setMem (X.sp + 360#64) P).setMem (X.sp + 376#64) A).setMem (X.sp + 368#64) nb with hM3
  have kL : M3.getMem (P + 18446744073709551608#64) = ga := by rw [hM3, rdH _ (by omega) (by omega), eL]
  have kH : M3.getMem P = gb := by rw [hM3, rdH _ (by omega) (by omega), eH]
  have k180 : M3.getMem (X.sp + 384#64) = 0xff000000#64 := by
    rw [hM3, rdM 384 (by omega) (by omega) (by omega) (by omega), g180]
  have k188 : M3.getMem (X.sp + 392#64) = 0xff00#64 := by
    rw [hM3, rdM 392 (by omega) (by omega) (by omega) (by omega), g188]
  have k190 : M3.getMem (X.sp + 400#64) = 0x2222222222222222#64 := by
    rw [hM3, rdM 400 (by omega) (by omega) (by omega) (by omega), g190]
  have k198 : M3.getMem (X.sp + 408#64) = 0x1111111111111111#64 := by
    rw [hM3, rdM 408 (by omega) (by omega) (by omega) (by omega), g198]
  have k1a0 : M3.getMem (X.sp + 416#64) = 0x4444444444444444#64 := by
    rw [hM3, rdM 416 (by omega) (by omega) (by omega) (by omega), g1a0]
  have k1a8 : M3.getMem (X.sp + 424#64) = 0x8888888888888888#64 := by
    rw [hM3, rdM 424 (by omega) (by omega) (by omega) (by omega), g1a8]
  have k128 : M3.getMem (X.sp + 296#64) = 0x5555555555555555#64 := by
    rw [hM3, rdM 296 (by omega) (by omega) (by omega) (by omega), g128]
  have q0 : M3.getMem (X.sp + 288#64) = fa &&& 0x1111111111111111#64 := by
    rw [hM3, rdM 288 (by omega) (by omega) (by omega) (by omega), p0]
  have q1 : M3.getMem (X.sp + 280#64) = fa &&& 0x2222222222222222#64 := by
    rw [hM3, rdM 280 (by omega) (by omega) (by omega) (by omega), p1]
  have q2 : M3.getMem (X.sp + 272#64) = fa &&& 0x4444444444444444#64 := by
    rw [hM3, rdM 272 (by omega) (by omega) (by omega) (by omega), p2]
  have q3 : M3.getMem (X.sp + 264#64) = fa &&& 0x8888888888888888#64 := by
    rw [hM3, rdM 264 (by omega) (by omega) (by omega) (by omega), p3]
  have q4 : M3.getMem (X.sp + 256#64) = ra &&& 0x1111111111111111#64 := by
    rw [hM3, rdM 256 (by omega) (by omega) (by omega) (by omega), p4]
  have q5 : M3.getMem (X.sp + 248#64) = ra &&& 0x2222222222222222#64 := by
    rw [hM3, rdM 248 (by omega) (by omega) (by omega) (by omega), p5]
  have q6 : M3.getMem (X.sp + 240#64) = ra &&& 0x4444444444444444#64 := by
    rw [hM3, rdM 240 (by omega) (by omega) (by omega) (by omega), p6]
  have q7 : M3.getMem (X.sp + 232#64) = ra &&& 0x8888888888888888#64 := by
    rw [hM3, rdM 232 (by omega) (by omega) (by omega) (by omega), p7]
  have q8 : M3.getMem (X.sp + 224#64) = fb &&& 0x1111111111111111#64 := by
    rw [hM3, rdM 224 (by omega) (by omega) (by omega) (by omega), p8]
  have q9 : M3.getMem (X.sp + 216#64) = fb &&& 0x2222222222222222#64 := by
    rw [hM3, rdM 216 (by omega) (by omega) (by omega) (by omega), p9]
  have q10 : M3.getMem (X.sp + 208#64) = fb &&& 0x4444444444444444#64 := by
    rw [hM3, rdM 208 (by omega) (by omega) (by omega) (by omega), p10]
  have q11 : M3.getMem (X.sp + 200#64) = fb &&& 0x8888888888888888#64 := by
    rw [hM3, rdM 200 (by omega) (by omega) (by omega) (by omega), p11]
  have q12 : M3.getMem (X.sp + 192#64) = rb &&& 0x1111111111111111#64 := by
    rw [hM3, rdM 192 (by omega) (by omega) (by omega) (by omega), p12]
  have q13 : M3.getMem (X.sp + 184#64) = rb &&& 0x2222222222222222#64 := by
    rw [hM3, rdM 184 (by omega) (by omega) (by omega) (by omega), p13]
  have q14 : M3.getMem (X.sp + 176#64) = rb &&& 0x4444444444444444#64 := by
    rw [hM3, rdM 176 (by omega) (by omega) (by omega) (by omega), p14]
  have q15 : M3.getMem (X.sp + 168#64) = rb &&& 0x8888888888888888#64 := by
    rw [hM3, rdM 168 (by omega) (by omega) (by omega) (by omega), p15]
  have q16 : M3.getMem (X.sp + 160#64) = fs &&& 0x1111111111111111#64 := by
    rw [hM3, rdM 160 (by omega) (by omega) (by omega) (by omega), p16]
  have q17 : M3.getMem (X.sp + 152#64) = fs &&& 0x2222222222222222#64 := by
    rw [hM3, rdM 152 (by omega) (by omega) (by omega) (by omega), p17]
  have q18 : M3.getMem (X.sp + 144#64) = fs &&& 0x4444444444444444#64 := by
    rw [hM3, rdM 144 (by omega) (by omega) (by omega) (by omega), p18]
  have q19 : M3.getMem (X.sp + 136#64) = fs &&& 0x8888888888888888#64 := by
    rw [hM3, rdM 136 (by omega) (by omega) (by omega) (by omega), p19]
  have q20 : M3.getMem (X.sp + 128#64) = rs &&& 0x1111111111111111#64 := by
    rw [hM3, rdM 128 (by omega) (by omega) (by omega) (by omega), p20]
  have q21 : M3.getMem (X.sp + 120#64) = rs &&& 0x2222222222222222#64 := by
    rw [hM3, rdM 120 (by omega) (by omega) (by omega) (by omega), p21]
  have q22 : M3.getMem (X.sp + 112#64) = rs &&& 0x4444444444444444#64 := by
    rw [hM3, rdM 112 (by omega) (by omega) (by omega) (by omega), p22]
  have q23 : M3.getMem (X.sp + 104#64) = rs &&& 0x8888888888888888#64 := by
    rw [hM3, rdM 104 (by omega) (by omega) (by omega) (by omega), p23]
  have hc3 : M3.code = M.code := by rw [hM3]; simp only [MachineState.code_setMem]
  clear_value M3
  have HF : True → (M3.getMem (P + 18446744073709551608#64) = ga ∧
      M3.getMem P = gb ∧
      M3.getMem (X.sp + 384#64) = 0xff000000#64 ∧
      M3.getMem (X.sp + 392#64) = 0xff00#64 ∧
      M3.getMem (X.sp + 400#64) = 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 408#64) = 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 416#64) = 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 424#64) = 0x8888888888888888#64 ∧
      M3.getMem (X.sp + 296#64) = 0x5555555555555555#64 ∧
      M3.getMem (X.sp + 288#64) = fa &&& 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 280#64) = fa &&& 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 272#64) = fa &&& 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 264#64) = fa &&& 0x8888888888888888#64 ∧
      M3.getMem (X.sp + 256#64) = ra &&& 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 248#64) = ra &&& 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 240#64) = ra &&& 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 232#64) = ra &&& 0x8888888888888888#64 ∧
      M3.getMem (X.sp + 224#64) = fb &&& 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 216#64) = fb &&& 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 208#64) = fb &&& 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 200#64) = fb &&& 0x8888888888888888#64 ∧
      M3.getMem (X.sp + 192#64) = rb &&& 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 184#64) = rb &&& 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 176#64) = rb &&& 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 168#64) = rb &&& 0x8888888888888888#64 ∧
      M3.getMem (X.sp + 160#64) = fs &&& 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 152#64) = fs &&& 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 144#64) = fs &&& 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 136#64) = fs &&& 0x8888888888888888#64 ∧
      M3.getMem (X.sp + 128#64) = rs &&& 0x1111111111111111#64 ∧
      M3.getMem (X.sp + 120#64) = rs &&& 0x2222222222222222#64 ∧
      M3.getMem (X.sp + 112#64) = rs &&& 0x4444444444444444#64 ∧
      M3.getMem (X.sp + 104#64) = rs &&& 0x8888888888888888#64) :=
    fun _ => ⟨kL, kH, k180, k188, k190, k198, k1a0, k1a8, k128, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23⟩
  clear kL kH k180 k188 k190 k198 k1a0 k1a8 k128 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17
    q18 q19 q20 q21 q22 q23
  clear hM3 rdM rdH eL eH g180 g188 g190 g198 g1a0 g1a8 g128 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    p16 p17 p18 p19 p20 p21 p22 p23 hfa hfb hga hgb hkl hlen
  obtain ⟨qa, hqa⟩ : ∃ x, x = ga.reverse := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ x, x = gb.reverse := ⟨_, rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ x, x = ga ^^^ gb := ⟨_, rfl⟩
  obtain ⟨qs, hqs⟩ : ∃ x, x = gs.reverse := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ x, x = Model.clmulLow ga fa := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = Model.clmulLow qa ra := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = m0.reverse := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = Model.clmulLow gb fb := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = Model.clmulLow qb rb := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = m1.reverse := ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ : ∃ x, x = Model.clmulLow gs fs := ⟨_, rfl⟩
  obtain ⟨ms, hms⟩ : ∃ x, x = Model.clmulLow qs rs := ⟨_, rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ x, x = ms.reverse := ⟨_, rfl⟩
  rv_symTH hp stop [1344] with [hn]
  all_goals try hside
  refine total_upd .x15 (v := qa) ?_ ?_
  · rw [Tactic.rf_get_x15]; hsimp; rw [hqa]; exact reverse_net ga
  rw [Tactic.rf_set_x15]
  rv_symTH hp stop [1466] with [hn]
  refine total_upd .x10 (v := m0) ?_ ?_
  · rw [Tactic.rf_get_x10]; hsimp; rw [hm0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1548] with [hn]
  refine total_upd .x11 (v := l0) ?_ ?_
  · rw [Tactic.rf_get_x11]; hsimp; rw [hl0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1614] with [hn]
  refine total_upd .x10 (v := h0) ?_ ?_
  · rw [Tactic.rf_get_x10]; hsimp; rw [hh0]; exact reverse_net m0
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1738] with [hn]
  refine total_upd .x15 (v := qb) ?_ ?_
  · rw [Tactic.rf_get_x15]; hsimp; rw [hqb]; exact reverse_net gb
  rw [Tactic.rf_set_x15]
  rv_symTH hp stop [1860] with [hn]
  refine total_upd .x10 (v := m1) ?_ ?_
  · rw [Tactic.rf_get_x10]; hsimp; rw [hm1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1914] with [hn]
  refine total_upd .x11 (v := l1) ?_ ?_
  · rw [Tactic.rf_get_x11]; hsimp; rw [hl1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1932] with [hn]
  refine total_upd .x16 (v := gs) ?_ ?_
  · rw [Tactic.rf_get_x16]; hsimp; rw [hgs, BitVec.xor_comm]
  rw [Tactic.rf_set_x16]
  rv_symTH hp stop [2106] with [hn]
  refine total_upd .x15 (v := qs) ?_ ?_
  · rw [Tactic.rf_get_x15]; hsimp; rw [hqs]; exact reverse_net gs
  rw [Tactic.rf_set_x15]
  rv_symTH hp stop [2226] with [hn]
  refine total_upd .x10 (v := ms) ?_ ?_
  · rw [Tactic.rf_get_x10]; hsimp; rw [hms]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [2282] with [hn]
  refine total_upd .x5 (v := h1) ?_ ?_
  · rw [Tactic.rf_get_x5]; hsimp; rw [hh1]; exact reverse_net m1
  rw [Tactic.rf_set_x5]
  rv_symTH hp stop [2320] with [hn]
  refine total_upd .x14 (v := ls) ?_ ?_
  · rw [Tactic.rf_get_x14]; hsimp; rw [hls]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rw [Tactic.rf_set_x14]
  rv_symTH hp stop [2344] with [hn]
  refine total_upd .x10 (v := hs) ?_ ?_
  · rw [Tactic.rf_get_x10]; hsimp; rw [hhs]; exact reverse_net ms
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [2406] with [hn]
  refine hk' _ _ ?_ (by simp only [MachineState.code_setMem]; exact hc3)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first | refine FrameW.setMem ?_ ⟨_, rfl, by decide, by decide⟩ | exact FrameW.refl _ _)
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8]; hsimp
  · rw [Tactic.rf_get_x9]; hsimp
  · rw [Tactic.rf_get_x18]
  · rw [Tactic.rf_get_x19]
  · rw [Tactic.rf_get_x22]; hsimp
  · rw [Tactic.rf_get_x23]; hsimp
  · rw [Tactic.rf_get_x24]
  · rw [Tactic.rf_get_x25]
  · rw [Tactic.rf_get_x27]; hsimp
  · rw [Tactic.rf_get_x11]
    rw [eMul_eq_halves]
    simp only [lo128_clmulB, hi128_clmulB]
    simp only [← hqa, ← hra, ← hqb, ← hrb, ← hl0, ← hm0, ← hh0, ← hl1, ← hm1, ← hh1]
    hfin
  · rw [Tactic.rf_get_x10]
    hsimp
    have hn1 : swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
        (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap m1))) = h1 := by rw [hh1]; exact reverse_net m1
    simp only [swapBits, bswap] at hn1
    simp only [m5_shl1_shr63]
    simp only [hn1]
    rw [eMul_eq_halves]
    simp only [lo128_clmulB, hi128_clmulB]
    rw [clmulLow_shr63 gb fb]
    simp only [← hqa, ← hra, ← hqb, ← hrb, ← hgs, ← hfs, ← hqs, ← hrs, ← hl0, ← hm0, ← hh0, ← hl1,
      ← hm1, ← hh1, ← hls, ← hms, ← hhs]
    hfin
  · rw [Tactic.rf_get_x7]
  · rw [Tactic.rf_get_x30]; hsimp

end Rv64mc.ProofF.RingSwitch2
