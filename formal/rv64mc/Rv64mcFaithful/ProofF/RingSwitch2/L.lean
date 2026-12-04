/-
  Rv64mcFaithful.ProofF.RingSwitch2.L

  **Part L of `ring_switch`** (labels 1416 to 2320, `Defs.lean`'s map): one step of `ring_psi`, `psi += g_b * power`
  and `power = power.square()`, both inlined, from `PsiAt k b` at label 1416 to `PsiEnd k b` at label 2321.

  The product is `E`'s Karatsuba product as in part H, but with both operands masked inline: three `clmul`s, each two
  `clmul_low`s (the second on bit-reversed operands) and a reversal of that low product, then `reduce`; the square is
  `E::square` as in part J. The partial sums go through `0x100 .. 0x160`, dead at both cuts, and the code reloads the
  masks it overwrites. The proof is one executor run with stops, as part H's: between stretches the registers that
  hold the operands' reversals, the six `clmul_low`s, the three reversed products, the new `psi` and the square's
  spread halves are renamed to fresh values. No predicate is stated between 1416 and 2321, so the part has no chunk
  predicate (and no twin). The memory after the step's first five stores is made opaque, with the words the block
  reads from it stated.

  ## Main definitions

  * `LW`

  ## Main results

  * `psiAcc_succ`, `psi_limbs`, `l_post`
  * `partL`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.H
import Rv64mcFaithful.ProofF.RingSwitch2.J
import Rv64mcFaithful.ProofF.RingSwitch2.Late

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Field.EPowBlocks
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Parameters (E)
open Rv64mc.ProofF.Layout.FormEval (lo128_clmulB hi128_clmulB shr1_shl1 and_fe_shr63 m5_shl1_shr63 clmulLow_shr63)

/-- The frame slots part L writes (labels 1416 to 2317): `sp + 0x100 .. sp + 0x160` but the mask at `0x128`. -/
def LW (X : Ctx) (a : Word) : Prop :=
  ∃ c : Word, a = X.sp + c ∧ 0x100 ≤ c.toNat ∧ c.toNat ≤ 0x160 ∧ c.toNat ≠ 0x128

/-- `ring_psi`'s fold one step on. -/
theorem psiAcc_succ (g : List E) (v : E) {b : Nat} (hb : b < g.length) :
    psiAcc g v (b + 1) = psiStep (psiAcc g v b) (g.getD b 0) := by
  simp only [psiAcc, List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hb]

/-- **One step's limbs**: `psi + g_b * power` and `power.square()`, as the code computes them. -/
theorem psi_limbs (acc : E × E) (gB : E) :
    Model.limbs (psiStep acc gB).1 =
        ((Model.limbs acc.1).1 ^^^ (Model.eMul (Model.limbs gB) (Model.limbs acc.2)).1,
          (Model.limbs acc.1).2 ^^^ (Model.eMul (Model.limbs gB) (Model.limbs acc.2)).2) ∧
      Model.limbs (psiStep acc gB).2 = Model.eSquare (Model.limbs acc.2) := by
  refine ⟨?_, by rw [psiStep, Model.squareE, Model.limbs_ofLimbsW]⟩
  rw [psiStep, ← Model.eAdd_eq, ← Model.eMul_eq]
  rfl

section

variable {X : Ctx} {need : Nat}

/-- A written slot is on the stack below the saved registers. -/
theorem lw_stk (hX : X.Ok need) {a : Word} (h : LW X a) : Late.StkW X a := by
  obtain ⟨c, rfl, h1, h2, -⟩ := h
  have e : c = BitVec.ofNat 64 c.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  exact Late.stkW hX (by omega)

/-- **Step `b` done** (labels 1416 to 2321): `PsiEnd k b` from `PsiAt k b`'s facts, any stores to the written slots
(`LW`), and the registers at label 2321. -/
theorem l_post (hX : X.Ok need) {r R' : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hPM : PMasks X r M) {k b : Nat} (hb : b < 8) {chs : List E} {t' : Model.TState} {cb kb : Hole}
    {ibs : List Hole} (hIm : Im X M chs t' cb kb ibs) (hImg : Img X M chs cb k) (hfw : FrameW (LW X) M M')
    (hcd : M'.code = M.code)
    (hR : R' .x2 = X.sp ∧ R' .x1 = 0x3333333333333333#64 ∧ R' .x5 = 0x5555555555555555#64 ∧
      R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R' .x20 = 0x00ff00ff00ff00ff#64 ∧
      R' .x22 = 0x2222222222222222#64 ∧ R' .x23 = 0x1111111111111111#64 ∧ R' .x24 = 0x0000ffff0000ffff#64 ∧
      R' .x25 = 0x00000000ffffffff#64 ∧ R' .x27 = 0x4444444444444444#64 ∧ R' .x30 = 0x0f0f0f0f0f0f0f0f#64 ∧
      R' .x10 = BitVec.ofNat 64 (cb.addr + 0x88 + 16 * (b + 1)) ∧ R' .x6 = BitVec.ofNat 64 (cb.addr + 0x108) ∧
      R' .x21 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) (b + 1)).1).1 ∧
      R' .x17 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) (b + 1)).1).2 ∧
      R' .x11 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) (b + 1)).2).1 ∧
      R' .x12 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) (b + 1)).2).2) :
    PsiEnd X k b R' M' := by
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have keep : ∀ o, o < 0x290 → (o < 0x100 ∨ 0x160 < o ∨ o = 0x128) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hno => hfw _ fun ⟨c, h, h1, h2, h3⟩ => by
      have e := congrArg BitVec.toNat h
      simp only [Ctx.at_] at e
      rw [Late.eo hX ho, BitVec.toNat_add] at e
      have := c.isLt
      have h0 := at_toNat hX (o := 0) (by omega)
      simp only [Ctx.at_, BitVec.add_zero] at h0
      omega
  have kp : ∀ o, o < 0x290 → (o < 0x100 ∨ 0x160 < o ∨ o = 0x128) → ∀ v, M.getMem (X.at_ o) = v →
      M'.getMem (X.at_ o) = v :=
    fun o ho hno v h => (keep o ho hno).trans h
  have hfS : FrameW (Late.StkW X) M M' := hfw.mono fun a h => lw_stk hX h
  have hfL : FrameW (LowW X) M M' := hfS.mono fun a h => Late.stk_lowW h
  obtain ⟨m60, m128, m168, m170, m178, m180, m188, m190, m198, m1a0, m1a8, -⟩ := hPM
  obtain ⟨r2, r1, r5, r18, r19, r20, r22, r23, r24, r25, r27, r30, r10, r6, r21, r17, r11, r12⟩ := hR
  obtain ⟨hk, sd8, se0, se8, sf8, hEi⟩ := hImg
  have hH := hIm.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨g, hA, -⟩ := id hH
  have hin := live_in hA fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  obtain ⟨ib, rfl, hibF, -, -, hf0⟩ := hIm.2.2.2.2.2.2.2.2.2.2.1.resolve_left fun h => by simp [h.1] at hk
  have hii := InHeapB.of_canon hA (b := ib) (by simp)
  unfold InHeapB at hii
  have hlay := X.env.layout
  have hst := X.env.stat_le_stack
  have hsz : 16 * X.s.length ≤ ib.size := hibF.2.1 ▸ le_alignSize _
  have hsp := (Late.stkW hX (o := 0) (by omega)).1
  have hib : ibAddr M' X = ibAddr M X := keep 0xf0 (by omega) (by omega)
  refine ⟨Fr.keepL hX hF r2 hfL hcd, Inp.keepL hX hF hI hin hfL,
    ⟨kp _ (by omega) (by omega) _ m60, kp _ (by omega) (by omega) _ m128, kp _ (by omega) (by omega) _ m168,
      kp _ (by omega) (by omega) _ m170, kp _ (by omega) (by omega) _ m178, kp _ (by omega) (by omega) _ m180,
      kp _ (by omega) (by omega) _ m188, kp _ (by omega) (by omega) _ m190, kp _ (by omega) (by omega) _ m198,
      kp _ (by omega) (by omega) _ m1a0, kp _ (by omega) (by omega) _ m1a8,
      r1, r5, r18, r19, r20, r22, r23, r24, r25, r27, r30⟩, hb, chs, t', cb, kb, [ib],
    Late.im_keepS hX hF hIm hfS fun o ho => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; exact keep o (by omega) (by omega),
    ⟨hk, kp _ (by omega) (by omega) _ sd8, kp _ (by omega) (by omega) _ se0, kp _ (by omega) (by omega) _ se8,
      kp _ (by omega) (by omega) _ sf8, hib ▸ elistAtH_keep hEi hfw fun a h1 h2 hw => ?_⟩,
    r10, r6, r21, r17, r11, r12⟩
  have hw' := (lw_stk hX hw).1
  simp only [Ctx.at_] at hf0
  simp only [ibAddr, Ctx.at_, hf0, BitVec.toNat_ofNat, List.length_map, List.length_take] at h1 h2
  have : ib.addr % 2 ^ 64 = ib.addr := Nat.mod_eq_of_lt (by omega)
  have : min k (X.images (chs.drop 8)).length ≤ X.s.length := by simp [Ctx.images]
  omega

end

set_option hygiene false in
/-- The words the block reads from the memory after the step's first five stores, by name. -/
local macro "lsimp" : tactic => `(tactic| ((obtain ⟨kL, kH, k158, k150, k138, k140, k160, k060, k128, k168, k170,
  k178, k180, k188, k190, k198, k1a0, k1a8, k0f8⟩ := HF trivial) <;>
  simp only [kL, kH, k158, k150, k138, k140, k160, k060, k128, k168, k170, k178, k180, k188, k190, k198, k1a0, k1a8,
    k0f8, BitVec.add_zero]))

set_option hygiene false in
/-- The window and alignment side goals of the loads of `g_b` (`hWM`, `hG8`, `hGn`). -/
local macro "lside" : tactic => `(tactic| first
  | ((with_reducible refine hWM.heap ?_ ?_) <;> first | (rw [hG8]; omega) | (rw [hGn]; omega))
  | (rw [hG8]; omega)
  | (rw [hGn]; omega))

set_option hygiene false in
/-- `clmul_low` unfolded, then `ac_rfl`. -/
local macro "lcl" : tactic => `(tactic| (
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
  ac_rfl))

set_option hygiene false in
/-- `reduce64` unfolded, the shifts distributed, the zero terms dropped, then `ac_rfl`. -/
local macro "lfin" : tactic => `(tactic| (
  simp only [reduce64, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_or_distrib, shr1_shl1, and_fe_shr63, shr_shr_zero _ (show 64 ≤ 1 + 63 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 63 by decide), shr_shr_zero _ (show 64 ≤ 63 + 61 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 60 by decide), BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft,
    BitVec.or_zero, BitVec.zero_or]
  ac_rfl))

set_option maxHeartbeats 625000 in -- one executor run: 905 instructions, seventeen stops (the last at the cut), namings
set_option rv_sym.heap true in
/-- **Part L**: from `PsiAt k b` at label 1416 to `PsiEnd k b` at label 2321. -/
theorem partL {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {k b : Nat}
    (hk : ∀ r M, PsiEnd X k b r M → At X p i Q rest 4642 r M) {R : Reg → Word} {M : MachineState}
    (hS : PsiAt X k b R M) : At X p i Q rest 2832 R M := by
  obtain ⟨hF, hI, hPM, hb, chs, t', cb, kb, ibs, hIm, hImg, h10, h21, h17, h11, h12⟩ := hS
  obtain ⟨m60, m128, m168, m170, m178, m180, m188, m190, m198, m1a0, m1a8, h1, h5, h18, h19, h20, h22, h23, h24,
    h25, h27, h30⟩ := id hPM
  obtain ⟨-, -, -, -, sf8, -⟩ := id hImg
  obtain ⟨⟨hpre, -, hcbF, hEc⟩, -⟩ := id hIm
  have hlen := pre_length hpre
  obtain ⟨G, hG⟩ : ∃ a, a = BitVec.ofNat 64 (cb.addr + 0x88 + 16 * b) := ⟨_, rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ x, x = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b).1).1 := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ x, x = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b).1).2 := ⟨_, rfl⟩
  obtain ⟨pa, hpa⟩ : ∃ x, x = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b).2).1 := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ x, x = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b).2).2 := ⟨_, rfl⟩
  obtain ⟨ga, hga⟩ : ∃ x, x = (Model.limbs ((chs.drop 8).getD b 0)).1 := ⟨_, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ x, x = (Model.limbs ((chs.drop 8).getD b 0)).2 := ⟨_, rfl⟩
  rw [← hG] at h10
  rw [← hsa] at h21
  rw [← hsb] at h17
  rw [← hpa] at h11
  rw [← hpb] at h12
  have hR := And.intro hF.2.2.1 (And.intro h1 (And.intro h5 (And.intro h18 (And.intro h19 (And.intro h20
    (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25 (And.intro h27 (And.intro h30 (And.intro h10
    (And.intro h21 (And.intro h17 (And.intro h11 h12)))))))))))))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hX.win.after hcM
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hlay := X.env.layout
  obtain ⟨-, -, hc8, hclo, hchi, -⟩ := id hcbF
  have hGn : G.toNat = cb.addr + 0x88 + 16 * b := by rw [hG, BitVec.toNat_ofNat]; omega
  have hG8 : (G + 18446744073709551608#64).toNat = cb.addr + 0x80 + 16 * b := by
    rw [BitVec.toNat_add, hGn]; simp only [BitVec.toNat_ofNat]; omega
  have hgl : b < (chs.drop 8).length := by simp only [List.length_drop, hlen]; omega
  have hg8 : 8 + b < (chs.map Model.limbs).length := by simp only [List.length_map, hlen]; omega
  have hgd : Model.limbs ((chs.drop 8).getD b 0) = (chs.map Model.limbs)[8 + b] := by
    rw [List.getD_eq_getElem _ _ hgl, List.getElem_drop, List.getElem_map]
  have eL : M.getMem (G + 18446744073709551608#64) = ga := by
    have h := (hEc.2 (8 + b) hg8).1
    have e : G + 18446744073709551608#64 = BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (16 * (8 + b)) := by
      apply BitVec.eq_of_toNat_eq; rw [hG8, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [hga, hgd, e]
    simpa [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0] using h
  have eH : M.getMem G = gb := by
    have h := (hEc.2 (8 + b) hg8).2
    have e : G = BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (16 * (8 + b)) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hGn, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
    rw [hgb, hgd, e]
    simpa [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1] using h
  have g060 : M.getMem (X.sp + 96#64) = 0xaaaaaaaaaaaaaaaa#64 := m60
  have g128 : M.getMem (X.sp + 296#64) = 0x5555555555555555#64 := m128
  have g168 : M.getMem (X.sp + 360#64) = 0xff000000#64 := m168
  have g170 : M.getMem (X.sp + 368#64) = 0x3333333333333333#64 := m170
  have g178 : M.getMem (X.sp + 376#64) = 0x5555555555555555#64 := m178
  have g180 : M.getMem (X.sp + 384#64) = 0x0f0f0f0f0f0f0f0f#64 := m180
  have g188 : M.getMem (X.sp + 392#64) = 0xff00#64 := m188
  have g190 : M.getMem (X.sp + 400#64) = 0x2222222222222222#64 := m190
  have g198 : M.getMem (X.sp + 408#64) = 0x1111111111111111#64 := m198
  have g1a0 : M.getMem (X.sp + 416#64) = 0x4444444444444444#64 := m1a0
  have g1a8 : M.getMem (X.sp + 424#64) = 0x8888888888888888#64 := m1a8
  have g0f8 : M.getMem (X.sp + 248#64) = BitVec.ofNat 64 (cb.addr + 0x108) := sf8
  have hk' : ∀ (R' : Reg → Word) (M' : MachineState),
      FrameW (LW X) (((((M.setMem (X.sp + 344#64) pa).setMem (X.sp + 336#64) pb).setMem (X.sp + 312#64) sb).setMem
        (X.sp + 320#64) sa).setMem (X.sp + 352#64) G) M' →
      M'.code = M.code →
      (R' .x2 = X.sp ∧ R' .x1 = 0x3333333333333333#64 ∧ R' .x5 = 0x5555555555555555#64 ∧
        R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R' .x20 = 0x00ff00ff00ff00ff#64 ∧
        R' .x22 = 0x2222222222222222#64 ∧ R' .x23 = 0x1111111111111111#64 ∧ R' .x24 = 0x0000ffff0000ffff#64 ∧
        R' .x25 = 0x00000000ffffffff#64 ∧ R' .x27 = 0x4444444444444444#64 ∧ R' .x30 = 0x0f0f0f0f0f0f0f0f#64 ∧
        R' .x10 = G + 16#64 ∧ R' .x6 = BitVec.ofNat 64 (cb.addr + 0x108) ∧
        R' .x21 = sa ^^^ (Model.eMul (ga, gb) (pa, pb)).1 ∧ R' .x17 = sb ^^^ (Model.eMul (ga, gb) (pa, pb)).2 ∧
        R' .x11 = (Model.eSquare (pa, pb)).1 ∧ R' .x12 = (Model.eSquare (pa, pb)).2) →
      At X p i Q rest 4642 R' M' :=
    fun R' M' hfw hcd h => by
    obtain ⟨r2, r1, r5, r18, r19, r20, r22, r23, r24, r25, r27, r30, r10, r6, r21, r17, r11, r12⟩ := h
    have hf5 : FrameW (LW X) M (((((M.setMem (X.sp + 344#64) pa).setMem (X.sp + 336#64) pb).setMem
        (X.sp + 312#64) sb).setMem (X.sp + 320#64) sa).setMem (X.sp + 352#64) G) := by
      repeat (first | refine FrameW.setMem ?_ ⟨_, rfl, by decide, by decide, by decide⟩ | exact FrameW.refl _ _)
    have hS2 : Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b).1 = (sa, sb) := by rw [hsa, hsb]
    have hP2 : Model.limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b).2 = (pa, pb) := by rw [hpa, hpb]
    have hG2 : Model.limbs ((chs.drop 8).getD b 0) = (ga, gb) := by rw [hga, hgb]
    have hst := psiAcc_succ (chs.drop 8) (X.s.getD k 0) hgl
    have hl := psi_limbs (psiAcc (chs.drop 8) (X.s.getD k 0) b) ((chs.drop 8).getD b 0)
    rw [← hst, hS2, hP2, hG2] at hl
    refine hk _ _ (l_post hX hF hI hPM hb hIm hImg (hf5.trans hfw fun a h => h) hcd
      ⟨r2, r1, r5, r18, r19, r20, r22, r23, r24, r25, r27, r30, ?_, r6, ?_, ?_, ?_, ?_⟩)
    · rw [r10, hG]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [r21, hl.1]
    · rw [r17, hl.1]
    · rw [r11, hl.2]
    · rw [r12, hl.2]
  clear hk hF hI hPM hIm hImg hEc hcbF m60 m128 m168 m170 m178 m180 m188 m190 m198 m1a0 m1a8 h1 h5 h18 h19 h20 h22
    h23 h24 h25 h27 h30 h10 h21 h17 h11 h12 sf8
  unfold At
  rv_introT hR
  rv_symTH hp stop [2842] with [hn]
  have eo : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have rdM : ∀ o : Nat, o < 0x228 → o ≠ 344 → o ≠ 336 → o ≠ 312 → o ≠ 320 → o ≠ 352 →
      (((((M.setMem (X.sp + 344#64) pa).setMem (X.sp + 336#64) pb).setMem (X.sp + 312#64) sb).setMem
        (X.sp + 320#64) sa).setMem (X.sp + 352#64) G).getMem (X.sp + BitVec.ofNat 64 o) =
        M.getMem (X.sp + BitVec.ofNat 64 o) := fun o ho h1 h2 h3 h4 h5 => by
    rw [get_ne (by rw [eo o ho, eo 352 (by omega)]; omega), get_ne (by rw [eo o ho, eo 320 (by omega)]; omega),
      get_ne (by rw [eo o ho, eo 312 (by omega)]; omega), get_ne (by rw [eo o ho, eo 336 (by omega)]; omega),
      get_ne (by rw [eo o ho, eo 344 (by omega)]; omega)]
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have rdH : ∀ a : Word, cb.addr ≤ a.toNat → a.toNat < cb.addr + 256 →
      (((((M.setMem (X.sp + 344#64) pa).setMem (X.sp + 336#64) pb).setMem (X.sp + 312#64) sb).setMem
        (X.sp + 320#64) sa).setMem (X.sp + 352#64) G).getMem a = M.getMem a := fun a h1 h2 => by
    rw [get_ne (by rw [eo 352 (by omega)]; omega), get_ne (by rw [eo 320 (by omega)]; omega),
      get_ne (by rw [eo 312 (by omega)]; omega), get_ne (by rw [eo 336 (by omega)]; omega),
      get_ne (by rw [eo 344 (by omega)]; omega)]
  set M5 := ((((M.setMem (X.sp + 344#64) pa).setMem (X.sp + 336#64) pb).setMem (X.sp + 312#64) sb).setMem
    (X.sp + 320#64) sa).setMem (X.sp + 352#64) G with hM5
  have kL : M5.getMem (G + 18446744073709551608#64) = ga := by rw [hM5, rdH _ (by omega) (by omega), eL]
  have kH : M5.getMem G = gb := by rw [hM5, rdH _ (by omega) (by omega), eH]
  have k158 : M5.getMem (X.sp + 344#64) = pa := by
    rw [hM5, get_ne (by rw [eo 344 (by omega), eo 352 (by omega)]; omega),
      get_ne (by rw [eo 344 (by omega), eo 320 (by omega)]; omega),
      get_ne (by rw [eo 344 (by omega), eo 312 (by omega)]; omega),
      get_ne (by rw [eo 344 (by omega), eo 336 (by omega)]; omega), MachineState.getMem_setMem_eq]
  have k150 : M5.getMem (X.sp + 336#64) = pb := by
    rw [hM5, get_ne (by rw [eo 336 (by omega), eo 352 (by omega)]; omega),
      get_ne (by rw [eo 336 (by omega), eo 320 (by omega)]; omega),
      get_ne (by rw [eo 336 (by omega), eo 312 (by omega)]; omega), MachineState.getMem_setMem_eq]
  have k138 : M5.getMem (X.sp + 312#64) = sb := by
    rw [hM5, get_ne (by rw [eo 312 (by omega), eo 352 (by omega)]; omega),
      get_ne (by rw [eo 312 (by omega), eo 320 (by omega)]; omega), MachineState.getMem_setMem_eq]
  have k140 : M5.getMem (X.sp + 320#64) = sa := by
    rw [hM5, get_ne (by rw [eo 320 (by omega), eo 352 (by omega)]; omega), MachineState.getMem_setMem_eq]
  have k160 : M5.getMem (X.sp + 352#64) = G := by rw [hM5, MachineState.getMem_setMem_eq]
  have k060 : M5.getMem (X.sp + 96#64) = 0xaaaaaaaaaaaaaaaa#64 := by
    rw [hM5, rdM 96 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g060]
  have k128 : M5.getMem (X.sp + 296#64) = 0x5555555555555555#64 := by
    rw [hM5, rdM 296 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g128]
  have k168 : M5.getMem (X.sp + 360#64) = 0xff000000#64 := by
    rw [hM5, rdM 360 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g168]
  have k170 : M5.getMem (X.sp + 368#64) = 0x3333333333333333#64 := by
    rw [hM5, rdM 368 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g170]
  have k178 : M5.getMem (X.sp + 376#64) = 0x5555555555555555#64 := by
    rw [hM5, rdM 376 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g178]
  have k180 : M5.getMem (X.sp + 384#64) = 0x0f0f0f0f0f0f0f0f#64 := by
    rw [hM5, rdM 384 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g180]
  have k188 : M5.getMem (X.sp + 392#64) = 0xff00#64 := by
    rw [hM5, rdM 392 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g188]
  have k190 : M5.getMem (X.sp + 400#64) = 0x2222222222222222#64 := by
    rw [hM5, rdM 400 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g190]
  have k198 : M5.getMem (X.sp + 408#64) = 0x1111111111111111#64 := by
    rw [hM5, rdM 408 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g198]
  have k1a0 : M5.getMem (X.sp + 416#64) = 0x4444444444444444#64 := by
    rw [hM5, rdM 416 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g1a0]
  have k1a8 : M5.getMem (X.sp + 424#64) = 0x8888888888888888#64 := by
    rw [hM5, rdM 424 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g1a8]
  have k0f8 : M5.getMem (X.sp + 248#64) = BitVec.ofNat 64 (cb.addr + 0x108) := by
    rw [hM5, rdM 248 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g0f8]
  have hc5 : M5.code = M.code := by rw [hM5]; simp only [MachineState.code_setMem]
  clear_value M5
  have HF : True → (M5.getMem (G + 18446744073709551608#64) = ga ∧ M5.getMem G = gb ∧
      M5.getMem (X.sp + 344#64) = pa ∧ M5.getMem (X.sp + 336#64) = pb ∧ M5.getMem (X.sp + 312#64) = sb ∧
      M5.getMem (X.sp + 320#64) = sa ∧ M5.getMem (X.sp + 352#64) = G ∧
      M5.getMem (X.sp + 96#64) = 0xaaaaaaaaaaaaaaaa#64 ∧ M5.getMem (X.sp + 296#64) = 0x5555555555555555#64 ∧
      M5.getMem (X.sp + 360#64) = 0xff000000#64 ∧ M5.getMem (X.sp + 368#64) = 0x3333333333333333#64 ∧
      M5.getMem (X.sp + 376#64) = 0x5555555555555555#64 ∧ M5.getMem (X.sp + 384#64) = 0x0f0f0f0f0f0f0f0f#64 ∧
      M5.getMem (X.sp + 392#64) = 0xff00#64 ∧ M5.getMem (X.sp + 400#64) = 0x2222222222222222#64 ∧
      M5.getMem (X.sp + 408#64) = 0x1111111111111111#64 ∧ M5.getMem (X.sp + 416#64) = 0x4444444444444444#64 ∧
      M5.getMem (X.sp + 424#64) = 0x8888888888888888#64 ∧
      M5.getMem (X.sp + 248#64) = BitVec.ofNat 64 (cb.addr + 0x108)) :=
    fun _ => ⟨kL, kH, k158, k150, k138, k140, k160, k060, k128, k168, k170, k178, k180, k188, k190, k198, k1a0, k1a8,
      k0f8⟩
  clear kL kH k158 k150 k138 k140 k160 k060 k128 k168 k170 k178 k180 k188 k190 k198 k1a0 k1a8 k0f8
  clear hM5 rdM rdH eL eH g060 g128 g168 g170 g178 g180 g188 g190 g198 g1a0 g1a8 g0f8 hsa hsb hpa hpb hga hgb hgd
    hgl hg8 hlen
  obtain ⟨qa, hqa⟩ : ∃ x, x = ga.reverse := ⟨_, rfl⟩
  obtain ⟨ra, hra⟩ : ∃ x, x = pa.reverse := ⟨_, rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ x, x = ga ^^^ gb := ⟨_, rfl⟩
  obtain ⟨ps, hps⟩ : ∃ x, x = pa ^^^ pb := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ x, x = gb.reverse := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ x, x = pb.reverse := ⟨_, rfl⟩
  obtain ⟨qs, hqs⟩ : ∃ x, x = gs.reverse := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ x, x = ps.reverse := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ x, x = Model.clmulLow ga pa := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = Model.clmulLow qa ra := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = m0.reverse := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = Model.clmulLow gb pb := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = Model.clmulLow qb rb := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = m1.reverse := ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ : ∃ x, x = Model.clmulLow gs ps := ⟨_, rfl⟩
  obtain ⟨ms, hms⟩ : ∃ x, x = Model.clmulLow qs rs := ⟨_, rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ x, x = ms.reverse := ⟨_, rfl⟩
  rv_symTH hp stop [3088] with [hn]
  all_goals try lside
  refine total_upd .x14 (v := qa) ?_ ?_
  · rw [Tactic.rf_get_x14]; lsimp; rw [hqa]; exact reverse_net ga
  rw [Tactic.rf_set_x14]
  refine total_upd .x15 (v := ra) ?_ ?_
  · rw [Tactic.rf_get_x15]; lsimp; rw [hra]; exact reverse_net pa
  rw [Tactic.rf_set_x15]
  rv_symTH hp stop [3204] with [hn]
  refine total_upd .x11 (v := m0) ?_ ?_
  · rw [Tactic.rf_get_x11]; lsimp; rw [hm0]; lcl
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [3380] with [hn]
  refine total_upd .x1 (v := l0) ?_ ?_
  · rw [Tactic.rf_get_x1]; lsimp; rw [hl0]; lcl
  rw [Tactic.rf_set_x1]
  rv_symTH hp stop [3384] with [hn]
  refine total_upd .x15 (v := h0) ?_ ?_
  · rw [Tactic.rf_get_x15]; lsimp; rw [hh0]; exact reverse_net m0
  rw [Tactic.rf_set_x15]
  rv_symTH hp stop [3612] with [hn]
  refine total_upd .x11 (v := qb) ?_ ?_
  · rw [Tactic.rf_get_x11]; lsimp; rw [hqb]; exact reverse_net gb
  rw [Tactic.rf_set_x11]
  refine total_upd .x12 (v := rb) ?_ ?_
  · rw [Tactic.rf_get_x12]; lsimp; rw [hrb]; exact reverse_net pb
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [3732] with [hn]
  refine total_upd .x14 (v := m1) ?_ ?_
  · rw [Tactic.rf_get_x14]; lsimp; rw [hm1]; lcl
  rw [Tactic.rf_set_x14]
  rv_symTH hp stop [3818] with [hn]
  refine total_upd .x10 (v := gs) ?_ ?_
  · rw [Tactic.rf_get_x10]; lsimp; rw [hgs, BitVec.xor_comm]
  rw [Tactic.rf_set_x10]
  refine total_upd .x13 (v := ps) ?_ ?_
  · rw [Tactic.rf_get_x13]; lsimp; rw [hps, BitVec.xor_comm]
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [3860] with [hn]
  refine total_upd .x12 (v := l1) ?_ ?_
  · rw [Tactic.rf_get_x12]; lsimp; rw [hl1]; lcl
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [4118] with [hn]
  refine total_upd .x11 (v := qs) ?_ ?_
  · rw [Tactic.rf_get_x11]; lsimp; rw [hqs]; exact reverse_net gs
  rw [Tactic.rf_set_x11]
  refine total_upd .x13 (v := rs) ?_ ?_
  · rw [Tactic.rf_get_x13]; lsimp; rw [hrs]; exact reverse_net ps
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [4256] with [hn]
  refine total_upd .x10 (v := ms) ?_ ?_
  · rw [Tactic.rf_get_x10]; lsimp; rw [hms]; lcl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [4312] with [hn]
  refine total_upd .x13 (v := h1) ?_ ?_
  · rw [Tactic.rf_get_x13]; lsimp; rw [hh1]; exact reverse_net m1
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [4348] with [hn]
  refine total_upd .x11 (v := ls) ?_ ?_
  · rw [Tactic.rf_get_x11]; lsimp; rw [hls]; lcl
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [4364] with [hn]
  refine total_upd .x10 (v := hs) ?_ ?_
  · rw [Tactic.rf_get_x10]; lsimp; rw [hhs]; exact reverse_net ms
  rw [Tactic.rf_set_x10]
  obtain ⟨ps1, hps1⟩ : ∃ x, x = sa ^^^ (Model.eMul (ga, gb) (pa, pb)).1 := ⟨_, rfl⟩
  obtain ⟨ps2, hps2⟩ : ∃ x, x = sb ^^^ (Model.eMul (ga, gb) (pa, pb)).2 := ⟨_, rfl⟩
  rv_symTH hp stop [4442] with [hn]
  refine total_upd .x21 (v := ps1) ?_ ?_
  · rw [Tactic.rf_get_x21]; lsimp
    rw [hps1, eMul_eq_halves]
    simp only [lo128_clmulB, hi128_clmulB]
    simp only [← hqa, ← hra, ← hqb, ← hrb, ← hl0, ← hm0, ← hh0, ← hl1, ← hm1, ← hh1]
    lfin
  rw [Tactic.rf_set_x21]
  refine total_upd .x17 (v := ps2) ?_ ?_
  · rw [Tactic.rf_get_x17]; lsimp
    have hn1 : swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
        (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap m1))) = h1 := by rw [hh1]; exact reverse_net m1
    simp only [swapBits, bswap] at hn1
    simp only [m5_shl1_shr63]
    simp only [hn1]
    rw [hps2, eMul_eq_halves]
    simp only [lo128_clmulB, hi128_clmulB]
    rw [clmulLow_shr63 gb pb]
    simp only [← hqa, ← hra, ← hqb, ← hrb, ← hgs, ← hps, ← hqs, ← hrs, ← hl0, ← hm0, ← hh0,
      ← hl1, ← hm1, ← hh1, ← hls, ← hms, ← hhs]
    lfin
  rw [Tactic.rf_set_x17]
  rv_symTH hp stop [4578] with [hn]
  refine total_upd .x10 (v := (sprU (pb >>> 32 &&& 0xffffffff#64) ^^^ sprU (pa >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64) (by rw [Tactic.rf_get_x10]; lsimp; rfl) ?_
  rw [Tactic.rf_set_x10]
  refine total_upd .x15 (v := ((sprU (pb >>> 32 &&& 0xffffffff#64) ^^^ sprU (pa >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64) >>> 61) (by rw [Tactic.rf_get_x15]; lsimp; rfl) ?_
  rw [Tactic.rf_set_x15]
  refine total_upd .x16 (v := ((sprU (pb >>> 32 &&& 0xffffffff#64) ^^^ sprU (pa >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64) >>> 60) (by rw [Tactic.rf_get_x16]; lsimp; rfl) ?_
  rw [Tactic.rf_set_x16]
  refine total_upd .x11 (v := sprU (pa &&& 0xffffffff#64)) (by rw [Tactic.rf_get_x11]; lsimp; rfl) ?_
  rw [Tactic.rf_set_x11]
  refine total_upd .x12 (v := sprU (pb &&& 0xffffffff#64)) (by rw [Tactic.rf_get_x12]; lsimp; rfl) ?_
  rw [Tactic.rf_set_x12]
  refine total_upd .x13 (v := sprU (pb >>> 32 &&& 0xffffffff#64)) (by rw [Tactic.rf_get_x13]; lsimp; rfl) ?_
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [4642] with [hn]
  refine hk' _ _ ?_ (by simp only [MachineState.code_setMem]; exact hc5)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first | refine FrameW.setMem ?_ ⟨_, rfl, by decide, by decide, by decide⟩ | exact FrameW.refl _ _)
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x1]; lsimp
  · rw [Tactic.rf_get_x5]; lsimp
  · rw [Tactic.rf_get_x18]
  · rw [Tactic.rf_get_x19]
  · rw [Tactic.rf_get_x20]
  · rw [Tactic.rf_get_x22]; lsimp
  · rw [Tactic.rf_get_x23]; lsimp
  · rw [Tactic.rf_get_x24]
  · rw [Tactic.rf_get_x25]
  · rw [Tactic.rf_get_x27]; lsimp
  · rw [Tactic.rf_get_x30]; lsimp
  · rw [Tactic.rf_get_x10]; lsimp
  · rw [Tactic.rf_get_x6]; lsimp
  · rw [Tactic.rf_get_x21, hps1]
  · rw [Tactic.rf_get_x17, hps2]
  · rw [Tactic.rf_get_x11, eSquare_fst]; lsimp; ac_rfl
  · rw [Tactic.rf_get_x12, eSquare_snd]; lsimp; simp only [aaaa_shr63]; ac_rfl

end Rv64mc.ProofF.RingSwitch2
