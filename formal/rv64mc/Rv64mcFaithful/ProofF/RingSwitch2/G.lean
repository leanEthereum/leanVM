/-
  Rv64mcFaithful.ProofF.RingSwitch2.G

  **Part G of `ring_switch`** (labels 412 to 587, `Defs.lean`'s map): row `p`'s head, `f_p` loaded from `cb`, the
  reserve check (`8 p < 64`, so `do_reserve` at 1331 is not taken), `16 (p + 1)` into the frame, `f_p`'s 24 pieces
  (each limb's and their sum's masked classes and their bit reversals, `reverse_net`) into `0x68 .. 0x120`, `8 p` at
  `0x50`, to `MulAt p 0` at label 588.

  ## Main definitions

  * `stk`, `gst`

  ## Main results

  * `stk_code`, `stk_frame`, `stk_get`, `coefAcc_len`, `g_post`
  * `partG`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.F
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Parameters (E)

/-- **Stores to the frame** in order: `(o, v)` writes `v` at `sp + o`. -/
def stk (X : Ctx) (M : MachineState) (l : List (Nat × Word)) : MachineState :=
  l.foldl (fun m ov => m.setMem (X.at_ ov.1) ov.2) M

/-- The stores keep the code. -/
theorem stk_code {X : Ctx} {M : MachineState} {l : List (Nat × Word)} : (stk X M l).code = M.code := by
  induction l generalizing M with
  | nil => rfl
  | cons ov l ih => exact ih.trans MachineState.code_setMem

/-- **The stores write only their slots.** -/
theorem stk_frame {X : Ctx} {M : MachineState} {l : List (Nat × Word)} :
    FrameW (fun a => ∃ ov ∈ l, a = X.at_ ov.1) M (stk X M l) := by
  induction l generalizing M with
  | nil => intro a _; rfl
  | cons ov l ih =>
    intro a ha
    show (stk X (M.setMem (X.at_ ov.1) ov.2) l).getMem a = M.getMem a
    rw [ih a fun ⟨ov', h1, h2⟩ => ha ⟨ov', List.mem_cons_of_mem _ h1, h2⟩]
    exact MachineState.getMem_setMem_ne fun h => ha ⟨ov, List.mem_cons_self .., h⟩

/-- **A frame word after the stores**: the last store to it, else the word before. -/
theorem stk_get {X : Ctx} {need : Nat} (hX : X.Ok need) {M : MachineState} {l : List (Nat × Word)}
    (hl : ∀ ov ∈ l, ov.1 < 0x228) {o : Nat} (ho : o < 0x228) :
    (stk X M l).getMem (X.at_ o) =
      ((l.reverse.find? fun ov => ov.1 == o).map Prod.snd).getD (M.getMem (X.at_ o)) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l ov ih =>
    have h1 := hl ov (List.mem_append_right _ (List.mem_singleton_self _))
    have e : stk X M (l ++ [ov]) = (stk X M l).setMem (X.at_ ov.1) ov.2 := by
      simp only [stk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    by_cases h : ov.1 = o
    · subst h; simp [MachineState.getMem_setMem_eq]
    · rw [get_ne (by rw [at_toNat hX (by omega), at_toNat hX (by omega)]; omega),
        ih fun ov h => hl ov (List.mem_append_left _ h)]
      have hb : (ov.1 == o) = false := by simpa using h
      rw [hb]

/-- **The coefficients' and the powers' lengths** after `p` rows. -/
theorem coefAcc_len (f g : List E) (p : Nat) :
    (coefAcc f g p).1.length = (f.take p).length * g.length ∧ (coefAcc f g p).2.length = g.length := by
  suffices h : ∀ (l : List E) (acc : List E × List E), (l.foldl coefStep acc).1.length =
      acc.1.length + l.length * acc.2.length ∧ (l.foldl coefStep acc).2.length = acc.2.length by
    simpa [coefAcc] using h (f.take p) ([], g)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (coefStep acc a)
    rw [List.foldl_cons, h1, h2]
    simp only [coefStep, List.length_append, List.length_map, List.length_cons]
    exact ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, trivial⟩

/-- Row `q`'s head's frame stores (labels 421 to 584), in order: `16 (q + 1)`, `f_q`'s 24 pieces, `8 q`. -/
def gst (q : Nat) (lo hi rl rh xo rx : Word) : List (Nat × Word) :=
  [(0x58, BitVec.ofNat 64 (16 * q) + 16#64),
    (0x120, lo &&& 0x1111111111111111#64), (0x118, lo &&& 0x2222222222222222#64),
    (0x110, lo &&& 0x4444444444444444#64), (0x108, lo &&& 0x8888888888888888#64),
    (0x100, rl &&& 0x1111111111111111#64), (0xf8, rl &&& 0x2222222222222222#64),
    (0xf0, rl &&& 0x4444444444444444#64), (0xe8, rl &&& 0x8888888888888888#64),
    (0xe0, hi &&& 0x1111111111111111#64), (0xd8, hi &&& 0x2222222222222222#64),
    (0xd0, hi &&& 0x4444444444444444#64), (0xc8, hi &&& 0x8888888888888888#64),
    (0xc0, rh &&& 0x1111111111111111#64), (0xb8, rh &&& 0x2222222222222222#64),
    (0xb0, rh &&& 0x4444444444444444#64), (0xa8, rh &&& 0x8888888888888888#64),
    (0xa0, xo &&& 0x1111111111111111#64), (0x98, xo &&& 0x2222222222222222#64),
    (0x90, xo &&& 0x4444444444444444#64), (0x88, xo &&& 0x8888888888888888#64),
    (0x80, rx &&& 0x1111111111111111#64), (0x78, rx &&& 0x2222222222222222#64),
    (0x70, rx &&& 0x4444444444444444#64), (0x50, BitVec.ofNat 64 (8 * q)),
    (0x68, rx &&& 0x8888888888888888#64)]

section

variable {X : Ctx} {need : Nat}

/-- **Row `q`'s head stored** (labels 421 to 587): `MulAt q 0`. -/
theorem g_post (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {q : Nat} (hq : q < 8) {chs : List E} {t' : Model.TState} {cb kb pw : Hole}
    (hC : Co X M chs t' cb kb pw)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) q).1.map Model.limbs))
    (hEp : EListAtH M (BitVec.ofNat 64 pw.addr) ((coefAcc (chs.take 8) (chs.drop 8) q).2.map Model.limbs))
    {lo hi rl rh xo rx : Word} (hlo : lo = (Model.limbs (chs.getD q 0)).1)
    (hhi : hi = (Model.limbs (chs.getD q 0)).2) (hrl : rl = lo.reverse) (hrh : rh = hi.reverse)
    (hxo : xo = lo ^^^ hi) (hrx : rx = xo.reverse)
    (hR : R' .x2 = X.sp ∧ R' .x8 = 0x8888888888888888#64 ∧ R' .x9 = 0x5555555555555555#64 ∧
      R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R' .x22 = 0x2222222222222222#64 ∧
      R' .x23 = 0x1111111111111111#64 ∧ R' .x24 = 0x0000ffff0000ffff#64 ∧ R' .x25 = 0x00000000ffffffff#64 ∧
      R' .x27 = 0x4444444444444444#64 ∧ R' .x10 = 0#64 ∧
      R' .x11 = BitVec.ofNat 64 kb.addr + BitVec.ofNat 64 (8 * q) <<< 4 + 8#64 ∧
      R' .x12 = M.getMem (X.sp + 48#64) ∧ R' .x30 = 0xff00#64) :
    MulAt X q 0 R' (stk X M (gst q lo hi rl rh xo rx)) := by
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hst : (X.at_ 0x228).toNat = X.top.toNat - 0x290 + 0x228 := at_toNat hX (by omega)
  have hlay := X.env.layout
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  set l := gst q lo hi rl rh xo rx with hl
  have hof : l.map Prod.fst = [0x58, 0x120, 0x118, 0x110, 0x108, 0x100, 0xf8, 0xf0, 0xe8, 0xe0, 0xd8, 0xd0, 0xc8,
      0xc0, 0xb8, 0xb0, 0xa8, 0xa0, 0x98, 0x90, 0x88, 0x80, 0x78, 0x70, 0x50, 0x68] := rfl
  have hoff : ∀ ov ∈ l, ov.1 < 0x228 := fun ov h => by
    have key : ∀ o ∈ l.map Prod.fst, o < 0x228 := by rw [hof]; decide
    exact key _ (List.mem_map_of_mem h)
  have keep : ∀ o, o < 0x228 → o ∉ l.map Prod.fst → (stk X M l).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hno => stk_frame _ fun ⟨ov, h1, h2⟩ => hno (by
      have h3 := hoff ov h1
      have e := congrArg BitVec.toNat h2
      rw [at_toNat hX (by omega), at_toNat hX (by omega)] at e
      rw [show o = ov.1 by omega]; exact List.mem_map_of_mem h1)
  have sk : ∀ a, (∃ ov ∈ l, a = X.at_ ov.1) → X.env.stackLimit.toNat ≤ a.toNat ∧
      a.toNat < (X.at_ 0x228).toNat ∧ a.toNat < X.top.toNat := by
    rintro a ⟨ov, h1, rfl⟩
    have := hoff ov h1
    rw [at_toNat hX (by omega), hst]; omega
  have away : ∀ b n : Nat, b + n ≤ X.env.alloc.top → ∀ a : Word, (BitVec.ofNat 64 b).toNat ≤ a.toNat →
      a.toNat < (BitVec.ofNat 64 b).toNat + n → ¬ (∃ ov ∈ l, a = X.at_ ov.1) := fun b n hb a h1 h2 h => by
    have := (sk a h).1
    rw [BitVec.toNat_ofNat] at h1 h2
    have : b % 2 ^ 64 ≤ b := Nat.mod_le _ _
    omega
  have hfS : FrameW (fun a => ∃ ov ∈ l, a = X.at_ ov.1) M (stk X M l) := stk_frame
  have hfL : FrameW (LowW X) M (stk X M l) := hfS.mono fun a h => .inl (StepW.stack (sk a h).1 (sk a h).2.1)
  have hcd : (stk X M l).code = M.code := stk_code
  obtain ⟨⟨hpre, hT, hcF, hEc⟩, ⟨f0, f8, f10, f18, f20, f48, f40⟩, hkF, hpF, hck, hcp, hkp, hH, hkbt, s1f8,
    s200, s38, s30⟩ := hC
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hlen := pre_length hpre
  obtain ⟨m28, m60, m128, m180, m188, m190, m198, m1a0, m1a8, -⟩ := hMk
  obtain ⟨r2, r8, r9, r18, r19, r22, r23, r24, r25, r27, r10, r11, r12, r30⟩ := hR
  have hkl := coefAcc_len (chs.take 8) (chs.drop 8) q
  simp only [List.length_take, List.length_drop, hlen] at hkl
  have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
  have hk1 := hkF.2.2.2.2.1
  have hp1 := hpF.2.2.2.2.1
  have hc1 := hcF.2.2.2.2.1
  have kp : ∀ o, o < 0x228 → o ∉ l.map Prod.fst → ∀ v, M.getMem (X.at_ o) = v →
      (stk X M l).getMem (X.at_ o) = v :=
    fun o ho hno v h => (keep o ho hno).trans h
  refine ⟨Fr.keepL hX hF r2 hfL hcd, Inp.keepL hX hF hI hin hfL, ⟨kp _ (by omega) (by rw [hof]; decide) _ m28,
    kp _ (by omega) (by rw [hof]; decide) _ m60, kp _ (by omega) (by rw [hof]; decide) _ m128,
    kp _ (by omega) (by rw [hof]; decide) _ m180, kp _ (by omega) (by rw [hof]; decide) _ m188,
    kp _ (by omega) (by rw [hof]; decide) _ m190, kp _ (by omega) (by rw [hof]; decide) _ m198,
    kp _ (by omega) (by rw [hof]; decide) _ m1a0, kp _ (by omega) (by rw [hof]; decide) _ m1a8,
    r8, r9, r18, r19, r22, r23, r24, r25, r27⟩, chs, t', cb, kb, pw,
    ⟨⟨hpre, Tr.keep hX hF.1 hF.2.1 hin hT hfS fun a h => StepW.stack (sk a h).1 (sk a h).2.2, hcF,
      elistAtH_keep hEc hfS fun a h1 h2 => away cb.addr 256 hc1 a h1 (by
        simp only [List.length_map, hlen] at h2; omega)⟩,
      ⟨kp _ (by omega) (by rw [hof]; decide) _ f0, kp _ (by omega) (by rw [hof]; decide) _ f8,
        kp _ (by omega) (by rw [hof]; decide) _ f10, kp _ (by omega) (by rw [hof]; decide) _ f18,
        kp _ (by omega) (by rw [hof]; decide) _ f20, kp _ (by omega) (by rw [hof]; decide) _ f48,
        kp _ (by omega) (by rw [hof]; decide) _ f40⟩, hkF, hpF, hck, hcp, hkp,
      Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hfS
        (fun a h => .inl ⟨(sk a h).1, (sk a h).2.2⟩), hkbt,
      kp _ (by omega) (by rw [hof]; decide) _ s1f8, kp _ (by omega) (by rw [hof]; decide) _ s200,
      kp _ (by omega) (by rw [hof]; decide) _ s38, kp _ (by omega) (by rw [hof]; decide) _ s30⟩,
    ⟨hq, by omega, ?_, ?_, ?_, elistAtH_keep hEp hfS fun a h1 h2 => away pw.addr 128 hp1 a h1 (by
        simp only [List.length_map, hkl.2] at h2; omega), ?_⟩, ?_, ?_, ?_, r30⟩
  · rw [stk_get hX hoff (by omega)]; rfl
  · rw [stk_get hX hoff (by omega)]
    show BitVec.ofNat 64 (16 * q) + 16#64 = _
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro j hj
    rw [stk_get hX hoff (by omega)]
    subst hrx hxo hrl hrh hlo hhi
    interval_cases j <;> rfl
  · simp only [List.take_zero, List.map_nil, List.append_nil]
    exact elistAtH_keep hEk hfS fun a h1 h2 => away kb.addr 1024 hk1 a h1 (by
      simp only [List.length_map, hkl.1] at h2; have : min q 8 ≤ 7 := by omega
      have : min q 8 * 8 ≤ 56 := by omega
      omega)
  · rw [r10]; rfl
  · have e : BitVec.ofNat 64 (8 * q) <<< 4 = BitVec.ofNat 64 (16 * (8 * q)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    rw [r11, e]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [r12]; exact s30.trans (by simp)

end


set_option rv_sym.heap true in
/-- **Part G**: from `CoefAt q` at label 412 to `MulAt q 0` at label 588. Five runs, each register that holds a
reversal or a load renamed to its value (`total_upd`): `f_q`'s limbs, the three reversals (`reverse_net`), `kb`, the
limbs' sum. -/
theorem partG {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {q : Nat}
    (hk : ∀ r M, MulAt X q 0 r M → At X p i Q rest 1176 r M) {R : Reg → Word} {M : MachineState}
    (hS : CoefAt X q R M) : At X p i Q rest 824 R M := by
  obtain ⟨hF, hI, hMk, hq, chs, t', cb, kb, pw, hC, h26, h12, h30, h6, h13, s208, hEk, hEp⟩ := hS
  obtain ⟨-, -, -, -, -, -, -, -, -, h8, h9, h18, h19, h22, h23, h24, h25, h27⟩ := id hMk
  have hR := And.intro hF.2.2.1 (And.intro h6 (And.intro h8 (And.intro h9 (And.intro h12 (And.intro h13
    (And.intro h18 (And.intro h19 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25 (And.intro h26
    (And.intro h27 h30)))))))))))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨hpre, -, hcF, hEc⟩ := id hC.1
  obtain ⟨-, hcsz, hc8, hclo, hchi, -⟩ := id hcF
  have hlen := pre_length hpre
  have hq16 : q < chs.length := by omega
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hcbv : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have hcq : (BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (16 * q)).toNat = cb.addr + 16 * q := by
    rw [BitVec.toNat_add, hcbv, BitVec.toNat_ofNat]; omega
  have hcq8 : (BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (16 * q) + 8#64).toNat = cb.addr + 16 * q + 8 := by
    rw [BitVec.toNat_add, hcq, BitVec.toNat_ofNat]; omega
  obtain ⟨lo, hlo⟩ : ∃ x, x = (Model.limbs (chs.getD q 0)).1 := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ x, x = (Model.limbs (chs.getD q 0)).2 := ⟨_, rfl⟩
  obtain ⟨rl, hrl⟩ : ∃ x, x = lo.reverse := ⟨_, rfl⟩
  obtain ⟨rh, hrh⟩ : ∃ x, x = hi.reverse := ⟨_, rfl⟩
  obtain ⟨xo, hxo⟩ : ∃ x, x = lo ^^^ hi := ⟨_, rfl⟩
  obtain ⟨rx, hrx⟩ : ∃ x, x = xo.reverse := ⟨_, rfl⟩
  have e0 : M.getMem (BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (16 * q)) = lo := by
    have h := (hEc.2 q (by simpa using hq16)).1
    rw [hlo, List.getD_eq_getElem _ _ hq16]
    simpa [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0] using h
  have e1 : M.getMem (BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (16 * q) + 8#64) = hi := by
    have h := (hEc.2 q (by simpa using hq16)).2
    rw [hhi, List.getD_eq_getElem _ _ hq16]
    simpa [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1] using h
  have eo : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have s1f8 : M.getMem (X.sp + 504#64) = 64#64 := hC.2.2.2.2.2.2.2.2.2.1
  have s200 : M.getMem (X.sp + 512#64) = BitVec.ofNat 64 kb.addr := hC.2.2.2.2.2.2.2.2.2.2.1
  have hk' : ∀ R' : Reg → Word, (R' .x2 = X.sp ∧ R' .x8 = 0x8888888888888888#64 ∧
      R' .x9 = 0x5555555555555555#64 ∧ R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧
      R' .x22 = 0x2222222222222222#64 ∧
      R' .x23 = 0x1111111111111111#64 ∧ R' .x24 = 0x0000ffff0000ffff#64 ∧ R' .x25 = 0x00000000ffffffff#64 ∧
      R' .x27 = 0x4444444444444444#64 ∧ R' .x10 = 0#64 ∧
      R' .x11 = BitVec.ofNat 64 kb.addr + BitVec.ofNat 64 (8 * q) <<< 4 + 8#64 ∧
      R' .x12 = M.getMem (X.sp + 48#64) ∧ R' .x30 = 0xff00#64) →
      At X p i Q rest 1176 R' (stk X M (gst q lo hi rl rh xo rx)) := fun R' h =>
    hk _ _ (g_post hX hF hI hMk hq hC hEk hEp hlo hhi hrl hrh hxo hrx h)
  clear hk hF hI hMk hC hEk hEp hEc hcF hpre hwf h8 h9 h18 h19 h22 h23 h24 h25 h27 h26 h12 h30 h6 h13 s208
  unfold At
  rv_introT hR
  rv_symTH hp stop [838, 2662] with [hn]
  all_goals try first
    | exact hWM.heap (by rw [hcq]; omega) (by rw [hcq]; omega)
    | (rw [hcq]; omega)
    | exact hWM.heap (by rw [hcq8]; omega) (by rw [hcq8]; omega)
    | (rw [hcq8]; omega)
  · -- `do_reserve` (label 1331) is not taken: `64 - 8 q > 7`
    exfalso
    rw [s1f8, BitVec.le_def, BitVec.toNat_sub] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  refine total_upd .x20 (v := lo) (by rw [Tactic.rf_get_x20, e0]) ?_
  rw [Tactic.rf_set_x20]
  refine total_upd .x26 (v := hi) (by rw [Tactic.rf_get_x26, e1]) ?_
  rw [Tactic.rf_set_x26]
  rv_symTH hp stop [934] with [hn]
  refine total_upd .x12 (v := rl) (by rw [Tactic.rf_get_x12, hrl]; exact reverse_net lo) ?_
  rw [Tactic.rf_set_x12]
  refine total_upd .x11 (v := BitVec.ofNat 64 kb.addr) (by rw [Tactic.rf_get_x11]; exact s200) ?_
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1038] with [hn]
  refine total_upd .x12 (v := rh) (by rw [Tactic.rf_get_x12, hrh]; exact reverse_net hi) ?_
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [1052] with [hn]
  refine total_upd .x13 (v := xo) (by rw [Tactic.rf_get_x13, hxo, BitVec.xor_comm]) ?_
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [1148] with [hn]
  refine total_upd .x12 (v := rx) (by rw [Tactic.rf_get_x12, hrx]; exact reverse_net xo) ?_
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [1176] with [hn]
  refine hk' _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Rv64mc.ProofF.RingSwitch2
