/-
  Rv64mcFaithful.ProofF.RingSwitch2.K

  **Part K of `ring_switch`** (`Defs.lean`'s map, labels 1343 to 1415 and 2331 to 2338): from `CoefDone`, the
  coefficients' `Vec` copied, the powers freed (`deallocate` at 1354), then for an empty `s` the target's loop
  `TgtAt 0`, else the images allocated (`allocate_first_fit` at 1368) and the images' loop head `PsiAt 0 0`, or the
  halt when there is no room for them.

  ## Main results

  * `K.k_post`: the images allocated, to the images' loop head `PsiHd 0`
  * `K.k_empty`: an empty `s`, to `TgtAt 0`
  * `partK`: `CoefDone` to `PsiAt 0 0`, `TgtAt 0` or the stop
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Late

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Protocol.Verifier (gen)

namespace K

open Late

variable {X : Ctx} {need : Nat}

/-- **A block the call allocated is `Fresh`**, with more blocks in use than the entry's. -/
theorem fresh' {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {g g' : LHeap} {lv : List Hole}
    (hl : ∀ b ∈ X.live, b ∈ lv) {τ s al q : Nat} {m : MachineState} (hN : AllocNew X.env g lv τ s al q g' m)
    {n : Nat} (hn : alignSize s = alignSize n) (hns : n ≤ alignSize s) : Fresh X ⟨q, alignSize s⟩ n := by
  obtain ⟨⟨-, -, -, ⟨-, -, hot, hoq, -, -, hos, -⟩, -⟩, -⟩ := hF
  have hc := hN.mem.1.2.2.1
  have hlo := hN.lo
  have hhi := hN.hi
  have hs := X.env.alloc_ok.2.2.1
  have hq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := X.env.layout; have := X.env.staticLo.isLt; omega)]
  have ap : ∀ {x : Word} {k : Nat}, 0 < k → OffFree X.env X.live x k →
      Apart (BitVec.ofNat 64 q) (alignSize s) x k :=
      fun {x k} hk ho => by
    unfold Apart
    rw [hq]
    rcases ho with h0 | ⟨h3, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b (hl b hb)
      unfold Disj Hole.stop at hd
      simp only at hd
      omega
  exact ⟨fun h => hN.fresh (hl _ h), hn, hN.al8, hlo, show q + n ≤ _ by omega, ap (by decide) hos,
    ap (by decide) hot,
    ap (by decide) hoq⟩


/-- The memory at the images' loop head from part K: the images' block's words stored after the allocation. -/
def kMf (X : Ctx) (m2 : MachineState) (cb : Hole) : MachineState :=
  ((((((((m2.setMem (X.sp + 216#64) (BitVec.ofNat 64 cb.addr + 136#64)).setMem 0xa0002008#64
    (m2.getMem 0xa0002008#64 + m2.getMem (X.sp + 544#64))).setMem (X.sp + 376#64) 6148914691236517205#64).setMem
    (X.sp + 240#64) (m2.getMem (X.sp + 528#64))).setMem (X.sp + 248#64) (BitVec.ofNat 64 cb.addr + 264#64)).setMem
    (X.sp + 384#64) 1085102592571150095#64).setMem (X.sp + 368#64) 3689348814741910323#64).setMem
    (X.sp + 360#64) 4278190080#64).setMem (X.sp + 392#64) 65280#64

/-- The memory at the powers' free (label 1354): the coefficients' `Vec` copied to `0x1b0`. -/
def kM1 (X : Ctx) (M : MachineState) : MachineState :=
  ((M.setMem (X.sp + 432#64) (M.getMem (X.sp + 504#64))).setMem (X.sp + 440#64) (M.getMem (X.sp + 512#64))).setMem
    (X.sp + 448#64) (M.getMem (X.sp + 520#64))

set_option hygiene false in
/-- A word part K stored to the frame, read back. -/
local macro "kv" : tactic => `(tactic| (
  simp only [Ctx.at_, kMf]
  simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
    only [gne, MachineState.getMem_setMem_eq]))

set_option hygiene false in
/-- A word part K copied before the free (`0x1b0 .. 0x1c0`), read back through the allocation and the free. -/
local macro "kr" : tactic => `(tactic| (
  simp only [Ctx.at_, kMf]
  simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
    only [gne]
  rw [rd_aff hX h14b (by omega) (by omega)]
  simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
    only [gne]
  rw [rd_free hX h14a (by omega)]
  simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
    only [kM1, gne, MachineState.getMem_setMem_eq]))

/-- **Part K's images allocated** (labels 1369 to 1404): the images' loop head `PsiHd 0` at label 1405. -/
theorem k_post (hX : X.Ok need) {r R : Reg → Word} {M m1 m2 : MachineState} {u v208 : Word} (hF : Fr X r M)
    (hI : Inp X M) (hMk : Masks X r M) {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb pw : Hole}
    (hCo : Co X M chs t' cb kb pw) (h208 : M.getMem (X.at_ 0x208) = 64#64)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) 8).1.map Model.limbs))
    {g : LHeap} (hAg : AllocAt X.env.alloc M g (pw :: kb :: cb :: X.live)) {l' : HoleList}
    (h14a : ∀ a, ¬ StepW X.env (kb :: cb :: X.live) X.sp a → m1.getMem a = (kM1 X M).getMem a)
    (hv208 : v208 = BitVec.ofNat 64 (16 * X.s.length))
    (h14b : ∀ a, ¬(StepW X.env (kb :: cb :: X.live) X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → m2.getMem a = ((m1.setMem 0xa0002008#64 u).setMem (X.sp + 208#64) v208).getMem a)
    {sz al : Nat} (hsz : sz = 16 * X.s.length) (hal : al = 8)
    (h16b : (∃ q g', AffNew X.env ⟨l', g.used - pw.size⟩ (kb :: cb :: X.live) (X.τ + ringSwitchP 0) sz al q g'
      (X.sp + 528#64).toNat 0xa0002008#64 m2) ∨ AffErr ⟨l', g.used - pw.size⟩ sz al (X.sp + 528#64).toNat m2)
    (h17b : m2.code = M.code) (hc : ¬ m2.getMem (X.sp + 536#64) = 0#64) (hs0 : X.s ≠ [])
    (hR : R .x2 = X.sp ∧ R .x5 = 0#64 ∧ R .x1 = 0x3333333333333333#64 ∧ R .x18 = 0x3333333333333333#64 ∧
      R .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x20 = 0x00ff00ff00ff00ff#64 ∧ R .x22 = 0x2222222222222222#64 ∧
      R .x23 = 0x1111111111111111#64 ∧ R .x24 = 0x0000ffff0000ffff#64 ∧ R .x25 = 0x00000000ffffffff#64 ∧
      R .x27 = 0x4444444444444444#64 ∧ R .x30 = 0x0f0f0f0f0f0f0f0f#64) :
    PsiHd X 0 R (kMf X m2 cb) := by
  subst hsz hal
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have ht := hX.win.top_le
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hX.alloc]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by
    rw [eo hX (o := 536) (by omega), eo hX (o := 528) (by omega)]
  have e544 : (X.sp + 544#64).toNat = (X.sp + 528#64).toNat + 16 := by
    rw [eo hX (o := 544) (by omega), eo hX (o := 528) (by omega)]
  obtain ⟨q, g', hN⟩ := AffNew.of_ne h16b e536 hc
  have hq := hN.ptr _ rfl
  have hD := hN.done _ e544
  have stk : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.alloc.heap ∨
      X.env.alloc.heap + X.env.alloc.statSize ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo hX (by omega)]; omega
  have stk' : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.alloc.bottom ∨
      X.env.alloc.top ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo hX (by omega)]; omega
  have hD1 := hD.under (s' := X.sp + 216#64) (w := BitVec.ofNat 64 cb.addr + 136#64) (stk 216 (by omega))
    (stk' 216 (by omega))
  -- the writes
  set WK := StepW X.env (kb :: cb :: X.live) (X.at_ 0x228) with hWK
  have sW : ∀ o : Nat, o < 0x228 → WK (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => StepW.stack (by rw [eo hX (by omega)]; omega) (by rw [eo hX (by omega), e228]; omega)
  have sA : WK 0xa0002008#64 := StepW.static (by rw [eA]) (by rw [eA, (imgFacts hX.alloc).2.1]; omega)
  have hW2 : ∀ a, (StepW X.env (kb :: cb :: X.live) X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → WK a := by
    have e5 := eo hX (o := 528) (by omega)
    rintro a (h | h | h | h)
    · exact h.mono (fun b hb => hb) (by rw [e228]; omega)
    · subst h; exact sW 528 (by omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, e5]; simp; omega)
        (by rw [BitVec.toNat_add, e5, e228]; simp; omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, e5]; simp; omega)
        (by rw [BitVec.toNat_add, e5, e228]; simp; omega)
  have hfM : FrameW WK M (kMf X m2 cb) := by
    have h1 : FrameW WK M (kM1 X M) :=
      (((FrameW.refl _ M).setMem (sW 432 (by omega))).setMem (sW 440 (by omega))).setMem (sW 448 (by omega))
    have h2 : FrameW WK M m1 := h1.trans (show FrameW _ _ m1 from h14a) fun a h =>
      h.mono (fun b hb => hb) (by rw [e228]; omega)
    have h3 : FrameW WK M m2 := ((h2.setMem sA).setMem (sW 208 (by omega))).trans (show FrameW _ _ m2 from h14b) hW2
    exact ((((((((h3.setMem (sW 216 (by omega))).setMem sA).setMem (sW 376 (by omega))).setMem
      (sW 240 (by omega))).setMem (sW 248 (by omega))).setMem (sW 384 (by omega))).setMem (sW 368 (by omega))).setMem
      (sW 360 (by omega))).setMem (sW 392 (by omega))
  have hcf : (kMf X m2 cb).code = M.code := by simp only [kMf, MachineState.code_setMem]; exact h17b
  -- the slots: through the stores, the allocation, the `used` store and the free
  have rd : ∀ o : Nat, o < 0x228 →
      o ∉ [216, 376, 240, 248, 384, 368, 360, 392, 208, 528, 536, 544, 432, 440, 448] →
      (kMf X m2 cb).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hm => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hm
    simp only [Ctx.at_, kMf]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_aff hX h14b (by omega) (by omega)]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_free hX h14a (by omega)]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [kM1, gne]
  have st : ∀ o : Nat, o < 0x228 → ∀ w : Word, (X.sp + BitVec.ofNat 64 o) ≠ 0xa0002008#64 := fun o ho w h => by
    have := congrArg BitVec.toNat h; rw [eo hX (by omega), eA] at this; omega
  obtain ⟨hCh, hFx, hkF, hpF, hcbk, hcbp, hkp, -, hkbt, h1f8, h200, -, -⟩ := id hCo
  obtain ⟨m28, m60, m128, -, -, m190, m198, m1a0, m1a8, -⟩ := hMk
  obtain ⟨hF', hI', hCh', hFx', hEk'⟩ := k_keep hX hF hI hCo hEk hAg hfM hcf hR.1 (by
    intro o ho; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact rd _ (by omega) (by simp))
  have hib := fresh' hF (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hD rfl (le_alignSize _)
  have hfr := hD.fresh
  have hns : X.s.length ≠ 0 := fun h => hs0 (List.length_eq_zero_iff.1 h)
  have hsl := s_len hF
  have hq' : (BitVec.ofNat 64 q).toNat = q := by
    have := hD.hi; rw [hat] at this; rw [BitVec.toNat_ofNat]; omega
  have hcbn : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hCh.2.2.1.2.2.2.2.1; rw [hat] at this; rw [BitVec.toNat_ofNat]; omega
  -- the frame's words this part stored
  have v1b0 : (kMf X m2 cb).getMem (X.at_ 0x1b0) = 64#64 := by kr; simpa only [Ctx.at_] using h1f8
  have v1b8 : (kMf X m2 cb).getMem (X.at_ 0x1b8) = BitVec.ofNat 64 kb.addr := by
    kr; simpa only [Ctx.at_] using h200
  have v1c0 : (kMf X m2 cb).getMem (X.at_ 0x1c0) = 64#64 := by kr; simpa only [Ctx.at_] using h208
  have v168 : (kMf X m2 cb).getMem (X.at_ 0x168) = 4278190080#64 := by kv
  have v170 : (kMf X m2 cb).getMem (X.at_ 0x170) = 3689348814741910323#64 := by kv
  have v178 : (kMf X m2 cb).getMem (X.at_ 0x178) = 6148914691236517205#64 := by kv
  have v180 : (kMf X m2 cb).getMem (X.at_ 0x180) = 1085102592571150095#64 := by kv
  have v188 : (kMf X m2 cb).getMem (X.at_ 0x188) = 65280#64 := by kv
  have vd8 : (kMf X m2 cb).getMem (X.at_ 0xd8) = BitVec.ofNat 64 cb.addr + 136#64 := by kv
  have vf0 : (kMf X m2 cb).getMem (X.at_ 0xf0) = m2.getMem (X.sp + 528#64) := by kv
  have vf8 : (kMf X m2 cb).getMem (X.at_ 0xf8) = BitVec.ofNat 64 cb.addr + 264#64 := by kv
  have vd0 : (kMf X m2 cb).getMem (X.at_ 0xd0) = BitVec.ofNat 64 (16 * X.s.length) := by
    simp only [Ctx.at_, kMf]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_aff hX h14b (by omega) (by omega), MachineState.getMem_setMem_eq, hv208]
  have rsP : ringSwitchP X.s.length = ringSwitchP 0 + alignSize (16 * X.s.length) := by
    simp only [ringSwitchP, allocP, GenF.Layouts.E.byteSize, Nat.mul_zero, ↓reduceIte, Nat.mul_eq_zero, hns,
      OfNat.ofNat_ne_zero, false_or]; omega
  have hHp : Hp X (kMf X m2 cb) ([⟨q, alignSize (16 * X.s.length)⟩] ++ kb :: cb :: X.live)
      (ringSwitchP X.s.length) :=
    ⟨g', (allocAtS_stk hX (o := 392) (allocAtS_stk hX (o := 360) (allocAtS_stk hX (o := 368)
      (allocAtS_stk hX (o := 384)
      (allocAtS_stk hX (o := 248) (allocAtS_stk hX (o := 240) (allocAtS_stk hX (o := 376) ⟨hD1.mem⟩ (by omega))
      (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)).get, by
        have := hD1.top; rw [rsP]; omega⟩
  refine ⟨hF', hI', ⟨(rd 0x60 (by omega) (by simp)).trans m60, (rd 0x128 (by omega) (by simp)).trans m128,
    v168, v170, v178, v180, v188, (rd 0x190 (by omega) (by simp)).trans m190,
    (rd 0x198 (by omega) (by simp)).trans m198, (rd 0x1a0 (by omega) (by simp)).trans m1a0,
    (rd 0x1a8 (by omega) (by simp)).trans m1a8, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
    hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.1,
    hR.2.2.2.2.2.2.2.2.2.2.2⟩, hR.2.1, chs, t', cb, kb, [⟨q, alignSize (16 * X.s.length)⟩],
    ⟨hCh', hFx', hkF, hcbk, hkbt, v1b0, v1b8, v1c0, hEk', vd0, .inr ⟨_, rfl, hib,
      fun h => hfr (by rw [h]; simp), fun h => hfr (by rw [h]; simp), ?_⟩, hHp⟩,
    List.length_pos_of_ne_nil hs0, ?_, ?_, ?_⟩
  · rw [vf0]; exact BitVec.eq_of_toNat_eq (by rw [hq, hq'])
  · rw [vd8]; exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, hcbn, BitVec.toNat_ofNat])
  · rw [vf8]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, hcbn, BitVec.toNat_ofNat])
  · have hib0 : ibAddr (kMf X m2 cb) X = BitVec.ofNat 64 q := by
      unfold ibAddr; rw [vf0]; exact BitVec.eq_of_toNat_eq (by rw [hq, hq'])
    refine ⟨?_, fun k hk => absurd hk (by simp)⟩
    simp only [List.take_zero, List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, hib0, hq']
    have := hD.hi; rw [hat] at this; omega

/-- **Part K with an empty `s`** (labels 1362 and 2332 to 2338): no images; the target's loop `TgtAt 0` at label
2339, the images' address the dangling `8`. -/
theorem k_empty (hX : X.Ok need) {r R : Reg → Word} {M m1 : MachineState} {u v208 : Word} (hF : Fr X r M)
    (hI : Inp X M) {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb pw : Hole}
    (hCo : Co X M chs t' cb kb pw) (h208 : M.getMem (X.at_ 0x208) = 64#64)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) 8).1.map Model.limbs))
    {g : LHeap} (hAg : AllocAt X.env.alloc M g (pw :: kb :: cb :: X.live)) {l' : HoleList} {used : Nat}
    (hl'hi : l'.hi ≤ X.τ + ringSwitchP 0)
    (h14a : ∀ a, ¬ StepW X.env (kb :: cb :: X.live) X.sp a → m1.getMem a = (kM1 X M).getMem a)
    (h19a : m1.code = M.code) (hv208 : v208 = BitVec.ofNat 64 (16 * X.s.length))
    (h18a : AllocAtS X.env (m1.setMem 0xa0002008#64 u) ⟨l', used⟩ (kb :: cb :: X.live)) (hs0 : X.s = [])
    (hR : R .x2 = X.sp ∧ R .x21 = 7#64 ∧ R .x23 = BitVec.ofNat 64 cb.addr + 120#64 ∧ R .x18 = 0#64 ∧
      R .x19 = 0#64 ∧ R .x24 = 2#64 ∧ R .x25 = 0#64) :
    TgtAt X 0 R (((m1.setMem 0xa0002008#64 u).setMem (X.sp + 208#64) v208).setMem (X.sp + 240#64) 8#64) := by
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have ht := hX.win.top_le
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hX.alloc]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  set WK := StepW X.env (kb :: cb :: X.live) (X.at_ 0x228) with hWK
  have sW : ∀ o : Nat, o < 0x228 → WK (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => StepW.stack (by rw [eo hX (by omega)]; omega) (by rw [eo hX (by omega), e228]; omega)
  have sA : WK 0xa0002008#64 := StepW.static (by rw [eA]) (by rw [eA, (imgFacts hX.alloc).2.1]; omega)
  set Me := ((m1.setMem 0xa0002008#64 u).setMem (X.sp + 208#64) v208).setMem (X.sp + 240#64) 8#64 with hMe
  have hfM : FrameW WK M Me := by
    have h1 : FrameW WK M (kM1 X M) :=
      (((FrameW.refl _ M).setMem (sW 432 (by omega))).setMem (sW 440 (by omega))).setMem (sW 448 (by omega))
    have h2 : FrameW WK M m1 := h1.trans (show FrameW _ _ m1 from h14a) fun a h =>
      h.mono (fun b hb => hb) (by rw [e228]; omega)
    exact ((h2.setMem sA).setMem (sW 208 (by omega))).setMem (sW 240 (by omega))
  have hcf : Me.code = M.code := by simp only [hMe, MachineState.code_setMem]; exact h19a
  have rd : ∀ o : Nat, o < 0x228 → o ∉ [208, 240, 432, 440, 448] → Me.getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o ho hm => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hm
    simp only [Ctx.at_, hMe]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_free hX h14a (by omega)]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [kM1, gne]
  obtain ⟨hCh, hFx, hkF, hpF, hcbk, hcbp, hkp, -, hkbt, h1f8, h200, -, -⟩ := id hCo
  obtain ⟨hF', hI', hCh', hFx', hEk'⟩ := k_keep hX hF hI hCo hEk hAg hfM hcf hR.1 (by
    intro o ho; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact rd _ (by omega) (by simp))
  have hcbn : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by
    have := hCh.2.2.1.2.2.2.2.1; rw [hat] at this; rw [BitVec.toNat_ofNat]; omega
  have v1b0 : Me.getMem (X.at_ 0x1b0) = 64#64 := by
    simp only [Ctx.at_, hMe]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_free hX h14a (by omega)]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [kM1, gne, MachineState.getMem_setMem_eq]
    simpa only [Ctx.at_] using h1f8
  have v1b8 : Me.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 kb.addr := by
    simp only [Ctx.at_, hMe]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_free hX h14a (by omega)]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [kM1, gne, MachineState.getMem_setMem_eq]
    simpa only [Ctx.at_] using h200
  have v1c0 : Me.getMem (X.at_ 0x1c0) = 64#64 := by
    simp only [Ctx.at_, hMe]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne]
    rw [rd_free hX h14a (by omega)]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [kM1, MachineState.getMem_setMem_eq]
    simpa only [Ctx.at_] using h208
  have vd0 : Me.getMem (X.at_ 0xd0) = BitVec.ofNat 64 (16 * X.s.length) := by
    simp only [Ctx.at_, hMe]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [gne, MachineState.getMem_setMem_eq]
    exact hv208
  have vf0 : ibAddr Me X = 8#64 := by
    simp only [ibAddr, Ctx.at_, hMe]
    simp (disch := first | (rw [eo hX (by omega), eo hX (by omega)]; omega) | (rw [eo hX (by omega), eA]; omega))
      only [MachineState.getMem_setMem_eq]
  have hHp : Hp X Me ([] ++ kb :: cb :: X.live) (ringSwitchP X.s.length) :=
    ⟨_, (allocAtS_stk hX (o := 240) (allocAtS_stk hX (o := 208) h18a (by omega)) (by omega)).get, by
      rw [hs0]; exact hl'hi⟩
  have ht0 : tgtAcc (X.images (chs.drop 8)) (chs.take 8) 0 = (0, gen) := by simp [tgtAcc]
  have hl0 : Model.limbs (0 : LeanVM.Parameters.E) = (0#64, 0#64) := by decide
  have hlg : Model.limbs gen = (2#64, 0#64) := by decide
  have hT0 : Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 0).1 = (0#64, 0#64) := by rw [ht0]; exact hl0
  have hT1 : Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 0).2 = (2#64, 0#64) := by rw [ht0]; exact hlg
  refine ⟨hF', hI', by omega, chs, t', cb, kb, [], ⟨hCh', hFx', hkF, hcbk, hkbt, v1b0, v1b8, v1c0, hEk', vd0,
    .inl ⟨hs0, rfl⟩, hHp⟩, ⟨?_, fun _ => vf0⟩, hR.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ctx.images, hs0, List.map_nil]
    have h8 : (8#64 : Word).toNat = 8 := rfl
    exact ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, vf0, h8]; omega,
      fun k hk => absurd hk (by simp)⟩
  · rw [hR.2.2.1]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, hcbn, BitVec.toNat_ofNat])
  -- the limbs rewritten, so that the kernel never unfolds `Model.limbs`
  · rw [hT0]; exact hR.2.2.2.1
  · rw [hT0]; exact hR.2.2.2.2.1
  · rw [hT1]; exact hR.2.2.2.2.2.1
  · rw [hT1]; exact hR.2.2.2.2.2.2

set_option rv_sym.heap true in
/-- **No room for the images** (labels 1371, 2479, 2480): the jump to the halt, the contract's stop. -/
theorem k_halt {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {rest : List Frame}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need) (hHalt : HaltH X.env p L.halt.idx)
    (hstop : Stp X p Q) (hnr : ¬ Room X.env.alloc X.τ (ringSwitchP (X.regs .x13).toNat)) {R : Reg → Word}
    {M : MachineState} (hR : R .x2 = X.sp) (hc : M.code = X.m.code) (hst : X.env.1 M) :
    At X p i Q rest 2742 R M := by
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hWM : WindowsH X.env X.top M := hW.after hc
  unfold At
  rv_introT hR
  rv_symTH hp stop [] with [hL, hn] using [hHalt]
  intro fr st r' m' h2
  exact hstop fr st r' m' ⟨h2, .inl hnr⟩

end K

set_option hygiene false in
/-- `A1`: the allocator's address read back from the frame after the powers' free. -/
local macro "a1" : tactic => `(tactic| have A1 : m1.getMem (X.sp + 16#64) = 0xa0002008#64 :=
  (Late.rd_free hX hret1_14 (o := 16) (by decide)).trans
    (by simp (disch := (rw [Late.eo hX (by omega), Late.eo hX (by omega)]; omega)) only [Late.gne]
        simpa only [Ctx.at_] using hFx.2.2.1))

set_option hygiene false in
/-- `rdF o`: a frame slot through the powers' free and the `used` store, back to the entry of part K. -/
local macro "rdF" o:num : tactic => `(tactic|
  (rw [Late.gne (by rw [Late.eo hX (by omega), BitVec.toNat_ofNat]; omega),
     Late.rd_free hX hret1_14 (o := $o) (by decide)]
   simp (disch := (rw [Late.eo hX (by omega), Late.eo hX (by omega)]; omega)) only [Late.gne]))

set_option hygiene false in
/-- `b1`: the allocator's address read back from the frame after the images' allocation. -/
local macro "b1" : tactic => `(tactic|
  have B1 : m2.getMem (X.sp + 16#64) = 0xa0002008#64 := (by
    rw [Late.rd_aff hX hret2_14 (o := 16) (by decide) (by decide),
      Late.gne (by rw [Late.eo hX (by omega), Late.eo hX (by omega)]; omega)]
    rdF 16
    simpa only [Ctx.at_] using hFx.2.2.1))

set_option hygiene false in
/-- A register of `rv_sym`'s register file, read through its writes. -/
local macro "rfs" : tactic => `(tactic| simp only [
  Tactic.rf_set_x0, Tactic.rf_set_x1, Tactic.rf_set_x2, Tactic.rf_set_x3, Tactic.rf_set_x4, Tactic.rf_set_x5,
  Tactic.rf_set_x6, Tactic.rf_set_x7, Tactic.rf_set_x8, Tactic.rf_set_x9, Tactic.rf_set_x10,
  Tactic.rf_set_x11, Tactic.rf_set_x12, Tactic.rf_set_x13, Tactic.rf_set_x14, Tactic.rf_set_x15,
  Tactic.rf_set_x16, Tactic.rf_set_x17, Tactic.rf_set_x18, Tactic.rf_set_x19, Tactic.rf_set_x20,
  Tactic.rf_set_x21, Tactic.rf_set_x22, Tactic.rf_set_x23, Tactic.rf_set_x24, Tactic.rf_set_x25,
  Tactic.rf_set_x26, Tactic.rf_set_x27, Tactic.rf_set_x28, Tactic.rf_set_x29, Tactic.rf_set_x30,
  Tactic.rf_set_x31, Tactic.rf_get_x0, Tactic.rf_get_x1, Tactic.rf_get_x2, Tactic.rf_get_x3, Tactic.rf_get_x4,
  Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x7, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x10,
  Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15,
  Tactic.rf_get_x16, Tactic.rf_get_x17, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
  Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25,
  Tactic.rf_get_x26, Tactic.rf_get_x27, Tactic.rf_get_x28, Tactic.rf_get_x29, Tactic.rf_get_x30,
  Tactic.rf_get_x31])

open Late K in
-- One executor run over the images' allocation, both arms of `|s| = 0` and of the allocation's result.
set_option maxHeartbeats 1500000 in
set_option rv_sym.heap true in
theorem partK {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hAff : Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hHalt : HaltH X.env p L.halt.idx) (hstop : Stp X p Q)
    (hk1 : ∀ r M, PsiAt X 0 0 r M → At X p i Q rest 2832 r M)
    (hk2 : ∀ r M, TgtAt X 0 r M → At X p i Q rest 4678 r M)
    {r : Reg → Word} {M : MachineState} (hC : CoefDone X r M) : At X p i Q rest 2686 r M := by
  obtain ⟨hF, hI, hMk, chs, t', cb, kb, pw, hCo, h208, hEk, hEp, h11, h26, h20⟩ := hC
  obtain ⟨hCh, hFx, hkF, hpF, hcbk, hcbp, hkp, hH, hkbt, h1f8, h200, h38, h30⟩ := id hCo
  obtain ⟨g, hAg, hhi⟩ := hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  obtain ⟨-, -, -, -, -, -, -, -, -, h18, h19, h22, h23, h24, h25, h27⟩ := id hMk
  have hx13 : X.regs .x13 = BitVec.ofNat 64 X.s.length := hF.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl := s_len hF
  have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by
    rw [eo hX (o := 536) (by omega), eo hX (o := 528) (by omega)]
  have hR := And.intro hF.2.2.1 (And.intro h11 (And.intro h26 (And.intro h20 (And.intro h18 (And.intro h19
    (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25 h27)))))))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hAd : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have hAS : AllocAtS X.env M g (pw :: kb :: cb :: X.live) := ⟨hAg⟩
  have hstM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAg.1.2.2.1 (List.mem_cons_self ..)
  have hgD := hD.site hae (lv := pw :: kb :: cb :: X.live) (rest := kb :: cb :: X.live) (b := pw)
    (List.mem_cons_self ..) (List.erase_cons_head _ _) hd' hAd
  have hl'hi : l'.hi ≤ X.τ + ringSwitchP 0 :=
    (Rv64mc.ProofF.Auto.free_hi hAg.1 (List.mem_cons_self ..) hd').trans hhi
  have hs := hAff.site hae (g := ⟨l', g.used - pw.size⟩) (lv := kb :: cb :: X.live) (τ := X.τ + ringSwitchP 0)
    hl'hi hAd
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  unfold At
  rv_introT hR
  rv_symTH hp stop [2832, 4678, 2742] with [hL, hn] using [hgD, hs]
  -- the dealloc's arguments
  · rfs
    rw [show M.getMem (X.sp + 24#64) = 0xa0002010#64 by simpa only [Ctx.at_] using hFx.2.2.2.1, hheap]; rfl
  · rfs
    have := hpF.2.2.2.2.1; rw [hae] at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [AllocEnv.image] at this; omega)]
  · a1; rw [A1]; exact A_win
  · a1; rw [A1]; exact A_al
  · a1; rw [A1]; exact A_win
  · a1; rw [A1]; exact A_al
  · a1
    have hc1 : m1.code = X.m.code := by rw [hret1_19]; simp only [MachineState.code_setMem]; exact hcM
    rw [A1]; exact (hW.after hc1).noCodeAt A_win (by omega)
  · -- the empty `s` (label 1362 to 2332)
    a1; rw [A1]
    have e72 : (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).getMem (X.sp + 72#64) =
        BitVec.ofNat 64 X.s.length := by
      rdF 72; rw [show M.getMem (X.sp + 72#64) = X.regs .x13 by simpa only [Ctx.at_] using hFx.2.2.2.2.2.1, hx13]
    rw [A1, e72] at hc
    have hs0 : X.s = [] := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    exact hk2 _ _ (k_empty hX hF hI hCo h208 hEk hAg hl'hi hret1_14
      (by rw [hret1_19]; simp only [MachineState.code_setMem]) (by rw [e72]; exact BitVec.eq_of_toNat_eq (by
        rw [shl4 hsl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])) hret1_18 hs0 (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfs))
  · a1; rw [A1, BitVec.toNat_ofNat, ← hheap]; have := hwf.2.2.2.2.2.2.2.2.2.2.2.1; omega
  · a1; rw [A1]; exact allocAtS_stk hX hret1_18 (o := 208) (by decide)
  · a1; rw [Tactic.rf_set_x1, Tactic.rf_get_x11, A1]; rdF 24
    rw [show M.getMem (X.sp + 24#64) = 0xa0002010#64 by simpa only [Ctx.at_] using hFx.2.2.2.1, hheap]; rfl
  · a1; rfs; rw [A1]; rdF 72
    rw [show M.getMem (X.sp + 72#64) = X.regs .x13 by simpa only [Ctx.at_] using hFx.2.2.2.2.2.1,
      hF.1.2.2.2.2.2.2.2.2.2.2.2.1,
      shl4 (s_len hF)]
    have := s_len hF; simp only [BitVec.toNat_ofNat]; omega
  · a1; rw [A1] at hret2_14; b1; rw [B1]; exact A_win
  · a1; rw [A1] at hret2_14; b1; rw [B1]; exact A_al
  · a1; rw [A1] at hret2_14; b1; rw [B1]; exact A_win
  · a1; rw [A1] at hret2_14; b1; rw [B1]; exact A_al
  · a1; rw [A1] at hret2_14; b1
    have hc2 : m2.code = X.m.code := by
      rw [hret2_17]; simp only [MachineState.code_setMem]; rw [hret1_19]; simp only [MachineState.code_setMem]
      exact hcM
    rw [B1]; exact (hW.after (by simp only [MachineState.code_setMem]; exact hc2)).noCodeAt A_win (by omega)
  all_goals (a1; rw [A1] at hret2_14 hret2_16 hret2_17; b1)
  all_goals
    have e72 : (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).getMem (X.sp + 72#64) =
        BitVec.ofNat 64 X.s.length := by
      rdF 72; rw [show M.getMem (X.sp + 72#64) = X.regs .x13 by simpa only [Ctx.at_] using hFx.2.2.2.2.2.1, hx13]
  all_goals rw [e72] at hret2_14 hret2_16 hret2_17
  all_goals
    have hsz : (BitVec.ofNat 64 X.s.length <<< 4).toNat = 16 * X.s.length := shl4 hsl
  · -- the images' loop head (label 1405)
    rw [A1, e72] at hc_1
    have hs0 : X.s ≠ [] := fun h => hc_1 (by simp [h])
    rw [B1]
    exact psiHead hp hX hk1 (k_post hX hF hI hMk hCo h208 hEk hAg hret1_14
      (BitVec.eq_of_toNat_eq (by rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])) hret2_14
      hsz rfl hret2_16 (by
        rw [hret2_17]; simp only [MachineState.code_setMem]; rw [hret1_19]; simp only [MachineState.code_setMem])
      hc hs0 (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfs))
  · -- the halt (label 2479): no room for the images
    have hne : X.s.length ≠ 0 := by
      intro h0; rw [A1, e72] at hc_1; exact hc_1 (by rw [h0])
    have hnr : ¬ Room X.env.alloc X.τ (ringSwitchP (X.regs .x13).toNat) := fun hr =>
      galloc_none_not_room hret1_18.get.1 hl'hi ⟨1, rfl⟩ (AffErr.of_eq hret2_16 e536 hc) (by
        rw [hsz]; unfold Room at hr ⊢
        rw [hx13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr
        unfold ringSwitchP allocP at hr ⊢
        simp only [GenF.Layouts.E.byteSize, Nat.mul_zero, ↓reduceIte,
          eq_false (show ¬ 16 * X.s.length = 0 by omega)] at hr ⊢
        omega)
    exact k_halt hp hL hX hHalt hstop hnr (by rfs) (by
      rw [hret2_17]; simp only [MachineState.code_setMem]; rw [hret1_19]; simp only [MachineState.code_setMem]
      exact hcM) hret2_15

/-- info: 'Rv64mc.ProofF.RingSwitch2.partK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partK

end Rv64mc.ProofF.RingSwitch2
