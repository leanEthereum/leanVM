/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Site

  **`spec_extend`'s inlined allocations** (two sites: a form's terms' buffer, a term's monomial): the call
  `allocate_first_fit(sp + 48, &ALLOCATOR.holes, 8, size)` (result slot at `top - 128`), then `used += size`. On
  `Ok` (`site_ok`): `alloc_site`'s new block in use, and every word changed inside a form's clone's write set
  `Wf top lvk` for any `lvk` among the blocks in use. On `Err` (`site_err`): no `Room` for the allocation above the
  current bound, hence none for the call's peak.

  ## Main results

  * `affW_wf`, `site_ok`, `site_err`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Store

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier

/-- **`allocate_first_fit`'s writes at a site lie in `Wf top lvk`**: its result's three words in the frame's
scratch slots, `first.next` in the allocator's static, and the holes, outside every block in use. -/
theorem affW_wf {env : EnvH} {top : Word} {lv lvk : List Hole} {M : MachineState} {g : LHeap}
    (hae : env.alloc = AllocEnv.image) (hA : AllocAt env.alloc M g lv) (hsub : ∀ b ∈ lvk, b ∈ lv)
    (hsl : env.stackLimit.toNat + 176 ≤ top.toNat)
    (htp : top.toNat ≤ 0xc0000000) {regs : Reg → Word} (h10 : (regs .x10).toNat = top.toNat - 128)
    (h11 : (regs .x11).toNat = env.alloc.heap + 8) {y : Word} (hw : AffW g.list.holes regs M y) :
    Wf env top lvk y := by
  have hss := env.stat_le_stack
  have hf := env.alloc_fields.2.2.1
  have hst := env.alloc_ok
  have t8 : (8 : Word).toNat = 8 := rfl
  have t16 : (16 : Word).toNat = 16 := rfl
  have hcan := hA.1.2.2.1
  rcases hw with e | e | e | e | ⟨g0, hg0, hm⟩
  · subst e; exact .inr (.inl ⟨by omega, by omega⟩)
  · subst e; refine .inr (.inl ⟨?_, ?_⟩) <;> rw [BitVec.toNat_add, t8] <;> omega
  · subst e; refine .inr (.inl ⟨?_, ?_⟩) <;> rw [BitVec.toNat_add, t16] <;> omega
  · subst e
    obtain ⟨i1, i2, -⟩ := imgFacts hae
    refine .inr (.inr (.inl ⟨?_, ?_⟩)) <;> rw [BitVec.toNat_add, t8] <;> omega
  · have hk := hcan.hole g0 hg0
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    simp only [Hole.Mem, Hole.stop] at hm hk
    exact .inr (.inr (.inr ⟨by omega, by omega, fun b hb hbm =>
      (hcan.hole_live hg0 (hsub b hb)).not_mem ⟨hm.1, by simp only [Hole.stop]; omega⟩ hbm⟩))

/-! ## Costs -/

theorem spent_succ {res : Nat} {src : List Form} {k : Nat} {f : Form} (hf : src[k]? = some f) :
    spent res src (k + 1) = spent res src k + cloneCost f := by
  obtain ⟨hk, hfk⟩ := List.getElem?_eq_some_iff.1 hf
  simp only [spent, List.take_add_one, List.getElem?_eq_getElem hk, hfk, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

theorem spent_mono {res : Nat} {src : List Form} {k k' : Nat} (h : k ≤ k') : spent res src k ≤ spent res src k' := by
  unfold spent
  have : src.take k = (src.take k').take k := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  have hs := List.take_append_drop k (src.take k')
  have := congrArg (fun l => (l.map cloneCost).sum) hs
  simp only [List.map_append, List.sum_append] at this
  omega

theorem specExtendP_eq (fs src : List Form) (cap : Nat) :
    specExtendP fs src cap = spent (reserveP cap fs.length src.length) src src.length := by
  simp only [specExtendP, spent, List.take_of_length_le (le_refl _)]

theorem bufCost_le_clone {f : Form} (h : 0 < f.terms.length) :
    alignSize (40 * f.terms.length) ≤ cloneCost f := by
  simp only [cloneCost, bufCost, GenF.Layouts.VecUsizeE.byteSize, show f.terms.length ≠ 0 by omega, ite_false]
  omega

theorem sh53' {w : Word} (h : 40 * w.toNat < 2 ^ 64) : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem sh43_ofNat {k : Nat} (h : 24 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [sh43' (by rw [toNat_ofNat_lt' (by omega)]; omega), toNat_ofNat_lt' (by omega), toNat_ofNat_lt' h]

/-! ## The sites -/

/-- **An allocation site, `Ok`** (the slot's alignment word at `top - 120` nonzero): the new block in use, fresh, at
most `alignSize size` above the bound, in the heap and aligned, and the memory after the call and `used +=` kept
outside `Wf top lvk`. -/
theorem site_ok {env : EnvH} (hae : env.alloc = AllocEnv.image) {M m1 : MachineState} {g : LHeap}
    {lv lvk : List Hole} {τ' : Nat} {regs r' : Reg → Word} {top : Word} (hA : AllocAt env.alloc M g lv)
    (hf : ∀ a, ¬ AffW g.list.holes regs M a → m1.getMem a = M.getMem a)
    (hpost : AffPost g.list.holes regs M r' m1) (hτ : g.list.hi ≤ τ') (hsub : ∀ b ∈ lvk, b ∈ lv)
    (hsl : env.stackLimit.toNat + 176 ≤ top.toNat)
    (htp : top.toNat ≤ 0xc0000000) (h10 : regs .x10 = top + 18446744073709551488#64)
    (h11 : (regs .x11).toNat = env.alloc.heap + 8) (h12 : regs .x12 = 8#64) {sz : Nat}
    (h13 : (regs .x13).toNat = sz) (hok : m1.getMem (top + 18446744073709551496#64) ≠ 0) :
    ∃ q g', galloc g sz 8 = some (q, g') ∧ (m1.getMem (top + 18446744073709551488#64)).toNat = q ∧
      AllocAt env.alloc (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551504#64)))
        g' (⟨q, alignSize sz⟩ :: lv) ∧
      (⟨q, alignSize sz⟩ : Hole) ∉ lv ∧ g'.list.hi ≤ τ' + alignSize sz ∧
      (env.alloc.bottom ≤ q ∧ q + alignSize sz ≤ env.alloc.top ∧ q % 8 = 0) ∧
      FrameW (Wf env top lvk) M
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551504#64))) := by
  obtain ⟨i1, -⟩ := imgFacts hae
  have e10 : (regs .x10).toNat = top.toNat - 128 := by rw [h10]; exact toNat_neg rfl (by omega)
  have hal : (regs .x12).toNat ∣ 8 := by rw [h12]; exact ⟨1, rfl⟩
  obtain ⟨q, g', hg, hq, hA', hn, hhi, hb, -⟩ := alloc_site (sp := top) (a := 2684362760#64)
    (s := top + 18446744073709551504#64) (offs_of_image hae) hA hτ h11 (by omega) (by omega) hal hf hpost
    (by rw [toNat_neg (k := 120) rfl (by omega)]; omega) hok (by rw [i1]; rfl)
    (by rw [toNat_neg (k := 112) rfl (by omega)]; omega) rfl
  rw [h12, h13] at hg
  rw [h13] at hA' hn hhi hb
  refine ⟨q, g', hg, by rw [← h10]; exact hq, hA', hn, hhi, hb, ?_⟩
  refine FrameW.setMem (fun y hy => hf y fun hw => hy (affW_wf hae hA hsub hsl htp e10 h11 hw)) ?_
  obtain ⟨-, i2, -⟩ := imgFacts hae
  exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))

/-- **An allocation site, `Err`**: no `Room` for the allocation above the current bound. -/
theorem site_err {env : EnvH} {M m1 : MachineState} {g : LHeap} {lv : List Hole} {τ' : Nat} {regs r' : Reg → Word}
    {top : Word} (hA : AllocAt env.alloc M g lv)
    (_hf : ∀ a, ¬ AffW g.list.holes regs M a → m1.getMem a = M.getMem a)
    (hpost : AffPost g.list.holes regs M r' m1) (hτ : g.list.hi ≤ τ') (htp : top.toNat ≤ 0xc0000000)
    (hsl : 128 ≤ top.toNat) (h10 : regs .x10 = top + 18446744073709551488#64) (h12 : regs .x12 = 8#64)
    {sz : Nat} (h13 : (regs .x13).toNat = sz) (hz : m1.getMem (top + 18446744073709551496#64) = 0) :
    ¬ Room env.alloc τ' (alignSize sz) := by
  have hal : (regs .x12).toNat ∣ 8 := by rw [h12]; exact ⟨1, rfl⟩
  have := alloc_site_err hal hpost (by rw [h10, toNat_neg (k := 120) rfl (by omega),
    toNat_neg (k := 128) rfl (by omega)]; omega) hz
  rw [h12, h13] at this
  exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ this

end Rv64mc.ProofF.Layout.SpecExtend
