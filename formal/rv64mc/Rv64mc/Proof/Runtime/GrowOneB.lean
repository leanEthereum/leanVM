/-
  Rv64mc.Proof.Runtime.GrowOneB

  `RawVec<T>::grow_one` never aborts (`GrowOneSpecB`) where the bytes of `3 cap + 9` elements fit below `2^63`, the
  alignment is at most the element's size, and the heap at entry holds that many bytes and `alloc`'s rounding
  (`growOneBudget`): it calls `grow_amortized(self, cap, 1, align, size)`, whose `GrowPreB` this is
  (`2 cap + cap + 1 + 8 = 3 cap + 9`), so `grow_amortized` returns `Ok` and `handle_error` is not called. The
  postcondition adds the new capacity's bound, `max(2 cap, cap + 1, 8)` (`GrowAmortizedB.CapBound`). The proof is
  `GrowOneT.total`'s, with `grow_amortized` through `GrowAmortizedSpecB`; one instance per `T` the image keeps.

  ## Main definitions

  * `growOneBudget`, `GrowOnePreB`, `GrowOnePostB`, `GrowOneSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`; `columnClaim_total`, `e_total`, `foldRound_total`, `gluedClaim_total`,
    `k_total`, `kVecU16_total`, `stackClaim_total`, `vecEVecE_total`, `vecUsizeE_total`, `u16_total`, `u64_total`,
    `usize_total`, `vecForm_total`
-/

import Rv64mc.Proof.Runtime.GrowOnesT
import Rv64mc.Proof.Runtime.GrowAmortizedB

namespace Rv64mc.Proof.Runtime.GrowOneB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.GrowOne
open Rv64mc.Proof.Runtime.VecReprT (RawVecT)
open Rv64mc.Proof.Runtime.GrowAmortizedT (GrowPreT)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowAmortizedSpecB CapBound gaBudget)
open Rv64mc.Proof.Runtime.GrowOneT (ra_store)

/-- The bytes of `3 cap + 9` elements, the most `grow_amortized(self, cap, 1, ..)`'s block takes, and `alloc`'s
    rounding. -/
def growOneBudget (size : Nat) (regs : Reg → Word) (m : MachineState) : Nat :=
  (3 * (m.getMem (rvCapAt (regs .x10))).toNat + 9) * size + 7

/-- `grow_one`'s precondition with no abort: `GrowPreT`, the bytes of `3 cap + 9` elements below `2^63`, the
    alignment at most the size, `Fits`. -/
def GrowOnePreB (env : Env) (align size : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  GrowPreT env align size regs m ∧ (3 * (m.getMem (rvCapAt (regs .x10))).toNat + 9) * size < 2 ^ 63 ∧
    align ≤ size ∧ Fits env (growOneBudget size) regs m

/-- `grow_one`'s postcondition with no abort: `GrowOneSpecT`'s, and the new capacity at most
    `max(2 cap, cap + 1, 8)`. -/
def GrowOnePostB (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  (GrowOnePost env size regs m r' m' ∧ RawVecT env m' (regs .x10) size) ∧
    CapBound (m.getMem (rvCapAt (regs .x10))).toNat ((m.getMem (rvCapAt (regs .x10))).toNat + 1)
      (m'.getMem (rvCapAt (regs .x10))).toNat

/-- **`RawVec<T>::grow_one` with no abort**, `T` of `size` bytes aligned to `align`. -/
def GrowOneSpecB (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowOnePreB env align size) (GrowOnePostB env size) GrowOut

set_option rv_sym.heap true in
/-- **`grow_one` with no abort**, with 16 bytes of stack beyond its callees'. -/
theorem total {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {fd : Lfundef (Op Reg) Reg} (hp : p[i]? = some fd)
    {base : Word} {s0 s1 : Site} {ga he : Callee} {align size : Nat}
    (hb : fd.body = growOneBody base s0 s1 ga he align size) (hga : ga.WF p) (hhe : he.WF p) (hs0 : s0.WF ga)
    (hs1 : s1.WF he) (halign : align < 2 ^ 63) (hsize : size < 2 ^ 63) {nga : Nat}
    (hGa : GrowAmortizedSpecB env p ga.idx nga) (hHe : Aborts env p he.idx nga) :
    GrowOneSpecB env align size p i (16 + nga) := by
  obtain ⟨name, addr, depth, body⟩ := fd
  simp only at hb
  subst hb
  simp only [Callee.WF] at hga hhe
  simp only [Site.WF] at hs0 hs1
  rv_autoT hp with [Lprog.Isa.addrAt, hga, hhe, hs0, hs1, growOneBody] using [hGa, hHe]
  all_goals
    have hlay := env.layout
    have hown : env.Owned m top (regs .x10) 16 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hlim : env.stackLimit.toNat + 16 ≤ top.toNat := by omega
    have hslot := slot_notin hown hpre_5 hlim
    obtain ⟨h8, h16, hb8, hcap1, hptr1, hout⟩ := ra_store (ret := ret) hown hpre_5 hlim
    have hnx1 := Env.next_setMem_stack (env := env) (m := m) (v := ret) hb8
    have hal' : (BitVec.ofNat 64 align).toNat = align := by rw [BitVec.toNat_ofNat]; omega
    have hsz' : (BitVec.ofNat 64 size).toNat = size := by rw [BitVec.toNat_ofNat]; omega
  -- `grow_amortized(self, cap, 1, align, size)`'s precondition, after `ra`'s store
  -- `grow_amortized(self, cap, 1, align, size)`'s precondition, after `ra`'s store
  all_goals
    have e1 : (1#64 : Word).toNat = 1 := rfl
    have e3 : ∀ c : Nat, 2 * c + c + 1 + 8 = 3 * c + 9 := fun c => by omega
  · rw [hsz']; exact hpre_8
  · rw [hal']; exact hpre_9
  · rw [hal']; exact hpre_10
  · rw [hcap1, hptr1, hsz']; unfold Env.Live; rw [hnx1]; exact hpre_11
  · rw [hcap1, hsz']; exact hpre_12
  · rw [hcap1, hptr1, hsz']; exact VecReprT.BufT.mono hpre_15 (by rw [hnx1])
  · rw [hcap1, hsz']; exact hpre_12
  · have h17 := hpre_17
    rw [rvCapAt_eq] at h17
    rw [hcap1, hsz', rvCapAt_eq, e1, e3]
    exact h17
  · rw [hal', hsz']; exact hpre_18
  · have h19 := hpre_19
    unfold Fits growOneBudget at h19
    rw [rvCapAt_eq] at h19
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hcap1, hsz', e1]
    rw [rvCapAt_eq, e3]
    exact h19
  -- `handle_error`: not reached, `grow_amortized` returns `Ok`
  · exact hc rfl
  -- `ra`, read back from its slot, which `grow_amortized` keeps
  · rw [hret1_14.getMem_above (by rw [h16]; omega) (by rw [h16, h8]; omega) hout]
    exact MachineState.getMem_setMem_eq
  -- the return
  · have hok := hret1_16 hret1_21
    rw [hsz', e1] at hok
    rw [hcap1, e1] at hret1_22
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (Env.Frame.setMem_stack hpre_5 hb8 (by rw [h8]; omega)).trans hret1_14
        (by rw [h16]; omega) fun a h => Or.inr (Or.inr (Or.inr h)), hret1_15,
      ⟨grown_of_store hown hpre_11 hslot hb8 hpre_5 (by simpa only [rvCapAt_eq] using hok),
        hret1_17, hret1_18, by rw [← hsz']; exact hret1_19, by rw [← hsz']; exact hret1_20⟩,
      by unfold CapBound; simpa only [rvCapAt_eq] using hret1_22⟩

/-- `GrowOnePreB` at the heap end `hE = NEXT + growOneBudget`: the header `Owned` (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {align size need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (GrowOnePreB env align size) ret top regs m)
    (hle : (env.next m).toNat + growOneBudget size regs m = hE.toNat) :
    GrowOnePreB (env.lowerHeap hE) align size regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hg, hr⟩, hb, ha, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hg, Runtime.WinB.RawVecT.lower hr ?_ hn hge⟩, hb, ha, ?_⟩
  · rcases hg.1.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`grow_one`'s heap use**: `NEXT` at most `growOneBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {align size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : GrowOneSpecB env align size p i need) (hl : ∀ hE, GrowOneSpecB (env.lowerHeap hE) align size p i need) :
    HoldsT env p i need (GrowOnePreB env align size)
      (fun regs m r' m' => GrowOnePostB env size regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget size regs m) GrowOut :=
  HoldsT.within (Pre := fun e => GrowOnePreB e align size) h hl fun _ _ _ _ _ h hE => preB_lower h hE

/-! ## The instances -/

section Instances

open Rv64mc.Gen.Alloc.RawVec

variable {env : Env} {p : Lprog (Op Reg) Reg} {i nga : Nat}

theorem columnClaim_total (L : RawVecColumnClaim.GrowOne.Link)
    (hp : p[i]? = some (RawVecColumnClaim.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem e_total (L : RawVecE.GrowOne.Link) (hp : p[i]? = some (RawVecE.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.E.byteAlign Layouts.E.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem foldRound_total (L : RawVecFoldRound.GrowOne.Link)
    (hp : p[i]? = some (RawVecFoldRound.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.FoldRound.byteAlign Layouts.FoldRound.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem gluedClaim_total (L : RawVecGluedClaim.GrowOne.Link)
    (hp : p[i]? = some (RawVecGluedClaim.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem k_total (L : RawVecK.GrowOne.Link) (hp : p[i]? = some (RawVecK.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.K.byteAlign Layouts.K.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem kVecU16_total (L : RawVecTKVecU16E.GrowOne.Link)
    (hp : p[i]? = some (RawVecTKVecU16E.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem stackClaim_total (L : RawVecTStackWeightEE.GrowOne.Link)
    (hp : p[i]? = some (RawVecTStackWeightEE.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem vecEVecE_total (L : RawVecTVecEVecEE.GrowOne.Link)
    (hp : p[i]? = some (RawVecTVecEVecEE.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.VecEVecE.byteAlign Layouts.VecEVecE.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem vecUsizeE_total (L : RawVecTVecUsizeEE.GrowOne.Link)
    (hp : p[i]? = some (RawVecTVecUsizeEE.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.VecUsizeE.byteAlign Layouts.VecUsizeE.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem u16_total (L : RawVecU16.GrowOne.Link) (hp : p[i]? = some (RawVecU16.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env 2 2 p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem u64_total (L : RawVecU64.GrowOne.Link) (hp : p[i]? = some (RawVecU64.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env 8 8 p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem usize_total (L : RawVecUsize.GrowOne.Link) (hp : p[i]? = some (RawVecUsize.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env 8 8 p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem vecForm_total (L : RawVecVecForm.GrowOne.Link) (hp : p[i]? = some (RawVecVecForm.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecB env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecB env Layouts.Vec.byteAlign Layouts.Vec.byteSize p i (16 + nga) :=
  total hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

end Instances

end Rv64mc.Proof.Runtime.GrowOneB

/-- info: 'Rv64mc.Proof.Runtime.GrowOneB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.GrowOneB.total
