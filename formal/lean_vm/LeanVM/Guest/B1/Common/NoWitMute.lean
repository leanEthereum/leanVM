/-
  LeanVM.Guest.B1.Common.NoWitMute

  The functions passing `noWitJ` form a mute set (`noWitS_mute`); a callee of function `j` passing it is in the set (`noWitS_of_callee`, decided by the kernel); and a block of function `j` with no witness hint whose callees pass the check is mute in it (`noWitBlock_mute`, decided by the kernel).
-/

module

public import LeanVM.Guest.B1.Common.MutePops
public import LeanVM.Guest.Memory.NoWitness
public import LeanVM.Guest.Memory.StaticRun
public import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Memory.CalleeIdx

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core LeanVM.Guest

@[expose] public section

theorem atomMute_eq (a : Atom) : atomMute a = atomNoWit a := by
  cases a with
  | hint x => cases x <;> rfl
  | _ => rfl

mutual
theorem Stmt.mute_of_noWit {S : FnId → Bool} : ∀ (s : Stmt), Stmt.noWit s = true →
    (∀ g ∈ Stmt.callees s, S g = true) → Stmt.mute S s = true
  | .atom a, h, _ => by rw [Stmt.mute, atomMute_eq]; exact h
  | .ite _ z n, h, hc => by
      simp only [Stmt.noWit, Bool.and_eq_true] at h
      simp only [Stmt.callees, List.mem_append] at hc
      simp only [Stmt.mute, Bool.and_eq_true]
      exact ⟨Stmt.muteList_of_noWit z h.1 fun g hg => hc g (.inl hg),
        Stmt.muteList_of_noWit n h.2 fun g hg => hc g (.inr hg)⟩
  | .match_ _ arms, h, hc => by
      rw [Stmt.mute]
      exact Stmt.muteArms_of_noWit arms h hc
  | .call f _ _, _, hc => hc f (by simp [Stmt.callees])
  | .callIf _ f _, _, hc => hc f (by simp [Stmt.callees])
  | .dispatch _ fs _ _, _, hc => List.all_eq_true.mpr fun g hg => hc g (by simpa [Stmt.callees] using hg)
  | .ret _, _, _ => rfl

theorem Stmt.muteList_of_noWit {S : FnId → Bool} : ∀ (ss : List Stmt), Stmt.noWitList ss = true →
    (∀ g ∈ Stmt.blockCallees ss, S g = true) → Stmt.muteList S ss = true
  | [], _, _ => rfl
  | s :: ss, h, hc => by
      simp only [Stmt.noWitList, Bool.and_eq_true] at h
      simp only [Stmt.blockCallees, List.mem_append] at hc
      simp only [Stmt.muteList, Bool.and_eq_true]
      exact ⟨Stmt.mute_of_noWit s h.1 fun g hg => hc g (.inl hg),
        Stmt.muteList_of_noWit ss h.2 fun g hg => hc g (.inr hg)⟩

theorem Stmt.muteArms_of_noWit {S : FnId → Bool} : ∀ (as : List (List Stmt)), Stmt.noWitArms as = true →
    (∀ g ∈ Stmt.armsCallees as, S g = true) → Stmt.muteArms S as = true
  | [], _, _ => rfl
  | a :: as, h, hc => by
      simp only [Stmt.noWitArms, Bool.and_eq_true] at h
      simp only [Stmt.armsCallees, List.mem_append] at hc
      simp only [Stmt.muteArms, Bool.and_eq_true]
      exact ⟨Stmt.muteList_of_noWit a h.1 fun g hg => hc g (.inl hg),
        Stmt.muteArms_of_noWit as h.2 fun g hg => hc g (.inr hg)⟩
end

/-- The functions passing `noWitJ`. -/
noncomputable def noWitS (g : FnId) : Bool := by classical exact decide (NoWitG g)

theorem noWitS_iff {g : FnId} : noWitS g = true ↔ NoWitG g := by
  classical
  unfold noWitS
  exact decide_eq_true_iff

/-- **The functions passing `noWitJ` are a mute set.** -/
theorem noWitS_mute : MuteIn coreProgram noWitS := fun g hg fn hf => by
  obtain ⟨hb, hc⟩ := coreProgram_noWitIn g (noWitS_iff.mp hg) fn hf
  exact Stmt.muteList_of_noWit fn.body hb fun g' hg' => noWitS_iff.mpr (hc g' hg')

/-- Function `j`'s callee `g` has no witness hint in its subtree. -/
noncomputable def noWitCallee (j : ℕ) (g : FnId) : Bool :=
  match calleeIdx j g with
  | some k => noWitJ 8 k
  | none => false

theorem noWitG_of_callee {j : ℕ} {g : FnId} (h : noWitCallee j g = true) : NoWitG g := by
  unfold noWitCallee at h
  split at h
  · next k hk => exact ⟨8, k, calleeIdx_spec hk, h⟩
  · exact absurd h Bool.false_ne_true

theorem noWitS_of_callee {j : ℕ} {g : FnId} (h : noWitCallee j g = true) : noWitS g = true :=
  noWitS_iff.mpr (noWitG_of_callee h)

/-! ## The walks the kernel evaluates, by the recursor -/

/-- `Stmt.noWit`, by the recursor. -/
noncomputable def noWitR (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomNoWit a) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) s

/-- `Stmt.noWitList`, by the recursor. -/
noncomputable def noWitLR (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomNoWit a) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) ss

/-- `Stmt.noWitArms`, by the recursor. -/
noncomputable def noWitAR (bs : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomNoWit a) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) bs

mutual
theorem noWitR_eq : ∀ s : Stmt, noWitR s = Stmt.noWit s
  | .ite _ z n => by
    show (noWitLR z && noWitLR n) = _
    rw [noWitLR_eq z, noWitLR_eq n, Stmt.noWit]
  | .match_ _ arms => by
    show noWitAR arms = _
    rw [noWitAR_eq arms, Stmt.noWit]
  | .atom _ => by simp [noWitR, Stmt.noWit]
  | .call .. => by simp [noWitR, Stmt.noWit]
  | .callIf .. => by simp [noWitR, Stmt.noWit]
  | .dispatch .. => by simp [noWitR, Stmt.noWit]
  | .ret _ => by simp [noWitR, Stmt.noWit]

theorem noWitLR_eq : ∀ ss : List Stmt, noWitLR ss = Stmt.noWitList ss
  | [] => by simp [noWitLR, Stmt.noWitList]
  | s :: ss => by
    show (noWitR s && noWitLR ss) = _
    rw [noWitR_eq s, noWitLR_eq ss, Stmt.noWitList]

theorem noWitAR_eq : ∀ bs : List (List Stmt), noWitAR bs = Stmt.noWitArms bs
  | [] => by simp [noWitAR, Stmt.noWitArms]
  | b :: bs => by
    show (noWitLR b && noWitAR bs) = _
    rw [noWitLR_eq b, noWitAR_eq bs, Stmt.noWitArms]
end

-- `noRetR` (`Memory/StaticRun.lean`) is `Stmt.noRet` of the core statements too.
mutual
theorem noRetR_core : ∀ s : Stmt, noRetR s = Core.Stmt.noRet s
  | .ite _ z n => by
    show (noRetLR z && noRetLR n) = _
    rw [noRetLR_core z, noRetLR_core n, Core.Stmt.noRet]
  | .match_ _ arms => by
    show noRetAR arms = _
    rw [noRetAR_core arms, Core.Stmt.noRet]
  | .atom _ => by simp [noRetR, Core.Stmt.noRet]
  | .call .. => by simp [noRetR, Core.Stmt.noRet]
  | .callIf .. => by simp [noRetR, Core.Stmt.noRet]
  | .dispatch .. => by simp [noRetR, Core.Stmt.noRet]
  | .ret _ => by simp [noRetR, Core.Stmt.noRet]

theorem noRetLR_core : ∀ ss : List Stmt, noRetLR ss = Core.Stmt.noRetList ss
  | [] => by simp [noRetLR, Core.Stmt.noRetList]
  | s :: ss => by
    show (noRetR s && noRetLR ss) = _
    rw [noRetR_core s, noRetLR_core ss, Core.Stmt.noRetList]

theorem noRetAR_core : ∀ bs : List (List Stmt), noRetAR bs = Core.Stmt.noRetArms bs
  | [] => by simp [noRetAR, Core.Stmt.noRetArms]
  | b :: bs => by
    show (noRetLR b && noRetAR bs) = _
    rw [noRetLR_core b, noRetAR_core bs, Core.Stmt.noRetArms]
end

/-- `(Stmt.callees s).all ok`, by the recursor. -/
noncomputable def calleeOkR (ok : FnId → Bool) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun f _ _ ↦ ok f) (fun _ f _ ↦ ok f)
    (fun _ fs _ _ ↦ fs.all ok) (fun _ ↦ true) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) s

/-- `(Stmt.blockCallees ss).all ok`, by the recursor. -/
noncomputable def calleeOkLR (ok : FnId → Bool) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun f _ _ ↦ ok f) (fun _ f _ ↦ ok f)
    (fun _ fs _ _ ↦ fs.all ok) (fun _ ↦ true) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) ss

/-- `(Stmt.armsCallees bs).all ok`, by the recursor. -/
noncomputable def calleeOkAR (ok : FnId → Bool) (bs : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun f _ _ ↦ ok f) (fun _ f _ ↦ ok f)
    (fun _ fs _ _ ↦ fs.all ok) (fun _ ↦ true) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) bs

mutual
theorem calleeOkR_eq (ok : FnId → Bool) : ∀ s : Stmt, calleeOkR ok s = (Stmt.callees s).all ok
  | .ite _ z n => by
    show (calleeOkLR ok z && calleeOkLR ok n) = _
    rw [calleeOkLR_eq ok z, calleeOkLR_eq ok n, Stmt.callees, List.all_append]
  | .match_ _ arms => by
    show calleeOkAR ok arms = _
    rw [calleeOkAR_eq ok arms, Stmt.callees]
  | .call f _ _ => by
    show ok f = _
    simp [Stmt.callees]
  | .callIf _ f _ => by
    show ok f = _
    simp [Stmt.callees]
  | .dispatch _ fs _ _ => by
    show fs.all ok = _
    rw [Stmt.callees]
  | .atom _ => by simp [calleeOkR, Stmt.callees]
  | .ret _ => by simp [calleeOkR, Stmt.callees]

theorem calleeOkLR_eq (ok : FnId → Bool) : ∀ ss : List Stmt, calleeOkLR ok ss = (Stmt.blockCallees ss).all ok
  | [] => by simp [calleeOkLR, Stmt.blockCallees]
  | s :: ss => by
    show (calleeOkR ok s && calleeOkLR ok ss) = _
    rw [calleeOkR_eq ok s, calleeOkLR_eq ok ss, Stmt.blockCallees, List.all_append]

theorem calleeOkAR_eq (ok : FnId → Bool) :
    ∀ bs : List (List Stmt), calleeOkAR ok bs = (Stmt.armsCallees bs).all ok
  | [] => by simp [calleeOkAR, Stmt.armsCallees]
  | b :: bs => by
    show (calleeOkLR ok b && calleeOkAR ok bs) = _
    rw [calleeOkLR_eq ok b, calleeOkAR_eq ok bs, Stmt.armsCallees, List.all_append]
end

/-- **A block of function `j` with no witness hint, nor any in its callees' subtrees.** -/
noncomputable def noWitBlock (j : ℕ) (l : List Stmt) : Bool :=
  noWitLR l && calleeOkLR (noWitCallee j) l

theorem noWitBlock_mute {j : ℕ} {l : List Stmt} (h : noWitBlock j l = true) : Stmt.muteList noWitS l = true := by
  simp only [noWitBlock, noWitLR_eq, calleeOkLR_eq, Bool.and_eq_true, List.all_eq_true] at h
  exact Stmt.muteList_of_noWit l h.1 fun g hg => noWitS_iff.mpr (noWitG_of_callee (h.2 g hg))

end
end LeanVM.Guest.Memory
