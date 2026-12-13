/-
  Guest.Functions.Place.ArmMuteDef

  The check that an arm of `open_stacked` pops nothing itself and calls only `level_queries` or functions with no witness hint in their subtrees, and what it gives.
-/

module

public import Guest.Functions.Common.NoWitMute
public import Guest.Functions.Whir.HelperTables
public import Guest.Functions.Place.ArmRoots
import Guest.Memory.CalleeIdx
import Guest.Functions.Common.Find

/-!
# The arms' mute check

* `lqNameB g`: `g` names an entry of `lqTable`;
* `armS g`: `g` is such a name or passes `noWitJ`;
* `armMuteOk name j`: function `j` is an arm of id `name`, has no witness hint in its body, and its callees have
  indices, decided by the kernel per arm (`ArmOkA`, `ArmOkB`);
* `nwLoc`: `noWitJ`'s own step (`noWitJ_succ`); `NwRootsOk`: every root (`armRoots`) names an entry of `lqTable` or
  has no witness hint in its subtree, from the groups' checks (`nwRootsOk_of`);
* `armMute_find`: so an arm's body is mute in `armS`.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions.Whir

@[expose] public section

/-- `g` is an entry of `lqTable`. -/
def lqNameB (g : FnId) : Bool := lqTable.any (·.1 == g)

/-- An entry of `lqTable`, or a function passing `noWitJ`. -/
noncomputable def armS (g : FnId) : Bool := lqNameB g || noWitS g

/-- **Function `j`, of id `name`, is an arm, pops nothing itself, and its callees have indices** (each
`level_queries` or with no witness hint in its subtree, `armMute_find`, by the roots' check). -/
noncomputable def armMuteOk (name : FnId) (j : ℕ) : Bool :=
  match coreProgram[j]? with
  | some fn => fn.id == name && armIdxs.contains j && Stmt.noWitList fn.body &&
      (Stmt.blockCallees fn.body).all fun g => (calleeIdx j g).isSome
  | none => false

/-- `noWitJ`'s own step on function `j`: no witness hint in its body, its callees indexed. -/
noncomputable def nwLoc (j : ℕ) : Bool :=
  match coreAt j with
  | some fn => Stmt.noWitList fn.body && (Stmt.blockCallees fn.body).all (fun g => (calleeIdx j g).isSome)
  | none => false

theorem noWitJ_succ (d j : ℕ) :
    noWitJ (d + 1) j = (nwLoc j && (Data.calleesJ j).all fun k ↦ k == j || noWitJ d k) := by
  rw [noWitJ, nwLoc, coreAt_eq]
  cases coreProgram[j]? <;> rfl

/-! ### The forms the kernel evaluates -/

/-- `nwLoc j`, as the kernel evaluates it: the callees once (`idxdCallees`), the body by the recursor. -/
noncomputable def nwLocR (j : ℕ) : Bool :=
  cond (idxdCallees j) (match coreAt j with | some fn => noWitLR fn.body | none => false) false

theorem nwLocR_eq (j : ℕ) : nwLocR j = nwLoc j := by
  unfold nwLocR nwLoc idxdCallees
  cases coreAt j with
  | none => rfl
  | some fn => simp only [cond_false_eq, noWitLR_eq, calleeOkLR_eq]

/-- `armMuteOk name j`, as the kernel evaluates it: its shared part once (`armHead`), the body by the recursor. -/
noncomputable def armMuteOkR (name : FnId) (j : ℕ) : Bool :=
  cond (armHead name j) (match coreAt j with | some fn => noWitLR fn.body | none => false) false

theorem armMuteOkR_eq (name : FnId) (j : ℕ) : armMuteOkR name j = armMuteOk name j := by
  unfold armMuteOkR armHead idxdCallees armMuteOk
  rw [coreAt_eq]
  cases coreProgram[j]? with
  | none => rfl
  | some fn =>
    simp only [cond_false_eq, noWitLR_eq, calleeOkLR_eq]
    generalize (fn.id == name) = a
    generalize armIdxs.contains j = b
    generalize Stmt.noWitList fn.body = c
    generalize (Stmt.blockCallees fn.body).all (fun g => (calleeIdx j g).isSome) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Root `k`'s id names an entry of `lqTable`. -/
def lqRootS (k : ℕ) : Bool := lqNameB (k + 1)

/-- **Each root names an entry of `lqTable` or has no witness hint in its subtree**, from the groups' checks
(`ArmFree0` to `ArmFree5`). -/
def NwRootsOk : Prop := ∀ k ∈ armRoots, lqRootS k = true ∨ ∃ d, noWitJ d k = true

theorem nwRootsOk_of (e0 : armGrpOk nwLoc lqRootS 0 = true) (e1 : armGrpOk nwLoc lqRootS 1 = true)
    (e2 : armGrpOk nwLoc lqRootS 2 = true) (e3 : armGrpOk nwLoc lqRootS 3 = true)
    (e4 : armGrpOk nwLoc lqRootS 4 = true) (e5 : armGrpOk nwLoc lqRootS 5 true = true) : NwRootsOk :=
  have s := fun {i last} (e : armGrpOk nwLoc lqRootS i last = true) ↦
    armGrpOk_sound (J := noWitJ) (fun _ ↦ rfl) noWitJ_succ e
  armRoots_all (s e0) (s e1) (s e2) (s e3) (s e4) (s e5)

theorem armMute_find (hR : NwRootsOk) {name : FnId} {j : ℕ} (h : armMuteOk name j = true) :
    ∃ fn, coreProgram.find? name = some fn ∧ Stmt.muteList armS fn.body = true := by
  unfold armMuteOk at h
  split at h
  · next fn hj =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at h
    obtain ⟨⟨⟨hn, hA⟩, hw⟩, hc⟩ := h
    refine ⟨fn, coreProgram_find?_at hj hn, Stmt.muteList_of_noWit fn.body hw fun g hg ↦ ?_⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hc g hg)
    obtain ⟨hr, hnk⟩ := calleeIdx_root hA hk
    rcases hR k hr with hs | ⟨d, hd⟩
    · rw [lqRootS, ← hnk] at hs
      simp [armS, hs]
    · simp [armS, noWitS_iff.mpr ⟨d, k, calleeIdx_spec hk, hd⟩]
  · exact absurd h Bool.false_ne_true

end
end LeanVM.Guest.Functions.Arm
