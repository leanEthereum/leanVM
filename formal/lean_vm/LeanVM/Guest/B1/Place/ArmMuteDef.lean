/-
  LeanVM.Guest.B1.Place.ArmMuteDef

  The check that an arm of `open_stacked` pops nothing itself and calls only `level_queries` or functions with no witness hint in their subtrees, and what it gives.
-/

module

public import LeanVM.Guest.B1.Common.NoWitMute
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Place.ArmRoots
import LeanVM.Guest.KernelRfl

/-!
# The arms' mute check

* `lqNameB g`: `g` names an entry of `lqTable`;
* `armS g`: `g` is such a name or passes `noWitJ`;
* `armMuteOk name j`: function `j` is an arm named `name`, has no witness hint in its body, and its callees have
  indices, decided by the kernel per arm (`ArmOkA`, `ArmOkB`);
* `nwLoc`: `noWitJ`'s own step (`noWitJ_succ`); `NwRootsOk`: every root (`armRoots`) names an entry of `lqTable` or
  has no witness hint in its subtree, from the groups' checks (`nwRootsOk_of`);
* `armMute_find`: so an arm's body is mute in `armS`.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1.Whir

@[expose] public section

/-- `g` names an entry of `lqTable`. -/
def lqNameB (g : String) : Bool := lqTable.any (·.1 == g)

/-- A name of `lqTable`, or a function passing `noWitJ`. -/
noncomputable def armS (g : String) : Bool := lqNameB g || noWitS g

/-- **Function `j`, named `name`, is an arm, pops nothing itself, and its callees have indices** (each
`level_queries` or with no witness hint in its subtree, `armMute_find`, by the roots' check). -/
noncomputable def armMuteOk (name : String) (j : ℕ) : Bool :=
  match coreProgram[j]? with
  | some fn => fn.name == name && armIdxs.contains j && Stmt.noWitList fn.body &&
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

/-- `nwLoc j`, as the kernel evaluates it: the callees once (`idxdCallees`), the body by the recursor. -/
noncomputable def nwLocR (j : ℕ) : Bool :=
  cond (idxdCallees j) (match coreAt j with | some fn => noWitLR fn.body | none => false) false

theorem nwLocR_eq (j : ℕ) : nwLocR j = nwLoc j := by
  unfold nwLocR nwLoc idxdCallees
  cases coreAt j with
  | none => rfl
  | some fn => simp only [cond_false_eq, noWitLR_eq, calleesLR_eq]

/-- `armMuteOk name j`, as the kernel evaluates it: its shared part once (`armHead`), the body by the recursor. -/
noncomputable def armMuteOkR (name : String) (j : ℕ) : Bool :=
  cond (armHead name j) (match coreAt j with | some fn => noWitLR fn.body | none => false) false

theorem armMuteOkR_eq (name : String) (j : ℕ) : armMuteOkR name j = armMuteOk name j := by
  unfold armMuteOkR armHead idxdCallees armMuteOk
  rw [coreAt_eq]
  cases coreProgram[j]? with
  | none => rfl
  | some fn =>
    simp only [cond_false_eq, noWitLR_eq, calleesLR_eq]
    generalize (fn.name == name) = a
    generalize armIdxs.contains j = b
    generalize Stmt.noWitList fn.body = c
    generalize (Stmt.blockCallees fn.body).all (fun g => (calleeIdx j g).isSome) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The indices of `lqTable`'s names, in order. -/
def lqIdxs : List ℕ := names_idx% lqTable

theorem lqIdxs_names : lqIdxs.map Data.nameT.find = lqTable.map (some ·.1) := by
  kernel_rfl

/-- Root `k` names an entry of `lqTable` by its index (`lqRootS_of`): the kernel tests a bit, never a name's
characters. -/
noncomputable def lqRootB (k : ℕ) : Bool := (bitsOf 0 lqIdxs).testBit k

/-- Root `k` names an entry of `lqTable`. -/
noncomputable def lqRootS (k : ℕ) : Bool := lqNameB ((Data.nameT.find k).getD "")

theorem lqRootS_of {k : ℕ} (h : lqRootB k = true) : lqRootS k = true := by
  have hk : k ∈ lqIdxs := by simpa using (testBit_bitsOf lqIdxs 0 k).mp h
  have hm := List.mem_map_of_mem (f := Data.nameT.find) hk
  rw [lqIdxs_names, List.mem_map] at hm
  obtain ⟨e, he, hn⟩ := hm
  unfold lqRootS lqNameB
  rw [← hn, Option.getD_some]
  exact List.any_eq_true.mpr ⟨e, he, beq_self_eq_true _⟩

/-- **Each root names an entry of `lqTable` or has no witness hint in its subtree**, from the groups' checks
(`ArmFree0` to `ArmFree5`). -/
def NwRootsOk : Prop := ∀ k ∈ armRoots, lqRootS k = true ∨ ∃ d, noWitJ d k = true

theorem nwRootsOk_of (e0 : armGrpOk nwLoc lqRootS 0 = true) (e1 : armGrpOk nwLoc lqRootS 1 = true)
    (e2 : armGrpOk nwLoc lqRootS 2 = true) (e3 : armGrpOk nwLoc lqRootS 3 = true)
    (e4 : armGrpOk nwLoc lqRootS 4 = true) (e5 : armGrpOk nwLoc lqRootS 5 true = true) : NwRootsOk :=
  have s := fun {i last} (e : armGrpOk nwLoc lqRootS i last = true) ↦
    armGrpOk_sound (J := noWitJ) (fun _ ↦ rfl) noWitJ_succ e
  armRoots_all (s e0) (s e1) (s e2) (s e3) (s e4) (s e5)

theorem armMute_find (hR : NwRootsOk) {name : String} {j : ℕ} (h : armMuteOk name j = true) :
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
    · rw [lqRootS, hnk, Option.getD_some] at hs
      simp [armS, hs]
    · simp [armS, noWitS_iff.mpr ⟨d, k, calleeIdx_spec hk, hd⟩]
  · exact absurd h Bool.false_ne_true

end
end LeanVM.Guest.B1.Arm
