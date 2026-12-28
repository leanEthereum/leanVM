/-
  LeanVM.Guest.Compiled.Cpl.Placed

  The guest's world on its placed functions, and what is checked of each of them.
-/

module

public import LeanVM.Compiler.Complete.OfCheck
public import LeanVM.Compiler.Sound.OfCheck
public import LeanVM.Guest.Compiled.Piece.Consts
public import LeanVM.Guest.Compiled.Cpl.Heads
public import LeanVM.Guest.Compiled.Cpl.ModedAt
public import LeanVM.Guest.Compiled.Facts
public import LeanVM.Guest.Compiled.Placed.All

/-!
# The guest's placed functions, checked

Three walks read a placed function beside its core function. `chkBT` (the field `sound`): a run of the placed code
satisfies the core body. `checkC` (`complete`): a run of the core body gives every cell one word. `modedB` (`moded`):
each cell is written before it is read, for the executor. The kernel evaluates `chkBT` on places read in windows
(`Check/Sound/PiecesSound.lean`), and `wL` for `modedB` (`Check/Moded/`): what they accept, the walk accepts. The field
`complete` asks for what `checkC` proves (`CheckC.Checked`): one evaluation gives it (`CheckC.checked_of_check`), or for
a long function the pieces of its walk (`CheckC.check_of`).

`W0` is the guest's world (`guestWorld`) on the memory of one word, its placed functions the generated data: the
completeness instance's frame words are chosen on it, once for every memory (`FnConds.frame` chooses them before the
memory).

`GuestChecks` is what is checked of the placed functions, one by one: entry `i` of each field is a theorem about the
generated `pf{i}` alone. From it and the emission (`GuestPlaced.guest_placed`), `guest_compiles`: the placed functions
are the guest compiled to the statement's bytecode.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core GuestPiece

@[expose] public section

/-- **The guest's world on the memory of one word.** -/
noncomputable def W0 : World 0 := guestWorld guestPlaced slotsG (fun _ => 0) (fun _ _ => True)

/-- **What is checked of the guest's placed functions**, function by function. -/
class GuestChecks : Prop where
  /-- The placed body computes the core body, for soundness, given shared jump tables of the program that the function
  finds written. -/
  sound : ∀ i < core_count%, ∃ shared, (∀ p ∈ shared, p ∈ (tablesEnd outsG).shared ∧
      slotsG.seesTable (guestTraced.getD i default).core.id p = true) ∧
    CheckT.SoundFn loopsG sigsG shared (placedG i).locs (guestTraced.getD i default).core
      (guestTraced.getD i default).rets (placedG i).fn.body
  /-- The placed body computes the core body, for completeness: the walk accepts it (`CheckC.Checked`), and the
  temporaries' cells are apart. -/
  complete : ∀ i < core_count%, Complete.CplChecked loopsG slotsG.vals (tablesEnd outsG) (guestTraced.getD i default)
    (placedG i)
  /-- The calling convention's cells and one value of the frame runs a cell (`ConventionCells`), the placed statements
  aligned with the core ones, the path maxima and the arms of the budget's tables, the places the decoder's row, within
  which is every value the core function names. -/
  layout : ∀ i < core_count%, LayoutFacts i (placedG i)
  /-- For the executor's completeness: hints that are the statement's advice and with which it is moded (`modedB`), a
  loop helper's shape (`loopFnB`), the loop counts of the calls and no call of itself but a loop helper's closing one
  (`loopB`), the jump tables within the slots the function finds written (`tablesB`) and calls of its group
  (`keyCallsB`). -/
  moded : ∀ i < core_count%, ModedFacts i (placedG i)

theorem W0_p : W0.p = guestTraced := guestWorld_p

/-- The loops of the guest's world are `loopsG`. -/
theorem W0_loops : loopTable W0.p = loopsG := loopsG_eq

theorem guestPlaced_length : guestPlaced.length = guestTraced.length := GuestPlaced.guest_placed.length_eq

theorem guestPlaced_get {j : ℕ} (hj : j < guestTraced.length) : guestPlaced[j]? = some (placedG j) := by
  have h : j < guestPlaced.length := lt_of_lt_of_eq hj guestPlaced_length.symm
  rw [placedG, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]

theorem tf_mem {i : ℕ} (hi : i < guestTraced.length) : guestTraced.getD i default ∈ W0.p := by
  rw [W0_p, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- The id of entry `i` placed. -/
theorem placedG_id {i : ℕ} (hi : i < guestTraced.length) :
    (placedG i).fn.id = (guestTraced.getD i default).core.id := by
  have h := congrArg (·[i]?) GuestPlaced.guest_placed.ids
  simp only [List.getElem?_map, guestPlaced_get hi, List.getElem?_eq_getElem hi, Option.map_some,
    Option.some.injEq] at h
  rw [h, List.getD_eq_getElem _ _ hi]

/-- **Entry `i` as the world places it.** -/
theorem guest_placed {i : ℕ} (hi : i < guestTraced.length) : W0.PlacedAs (guestTraced.getD i default) (placedG i) :=
  ⟨List.mem_of_getElem? (guestPlaced_get hi), placedG_id hi⟩

set_option maxRecDepth 100000 in
/-- **The frame sizes** are the completeness instance's. -/
theorem guest_frames : guestPlaced.map (·.fn.frameSize) =
    Deployed.Data.mainCells :: (Deployed.Data.frameSizes.drop 2).map (max 2) := by
  decide +kernel

/-- The frame size of entry `i`. -/
theorem frame_placed {i : ℕ} (hi : i < guestTraced.length) : (placedG i).fn.frameSize = fsWant i := by
  have h := congrArg (·[i]?) guest_frames
  simp only [List.getElem?_map, guestPlaced_get hi, Option.map_some] at h
  cases i with
  | zero => simpa [fsWant] using h
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop, Nat.add_comm 2 i] at h
    obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.mp h.symm
    rw [fsWant, ite_eq_right (Nat.succ_ne_zero i), List.getD_eq_getElem?_getD, ha]
    exact h.symm

set_option linter.concreteInstances false

variable [checks : GuestChecks]

/-- **What `GuestChecks.layout` says of entry `i`.** -/
theorem factsAt {i : ℕ} (hi : i < guestTraced.length) : LayoutFacts i (placedG i) :=
  checks.layout i (GuestPiece.guestTraced_length ▸ hi)

/-- **Entry `i` is placed as the proofs need.** -/
theorem guest_placedOk {i : ℕ} (hi : i < guestTraced.length) :
    PlacedOk loopsG sigsG (slotsG.forFn (guestTraced.getD i default).core.id) (guestTraced.getD i default)
      (placedG i) := by
  have S := (factsAt hi).convention
  obtain ⟨shared, hs, hsound⟩ := checks.sound i (GuestPiece.guestTraced_length ▸ hi)
  have hget : guestTraced[i]? = some (guestTraced.getD i default) := by
    rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
  exact .of_head (headsAll_get guest_heads i _ _ hget (guestPlaced_get hi))
    (PlacedSound.of_soundFn hsound ((GuestPlaced.guest_placed.shared.shared fun p hp => (hs p hp).1).forFn
      fun p hp => (hs p hp).2))
    (fun k hk => CheckC.cellP_loc (S.params k hk))
    fun vs hvs k hk => CheckC.cellP_loc (S.rets vs hvs k hk)

/-- **The guest's functions find the jump tables they read written.** -/
theorem guest_keys : keysB slotsG guestPlaced = true := by
  rw [keysB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨GuestPlaced.keys_main, fun pf hpf => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpf
  have hi' : i < guestTraced.length := guestPlaced_length ▸ (List.getElem?_eq_some_iff.mp hi).1
  rw [guestPlaced_get hi', Option.some.injEq] at hi
  rw [← hi, placedG_id hi']
  exact (checks.moded i (GuestPiece.guestTraced_length ▸ hi')).calls

/-- **The guest's placed functions are the guest compiled to the statement's bytecode.** -/
theorem guest_compiles : GuestCompiles guestPlaced slotsG where
  compiled := by
    have hP : PlacedProgram guestTraced guestPlaced (tablesEnd outsG) slotsG Data.functions 19 :=
      GuestPlaced.guest_placed
    refine PlacedProgram.compiled hP (show ConstsOk (constsOf (loopTable guestTraced)) _ = true from ?_) ?_
      guest_keys slots_lt
    · rw [loopsG_eq]
      exact guest_consts
    · intro i tf pf h1 h2
      have h1 : guestTraced[i]? = some tf := h1
      have h2 : guestPlaced[i]? = some pf := h2
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h1
      rw [guestPlaced_get hi, Option.some.injEq] at h2
      have := guest_placedOk hi
      rw [h2, List.getD_eq_getElem _ _ hi] at this
      show PlacedOk (loopTable guestTraced) (sigTable guestTraced) (slotsG.forFn _) _ _
      rw [loopsG_eq, sigsG_eq]
      exact this
  functions := GuestPlaced.guest_placed.functions

theorem W0_compiled : W0.Compiled := guestWorld_compiled guest_compiles

end
end LeanVM.Guest.Compiled.Cpl
