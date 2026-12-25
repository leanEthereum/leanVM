/-
  LeanVM.Guest.Compiled.Cpl.Pipeline

  The guest's assembled program: its placed functions with their hints, the statement's program.
-/

module

public import LeanVM.Guest.Compiled.Cpl.DataFacts
public import LeanVM.Guest.Compiled.Cpl.Placed
public import LeanVM.Compiler.Complete.Checked
public import LeanVM.Guest.Bytecode

/-!
# The guest's assembled program

`guestAssembled` is the guest's placed functions with the hints `GuestChecks.moded` finds for them (`hintsG`), assembled
with its jump tables. The hints aside, a function so hinted is its emitted code (`hintedAt_ops`), so the
assembled code is the statement's, whose frame offsets `guest_offsetsAll` checks.
`guest_hoists`: `W0.Hoists guestAssembled`;
`guestAssembled_program`: its program is the statement's `guestProgram`.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- Hints of entry `j` that are the statement's advice and with which it is moded. -/
noncomputable def hintsG (j : ℕ) : List (List LHint) := Classical.epsilon fun H =>
  HintsOk j (placedG j).fn H ∧ modedB (guestTraced.getD j default) (placedG j) (fun p => H.getD p []) = true

/-- Entry `j` with its hints. -/
noncomputable def hintedG (j : ℕ) : Lowered := hintedAt (placedG j).fn (hintsG j)

/-- The guest's placed functions, with their hints. -/
noncomputable def guestHinted : List Lowered := (List.range guestTraced.length).map hintedG

/-- **The guest, with its hints, assembled.** -/
noncomputable def guestAssembled : Assembled := Compiler.assemble guestHinted slotsG

theorem guestPlaced_range : guestPlaced = (List.range guestTraced.length).map placedG := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases hj : j < guestTraced.length
  · rw [guestPlaced_get hj, List.getElem?_range hj]
    rfl
  · rw [List.getElem?_eq_none (by rw [guestPlaced_length]; omega), List.getElem?_eq_none (by simp; omega)]
    rfl

theorem guestHinted_opsKey : guestHinted.map opsKey = (emitted guestPlaced).map opsKey := by
  rw [guestPlaced_range, guestHinted, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left fun j _ => hintedAt_ops _ _

set_option linter.concreteInstances false

variable [checks : GuestChecks]

theorem hintsG_spec {j : ℕ} (hj : j < guestTraced.length) : HintsOk j (placedG j).fn (hintsG j) ∧
    modedB (guestTraced.getD j default) (placedG j) (fun p => (hintsG j).getD p []) = true :=
  Classical.epsilon_spec (checks.moded j (GuestPiece.guestTraced_length ▸ hj)).hinted

/-! ## The assembled code -/

omit checks in
theorem assemble_code_dropHints (fns : List Lowered) (slots : Array KVal) :
    (Compiler.assemble (fns.map Lowered.dropHints) slots).code = (Compiler.assemble fns slots).code := by
  simp only [assemble_def, withTables_dropHints, layout_dropHints]
  apply Array.toList_inj.mp
  rw [assembleAt_code, assembleAt_code, resolvedFrom_dropHints]

omit checks in
theorem rangesFrom_flatten (l : Layout) (C : Array OffsetInstruction) :
    ∀ (fs : List Lowered) (pc : ℕ) (X : List OffsetInstruction), C.toList = X ++ resolvedFrom l fs pc →
      X.length = pc →
      ((rangesFrom fs pc).flatMap fun x => (chunked (C.extract x.2.1 (x.2.1 + x.2.2)).toList).flatten) =
        resolvedFrom l fs pc
  | [], _, _, _, _ => rfl
  | f :: fs, pc, X, hC, hX => by
      have hlen := resolvedFn_length l (l.entry.getD f.id pc) f
      have hrest := rangesFrom_flatten l C fs (pc + f.code.size) (X ++ resolvedFn l (l.entry.getD f.id pc) f)
        (by rw [hC, resolvedFrom, List.append_assoc]) (by rw [List.length_append, hX, hlen])
      rw [rangesFrom, List.flatMap_cons, hrest]
      dsimp only
      rw [(chunked_ok _).2, Array.toList_extract, List.extract_eq_take_drop, hC, List.drop_left' hX,
        Nat.add_sub_cancel_left, resolvedFrom, List.take_left' hlen]

omit checks in
/-- The assembled code is its functions' chunks, in order. -/
theorem assembleAt_flatten (l : Layout) (size : ℕ) (fns : List Lowered) :
    ((assembleAt l size fns).toFunctions.flatMap fun cf => cf.chunks.flatten) =
      (assembleAt l size fns).code.toList := by
  unfold Assembled.toFunctions
  rw [assembleAt_fns, List.flatMap_map, assembleAt_code]
  exact rangesFrom_flatten l _ fns 0 [] (by rw [assembleAt_code]; rfl) rfl

omit [GuestChecks] in
theorem assemble_offsets {fns : List Lowered} {slots : Array KVal}
    (h : (Compiler.assemble fns slots).toFunctions.all (fun cf => cf.chunks.all (·.all offsetsOkB)) = true) :
    (Compiler.assemble fns slots).code.all offsetsOkB = true := by
  rw [← Array.all_toList, assemble_def, ← assembleAt_flatten, List.all_flatMap]
  rw [assemble_def] at h
  simpa [List.all_flatten] using h

/-! ## The pipeline -/

omit checks in
theorem guestAssembled_code : guestAssembled.code = (Compiler.assemble (emitted guestPlaced) slotsG).code := by
  rw [guestAssembled, ← assemble_code_dropHints, map_dropHints_of_opsKey guestHinted_opsKey,
    assemble_code_dropHints]

/-- **The guest's assembled program is its world's, with hints.** -/
theorem guest_hoists : W0.Hoists guestAssembled where
  code := by
    refine ⟨guestHinted, ?_, rfl⟩
    change List.Forall₂ W0.Hinted guestPlaced guestHinted
    rw [guestPlaced_range, guestHinted, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j hj
    have hj := List.mem_range.mp hj
    obtain ⟨h1, h2⟩ := hintsG_spec hj
    refine ⟨hintedAt_ops _ _, fun tf htf hid => ?_⟩
    obtain rfl : tf = guestTraced.getD j default :=
      eq_of_name W0_compiled.nodup htf (tf_mem hj) (hid.symm.trans (placedG_id hj))
    rw [hintedG, hintedAt_hintsAt h1.length]
    exact h2
  offsets := by
    rw [guestAssembled_code]
    exact assemble_offsets (by rw [guest_compiles.functions]; exact guest_offsetsAll)

theorem guestAssembled_program (hl : 19 ≤ Parameters.maxLogBytecode) :
    guestAssembled.program 19 hl = guestProgram := by
  have A := assemble_dropHints guestHinted slotsG
  have B := assemble_dropHints (emitted guestPlaced) slotsG
  rw [map_dropHints_of_opsKey guestHinted_opsKey] at A
  rw [guestAssembled, ← A.2, B.2, Assembled.program, guest_compiles.functions]
  exact LeanVM.Guest.guestProgram_eq.symm

end
end LeanVM.Guest.Compiled.Cpl
