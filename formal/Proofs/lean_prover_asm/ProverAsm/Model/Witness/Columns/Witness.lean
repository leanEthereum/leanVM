module

public import ProverAsm.Model.Witness.Columns.Equiv
import Mathlib.Tactic.SplitIfs

/-!
# The witness build against `witness?`

When `witness?` gives the prover's data `W` of an execution, `build` at `W`'s layout, with the
tables' columns those of `W`'s rows and the run's data agreeing with them, gives `W`'s columns and
`W`'s stack (`build_witness`). The rows' counters have the memory's and the bytecode's sizes
(`rowsOf_sizes`), so the agreement is the run's alone.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Extraction

theorem size_countReads (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) :
    ∀ (addrs : List K) (cs ctr : Array K), (countReads memIdx κ addrs cs ctr).2.size = ctr.size
  | [], _, _ => rfl
  | a :: rest, cs, ctr => by
    unfold countReads
    split
    · rw [size_countReads memIdx κ rest, Array.size_modify]
    · exact size_countReads memIdx κ rest _ _

/-- **The rows' counters keep their sizes**: one per memory cell and one per bytecode slot. -/
theorem rowsOf_sizes (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (logSize : Nat) (steps : Array Step) :
    (rowsOf memIdx img logSize steps).mem.size = 2 ^ κ ∧
      (rowsOf memIdx img logSize steps).bc.size = 2 ^ logSize := by
  unfold rowsOf
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Step) (acc : Rows), (l.foldl (stepRows memIdx img) acc).mem.size = acc.mem.size ∧
      (l.foldl (stepRows memIdx img) acc).bc.size = acc.bc.size by
    obtain ⟨h1, h2⟩ := this steps.toList _
    exact ⟨h1.trans (Array.size_replicate ..), h2.trans (Array.size_replicate ..)⟩
  intro l
  induction l with
  | nil => intro acc; exact ⟨rfl, rfl⟩
  | cons st l ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (stepRows memIdx img acc st)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> obtain ⟨tabs, mem, bc⟩ := acc
    · exact size_countReads memIdx κ _ _ _
    · exact Array.size_modify ..

theorem length_bytecodeWords (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 2 ^ (prog.logSize + 4) := by
  have hc : ∀ (l : List (Fin 16)) (c : Nat), (l.map fun _ ↦ c).sum = l.length * c := by
    intro l c; induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp only [bytecodeWords, List.length_flatMap, List.length_map, List.length_finRange, hc]
  rw [Nat.pow_add]; omega

theorem log2Strict_two_pow (n : Nat) : log2Strict (2 ^ n) = some n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hand : 2 ^ n &&& (2 ^ n - 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    simp only [Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h : n = i <;> simp [h]
  have hbl : bitLength (2 ^ n) = n + 1 := by simp [bitLength, Nat.log2_two_pow]
  simp [log2Strict, hpos, hand, hbl]

/-- The layout of a program's bytecode has its log-size. -/
theorem logBytecode_eq {prog : LeanIsaProgram} {κ : Nat} {rows : List Nat} {L : Layout}
    (h : buildLayout (bytecodeWords prog) κ rows = some L) : L.logBytecode = prog.logSize := by
  unfold buildLayout at h
  rw [length_bytecodeWords, log2Strict_two_pow] at h
  simp only at h
  split_ifs at h
  cases h
  show prog.logSize + 4 - busBits = _
  rfl

/-- **The witness build gives `witness?`'s columns and stack**: for the prover's data `W` of an
execution, at `W`'s layout, with every table's column of `W`'s rows (`fill`, the tables' fill)
and the run's data agreeing with the rows, `build` succeeds at every chunk size, its columns are
`W.cols` and `W.stack` is its committed words zero-padded, `W.layout.stackLanes` whole lanes of
`2^(stackLog - 6)` words. -/
theorem build_witness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {W : Witness}
    (h : witness? prog input t = some W) :
    ∃ steps : Array Step,
      let acc := rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps
      ∀ (r : Run), RunAgrees t.memory acc r → ∀ (fill : Nat → Nat → Array K),
        (∀ tb < 6, ∀ i < tableWidths.getD tb 0, fill tb i = tableCol acc W.layout.tableLogHeights tb i) →
        ∀ chunk, 0 < chunk →
        ∃ w, build chunk fill r (StackLayout.ofLayout W.layout) = some w ∧
          w.columns (StackLayout.ofLayout W.layout) = W.cols ∧
          W.stack = w.q ++ Array.replicate (2 ^ W.layout.stackLog - w.q.size) 0 ∧
          w.q.size = W.layout.stackLanes <<< (W.layout.stackLog - 6) := by
  unfold witness? at h
  split_ifs at h
  rcases hrs : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t with _ | steps
  · simp [hrs] at h
  simp only [hrs] at h
  split_ifs at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨steps, fun r hr fill hfill chunk hchunk ↦ ?_⟩
  obtain ⟨hmem, hbc⟩ := rowsOf_sizes (powIndex t.logMemorySize) t.memory prog.logSize steps
  have hbc' : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).bc.size =
      2 ^ L.logBytecode := by rw [logBytecode_eq hL]; exact hbc
  obtain ⟨w, hb, hc, hs, hq⟩ := build_eq t.memory _ _ L hL hmem hbc' r hr fill hfill chunk hchunk
  simp only [buildWitness]
  exact ⟨w, hb, hc, hs, hq⟩

end ProverAsm.Model.Witness.Columns

end
