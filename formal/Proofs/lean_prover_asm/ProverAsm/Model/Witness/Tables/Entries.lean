module

public import Spec.Prover.Witness
public import Common.FieldLaws

/-!
# The rows of a run, their counts as exponents

`rowsOf` gives each read the count of its cell as a `g`-power, the counter stepping by `g`; the
trace the Rust fills from holds the exponent instead (`cpu::trace`: the row holds `k`, the column
`g^k`). `entriesOf` is the same pass with the counters as natural numbers: each step with its
reads' counts and its bytecode count (`Entry`). `rowsOf_tabs` proves `rowsOf`'s tables those
entries' rows (`Entry.row`), each count `g` to its exponent.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover

/-- `countReads` with the counters as exponents: each read gets its cell's count, which then steps
by one; a read outside the memory gets `0`. -/
def countReadsN (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) :
    List K → Array Nat → Array Nat → Array Nat × Array Nat
  | [], cs, ctr => (cs, ctr)
  | a :: rest, cs, ctr =>
    match gLogIn memIdx κ a with
    | some i => countReadsN memIdx κ rest (cs.push (ctr.getD i.val 0)) (ctr.modify i.val (· + 1))
    | none => countReadsN memIdx κ rest (cs.push 0) ctr

/-- A step with the counts its row carries: its reads' (`addrsIn`'s order) and its bytecode
slot's. -/
structure Entry where
  step : Step
  reads : Array Nat
  bc : Nat

instance : Inhabited Entry := ⟨⟨⟨0, 0, 0, .xor 0 0 0⟩, #[], 0⟩⟩

/-- The entries built so far: the six tables', the cells' and the slots' counters. -/
structure Entries where
  tabs : Array (Array Entry)
  mem : Array Nat
  bc : Array Nat

/-- `stepRows` with the counters as exponents. -/
def stepEntries (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (acc : Entries)
    (st : Step) : Entries :=
  let ⟨tabs, mem, bc⟩ := acc
  let (cs, mem) := countReadsN memIdx κ (addrsIn memIdx img st.fp st.ins) #[] mem
  ⟨tabs.modify (opTableIdx st.ins.opcode) (·.push ⟨st, cs, bc.getD st.slot 0⟩), mem,
    bc.modify st.slot (· + 1)⟩

/-- **The entries of a run**: `rowsOf`'s pass, every counter from `0`. -/
def entriesOf (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (logSize : Nat)
    (steps : Array Step) : Entries :=
  steps.foldl (stepEntries memIdx img)
    ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 0, Array.replicate (2 ^ logSize) 0⟩

/-- An entry's row: `rowIn` with each count `g` to its exponent. -/
def Entry.row (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (e : Entry) :
    Array K :=
  rowIn memIdx img e.step.pc e.step.fp (fun j ↦ g ^ e.reads.getD j 0) (g ^ e.bc) e.step.ins

/-! ## `rowsOf` is the entries' rows -/

/-- Counters as `g`-powers. -/
def powers (a : Array Nat) : Array K := a.map (g ^ ·)

theorem powers_getD (a : Array Nat) (i : Nat) : (powers a).getD i 1 = g ^ a.getD i 0 := by
  unfold powers
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp

theorem powers_empty : powers #[] = #[] := by simp [powers]

theorem powers_push (a : Array Nat) (n : Nat) : (powers a).push (g ^ n) = powers (a.push n) := by
  simp [powers]

theorem powers_modify (a : Array Nat) (i : Nat) :
    (powers a).modify i (g * ·) = powers (a.modify i (· + 1)) := by
  apply Array.ext
  · simp [powers]
  · intro j h₁ h₂
    simp only [powers, Array.getElem_modify, Array.getElem_map] at *
    split <;> simp [pow_succ, mul_comm]

theorem countReads_powers (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) (as : List K)
    (cs ctr : Array Nat) :
    countReads memIdx κ as (powers cs) (powers ctr) =
      (powers (countReadsN memIdx κ as cs ctr).1, powers (countReadsN memIdx κ as cs ctr).2) := by
  induction as generalizing cs ctr with
  | nil => rfl
  | cons a rest ih =>
    cases h : gLogIn memIdx κ a with
    | some i => simp only [countReads, countReadsN, h, powers_getD, powers_push, powers_modify, ih]
    | none =>
      simp only [countReads, countReadsN, h]
      rw [show (1 : K) = g ^ 0 from (pow_zero g).symm, powers_push, ih]

theorem map_modify {α β : Type} (a : Array α) (i : Nat) (f : α → α) (h : α → β) (f' : β → β)
    (hf : ∀ x, h (f x) = f' (h x)) : (a.modify i f).map h = (a.map h).modify i f' := by
  apply Array.ext
  · simp
  · intro j h₁ h₂
    simp only [Array.getElem_modify, Array.getElem_map]
    split <;> simp [hf]

/-- The rows built so far as the entries' rows and counters. -/
def Entries.rows (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (acc : Entries) : Rows :=
  ⟨acc.tabs.map (·.map (Entry.row memIdx img)), powers acc.mem, powers acc.bc⟩

theorem stepRows_rows (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (acc : Entries) (st : Step) :
    stepRows memIdx img (acc.rows memIdx img) st =
      (stepEntries memIdx img acc st).rows memIdx img := by
  obtain ⟨tabs, mem, bc⟩ := acc
  simp only [stepRows, stepEntries, Entries.rows, Rows.mk.injEq]
  rw [← powers_empty, countReads_powers]
  refine ⟨(map_modify _ _ _ _ _ fun es ↦ ?_).symm, rfl, powers_modify bc st.slot⟩
  simp only [Array.map_push, Entry.row, powers_getD]

/-- **`rowsOf`'s tables are the entries' rows.** -/
theorem rowsOf_tabs (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (logSize : Nat) (steps : Array Step) :
    (rowsOf memIdx img logSize steps).tabs =
      (entriesOf memIdx img logSize steps).tabs.map (·.map (Entry.row memIdx img)) := by
  suffices h : rowsOf memIdx img logSize steps =
      (entriesOf memIdx img logSize steps).rows memIdx img by rw [h]; rfl
  unfold rowsOf entriesOf
  rw [show (⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1, Array.replicate (2 ^ logSize) 1⟩ :
      Rows) = Entries.rows memIdx img
        ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 0, Array.replicate (2 ^ logSize) 0⟩ by
    simp [Entries.rows, powers]]
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize (⟨Array.replicate 6 #[], _, _⟩ : Entries) = acc
  induction steps.toList generalizing acc with
  | nil => rfl
  | cons st rest ih => rw [List.foldl_cons, List.foldl_cons, stepRows_rows, ih]

end ProverAsm.Model.Witness.Tables

end
