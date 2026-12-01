module

public import X86Bridge.PinAnnLayout
public import Statement.Prover.Columns

/-!
# The witness's row counts (P5)

The row counts of `witness?`'s tables are the run's opcode counts (`rows_counts`), so the committed size the prover
checks is the stack's (`witness_stack`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Prover LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Parameters

/-- The number of rows of table `j`. -/
def sz (acc : Rows) (j : ℕ) : ℕ := (acc.tabs[j]?.map (·.size)).getD 0

theorem opTableIdx_lt (op : Opcode) : opTableIdx op < 6 := by cases op <;> decide

theorem stepRows_size (memIdx : Std.HashMap UInt64 ℕ) {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (st : Step) :
    (stepRows memIdx img acc st).tabs.size = acc.tabs.size := by
  simp [stepRows]

theorem stepRows_sz (memIdx : Std.HashMap UInt64 ℕ) {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (st : Step)
    (j : ℕ) (h6 : acc.tabs.size = 6) :
    sz (stepRows memIdx img acc st) j = sz acc j + if opTableIdx st.ins.opcode = j then 1 else 0 := by
  unfold sz stepRows
  dsimp only
  rw [Array.getElem?_modify]
  by_cases hj : opTableIdx st.ins.opcode = j
  · have : j < acc.tabs.size := by rw [h6, ← hj]; exact opTableIdx_lt _
    simp [hj, Array.getElem?_eq_getElem this]
  · simp [hj]

theorem foldl_sz (memIdx : Std.HashMap UInt64 ℕ) {κ : ℕ} (img : MemoryImage κ) (l : List Step) :
    ∀ (acc : Rows), acc.tabs.size = 6 →
      (l.foldl (stepRows memIdx img) acc).tabs.size = 6 ∧ ∀ j,
        sz (l.foldl (stepRows memIdx img) acc) j =
          sz acc j + l.countP fun st => decide (opTableIdx st.ins.opcode = j) := by
  induction l with
  | nil => intro acc h; exact ⟨h, fun j => by simp⟩
  | cons st t ih =>
    intro acc h
    have h' : (stepRows memIdx img acc st).tabs.size = 6 := by rw [stepRows_size, h]
    obtain ⟨h1, h2⟩ := ih _ h'
    refine ⟨h1, fun j => ?_⟩
    rw [List.foldl_cons, h2, stepRows_sz _ _ _ _ _ h, List.countP_cons]
    simp only [decide_eq_true_eq]
    omega

/-- **The tables' row counts are the run's opcode counts.** -/
theorem rows_counts (memIdx : Std.HashMap UInt64 ℕ) {κ : ℕ} (img : MemoryImage κ) (logSize : ℕ)
    (steps : Array Step) :
    (rowsOf memIdx img logSize steps).tabs.toList.map (·.size) =
      [opCount steps .xor, opCount steps .mulNative, opCount steps .setConstant, opCount steps .deref,
        opCount steps .jump, opCount steps .keccak] := by
  unfold rowsOf
  obtain ⟨h1, h2⟩ := foldl_sz memIdx img steps.toList ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1,
    Array.replicate (2 ^ logSize) 1⟩ (by simp)
  simp only [Array.foldl_toList] at h1 h2
  have hc : ∀ op : Opcode, opCount steps op =
      steps.toList.countP fun st => decide (opTableIdx st.ins.opcode = opTableIdx op) := fun op => by
    unfold opCount
    rw [← Array.countP_toList]
    refine (List.countP_congr fun st _ => ?_)
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [h]
    · intro h; cases op <;> cases hh : st.ins.opcode <;> simp_all [opTableIdx]
  apply List.ext_getElem
  · simp [h1]
  · intro j hj hj'
    have hj6 : j < 6 := by simpa [h1] using hj
    have e : (List.map (·.size) (Array.foldl (stepRows memIdx img) ⟨Array.replicate 6 #[],
        Array.replicate (2 ^ κ) 1, Array.replicate (2 ^ logSize) 1⟩ steps).tabs.toList)[j] =
        sz (Array.foldl (stepRows memIdx img) ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1,
          Array.replicate (2 ^ logSize) 1⟩ steps) j := by
      unfold sz
      rw [List.getElem_map, Array.getElem?_eq_getElem (by rw [h1]; exact hj6)]
      simp
    have hz : sz ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1, Array.replicate (2 ^ logSize) 1⟩ j = 0 := by
      unfold sz
      rw [Array.getElem?_replicate]
      split <;> simp
    rw [e, h2 j, hz, Nat.zero_add]
    interval_cases j <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hc]; rfl)

theorem log2Ceil_le_30 {x : ℕ} (h : x ≤ 2 ^ 30) : log2Ceil x ≤ 30 := by
  unfold log2Ceil bitLength
  split
  · omega
  · rename_i hne
    have := (Nat.log2_lt hne).mpr (show x - 1 < 2 ^ 30 by have := Nat.two_pow_pos 30; omega)
    omega

/-- **What `witness?` returning gives the announcement**: the six row counts, the memory size and the row counts
within `build_layout`'s window, the layout's stack within `[minLogStack, maxLogStack]`, and `build_layout`'s result. -/
theorem witness_sizes {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {W : Witness}
    (hlen : log2Strict (bytecodeWords prog).length = some (prog.logSize + 4))
    (hw : witness? prog input t = some W) :
    ∃ r0 r1 r2 r3 r4 r5 : ℕ, W.rows = [r0, r1, r2, r3, r4, r5] ∧
      1 ≤ W.layout.logMemory ∧ W.layout.logMemory ≤ 30 ∧ (∀ r ∈ W.rows, r ≤ 2 ^ 30) ∧
      Whir.minLogStack ≤ W.layout.stackLog ∧ W.layout.stackLog ≤ Whir.maxLogStack ∧
      buildLayout (bytecodeWords prog) W.layout.logMemory W.rows = some W.layout := by
  unfold witness? at hw
  split at hw
  · dsimp only at hw
    split at hw
    · rename_i steps _
      split at hw
      · rename_i hcs
        generalize hr : rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory prog.logSize steps = acc at hw
        cases hb : buildLayout (bytecodeWords prog) t.logMemorySize (acc.tabs.toList.map (·.size)) with
        | none => rw [hb] at hw; simp at hw
        | some L =>
          rw [hb] at hw
          simp only [Option.map_some, Option.some.injEq] at hw
          subst hw
          have hrows : acc.tabs.toList.map (·.size) = [opCount steps .xor, opCount steps .mulNative,
              opCount steps .setConstant, opCount steps .deref, opCount steps .jump, opCount steps .keccak] := by
            rw [← hr]; exact rows_counts _ _ _ _
          rw [hrows] at hb
          obtain ⟨r0, r1, r2, r3, r4, r5, hrs, hlm, h1, h2, h3, hst⟩ := buildLayout_stack hlen hb
          have hq : qkeccakSlotBits = 6 := by decide
          have hcs' : committedSizeOf prog.logSize t.logMemorySize (opCount steps) ≤ 2 ^ 30 := hcs
          simp only [List.cons.injEq, and_true] at hrs
          obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hrs
          have hS : 3 * 2 ^ t.logMemorySize + 2 ^ prog.logSize +
              2 ^ (max (log2Ceil r5) 9 + qkeccakSlotBits) + 13 * 2 ^ log2Ceil r0 + 13 * 2 ^ log2Ceil r1 +
              7 * 2 ^ log2Ceil r2 + 14 * 2 ^ log2Ceil r3 + 14 * 2 ^ log2Ceil r4 + 28 * 2 ^ max (log2Ceil r5) 9
              ≤ 2 ^ 30 := by
            refine le_trans (le_of_eq ?_) hcs'
            unfold committedSizeOf
            subst e0 e1 e2 e3 e4 e5
            simp only [hq, pow_add]
            ring
          refine ⟨r0, r1, r2, r3, r4, r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show acc.tabs.toList.map (·.size) = _
            rw [hrows, e0, e1, e2, e3, e4, e5]
          · show 1 ≤ L.logMemory; rw [hlm]; exact h1
          · show L.logMemory ≤ 30; rw [hlm]; exact h2
          · show ∀ r ∈ acc.tabs.toList.map (·.size), r ≤ 2 ^ 30
            rw [hrows]; exact h3
          · show Whir.minLogStack ≤ L.stackLog; rw [hst]; exact le_max_left _ _
          · show L.stackLog ≤ Whir.maxLogStack; rw [hst]
            exact max_le (by decide) (log2Ceil_le_30 hS)
          · show buildLayout (bytecodeWords prog) L.logMemory (acc.tabs.toList.map (·.size)) = some L
            rw [hlm, hrows]; exact hb
      · simp at hw
    · simp at hw
  · simp at hw

end X86Bridge.Pin

end
