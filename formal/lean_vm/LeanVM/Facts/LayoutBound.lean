/-
  LeanVM.Facts.LayoutBound

  Every program-dependent cost of a run folds into the stack's size: the step cap, the memory and
  the bytecode are below it, wherever the verifier admits the layout.
-/

module

public import LeanVM.Protocol.Extraction.Fast.RunVec
import LeanVM.Facts.Layout

/-!
# The layout bound

Every block the step cap counts sits in the stack (`stackLog_columnKappas`, `Facts/Layout.lean`):
the memory's three columns, the bytecode's counters, `q_keccak` (`2^6` times `KECCAK`'s height)
and each other table's columns. So wherever the verifier admits a layout (`buildLayoutLite`),
`stepCapLite ≤ 2^stackLog` (`stepCapLite_le_stack`), and the memory's and bytecode's log-sizes
are below `stackLog` (`logMemory_lt_stackLog`, `logBytecode_lt_stackLog`).
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Protocol.Verifier

public section

variable {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ}

/-- The stack holds the step cap's blocks and two more memory columns. -/
private theorem stack_covers {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    stepCapLite L + 2 * 2 ^ L.logMemory ≤ 2 ^ L.stackLog := by
  unfold buildLayoutLite at h
  split at h
  · cases h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨-, -, -, -, -, hrows⟩ := hc
    generalize hH : List.zipWith _ tableRows tableLogFloors = H
    have hl : H.length = 6 := by rw [← hH, List.length_zipWith, hrows]; rfl
    obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ :
        ∃ h0 h1 h2 h3 h4 h5, H = [h0, h1, h2, h3, h4, h5] :=
      match H, hl with
      | [h0, h1, h2, h3, h4, h5], _ => ⟨h0, h1, h2, h3, h4, h5, rfl⟩
    simp only [stepCapLite, stackLog_columnKappas, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    refine le_trans ?_ (le_two_pow_log2Ceil _)
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right h5 6)
    omega

/-- **The step cap is at most the stack**, wherever the verifier admits the layout. -/
theorem stepCapLite_le_stack {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    stepCapLite L ≤ 2 ^ L.stackLog := by
  have := stack_covers h
  omega

private theorem pow_lt_stack {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    2 ^ L.logMemory < 2 ^ L.stackLog ∧ 2 ^ L.logBytecode < 2 ^ L.stackLog := by
  have h1 := stack_covers h
  have : 1 ≤ 2 ^ L.logMemory := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ L.logBytecode := Nat.one_le_two_pow
  unfold stepCapLite at h1
  omega

/-- **The memory is below the stack.** -/
theorem logMemory_lt_stackLog {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    L.logMemory < L.stackLog :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 (pow_lt_stack h).1

/-- **The bytecode is below the stack.** -/
theorem logBytecode_lt_stackLog {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    L.logBytecode < L.stackLog :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 (pow_lt_stack h).2

/-- `stepCapLite_le_stack` on the verifier's layout. -/
theorem stepCap_le_stack {layout : Layout}
    (h : buildLayout bytecode logMemory tableRows = some layout) :
    stepCap layout ≤ 2 ^ layout.stackLog := by
  rw [← stepCapLite_layoutLite]
  exact stepCapLite_le_stack (L := layoutLite layout) (by rw [buildLayoutLite_eq, h]; rfl)

end

end LeanVM.Extraction.Fast
