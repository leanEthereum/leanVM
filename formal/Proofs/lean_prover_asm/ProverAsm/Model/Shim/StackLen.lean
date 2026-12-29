module

public import ProverAsm.Model.Shim.Stack
import all Init.Data.Nat.Power2.Basic

/-!
# `Program::new`'s model: the lengths of a program it accepts

`programNew_ok_len`: a program that `programNew` accepts has a power of two of at most `2^30` instructions, and its
stacked bytecode `2^BUS_BITS` words for each.
-/

namespace ProverAsm.Model.Shim

open ProverAsm.Model.Execute (Op)

public section

/-- The tuples `encodeAll` gives are one per instruction. -/
theorem encodeAll_run_ok_length {l : List Op} {st st' : List Bool} {ts : List (List Nat)}
    (h : (encodeAll l).run st = .ok (ts, st')) : ts.length = l.length := by
  induction l generalizing st ts st' with
  | nil =>
    simp only [encodeAll, List.mapM_nil] at h
    cases h; rfl
  | cons op l ih =>
    simp only [encodeAll, List.mapM_cons] at h ih
    cases hop : encode op with
    | none => simp [hop, fail] at h; cases h
    | some t =>
      simp only [hop, StateT.run_bind, StateT.run_pure, pure_bind] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i p hr
        cases h
        simp [ih hr]

/-- **`Program::new` succeeds only on a power of two of at most `2^30` instructions**
(`Bytecode::new`'s length check), the stacked bytecode `2^BUS_BITS` words per instruction. -/
theorem programNew_ok_len {prog : List Op} {st st' : List Bool} {s : Array Nat}
    (h : (programNew prog).run st = .ok (s, st')) :
    prog.length.isPowerOfTwo ∧ prog.length ≤ 2 ^ 30 ∧ s.size = prog.length <<< busBits := by
  unfold programNew at h
  simp only [StateT.run_bind] at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hp
    have hsize : (stackBytecode p.1).size = prog.length <<< busBits := by
      rw [stackBytecode, foldl_setIfInBounds_size, Array.size_replicate, encodeAll_run_ok_length hp]
    by_cases hv : bytecodeValid (stackBytecode p.1) = true
    · simp only [hv, ↓reduceIte, pure] at h
      cases h
      have hn : prog.length <<< busBits >>> busBits = prog.length := by
        rw [busBits, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]
      unfold bytecodeValid at hv
      simp only [hsize, hn, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1.1.1, hv.1.2, hsize⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, fail] at h
      cases h

end

end ProverAsm.Model.Shim
