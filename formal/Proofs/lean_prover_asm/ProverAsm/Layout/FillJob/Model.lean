module

public import ProverAsm.Layout.FillJob.Kit
public import ProverAsm.Heavy

/-!
# The fills' model: a window's word is its block's

`FillCtx.runs` streams block `b`'s buffer into rows `[32 b, 32 b + 32)` of every window of the height
(`fillBlock`). `fill_getD`: row `j` of window `i` of `TableKind.fill` is word `j % 32` of column `i` of block `j / 32`'s
buffer (`blockOut`), the one the trampoline's block closure leaves (`FillBlockSpec`).
-/

namespace ProverAsm.Contract.Layout

open ProverAsm.Model.Witness.Tables LeanVM.Parameters

public section


theorem getD_setIfInBounds {α : Type} (w : Array α) (i r : Nat) (v d : α) :
    (w.setIfInBounds i v).getD r d = if r = i ∧ i < w.size then v else w.getD r d := by
  by_cases hr : r = i
  · subst hr
    by_cases hi : r < w.size
    · simp [Array.getD_eq_getD_getElem?, hi]
    · simp [Array.getD_eq_getD_getElem?, hi, Array.setIfInBounds]
  · simp [Array.getD_eq_getD_getElem?, hr, Array.getElem?_setIfInBounds_ne (Ne.symm hr)]

theorem size_writeWindow (w : Array K) (start len : Nat) (col : Vector K runRows) :
    (writeWindow w start len col).size = w.size := by
  unfold writeWindow
  induction len generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp [ih]

theorem getD_writeWindow (w : Array K) (start len : Nat) (col : Vector K runRows) (r : Nat) :
    (writeWindow w start len col).getD r 0 =
      if start ≤ r ∧ r < start + len ∧ r < w.size then col[r - start]?.getD 0 else w.getD r 0 := by
  induction len with
  | zero => simp [writeWindow]; intro h1 h2; omega
  | succ n ih =>
    have e : writeWindow w start (n + 1) col =
        (writeWindow w start n col).setIfInBounds (start + n) (col[n]?.getD 0) := by
      simp only [writeWindow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, getD_setIfInBounds, size_writeWindow, ih]
    by_cases h : r = start + n
    · subst h; simp
    · have hc : (start ≤ r ∧ r < start + n ∧ r < w.size) ↔ (start ≤ r ∧ r < start + (n + 1) ∧ r < w.size) := by
        omega
      simp only [h, false_and, ite_false, hc]


/-- Block `b`'s buffer in `runs`. -/
@[expose] def blockBuf {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (b : Nat) : Buf N :=
  let start := b * runRows
  let len := min runRows (n - start)
  if start < nRows then f start (min len (nRows - start)) padding else padding

/-- Word `j` of column `c` of block `b`'s buffer. -/
@[expose] def blockWord {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (b c j : Nat) : K :=
  ((blockBuf padding n nRows f b)[c]?.getD (Vector.replicate _ 0))[j]?.getD 0

theorem getD_fillBlock {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (out : Array (Array K)) (b i : Nat) :
    (fillBlock padding n nRows f out b).getD i #[] =
      if (out.getD i #[]).isEmpty then out.getD i #[] else
        writeWindow (out.getD i #[]) (b * runRows) (min runRows (n - b * runRows))
          ((blockBuf padding n nRows f b)[i]?.getD (Vector.replicate _ 0)) := by
  unfold fillBlock
  by_cases hi : i < out.size
  · simp [Array.getD_eq_getD_getElem?, hi, blockBuf]
  · simp [Array.getD_eq_getD_getElem?, hi]

theorem runs_inv {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (out : Array (Array K)) (nb : Nat) (i : Nat) :
    (((List.range nb).foldl (fillBlock padding n nRows f) out).getD i #[]).size = (out.getD i #[]).size ∧
    ∀ r, r < n → (out.getD i #[]).size = n →
      (((List.range nb).foldl (fillBlock padding n nRows f) out).getD i #[]).getD r 0 =
        if r / runRows < nb then blockWord padding n nRows f (r / runRows) i (r % runRows)
        else (out.getD i #[]).getD r 0 := by
  induction nb with
  | zero => simp
  | succ b ih =>
    obtain ⟨ihs, ihv⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_fillBlock]
    by_cases he : (((List.range b).foldl (fillBlock padding n nRows f) out).getD i #[]).isEmpty
    · simp only [he, ite_true]
      refine ⟨ihs, fun r hr hs ↦ ?_⟩
      have : (((List.range b).foldl (fillBlock padding n nRows f) out).getD i #[]).size = 0 := by
        simpa using he
      omega
    · simp only [he, Bool.false_eq_true, ite_false]
      refine ⟨by rw [size_writeWindow, ihs], fun r hr hs ↦ ?_⟩
      rw [getD_writeWindow, ihs, hs, ihv r hr hs]
      unfold blockWord runRows at *
      by_cases hb : r / 32 = b
      · subst hb
        have h1 : r / 32 * 32 ≤ r ∧ r < r / 32 * 32 + min 32 (n - r / 32 * 32) ∧ r < n := by omega
        simp only [h1, and_self, ite_true, Nat.lt_succ_self, show r - r / 32 * 32 = r % 32 by omega]
      · have h1 : ¬ (b * 32 ≤ r ∧ r < b * 32 + min 32 (n - b * 32) ∧ r < n) := by omega
        have h2 : r / 32 < b + 1 ↔ r / 32 < b := by omega
        simp only [h1, ite_false, h2]

theorem ctx_padding (a : FillArgs) (kind : TableKind) : (a.ctx kind).padding = kind.padding := by
  unfold FillArgs.ctx
  rfl

/-- **Row `j` of window `i` of a fill** is word `j % 32` of column `i` of block `j / 32`'s buffer, for a window of the
height. -/
theorem fill_getD (kind : TableKind) (a : FillArgs) {i : Nat} (hi : (a.out.getD i #[]).size = a.height) {j : Nat}
    (hj : j < a.height) :
    ((kind.fill (a.ctx kind) a.out).getD i #[]).getD j 0 =
      ((blockOut kind a (j / runRows))[i]?.getD (Vector.replicate _ 0))[j % runRows]?.getD 0 := by
  have hnb : j / runRows < (a.height + runRows - 1) / runRows := by unfold runRows; omega
  have key := fun {N : Nat} (f : Nat → Nat → Buf N → Buf N) (nRows : Nat) (pad : Buf N) ↦
    (runs_inv pad a.height nRows f a.out ((a.height + runRows - 1) / runRows) i).2 j hj hi
  cases kind with
  | arith isXor =>
    have := key (N := 15) (fillBlockFn (.arith isXor) (a.ctx (.arith isXor))) (fillRows (.arith isXor) a.trace)
      (padBuf (.arith isXor))
    simp only [hnb, ↓reduceIte] at this
    exact this
  | set =>
    have := key (N := 8) (fillBlockFn .set (a.ctx .set)) (fillRows .set a.trace) (padBuf .set)
    simp only [hnb, ↓reduceIte] at this
    exact this
  | deref =>
    have := key (N := 15) (fillBlockFn .deref (a.ctx .deref)) (fillRows .deref a.trace) (padBuf .deref)
    simp only [hnb, ↓reduceIte] at this
    exact this
  | jump =>
    have := key (N := 14) (fillBlockFn .jump (a.ctx .jump)) (fillRows .jump a.trace) (padBuf .jump)
    simp only [hnb, ↓reduceIte] at this
    exact this
  | keccak =>
    have hpad : padBuf .keccak = Vector.ofFn (fun c : Fin keccakN ↦
        Vector.replicate runRows ((a.ctx .keccak).padding.getD c 0)) := by
      rw [ctx_padding]
      rfl
    have := key (N := keccakN) (fillBlockFn .keccak (a.ctx .keccak)) (fillRows .keccak a.trace)
      (Vector.ofFn fun c : Fin keccakN ↦ Vector.replicate runRows ((a.ctx .keccak).padding.getD c 0))
    simp only [hnb, ↓reduceIte] at this
    unfold blockOut
    rw [hpad]
    exact this

end

#guard_axioms fill_getD

end ProverAsm.Contract.Layout
