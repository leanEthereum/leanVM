module

public import ProverAsm.Model.Witness.Tables.Model

/-!
# What `runs` writes

`runs_eq`: when a table's closure writes each block's trace rows as one row function's
(`WritesRows`), `runs` leaves a window-less column empty and fills each window with the trace
rows' cells, then the padding row's (`target`). `colsBlock_writesRows` proves `FillCtx::cols`'
closure such a writer.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

/-- Row `x` of column `c` of a filled table: the trace row's cell, the padding row's past the
trace. -/
def target (row : Nat → Array K) (nRows : Nat) (padRow : Array K) (c x : Nat) : K :=
  if x < nRows then (row x).getD c 0 else padRow.getD c 0

/-- `f start len` writes rows `start` to `start + len - 1` of `row` into a block and leaves the
rest of it, for every block within the trace. -/
def WritesRows {N : Nat} (row : Nat → Array K) (nRows : Nat) (f : Nat → Nat → Buf N → Buf N) :
    Prop :=
  ∀ start len (buf : Buf N), start + len ≤ nRows → len ≤ runRows →
    ∀ c (hc : c < N) i (hi : i < runRows),
      (f start len buf)[c][i] = if i < len then (row (start + i)).getD c 0 else buf[c][i]

theorem setRow_getElem {N : Nat} (buf : Buf N) (j : Nat) (row : Array K) (c : Nat) (hc : c < N)
    (i : Nat) (hi : i < runRows) :
    (setRow buf j row)[c][i] = if j = i then row.getD c 0 else buf[c][i] := by
  simp only [setRow, Vector.getElem_ofFn, Vector.getElem_setIfInBounds]
  rfl

theorem colsBlock_writesRows {N : Nat} (row : Nat → Array K) (nRows : Nat) :
    WritesRows (N := N) row nRows (colsBlock row) := by
  intro start len buf _ _ c hc i hi
  unfold colsBlock
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, setRow_getElem, ih (by omega) (by omega)]
    by_cases h : len = i
    · subst h; simp
    · by_cases h' : i < len
      · simp [h, h', show i < len + 1 by omega]
      · simp [h, h', show ¬ i < len + 1 by omega]

/-! ## The windows -/

theorem writeWindow_succ (w : Array K) (start len : Nat) (col : Vector K runRows) :
    writeWindow w start (len + 1) col =
      (writeWindow w start len col).setIfInBounds (start + len) (col[len]?.getD 0) := by
  simp [writeWindow, List.range_succ, List.foldl_append]

theorem writeWindow_size (w : Array K) (start len : Nat) (col : Vector K runRows) :
    (writeWindow w start len col).size = w.size := by
  induction len with
  | zero => rfl
  | succ len ih => rw [writeWindow_succ, Array.size_setIfInBounds, ih]

theorem writeWindow_getElem? (w : Array K) (start len : Nat) (col : Vector K runRows) (x : Nat) :
    (writeWindow w start len col)[x]? =
      if start ≤ x ∧ x < start + len ∧ x < w.size then some (col[x - start]?.getD 0)
      else w[x]? := by
  induction len with
  | zero => simp only [writeWindow, List.range_zero, List.foldl_nil]; split <;> first | omega | rfl
  | succ len ih =>
    rw [writeWindow_succ, Array.getElem?_setIfInBounds, ih, writeWindow_size]
    by_cases h : start + len = x
    · subst h; by_cases hs : start + len < w.size <;> simp [hs]
    · simp only [h, ite_false]
      by_cases h' : start ≤ x ∧ x < start + len ∧ x < w.size
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- A window's block `B`: the window after `B` blocks, block `B`'s rows of `col` written, is the
window after `B + 1`, when `col` holds `T` at the block's rows. -/
theorem writeWindow_block (w0 : Array K) (B : Nat) (T : Nat → K) (col : Vector K runRows)
    (hcol : ∀ i (hi : i < runRows), B * runRows + i < w0.size → col[i] = T (B * runRows + i)) :
    writeWindow (Array.ofFn (n := w0.size) fun x ↦ if x.val < B * runRows then T x else w0[x])
        (B * runRows) (min runRows (w0.size - B * runRows)) col =
      Array.ofFn (n := w0.size) fun x ↦ if x.val < (B + 1) * runRows then T x else w0[x] := by
  apply Array.ext_getElem?
  intro x
  rw [writeWindow_getElem?, Array.size_ofFn]
  simp only [Array.getElem?_ofFn]
  have hm : min runRows (w0.size - B * runRows) ≤ runRows := Nat.min_le_left _ _
  have hB : (B + 1) * runRows = B * runRows + runRows := Nat.succ_mul _ _
  by_cases h : B * runRows ≤ x ∧ x < B * runRows + min runRows (w0.size - B * runRows) ∧
      x < w0.size
  · rw [ite_eq_left h, dite_eq_left h.2.2, ite_eq_left (by omega), Vector.getElem?_eq_getElem (by omega),
      Option.getD_some, hcol _ (by omega) (by omega), Nat.add_sub_cancel' h.1]
  · rw [ite_eq_right h]
    by_cases hx : x < w0.size
    · rw [dite_eq_left hx, dite_eq_left hx]
      by_cases hb : x < B * runRows
      · rw [ite_eq_left hb, ite_eq_left (by omega)]
      · rw [ite_eq_right hb, ite_eq_right (by omega)]
    · rw [dite_eq_right hx, dite_eq_right hx]

/-- The windows after the first `B` blocks: a window's rows below `32 B` hold `target`. -/
def afterBlocks (row : Nat → Array K) (nRows : Nat) (padRow : Array K) (B : Nat)
    (out : Array (Array K)) : Array (Array K) :=
  out.mapFinIdx fun c w _ ↦
    if w.isEmpty then w
    else Array.ofFn (n := w.size) fun x ↦
      if x.val < B * runRows then target row nRows padRow c x else w[x]

theorem afterBlocks_zero (row : Nat → Array K) (nRows : Nat) (padRow : Array K)
    (out : Array (Array K)) : afterBlocks row nRows padRow 0 out = out := by
  apply Array.ext
  · simp [afterBlocks]
  · intro c h₁ h₂
    simp only [afterBlocks, Array.getElem_mapFinIdx]
    split
    · rfl
    · apply Array.ext <;> simp

/-- Block `B`'s buffer holds `target` at its rows within the height. -/
theorem block_getElem {N : Nat} (row : Nat → Array K) (nRows n : Nat) (padRow : Array K)
    (f : Nat → Nat → Buf N → Buf N) (hf : WritesRows row nRows f) (B c : Nat) (hc : c < N)
    (i : Nat) (hi : i < runRows) (hin : B * runRows + i < n) :
    (if B * runRows < nRows then
        f (B * runRows) (min (min runRows (n - B * runRows)) (nRows - B * runRows))
          (Vector.ofFn fun c ↦ Vector.replicate runRows (padRow.getD c 0))
      else Vector.ofFn fun c ↦ Vector.replicate runRows (padRow.getD c 0))[c][i] =
      target row nRows padRow c (B * runRows + i) := by
  unfold target
  by_cases hs : B * runRows < nRows
  · rw [ite_eq_left hs, hf _ _ _ (by omega) (by omega) c hc i hi]
    by_cases hr : B * runRows + i < nRows
    · rw [ite_eq_left (by omega), ite_eq_left hr]
    · rw [ite_eq_right (by omega), ite_eq_right hr]; simp
  · rw [ite_eq_right hs, ite_eq_right (by omega)]; simp

/-- One more block: `fillBlock` turns the windows after `B` blocks into those after `B + 1`. -/
theorem fillBlock_afterBlocks {N : Nat} (row : Nat → Array K) (nRows n : Nat)
    (padRow : Array K) (f : Nat → Nat → Buf N → Buf N) (hf : WritesRows row nRows f)
    (out : Array (Array K)) (hsize : out.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = n) (B : Nat) :
    fillBlock (Vector.ofFn fun c ↦ Vector.replicate runRows (padRow.getD c 0)) n nRows f
        (afterBlocks row nRows padRow B out) B =
      afterBlocks row nRows padRow (B + 1) out := by
  apply Array.ext
  · simp [fillBlock, afterBlocks]
  · intro c h₁ h₂
    have hc : c < out.size := by simpa [afterBlocks] using h₂
    have hcN : c < N := hsize ▸ hc
    simp only [fillBlock, afterBlocks, Array.getElem_mapFinIdx]
    by_cases he : out[c].isEmpty
    · simp [he]
    · have hn : out[c].size = n := (hout c hc).resolve_left he
      have hne : (Array.ofFn (n := out[c].size) fun x ↦
          if x.val < B * runRows then target row nRows padRow c x else out[c][x]).isEmpty =
            false := by
        simpa [Array.isEmpty_iff_size_eq_zero] using he
      simp only [he, hne, Bool.false_eq_true, ite_false]
      subst hn
      rw [Vector.getElem?_eq_getElem hcN, Option.getD_some]
      exact writeWindow_block _ B _ _ fun i hi hin ↦
        block_getElem row nRows _ padRow f hf B c hcN i hi hin

/-- **What `runs` writes**: a window-less column stays empty; a window holds, at row `x`, the
trace row's cell below `nRows` and the padding row's past it. The hypotheses are `runs`'
`assert!`s: a window per column, each empty or of the table's height, and the trace within it. -/
theorem runs_eq (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (row : Nat → Array K) (hf : WritesRows row nRows f) (out : Array (Array K))
    (hsize : out.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height) :
    ctx.runs N nRows f out = out.mapFinIdx fun c w _ ↦
      if w.isEmpty then w
      else Array.ofFn (n := ctx.height) fun x ↦ target row nRows ctx.padding c x := by
  unfold FillCtx.runs
  have hblocks : ∀ B, (List.range B).foldl
      (fillBlock (Vector.ofFn fun c ↦ Vector.replicate runRows (ctx.padding.getD c 0))
        ctx.height nRows f) out = afterBlocks row nRows ctx.padding B out := by
    intro B
    induction B with
    | zero => exact (afterBlocks_zero _ _ _ _).symm
    | succ B ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        fillBlock_afterBlocks row nRows ctx.height ctx.padding f hf out hsize hout]
  rw [hblocks]
  apply Array.ext
  · simp [afterBlocks]
  · intro c h₁ h₂
    have hc : c < out.size := by simpa [afterBlocks] using h₁
    simp only [afterBlocks, Array.getElem_mapFinIdx]
    split
    · rfl
    · rename_i he
      have hn : out[c].size = ctx.height := (hout c hc).resolve_left he
      apply Array.ext
      · simp [hn]
      · intro x hx₁ hx₂
        simp only [Array.getElem_ofFn]
        simp only [Array.size_ofFn] at hx₁
        rw [ite_eq_left]
        have : ctx.height ≤ (ctx.height + runRows - 1) / runRows * runRows := by
          unfold runRows; omega
        omega

end ProverAsm.Model.Witness.Tables

end
