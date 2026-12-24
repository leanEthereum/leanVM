module

public import ProverAsm.Layout.FillJob.Kit
public import ProverAsm.Model.Witness.Tables.Jump
public import ProverAsm.Layout.FillJob.Block.Buf

/-!
# `JUMP`'s block closure: the model's block, row by row

Block `t` of `JUMP` (`blockOut .jump a t`) is `jumpBlock` of the trace's rows from `32 t`, `blen a t` of them, on the
padding block (`blockOut_lt`), or the padding block when the trace has no row from `32 t` (`blockOut_ge`). Its
forward pass after `j` rows (`fwd`) holds, at row `i < j`, the row with the product of the nonzero conditions before
it in column `W` (`fwd_cell`); the backward pass's state after the rows from `m` (`bwd`) holds the hint
`invOrZero` of each condition from `m` on in column `W` (`bwd_cell`, `blockOut_cell`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables
open LeanVM.Parameters (K)

@[expose] public section

/-- The model's context of `JUMP`. -/
abbrev jctx (a : FillArgs) : FillCtx := a.ctx .jump

/-- Row `j` of block `t`. -/
def row (a : FillArgs) (t j : Nat) : Jrow := (jctx a).trace.jump.getD (t * runRows + j) default

/-- Row `j`'s condition. -/
def cond (a : FillArgs) (t j : Nat) : K := jumpCond (jctx a) (row a t j)

/-- The rows of block `t`: below `RUN`, the height's and the trace's rows from `32 t`. -/
def blen (a : FillArgs) (t : Nat) : Nat :=
  min (min runRows (a.height - t * runRows)) (a.trace.jump.size - t * runRows)

/-- The forward pass's buffer after `j` rows: row `i < j` with the product before it in column `W`, the padding
row below. -/
def fwd (a : FillArgs) (t j : Nat) : Buf 14 :=
  Vector.ofFn fun c ↦ Vector.ofFn fun i ↦
    if i.val < j then (jumpRow (jctx a) (row a t i) (prefProd (cond a t) i)).getD c 0
    else (padBuf .jump)[c][i]

/-- The backward pass's buffer with the rows from `m` done: column `W`'s cells from `m` below `blen` the hints. -/
def bwd (a : FillArgs) (t m : Nat) : Buf 14 :=
  Vector.ofFn fun c ↦ Vector.ofFn fun i ↦
    if c.val = jumpW ∧ m ≤ i.val ∧ i.val < blen a t then invOrZero (cond a t i) else (fwd a t (blen a t))[c][i]

theorem blen_le (a : FillArgs) (t : Nat) : blen a t ≤ runRows := by
  unfold blen; omega

theorem fwd_get (a : FillArgs) (t j c : Nat) (hc : c < 14) (i : Nat) (hi : i < runRows) :
    (fwd a t j)[c][i] = if i < j then (jumpRow (jctx a) (row a t i) (prefProd (cond a t) i)).getD c 0
      else (padBuf .jump)[c][i] := by
  simp only [fwd, Vector.getElem_ofFn]
  rfl

theorem bwd_get (a : FillArgs) (t m c : Nat) (hc : c < 14) (i : Nat) (hi : i < runRows) :
    (bwd a t m)[c][i] = if c = jumpW ∧ m ≤ i ∧ i < blen a t then invOrZero (cond a t i)
      else (fwd a t (blen a t))[c][i] := by
  simp only [bwd, Vector.getElem_ofFn]
  rfl

/-- **Block `t`, rows in the trace**: the hints written into the forward pass's buffer. -/
theorem blockOut_lt {a : FillArgs} {t : Nat} (h : t * runRows < a.trace.jump.size) :
    blockOut .jump a t = bwd a t 0 := by
  have hb : blockOut .jump a t = jumpBlock (jctx a) (t * runRows) (blen a t) (padBuf .jump) := by
    simp only [blockOut, fillRows, h, fillBlockFn, blen]
    rfl
  rw [hb]
  obtain ⟨h1, h2⟩ := jumpForward (jctx a) (t * runRows) (blen a t) (padBuf .jump)
  apply Vector.ext
  intro c hc
  apply Vector.ext
  intro i hi
  unfold jumpBlock
  simp only at h1 h2 ⊢
  rw [h1, jumpBack_getElem _ _ (blen_le a t) _ (fun i hi ↦ ?_) (fun i hi ↦ ?_) c hc i hi, h2 c hc i hi,
    bwd_get a t 0 c hc i hi, fwd_get a t _ c hc i hi]
  · simp only [Nat.zero_le, true_and, row, cond]
    rfl
  · rw [h2 _ (by decide) i (by have := blen_le a t; unfold runRows at *; omega), ite_eq_left hi, jumpRow_getD]
    rfl
  · rw [h2 _ (by decide) i (by have := blen_le a t; unfold runRows at *; omega), ite_eq_left hi, jumpRow_getD]
    simp [jumpW]

/-- **Block `t`, no row in the trace**: the padding block. -/
theorem blockOut_ge {a : FillArgs} {t : Nat} (h : a.trace.jump.size ≤ t * runRows) :
    blockOut .jump a t = padBuf .jump := by
  simp only [blockOut, fillRows, Nat.not_lt.mpr h, ite_false]

end

end ProverAsm.Layout.FillJob.Jump
