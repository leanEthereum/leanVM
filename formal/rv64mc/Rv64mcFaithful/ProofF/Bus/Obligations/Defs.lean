/-
  Rv64mcFaithful.ProofF.Bus.Obligations.Defs

  **The Model facts that make wave B2's Rust-only `Fail`s unreachable on a decodable input** (review of wave B2's
  statements, R1-4), stated as propositions for track E (`walk`) to prove and discharge at the real calls. Each
  contract below stops where its `Fail` holds; `BoolVerdict` allows the exit code `2` only on input that does not
  decode, so `walk` must show that none of these `Fail`s holds at its calls.

  * `EvaluateNewObligation`: a bytecode `Bytecode::new` built has no position past its low table
    (`Bytecode.Evaluate.EvaluateFail`, `EvaluateC`).
  * `NextScalarsLengthObligation` and `JumpWidthObligation`: `next_scalars(n)` returns `n` scalars, and `JUMP`'s row
    has `14` columns, so `Table::constraints`' column index (`termsFail`'s first disjunct, `TableSumcheckC`) never
    fails on a row `next_scalars(width)` read.
  * `FormsIndexObligation`: every monomial index of `verify_bus_balance`'s forms of table `k` is below that table's
    width, for a layout `build_layout` made (`FormFail` in `termsFail`'s second disjunct, `TableSumcheckC`, and in
    `VerifyBusBalance.sideFail` through the forms).
  * `LayoutBlocksObligation`: the base fact of a layout `build_layout` made (review round 2, R2-1): every block's
    owner below `6`, every coordinate's monomial indices below the owner's table width, every table's padding as
    long as its width; it excludes `sideFail`'s `FormFail` (a block's form against its owner's padding row).

  ## Main definitions

  * `EvaluateNewObligation`, `NextScalarsLengthObligation`, `JumpWidthObligation`, `FormsIndexObligation`,
    `LayoutBlocksObligation`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs
import Rv64mc.Model.Bus

namespace Rv64mc.ProofF.Bus.Obligations

open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)

/-- **`newRust words = some bc → ¬ EvaluateFail bc pt`**: every position is an index into a chunk of at most
`min(2^14, bc.len)` words, which `SizeOk` makes `2^lowLog`. -/
def EvaluateNewObligation : Prop :=
  ∀ (words : List (BitVec 64)) (bc : Model.BytecodeRust) (pt : List E), Model.newRust words = some bc →
    ¬ EvaluateFail bc pt

/-- **`next_scalars(n)` returns `n` scalars.** -/
def NextScalarsLengthObligation : Prop :=
  ∀ (n : Nat) (t t' : Model.TState) (vs : List E), (Model.TM.nextScalars n).run t = some (vs, t') → vs.length = n

/-- **`JUMP`'s width is `14`.** -/
def JumpWidthObligation : Prop := Model.tableWidthsRust.getD 4 0 = 14

/-- **Every monomial index of `verify_bus_balance`'s forms of table `k` is below `tablesRust[k]`'s width**, for a
layout `build_layout` made. -/
def FormsIndexObligation : Prop :=
  ∀ (len : Nat) (lm : BitVec 64) (rows : List (BitVec 64)) (l : Model.LayoutRust) (bc : Model.BytecodeRust)
    (t t' : Model.TState) (r : Model.BusResultRust),
    rows.length = 6 → Model.buildLayoutRust len lm rows = some l →
      (Model.verifyBusBalanceRust l bc).run t = some (r, t') →
        ∀ k (h : k < r.forms.length), ∀ f ∈ r.forms[k], ∀ tm ∈ f.terms, ∀ i ∈ tm.1,
          i < (Model.tablesRust.getD k default).width

/-- **A layout `build_layout` made has well-placed blocks**: each block's owner below `6`, its coordinates' monomial
indices below the owner's table width, and every table's padding as long as its width. -/
def LayoutBlocksObligation : Prop :=
  ∀ (len : Nat) (lm : BitVec 64) (rows : List (BitVec 64)) (l : Model.LayoutRust),
    rows.length = 6 → Model.buildLayoutRust len lm rows = some l →
      (∀ b ∈ l.push ++ l.pull ++ l.count, b.owner < 6 ∧
        ∀ f ∈ b.coordinates, ∀ tm ∈ f.terms, ∀ i ∈ tm.1, i < (l.tables.getD b.owner default).width) ∧
      ∀ t ∈ l.tables, t.padding.length = t.width

end Rv64mc.ProofF.Bus.Obligations
