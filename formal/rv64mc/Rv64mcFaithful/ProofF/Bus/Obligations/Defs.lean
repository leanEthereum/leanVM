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

  * `VbbNoFailObligation`: `verify_bus_balance`'s `Fail` (`VerifyBusBalanceFail`) does not hold at `walk`'s call: a
    layout `build_layout` made, a bytecode `Bytecode::new` made, a transcript keeping `TState.Inv` with no ground
    challenge waiting (review of the vbb statements, M5). It covers the Rust-only panics of the map's finding 3:
    `side_weights[slot]` (at most `16` coordinates on a push or pull block, exactly one on a count block),
    `forms[owner]` and `tables[owner]` (`|tables| = 6`), `point[..log_rows]`, `tree_values[side]`.
  * `VbbPreObligation`: for such a layout, `VerifyBusBalancePre`'s depth conjuncts (both logs and every block's
    `log_rows` at most the push depth, for pull and count blocks because every table pushes); the push depth
    positive (the framework's three rows stack to at least `4`), which makes the GKR's depth-0 path (labels 645 to
    2097, joining at 2103 past `GkrOut`) dead (review round 2, R2-2). Six tables is a lemma
    (`tablesRust_length`, `buildLayoutRust_tables`), not an obligation.

  ## Main definitions

  * `EvaluateNewObligation`, `NextScalarsLengthObligation`, `JumpWidthObligation`, `FormsIndexObligation`,
    `LayoutBlocksObligation`, `VbbNoFailObligation`, `VbbPreObligation`
  * `tablesRust_length`, `buildLayoutRust_tables`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Defs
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

/-- **`verify_bus_balance` does not panic at `walk`'s call**: for a layout `build_layout` made, a bytecode
`Bytecode::new` made, and a transcript keeping its invariant with no ground challenge waiting. -/
def VbbNoFailObligation : Prop :=
  ∀ (len : Nat) (lm : BitVec 64) (rows words : List (BitVec 64)) (l : Model.LayoutRust) (bc : Model.BytecodeRust)
    (t : Model.TState),
    rows.length = 6 → Model.buildLayoutRust len lm rows = some l → Model.newRust words = some bc → t.Inv →
      t.sponge.ground = none → ¬ VerifyBusBalance.VerifyBusBalanceFail l bc t

/-- **A layout `build_layout` made has `VerifyBusBalancePre`'s depth conjuncts**: both logs and every block's
`log_rows` at most the push depth, and the push depth positive. -/
def VbbPreObligation : Prop :=
  ∀ (len : Nat) (lm : BitVec 64) (rows : List (BitVec 64)) (l : Model.LayoutRust),
    rows.length = 6 → Model.buildLayoutRust len lm rows = some l →
      let d := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth
      l.logMemory ≤ d ∧ l.logBytecode ≤ d ∧ (∀ b ∈ l.push ++ l.pull ++ l.count, b.logRows ≤ d) ∧ 0 < d

/-- `tables()` has six entries. -/
theorem tablesRust_length : Model.tablesRust.length = 6 := by
  simp only [Model.tablesRust, List.length_cons, List.length_nil]

/-- **A layout `build_layout` made has `tables()`'s six tables** (what `VbbNoFailObligation`'s proof uses for
`forms[owner]` and `tables[owner]`). -/
theorem buildLayoutRust_tables {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : l.tables = Model.tablesRust := by
  simp only [Model.buildLayoutRust, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl
  · cases h

end Rv64mc.ProofF.Bus.Obligations
