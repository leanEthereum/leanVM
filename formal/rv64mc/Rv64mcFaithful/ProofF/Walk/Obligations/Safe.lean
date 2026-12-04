/-
  Rv64mcFaithful.ProofF.Walk.Obligations.Safe

  **The Model facts `walk` owes its callees' preconditions**, on the soundness path (every one is needed for `walk`
  to reach a return at all, whatever the verdict). Each is a fact of a layout `build_layout` made (`BuiltFor`) or of
  the stage before the call; none mentions `walkP`, `Room` or a callee's `Fail`.

  * `VbbPreObligation` (`Bus/Obligations/Defs.lean`, B's statement, E proves it): `VerifyBusBalancePre`'s depth
    conjuncts.
  * `PlacementsFitObligation`: every placement has at most `stack_log` variables, for `ExtendClaimsPre`'s last
    conjunct and `VsoPre`'s `PlacedFits` (the ring claim's placement is `QKECCAK`'s). The legacy `LayoutOkB.vars`
    proves the same of the legacy layout.
  * `TsShapeObligation`: `TableSumcheckPre`'s layout bounds (`heights.length ≤ tables.length`, the highest table at
    most the bus point's length, and `OptionE`'s buffer at most `isize::MAX`), at the bus result `walk` passes.
  * `keccak_depth`: `VkPre`'s `a3 = 12`, proved (`buildLayoutRust_depth`).

  `VkPre`'s `output.length = 25` is the slice `walk` takes (`stateLanesRust`), `TableSumcheckPre`'s constraint count
  is `powers`' length (`PowersC`'s post): both are local to E1's proof, not obligations. `NewPre` at `main`'s
  `Bytecode::new` call is a fact of `main`'s frame and input window (`maps/main.md`), not a Model fact.

  ## Main definitions

  * `PlacementsFitObligation`, `TsShapeObligation`

  ## Main results

  * `keccak_depth`
-/

import Rv64mcFaithful.ProofF.Walk.Stages
import Rv64mcFaithful.ProofF.Bus.Obligations.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.LayoutBuild

namespace Rv64mc.ProofF.Walk.Obligations

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Walk
open Rv64mc.ProofF.Bus.TableSumcheck (maxHeight)

/-- **Every placement of a layout `build_layout` made has at most `stack_log` variables.** -/
def PlacementsFitObligation : Prop :=
  ∀ (n : Nat) (l : Model.LayoutRust), BuiltFor n l →
    ∀ i p, l.committed i = some p → p.variableCount ≤ l.stackLog

/-- **`TableSumcheckPre`'s layout bounds** at the forms and point `verify_bus_balance` returns for a layout
`build_layout` made. -/
def TsShapeObligation : Prop :=
  ∀ (n : Nat) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t t' : Model.TState) (bus : Model.BusResultRust),
    BuiltFor n l → (Model.verifyBusBalanceRust l bc).run t = some (bus, t') →
      l.tableLogHeights.length ≤ l.tables.length ∧ maxHeight l.tableLogHeights ≤ bus.point.length ∧
        GenF.Layouts.OptionE.byteSize * maxHeight l.tableLogHeights ≤ 2 ^ 63 - 1

/-- **`verify_keccak`'s depth is `12`** on a layout `build_layout` made (`VkPre`'s `a3`). -/
theorem keccak_depth {n : Nat} {l : Model.LayoutRust} (h : BuiltFor n l) : l.keccak.depth = 12 := by
  obtain ⟨_, _, -, hb⟩ := h
  exact Layout.buildLayoutRust_depth hb

/-- info: 'Rv64mc.ProofF.Walk.Obligations.keccak_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keccak_depth

end Rv64mc.ProofF.Walk.Obligations
