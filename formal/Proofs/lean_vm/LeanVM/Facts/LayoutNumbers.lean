/-
  LeanVM.Facts.LayoutNumbers

  The layout's counts and positions, each the number the verifier's tables give.
-/

module

public import Spec.Verifier.Layout
public import LeanVM.Guest.KernelLit
public import LeanVM.Guest.LitRef

/-!
# The layout's numbers

The global columns' counts and the `KECCAK` table's positions among them, each the literal the
kernel computes from the verifier's tables (`kernel_lit`, which also adds `x_eq`: the expression is
`x`). A proof that states one writes `lit% nGlobalCols` (`Guest/LitRef.lean`), or an expression of
them and of the layout's own definitions (`lit% (keccakBase + keccakIn)`): the site elaborates to
the numeral, which `omega` and `decide +kernel` read, and a change to a table's columns reaches it by
itself.
-/

namespace LeanVM.Protocol.Verifier

@[expose] public section

/-- The tables' columns. -/
kernel_lit nTableCols : Nat := tableWidths.sum

/-- The tuples the tables push. -/
kernel_lit nTablePushes : Nat := (tables.map fun t ↦ t.flushes.push.length).sum

/-- The global columns: those no table owns, then the tables'. -/
kernel_lit compiled nGlobalCols : Nat := globalColumnCount + tableWidths.sum

/-- The `KECCAK` table's first global column. -/
kernel_lit keccakBase : Nat := globalColumnBases.getD opKeccak 0

/-- The global column of the `KECCAK` table's first input lane (its local column `keccakIn`). -/
kernel_lit keccakInAt : Nat := globalColumnBases.getD opKeccak 0 + keccakIn

/-- The global column of the `KECCAK` table's first virtual column, its first output word (its
local column `keccakOut`). -/
kernel_lit keccakOutAt : Nat := globalColumnBases.getD opKeccak 0 + keccakOut

/-- The global column of the `KECCAK` table's first committed column (its local column
`keccakCnt`), past its virtual columns. -/
kernel_lit keccakCommittedAt : Nat := globalColumnBases.getD opKeccak 0 + keccakCnt

/-- The `KECCAK` table's virtual columns: its output words, then its input words. -/
kernel_lit nVirtualCols : Nat := keccakVirtualColumns.length

/-- The `KECCAK` table's columns. -/
kernel_lit nKeccakCols : Nat := keccakColumns.length

/-- The stacked columns: every global column but the `KECCAK` virtual columns (`placementsOf`'s
blocks). -/
kernel_lit nStackedCols : Nat :=
  ((List.range nGlobalCols).filter fun c ↦ c ∉ keccakVirtualColumns).length

end

end LeanVM.Protocol.Verifier
