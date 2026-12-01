import LeanVM.FvEntry.Replay

/-!
# The unchecked replay's constants and sizes

`LeanVM.FvEntry.Replay` carries the Rust replay's constants (`N_TABLES`, `PUSH_BLOCKS`, `N_CONSTRAINTS`,
`STACKED_WIDTHS`) where the statement's verifier derives them from its tables: they agree, and so do `sizes`' stack
log and the bus's push depth with `buildLayout`'s and `busLayout`'s at the extremes of the announced sizes. A replay
of an empty proof runs out of stream. The replay on real proofs is compared with the Rust's by
`scripts/fuzz-verifier.py --replay`.
-/

namespace LeanVMTests.Spec.Replay

open LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay

#guard nTables = tables.length
#guard pushBlocks = tables.map (·.flushes.push.length)
#guard nConstraints = (tables.map Table.nConstraints).sum

/-- `sizes`' stack log and push depth against `buildLayout` and `busLayout` on a bytecode of `n` words. -/
def agrees (n logMemory : ℕ) (rows : List ℕ) : Bool :=
  match sizes n logMemory rows, buildLayout (List.replicate n 0) logMemory rows with
  | .ok sz, some layout =>
    sz.stackLog == layout.stackLog && sz.tableLogHeights == layout.tableLogHeights &&
      busDepth sz == (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth
  | .error _, none => true
  | _, _ => false

#guard agrees 16 1 [0, 0, 0, 0, 0, 0]
#guard agrees 64 5 [3, 100, 7, 1, 2, 300]
#guard agrees 1024 30 [2 ^ 30, 2 ^ 30, 2 ^ 30, 2 ^ 30, 2 ^ 30, 2 ^ 30]
#guard agrees 256 12 [1000, 1, 2 ^ 20 + 1, 5, 0, 2 ^ 9]
#guard agrees 64 0 [1, 1, 1, 1, 1, 1]
#guard agrees 64 31 [1, 1, 1, 1, 1, 1]
#guard agrees 64 3 [1, 2 ^ 30 + 1, 1, 1, 1, 1]
#guard agrees 48 3 [1, 1, 1, 1, 1, 1]
#guard agrees 8 3 [1, 1, 1, 1, 1, 1]

#guard (replayUnchecked 16 default default ⟨[], []⟩).toOption.isNone
#guard match replayUnchecked 16 default default ⟨[], []⟩ with
  | .error .streamExhausted => true
  | _ => false

end LeanVMTests.Spec.Replay
