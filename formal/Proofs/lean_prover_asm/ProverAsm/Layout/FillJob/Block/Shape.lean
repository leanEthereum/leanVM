module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Layout.FillJob.Kit

/-!
# The fills' block closures: a trampoline's shape

A block closure's piece (`FillBlockSpec`) differs between the trampolines in its table (`kind`), the frame's size,
the buffer's offset, the live slots and the frame's layout (`FrameAt`): a `Shape`. Every cut of a piece, entered
with `fsz = 8` (`Block.Base`), has the same first six regions (`baseRs`: the frame region from RSP − 8, the
closure, the word holding `ctx`, `ctx`, the rows' `Rows`, `TABLES`' 56 bytes), the same dirty ranges (`dirtyAll`: the
frame region and `TABLES`' 56 bytes), and every leaf's writes lie in the frame region, miss the live slots and, but
at a row's end, the buffer (`frameOk`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- A trampoline's block closure's piece: its table, frame size, buffer offset, live slots, frame layout. -/
structure Shape where
  kind : TableKind
  frameSize : Nat
  bufOff : Nat
  keep : List (Nat × Nat)
  FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop
  keep_le : ∀ o ∈ keep, o.1 + o.2 ≤ frameSize
  buf_le : bufOff + 8 * runRows * kind.nCommittedColumns ≤ frameSize

/-- `g_pow`'s `TABLES`. -/
def tLabel : Label := "_RNvNvNtCsd8h9mZOP97a_3isa7program5g_pow6TABLES"

/-- The regions of every cut, the frame region `fs` bytes. -/
def baseRs (fs : Nat) : List (Nat × Nat) := [(17, fs), (18, 16), (19, 8), (20, 96), (21, 32), (22, 56)]

/-- The ranges a cut past the start may have changed: the frame region and `TABLES`' 56 bytes (built by
`OnceLock::initialize`). -/
def dirtyAll (fs : Nat) : List (Nat × Nat × Nat) := [(0, 0, fs), (5, 0, 56)]

namespace Shape

variable (sh : Shape)

/-- The frame region's size, from RSP − 8. -/
abbrev fs : Nat := sh.frameSize + 8

/-- The buffer's bytes. -/
abbrev bufSize : Nat := 8 * runRows * sh.kind.nCommittedColumns

/-- The live slots' bytes in region 0. -/
def keepR : List (Nat × Nat) := sh.keep.map fun q => (q.1 + 8, q.2)

/-- A leaf's writes lie in the frame region and miss the live slots, and the buffer when `buf`. -/
def frameOk (buf : Bool) (S : SState) : Bool :=
  writesWithin S [(0, 0, sh.fs)] && sh.keepR.all (fun q => ProverAsm.Bus.X64.LayoutTables.untouched S 0 q.1 q.2) &&
    (!buf || ProverAsm.Bus.X64.LayoutTables.untouched S 0 (sh.bufOff + 8) sh.bufSize)

/-- A cut past the start: the shared regions, the dirty ranges, `TABLES` region 5's label. -/
def IsCut (c : Cut2) : Bool := c.rs.take 6 == baseRs sh.fs && c.dirty == dirtyAll sh.fs && c.labels == [(tLabel, 5)]

end Shape

end

end ProverAsm.Layout.FillJob.Block
