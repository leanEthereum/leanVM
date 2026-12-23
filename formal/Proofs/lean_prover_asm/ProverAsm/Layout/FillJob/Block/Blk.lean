module

public import ProverAsm.Layout.FillJob.Block.Shape
public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Block.Tables

/-!
# The fills' block closures: the block and the facts every cut carries

The block (`Blk`): the runtime and the job at the start `m0` of `FillBlockPre`, task `t`, of a trampoline of shape
`sh`. Its rows `32 t + j`, `j < cnt` (`cnt`, the trace rows the block holds); `bufAt j`, the buffer once rows
`0 … j - 1` are written (`fillBlockFn`'s fold so far), `bufAt cnt` the block's (`blockOut`).

Every cut but the start carries `Com`: the direction flag clear, the runtime (`BlockRtAt`), the frame's live slots
(`keep`) the start's. A row's cuts carry `RowF j`: `j` (ghost 26) below `cnt`, `32 t` (27), `cnt` (36), the buffer
`bufAt j`; every cut `Gh`, the regions' bases (18 … 22).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind runRows FillCtx)

@[expose] public section

/-- The block: the runtime and the job at the start `m0`, task `t`. -/
structure Blk where
  rt : Runtime
  S : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  y : FillEnv
  a : FillArgs
  Fresh : BitVec 64 → Prop
  d0 : DataMem
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  t : Nat
  m0 : MachineData

namespace Blk

variable (sh : Shape) (B : Blk)

/-- The block's first row, `32 t`. -/
abbrev start : Nat := B.t * runRows

/-- The trace rows the block holds. -/
def cnt : Nat := min (min runRows (B.a.height - B.start)) (fillRows sh.kind B.a.trace - B.start)

/-- The buffer once the block's rows `0 … j - 1` are written. -/
def bufAt (j : Nat) : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns :=
  fillBlockFn sh.kind (B.a.ctx sh.kind) B.start j (padBuf sh.kind)

/-- The block's precondition. -/
abbrev Pre [Kraken.Labels] : Prop :=
  FillBlockPre B.rt B.S sh.frameSize sh.bufOff sh.kind sh.FrameAt B.T B.tbs B.off B.y B.a B.Fresh B.d0 B.σ0 B.lines B.t
    B.m0

/-- The buffer's address. -/
abbrev bufA : BitVec 64 := rspOf B.m0 + BitVec.ofNat 64 sh.bufOff

end Blk

section
variable [Kraken.Labels] (sh : Shape) (B : Blk)

/-- **Every cut's facts but the start's**: the direction flag clear, the runtime, the live slots the start's. -/
def Com (d : MachineData) : Prop :=
  d.df = false ∧ BlockRt B.rt B.T B.tbs B.off B.σ0 B.lines B.m0.dmem d.dmem ∧
    ∀ o ∈ sh.keep, ∀ i < o.2, d.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i))

/-- **A row's facts**, row `j`: `j`, `32 t`, `cnt` in their ghosts, the rows before it in the buffer. -/
def RowF (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 26).toNat = j ∧ j < B.cnt sh ∧ g 27 = BitVec.ofNat 64 B.start ∧ (g 36).toNat = B.cnt sh ∧
    BufAt d.dmem (B.bufA sh) (B.bufAt sh j)

/-- **The regions' bases**, every cut's: the closure, the word holding `ctx`, `ctx`, the table's rows' `Rows`,
`TABLES`. -/
def Gh (g : Nat → BitVec 64) : Prop :=
  g 18 = B.y.clo ∧ g 19 = B.y.cs ∧ g 20 = B.y.ctx ∧ g 21 = off B.y.ta (traceRowsOff sh.kind) ∧
    g 22 = addrOf gPowTablesLabel

/-- **The end or a stop**: at the piece's end (`tl`, of the code placed at `k`) with `FillBlockPost`, or at a stop
entry. -/
def Done [Host] (k tl : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + tl) ∧
    FillBlockPost B.rt B.S sh.frameSize sh.bufOff sh.keep [] sh.kind B.T B.tbs B.off B.a B.σ0 B.lines B.t B.m0
      st.data) ∨ AtStop st

/-- **The facts at a row's head.** -/
def AtLoop (g : Nat → BitVec 64) (d : MachineData) : Prop := Gh sh B g ∧ Com sh B d ∧ ∃ j, RowF sh B j g d

end

end

end ProverAsm.Layout.FillJob.Block
