module

public import ProverAsm.Layout.FillJob.Block.Set.Start
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Layout.FillJob.Block.Tables

/-!
# `SET`'s block closure: the facts at its cuts

The block (`Blk`): the runtime and the job at the start `m0` of `FillBlockPre`, task `t`. Its rows `32 t + j`,
`j < cnt` (`cnt`, the trace rows the block holds); `bufAt j`, the buffer once rows `0 … j - 1` are written
(`colsBlock`'s fold so far), `bufAt cnt` the block's (`blockOut`).

Every cut but the start carries `Com`: the direction flag clear, the runtime (`BlockRtAt`), the frame's live slots
(`keep`) the start's, and the label region `TABLES`. A row's cuts carry `RowF j`: `j` (ghost 26) below `cnt`, `32 t`
(27), `cnt` (36), the buffer `bufAt j`. A site's cuts carry `SiteF s`: the row (region 6, ghost 23, R12 ghost 37),
its `Op` a `SET` of offset `o` (28) and immediate `k` (29, 30, 31), the values of the sites before `s` (32 … 35,
`kWord (g_at x)`), site `s`'s index `x` (38, but site 3's, `o`); then per phase: `gpow`'s buffer and length (42, 43)
above `x` (`gC`); `TABLES` built (`Built`) and `gpow` at most `x` (`cC`, `iC`, `rC`, `loC`); the product's words
(44, 45) of `TABLES[0][x mod 2^16]` and `TABLES[1][x / 2^16]` (`rC`); `x < 2^16` (50, `loC`).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind runRows Srow Op colsBlock setRowOf FillCtx)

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

variable (B : Blk)

/-- The model's context. -/
abbrev ctx : FillCtx := B.a.ctx .set

/-- The block's first row, `32 t`. -/
abbrev start : Nat := B.t * runRows

/-- The trace rows the block holds. -/
def cnt : Nat := min (min runRows (B.a.height - B.start)) (fillRows .set B.a.trace - B.start)

/-- Row `x`'s values (`fillBlockFn .set`'s). -/
abbrev rowFn (x : Nat) : Array K := setRowOf B.ctx (B.a.trace.set.getD x default)

/-- The buffer once the block's rows `0 … j - 1` are written. -/
def bufAt (j : Nat) : ProverAsm.Model.Witness.Tables.Buf 8 :=
  colsBlock B.rowFn B.start j (padBuf .set)

/-- The block's row `j`. -/
abbrev row (j : Nat) : Srow := B.a.trace.set.getD (B.start + j) default

/-- The block's precondition. -/
abbrev Pre [Kraken.Labels] : Prop :=
  FillBlockPre B.rt B.S FillJobSet.frameSize FillJobSet.bufOff .set FillJobSet.FrameAt B.T B.tbs B.off B.y B.a B.Fresh B.d0
    B.σ0 B.lines B.t B.m0

end Blk

/-- Site `s`'s index, of row `r` whose `Op`'s offset is `o`: `pc`, `fp`, `o`, `r`, `bytecode_read`. -/
def idxOfRow (r : Srow) (o : Nat) : Nat → Nat
  | 1 => r.pc
  | 2 => r.fp
  | 3 => o
  | 4 => r.r
  | _ => r.bytecodeRead

/-- The ghost holding site `s`'s value, for `s ≤ 4` (site 5's is no cut's). -/
def valG : Nat → Nat
  | 1 => 32
  | 2 => 33
  | 3 => 34
  | _ => 35

section
variable [Kraken.Labels] (B : Blk)

/-- **Every cut's facts but the start's**: the direction flag clear, the runtime, the live slots the start's. -/
def Com (d : MachineData) : Prop :=
  d.df = false ∧ BlockRt B.rt B.T B.tbs B.off B.σ0 B.lines B.m0.dmem d.dmem ∧
    ∀ o ∈ FillJobSet.keep, ∀ i < o.2, d.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i))

/-- **A row's facts**, row `j`: `j`, `32 t`, `cnt` in their ghosts, the rows before it in the buffer. -/
def RowF (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 26).toNat = j ∧ j < B.cnt ∧ g 27 = BitVec.ofNat 64 B.start ∧ (g 36).toNat = B.cnt ∧
    BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (B.bufAt j)

/-- **The row** at `a`, row `j` of the block: its 16 bytes are bytes the claims read, not wrapping. -/
def RowAt (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  SrowAt d.dmem a (B.row j) ∧ NoWrap a 16 ∧ ∀ i < 16, B.a.reads (a + BitVec.ofNat 64 i)

/-- **Before site `s` of row `j`**: the row (ghost 23, R12's 37), its `Op` `SET o k` (28, `o` below `2^32`, and the
immediate's limbs 29, 30, 31), the values of the sites before `s`, site `s`'s index (38, but at site 3). -/
def SiteF (j s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o k, B.ctx.prog.getD (B.row j).pc default = .set o k ∧ g 37 = g 23 ∧ RowAt B j (g 23) d ∧
    g 28 = BitVec.ofNat 64 o ∧ o < 2 ^ 32 ∧ g 29 = kWord (k.limb 0) ∧ g 30 = kWord (k.limb 1) ∧
    g 31 = kWord (k.limb 2) ∧
    (∀ s' < s, 1 ≤ s' → g (valG s') = kWord (B.ctx.gAt (idxOfRow (B.row j) o s'))) ∧
    (s ≠ 3 → g 38 = BitVec.ofNat 64 (idxOfRow (B.row j) o s))

/-- Site `s`'s index of row `j`, its `Op`'s offset `o`. -/
abbrev Blk.x (j s o : Nat) : Nat := idxOfRow (B.row j) o s

/-- The phase's facts of site `s` of row `j` (`o` the `Op`'s offset): at `gC` (`0`) `gpow`'s buffer, and its length
(but at site 5, whose load is past the test) above the index; at `cC` (`1`), `iC` (`2`), `rC` (`3`), `loC` (`4`)
`gpow` at most the index, `TABLES` built but at `iC`; at `rC` the product's words, at `loC` the index below `2^16`. -/
def PhaseF (j s o ph : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  match ph with
  | 0 => B.x j s o < B.ctx.gpow.size ∧ (s ≠ 5 → (g 43).toNat = B.ctx.gpow.size) ∧
      KsAt d.dmem (g 42) B.ctx.gpow.toList
  | 3 => B.ctx.gpow.size ≤ B.x j s o ∧ Built d.dmem ∧
      g 44 = (NativeRustcVm.Field.clmul (kWord (LeanVM.Parameters.g ^ (B.x j s o % 2 ^ 16)))
        (kWord (LeanVM.Parameters.g ^ (2 ^ 16 * (B.x j s o / 2 ^ 16))))).1 ∧
      g 45 = (NativeRustcVm.Field.clmul (kWord (LeanVM.Parameters.g ^ (B.x j s o % 2 ^ 16)))
        (kWord (LeanVM.Parameters.g ^ (2 ^ 16 * (B.x j s o / 2 ^ 16))))).2
  | 4 => B.ctx.gpow.size ≤ B.x j s o ∧ Built d.dmem ∧ g 50 = BitVec.ofNat 64 (B.x j s o) ∧ B.x j s o < 2 ^ 16
  | 2 => B.ctx.gpow.size ≤ B.x j s o ∧ Built d.dmem
  | _ => B.ctx.gpow.size ≤ B.x j s o ∧ Built d.dmem

/-- **The regions' bases**, every cut's: the closure, the word holding `ctx`, `ctx`, the `SET` rows' `Rows`,
`TABLES`. -/
def Gh (g : Nat → BitVec 64) : Prop :=
  g 18 = B.y.clo ∧ g 19 = B.y.cs ∧ g 20 = B.y.ctx ∧ g 21 = off B.y.ta 64 ∧ g 22 = addrOf gPowTablesLabel

/-- **The facts at the row's load** (`rowC`): the row (region 7, ghost 23). -/
def AtRow (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh B g ∧ Com B d ∧ ∃ j, RowF B j g d ∧ RowAt B j (g 23) d

/-- **The row's `Op`** at `a`: the program's `Op` at the row's `pc` (below the program's length), its 48 bytes
bytes the claims read. -/
def OpRowAt (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  ∃ h : (B.row j).pc < B.ctx.prog.size, OpAt d.dmem a B.ctx.prog[(B.row j).pc] ∧
    ∀ i < 48, B.a.reads (a + BitVec.ofNat 64 i)

/-- **The facts at the `Op`'s tag check** (`opC`): the row (region 6, ghost 23, R12 ghost 37), its `pc` (38), the
`Op` (region 7, ghost 25; RAX ghost 54). -/
def AtOp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh B g ∧ Com B d ∧ ∃ j, RowF B j g d ∧ RowAt B j (g 23) d ∧ g 37 = g 23 ∧
    g 38 = BitVec.ofNat 64 (B.row j).pc ∧ g 54 = g 25 ∧ OpRowAt B j (g 25) d

/-- **The end or a stop**: at the piece's end (`tl`) with `FillBlockPost`, or at a stop entry. -/
def Done [Host] (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + FillPieces.setTl) ∧
    FillBlockPost B.rt B.S FillJobSet.frameSize FillJobSet.bufOff FillJobSet.keep [] .set B.T B.tbs B.off B.a
      B.σ0 B.lines B.t B.m0 st.data) ∨ AtStop st

/-- **The facts at site `s`'s phase `ph`** (row `j`). -/
def AtSite (s ph : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh B g ∧ Com B d ∧ ∃ j, RowF B j g d ∧ SiteF B j s g d ∧ ∃ o k, B.ctx.prog.getD (B.row j).pc default = .set o k ∧
    PhaseF B j s o ph g d

/-- **The facts at a row's head.** -/
def AtLoop (g : Nat → BitVec 64) (d : MachineData) : Prop := Gh B g ∧ Com B d ∧ ∃ j, RowF B j g d

/-- **The facts at the start**: the regions' bases, the start's memory, `32 t` (ghost 27), the trace rows' count (49), the height (46),
`-32 t` (47), the block's row count (48). -/
def AtHd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh B g ∧ d = B.m0 ∧ g 27 = BitVec.ofNat 64 B.start ∧ (g 49).toNat = fillRows .set B.a.trace ∧
    (g 46).toNat = B.a.height ∧ g 47 = BitVec.ofNat 64 ((2 ^ 64 - B.start) % 2 ^ 64) ∧
    (g 48).toNat = min runRows (B.a.height - B.start)

end

end

end ProverAsm.Layout.FillJob.Block.Set
