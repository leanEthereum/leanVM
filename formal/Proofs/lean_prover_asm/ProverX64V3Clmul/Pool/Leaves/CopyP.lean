module

public import ProverX64V3Clmul.Pool.Leaves.CopyArith

/-!
# `build_leaves`' trampoline: a block's copies, their facts

Copy `l` (`0` the leaves, `1` the products of four, `2` of sixteen) of block `j` of chunk `ci`
writes its part (`cPart`) from the stage at frame offset `cSo l` into level `l` of the block's
side from slot `cPos` (`cDst`), `cN` bytes, over the levels `cLv` (the copies before it done).

`PCb x l c ci j g d`: the block's context, the runtime, the output's bytes `c` bytes into copy
`l` (`LvCopy`), the three stages' slots, the products' ghosts, the side below `3`.

`Ok.memcpyStep`: a `memcpy` call between block cuts, from the stage into the output.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)
open ProverAsm.Witness.X64.Tramp (Copied)
open LeanVM.Parameters (E)

@[expose] public section

section
variable (y : LeavesJob) (t ci j : Nat)

/-- The levels before copy `l`. -/
def cLv : Nat → Levels
  | 0 => (stB y t ci j).1
  | 1 => lv1B y t ci j
  | _ => lv2B y t ci j

/-- Copy `l`'s part. -/
def cPart : Nat → Array (Option E)
  | 0 => lvsB y t ci j
  | 1 => f4B y t ci j
  | _ => f16B y t ci j

/-- Copy `l`'s first slot. -/
def cPos (l : Nat) : Nat := posB y t ci j / 4 ^ l

/-- Copy `l`'s destination. -/
def cDst (l : Nat) : BitVec 64 := off (y.bases l (blkOf y t j).side) (24 * cPos y t ci j l)

/-- Copy `l`'s bytes. -/
def cN (l : Nat) : Nat := 24 * (lenOf y t / 4 ^ l)

/-- Copy `l`'s head. -/
def cH (l : Nat) : Nat := min (cN y t l) (toAlign (cDst y t ci j l).toNat)

/-- Copy `l`'s 64-byte blocks. -/
def cB (l : Nat) : Nat := (cN y t l - cH y t ci j l) - (cN y t l - cH y t ci j l) % 64

end

/-- Copy `l`'s stage's frame offset. -/
def cSo : Nat → Nat
  | 0 => 15552
  | 1 => 3264
  | _ => 192

section
variable [Kraken.Labels] (x : Ctx)

/-- **During copy `l`**, `c` bytes copied. -/
def PCb (l c ci j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlockCtx x g ci j ∧ Rt x d ∧ d.df = false ∧
    LvCopy x.y (bef x (tk g)) (cLv x.y (tk g) ci j l) (cDst x.y (tk g) ci j l) (off x.fb (cSo l)) c d.dmem ∧
    SlotsAt d.dmem (stage x) (lvsB x.y (tk g) ci j) ∧ SlotsAt d.dmem (stage4 x) (f4B x.y (tk g) ci j) ∧
    SlotsAt d.dmem (stage16 x) (f16B x.y (tk g) ci j) ∧ ProdG x (tk g) ci j g ∧
    (blkOf x.y (tk g) j).side < 3

/-- The side checked. -/
def Pside (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, PCb x 0 0 ci j g d ∧ g 50 = BitVec.ofNat 64 (blkOf x.y (tk g) j).side ∧
    g 51 = BitVec.ofNat 64 (blkOf x.y (tk g) j).offset

/-- The ghosts of copy `l`'s registers: the destination, the head, the rest, the side's buffer. -/
def CopyG (l : Nat) (gd gh gr gb : Nat) (t ci j : Nat) (g : Nat → BitVec 64) : Prop :=
  g gd = cDst x.y t ci j l ∧ g gh = BitVec.ofNat 64 (cH x.y t ci j l) ∧
    g gr = BitVec.ofNat 64 (cN x.y t l - cH x.y t ci j l) ∧ g gb = x.y.bases l (blkOf x.y t j).side ∧
    g 55 = BitVec.ofNat 64 (posB x.y t ci j)

/-- After copy `l`'s head. -/
def Pmh (l gd gh gr gb : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, PCb x l (cH x.y (tk g) ci j l) ci j g d ∧ CopyG x l gd gh gr gb (tk g) ci j g

/-- After copy `l`'s loop. -/
def Pmx (l gd gh gr gb gB : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, PCb x l (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l) ci j g d ∧
    CopyG x l gd gh gr gb (tk g) ci j g ∧ g gB = BitVec.ofNat 64 (cB x.y (tk g) ci j l)

/-- Before copy `l` (`l = 1, 2`): the copies before it done. -/
def Pmc (l : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, PCb x l 0 ci j g d ∧ g 55 = BitVec.ofNat 64 (posB x.y (tk g) ci j)

/-- **A block done**: its chunk's state in memory. -/
def Pdone (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BlockCtx x g ci j ∧ Rt x d ∧ d.df = false ∧ StAt x (tk g) (stB x.y (tk g) ci (j + 1)) d

end

end

end ProverX64V3Clmul.Pool.Leaves
