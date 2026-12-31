module

public import NativeRustcVmArm.Bus.AccumulateSide.Env
public import NativeRustcVmArm.Bus.AccumulateSide.StartKit

/-! Live registers and stack words for the pinned cubic table loop. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Bus.AccumulateSide

@[expose] public section

abbrev tableWord (o c : Nat) : UInt64 :=
  NativeRustcVm.Tables.TableTerms.tablesWords.getD (4 * o + c) 0

/-- The two sums, remaining count, and cursors carried from one turn to the next. -/
def turnValues (SL : BusLayoutW) (m0 : MachineData) (B : Array BusBlockW)
    (Fm : Array (Array FormW)) (j : Nat) : Nat → UInt64
  | 27 => (onesT SL (ptA m0) j).c0
  | 28 => (onesT SL (ptA m0) j).c1
  | 29 => (onesT SL (ptA m0) j).c2
  | 30 => (sta SL m0 B Fm j).2.c0
  | 31 => (sta SL m0 B Fm j).2.c1
  | 32 => (sta SL m0 B Fm j).2.c2
  | 33 => (B.size - j).toUInt64
  | 34 => UInt64.ofBitVec (m0.regs.X7.toBitVec + BitVec.ofNat 64 (96 + 16 * j))
  | 35 => UInt64.ofBitVec (m0.regs.X4.toBitVec + BitVec.ofNat 64 (8 + 16 * j))
  | _ => 0

def transientValues [Labels] (SL : BusLayoutW) (m0 : MachineData) (B : Array BusBlockW)
    (j : Nat) : Nat → UInt64
  | 40 => (tsl SL m0 j).c0
  | 41 => (tsl SL m0 j).c1
  | 42 => (tsl SL m0 j).c2
  | 43 => (blk B j).owner.toUInt64
  | 44 => tableWord (blk B j).owner 2
  | 45 => tableWord (blk B j).owner 3
  | 46 => (gf m0 B j).size.toUInt64
  | 48 => UInt64.ofBitVec (NativeRustcVmArm.rodataAddr .padding +
            BitVec.ofNat 64 (24 * (tableWord (blk B j).owner 2).toNat))
  | 49 => 1
  | 50 => (pterm SL m0 B j).c0
  | 51 => (pterm SL m0 B j).c1
  | 52 => (pterm SL m0 B j).c2
  | _ => 0

def stableValues (SL : BusLayoutW) (m0 : MachineData) : Nat → UInt64
  | 36 => 24
  | 37 => 8
  | 47 => m0.regs.X2 + 8
  | i => frameworkValues SL m0 i

/-- Indices `127` through `135` describe the next turn. -/
def tableValues [Labels] (SL : BusLayoutW) (m0 : MachineData) (B : Array BusBlockW)
    (Fm : Array (Array FormW)) (j i : Nat) : UInt64 :=
  if 127 ≤ i ∧ i ≤ 135 then turnValues SL m0 B Fm (j + 1) (i - 100)
  else if 27 ≤ i ∧ i ≤ 35 then turnValues SL m0 B Fm j i
  else if 40 ≤ i ∧ i ≤ 52 ∧ i ≠ 47 then transientValues SL m0 B j i
  else stableValues SL m0 i

abbrev TV [Labels] (SL : BusLayoutW) (m0 : MachineData) (L : LayoutW) (rows : Array Nat)
    (bl : List NativeRustcVm.Data.Block) (Fm : Array (Array FormW)) (j : Nat) : Nat → UInt64 :=
  tableValues SL m0 (BA L rows bl) Fm j

/-- The known sum and output address are invariant across the entire table suffix. -/
def tableKnown : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26), (.load 0 40 8, 0)]

def tablePrep : List (Sym × Nat) :=
  [(.reg .X12, 33), (.load 0 160 8, 29)] ++ frameworkSlots

def tableFrame : List (Sym × Nat) :=
  [(.load 0 168 8, 27), (.load 0 160 8, 29), (.load 0 48 8, 21), (.load 0 56 8, 20),
    (.load 0 64 8, 47), (.load 0 72 8, 22), (.load 0 80 8, 10), (.load 0 88 8, 11),
    (.load 0 96 8, 12), (.load 0 104 8, 2), (.load 0 112 8, 13)] ++ tableKnown

def tableHead : List (Sym × Nat) :=
  [(.reg .X29, 28), (.reg .X11, 30), (.reg .X21, 31), (.reg .X22, 32), (.reg .X12, 33),
    (.reg .X25, 34), (.reg .X23, 35), (.reg .X26, 36), (.reg .X13, 37),
    (.reg .X19, 12), (.reg .X24, 2), (.reg .X27, 13), (.reg .X28, 14)] ++ tableFrame

def tableEqKept : List (Sym × Nat) :=
  [(.reg .X29, 28), (.reg .X21, 31), (.reg .X22, 32),
    (.reg .X25, 34), (.reg .X23, 35), (.reg .X19, 12), (.reg .X24, 2), (.reg .X28, 14),
    (.load 0 144 8, 33), (.load 0 152 8, 30)] ++ tableFrame

def tableBlockKept : List (Sym × Nat) :=
  [(.reg .X20, 40), (.reg .X26, 41), (.load 0 136 8, 42)] ++ tableEqKept

def tableTag : List (Sym × Nat) := (.reg .X0, 49) :: tableBlockKept

def tableOwner : List (Sym × Nat) :=
  [(.reg .X21, 43), (.reg .X26, 41), (.reg .X23, 35), (.reg .X20, 40), (.load 0 136 8, 42),
    (.reg .X29, 28), (.load 0 128 8, 31), (.reg .X22, 32),
    (.reg .X25, 34), (.reg .X24, 2), (.reg .X28, 14),
    (.load 0 144 8, 33), (.load 0 152 8, 30)] ++ tableFrame

def tableAddKept : List (Sym × Nat) :=
  [(.reg .X21, 43), (.reg .X19, 41), (.reg .X26, 35), (.reg .X20, 40), (.load 0 136 8, 42),
    (.reg .X22, 28), (.reg .X25, 34), (.reg .X27, 14),
    (.reg .X23, 47), (.reg .X24, 46), (.reg .X29, 44), (.reg .X28, 45),
    (.load 0 128 8, 31), (.load 0 120 8, 32),
    (.load 0 144 8, 33), (.load 0 152 8, 30)] ++ tableFrame

def tablePadReady : List (Sym × Nat) := (.reg .X0, 49) :: tableAddKept

def tablePadKept : List (Sym × Nat) :=
  [(.load 0 168 8, 127), (.reg .X29, 128), (.load 0 160 8, 129),
    (.reg .X21, 134), (.reg .X25, 135), (.reg .X26, 36), (.reg .X27, 13), (.reg .X28, 14),
    (.reg .X23, 47), (.reg .X24, 46), (.reg .X22, 48), (.reg .X20, 45),
    (.load 0 128 8, 31), (.load 0 120 8, 32), (.load 0 144 8, 33), (.load 0 152 8, 30),
    (.load 0 48 8, 21), (.load 0 56 8, 20), (.load 0 64 8, 47), (.load 0 72 8, 22),
    (.load 0 80 8, 10), (.load 0 88 8, 11), (.load 0 96 8, 12), (.load 0 104 8, 2),
    (.load 0 112 8, 13)] ++ tableKnown

/-- The two cursors change registers before `evaluate`, which keeps them to the latch. -/
def tableLatchKept : List (Sym × Nat) :=
  [(.reg .X23, 135), (.reg .X25, 134)] ++
    tablePadKept.filter fun p ↦ p.1 != .reg .X23 && p.1 != .reg .X21 && p.1 != .reg .X25

def tableExit : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26),
    (.load 0 168 8, 127), (.reg .X29, 128), (.load 0 160 8, 129),
    (.reg .X11, 130), (.reg .X21, 131), (.reg .X22, 132), (.load 0 40 8, 0)]

def nextHead : List (Sym × Nat) := tableHead.map fun (p, i) ↦
  (p, if 27 ≤ i && i ≤ 35 then i + 100 else i)

end
end NativeRustcVmArm.Bus.AccumulateSide
