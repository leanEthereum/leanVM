module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Steps
public import ProverAsm.Bus.X64.LayoutOf.Tail.CutsC
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract
import ProverAsm.Heavy

/-!
# `layout_of` from directive 763 on: the states between its parts

The parts do not depend on each other. Each part is a statement `Seg` from the cut at its start to the cut at its end:

- `SegF`, 763 to 1047: the filter of the 210 columns into the 108 stacked ones, and their sizes;
- `SegG`, 1047 to 1234: `stack_offsets`, the sum of the sizes' powers of two, the pairs, `SortedTo`;
- `SegH`, 1234 to 1479: the tree of the pairs;
- `SegI`, 1479 to 1840: the 210 placements by search in the tree;
- `SegJ`, 1840 to 1848: the drop of the tree and the free of the columns' sizes.

`P` is what the caller keeps: it reads only the ghosts 42 to 89 and the blocks `bl` (`Keeps 42 bl P`). The parts keep
these ghosts and use their own from 90 on.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Protocol.Verifier ProverAsm.Model.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutOf.Body (Blk veW sgW Al8)
open ProverAsm.Bus.X64.LayoutOf.Fn

@[expose] public section

/-! ## The values -/

/-- What is known of the columns' sizes: 210 of them, each at most 36. -/
def KapOk (kap : List Nat) : Prop := kap.length = 210 ∧ ∀ x ∈ kap, x ≤ 36

/-- The sizes of the 108 stacked columns `stackedBlocksRs 210`. -/
def szOf (kap : List Nat) : List Nat := (stackedBlocksRs 210).map fun c ↦ kap.getD c 0

/-- Pair `i` of the tree: the column and its offset. -/
def kvOf (kap : List Nat) (i : Nat) : Nat × Nat :=
  ((stackedBlocksRs 210).getD i 0, (stackOffsetsRs (szOf kap)).1.getD i 0)

/-- The placement of column `c`. -/
def plOf (kap : List Nat) (c : Nat) : Option Placement :=
  (((stackedBlocksRs 210).zip (stackOffsetsRs (szOf kap)).1).lookup c).map fun index ↦
    { variableCount := kap.getD c 0, index }

/-- Words of eight bytes from `p` on. -/
def Arr8 (d : DataMem) (p : BitVec 64) (xs : List Nat) : Prop :=
  ∀ i (h : i < xs.length), UsizeAt d (off p (8 * i)) xs[i]

/-! ## The cuts -/

/-- What the frame keeps from 584 to the end: the row counts' address, the heights' buffer (ghost 42), `taus` (70 to
75), the capacity, buffer and length of `push` (43 to 45), `pull` (46 to 48) and `count` (49 to 51). -/
def wsK : List Write := [sp 320 (.ptr 2 0), sp 576 (.var 42), sp 768 (.var 70), sp 776 (.var 71), sp 784 (.var 72),
  sp 792 (.var 73), sp 800 (.var 74), sp 808 (.var 75)] ++
  ppW (.var 43) (.var 44) (.var 45) (.var 46) (.var 47) (.var 48) ++ veW 336 (.var 49) (.var 50) (.var 51)

/-- The columns' sizes are at ghost 90, their capacity is not 0. -/
def wsS : List Write := wsK ++ [sp 8 (.var 90), ⟨0, 124, 1, .lit 0⟩]

/-- Before the filter. -/
def c763 : Cut2 := mkT [] bdA 763 768 [] [(.r12, .var 90), (.r13, .lit 210)] [] (wsS ++ sgW)

/-- Before `stack_offsets`: the stacked columns are at ghost 97, of capacity 98, their sizes at ghost 92. -/
def c1047 : Cut2 := mkT [] bdA 1047 1053 [] [(.r12, .var 90), (.r13, .lit 210), (.r15, .lit 108), (.rbp, .var 97),
  (.rsi, .var 92)] [] (wsS ++ [sp 304 (.var 98)])

/-- What stays through the tree's build: the sizes' block at ghost 92, the pairs' at 93; the stack's log-size is ghost
94, the sum of the blocks' sizes is ghost 95. -/
def ws1234 : List Write := wsS ++ [sp 312 (.lit 210), sp 384 (.lit 108), sp 120 (.var 92), sp 176 (.var 93),
  sp 744 (.var 94), sp 752 (.var 95)]

/-- Before the tree. The code stores RBP but uses it on a stop only. -/
def c1234 : Cut2 := mkT [] bdA 1234 1238 [] [(.r13, .lit 108), (.r14, .lit 1728), (.rbp, .var 97)] [] ws1234

/-- After the tree: its root is ghost 96. -/
def c1479 : Cut2 := mkT [] bdA 1479 1503 [] [(.r12, .var 90), (.r13, .lit 210), (.rcx, .lit 108)] []
  (wsS ++ [sp 744 (.var 94), sp 752 (.var 95), sp 672 (.var 96), sp 448 (.lit 1)])

/-- After the search: the placements are at ghost 97. -/
def c1840 : Cut2 := mkT [] bdA 1840 1844 [] [(.r12, .var 90), (.rbx, .var 97), (.r13, .lit 210), (.r14, .lit 210)] []
  (wsS ++ [sp 744 (.var 94), sp 752 (.var 95), sp 16 (.var 96), sp 24 (.lit 1), sp 32 (.lit 108)])

/-- After the drops. -/
def c1848 : Cut2 := mkT [] bdA 1848 1890 [] [(.rbx, .var 97), (.r13, .lit 210), (.r14, .lit 210)] []
  (wsK ++ [sp 744 (.var 94), sp 752 (.var 95)])

/-! ## The facts and the blocks -/

/-- The block of the columns' sizes. -/
def kapB (g : Nat → BitVec 64) : Blk := (g 90, 8 * (g 91).toNat)

/-- The columns' sizes. -/
def KapP (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Arr8 d (g 90) kap ∧ 210 ≤ (g 91).toNat ∧ Al8 (g 90)

/-- The leaves are ghosts 100 to 109. -/
def lfG (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := g (100 + j)

/-- The stack's log-size and the sum. -/
def TotP (kap : List Nat) (g : Nat → BitVec 64) : Prop :=
  (g 94).toNat = (stackOffsetsRs (szOf kap)).2 ∧ (g 95).toNat = ((szOf kap).map (2 ^ ·)).sum

/-- At 763. -/
def P763 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d

/-- At 1047. -/
def P1047 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ Arr8 d (g 97) (stackedBlocksRs 210) ∧ Al8 (g 97) ∧ 108 ≤ (g 98).toNat ∧
    Arr8 d (g 92) (szOf kap) ∧ Al8 (g 92)

/-- At 1234. -/
def P1234 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ TotP kap g ∧ Al8 (g 93) ∧ ∀ i < 108,
    UsizeAt d (off (g 93) (16 * i)) (kvOf kap i).1 ∧ UsizeAt d (off (g 93) (16 * i + 8)) (kvOf kap i).2

/-- At 1479. -/
def P1479 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ TotP kap g ∧ TreeAt d (g 96) (lfG g) (kvOf kap)

/-- The placements. -/
def PlP (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Al8 (g 97) ∧ ∀ c < 210, OptPlacementAt d (off (g 97) (24 * c)) (plOf kap c)

/-- At 1840. -/
def P1840 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ TotP kap g ∧ TreeAt d (g 96) (lfG g) (kvOf kap) ∧ PlP kap g d

/-- At 1848. -/
def P1848 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ TotP kap g ∧ PlP kap g d

def B763 (bl : List Blk) (g : Nat → BitVec 64) : List Blk := kapB g :: bl
def B1047 (bl : List Blk) (g : Nat → BitVec 64) : List Blk :=
  (g 97, 8 * (g 98).toNat) :: (g 92, 864) :: kapB g :: bl
def B1234 (bl : List Blk) (g : Nat → BitVec 64) : List Blk := (g 93, 1728) :: (g 92, 864) :: kapB g :: bl
def B1479 (bl : List Blk) (g : Nat → BitVec 64) : List Blk := treeBlocks (g 96) (lfG g) ++ kapB g :: bl
def B1840 (bl : List Blk) (g : Nat → BitVec 64) : List Blk :=
  (g 97, 5040) :: (treeBlocks (g 96) (lfG g) ++ kapB g :: bl)
def B1848 (bl : List Blk) (g : Nat → BitVec 64) : List Blk := (g 97, 5040) :: bl

/-! ## The parts -/

/-- **A part**: from every state at the cut `A` the code gets to one at `B`, or stops. -/
def Seg [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat)
    (A : Cut2) (bA : (Nat → BitVec 64) → List Blk) (PA : (Nat → BitVec 64) → DataMem → Prop) (B : Cut2)
    (bB : (Nat → BitVec 64) → List Blk) (PB : (Nat → BitVec 64) → DataMem → Prop) : Prop :=
  ∀ g st, AtO (lz rt S σ0 m0) k (nbT []) [1] A bA PA g st →
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] B bB PB g' st1) ∨ Stp st1) st

section
variable [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat)

/-- 763 to 1047. -/
def SegF : Prop := ∀ kap bl P, KapOk kap → Keeps 42 bl P →
  Seg Stp rt S σ0 m0 k c763 (B763 bl) (P763 P kap) c1047 (B1047 bl) (P1047 P kap)

/-- 1047 to 1234. -/
def SegG : Prop := ∀ kap bl P, KapOk kap → Keeps 42 bl P →
  Seg Stp rt S σ0 m0 k c1047 (B1047 bl) (P1047 P kap) c1234 (B1234 bl) (P1234 P kap)

/-- 1234 to 1479. -/
def SegH : Prop := ∀ kap bl P, KapOk kap → Keeps 42 bl P →
  Seg Stp rt S σ0 m0 k c1234 (B1234 bl) (P1234 P kap) c1479 (B1479 bl) (P1479 P kap)

/-- 1479 to 1840. -/
def SegI : Prop := ∀ kap bl P, KapOk kap → Keeps 42 bl P →
  Seg Stp rt S σ0 m0 k c1479 (B1479 bl) (P1479 P kap) c1840 (B1840 bl) (P1840 P kap)

/-- 1840 to 1848. -/
def SegJ : Prop := ∀ kap bl P, KapOk kap → Keeps 42 bl P →
  Seg Stp rt S σ0 m0 k c1840 (B1840 bl) (P1840 P kap) c1848 (B1848 bl) (P1848 P kap)

end

end

end ProverAsm.Bus.X64.LayoutOf.Tail
