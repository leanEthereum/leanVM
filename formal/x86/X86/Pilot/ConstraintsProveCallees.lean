module

public import X86.Pilot.ConstraintsProveModel
public import X86.Pilot.ADCallees
public import X86.Code.Image

/-!
# `constraints::prove`'s unproved callees: their contracts

`constraints::prove` calls two functions no program theorem covers yet; their contracts are hypotheses of its proof,
stated here over `ConstraintsProveModel`:

- `EqTab`: `primitives::multilinear::eq_table(r)` (`Multilinear_eq_table`): a fresh vector of `2^k` elements,
  `eqTab r` (serial below 16 variables, else the pool's products, recursively).
- `EqSums`: `primitives::multilinear::eq_sums(point, columns)` (`Multilinear_eq_sums`): a fresh vector of one element
  per column, `eqSums point columns` (`SplitEq::new`'s two tables, the pool's `fold_reduce`, their blocks freed).

Each takes `K` bytes of stack below its return address (`MallocKit.Stk K`), the pool's included. A column is a
16-byte header (pointer, length) of `K` words.
-/

namespace X86.Pilot.ConstraintsProveCallees

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.ConstraintsProveModel

@[expose] public section

/-- The `n` words at `p`. -/
def wordsV (d : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec 64) :=
  (List.range n).map fun t => word d (p + BitVec.ofNat 64 (8 * t))

/-- Column `c`'s header in a slice of headers at `p`: its words' pointer and length. -/
def colP (d : DataMem) (p : BitVec 64) (c : Nat) : BitVec 64 := word d (p + BitVec.ofNat 64 (16 * c))
def colN (d : DataMem) (p : BitVec 64) (c : Nat) : Nat := (word d (p + BitVec.ofNat 64 (16 * c + 8))).toNat

/-- The `n` columns whose headers are at `p`. -/
def colsV (d : DataMem) (p : BitVec 64) (n : Nat) : List (List (BitVec 64)) :=
  (List.range n).map fun c => wordsV d (colP d p c) (colN d p c)

section
variable [XHost] [AllocModel]

/-! ## `eq_table` -/

namespace EqTab

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def rOf (m : MachineData) : BitVec 64 := reg m .rsi
def kOf (m : MachineData) : Nat := (reg m .rdx).toNat

variable (K : Nat)

/-- **`eq_table(r)`'s precondition**: `k ≤ 40` coordinates at `r`; the output header and the coordinates data memory,
apart from each other, the registry and the stack; the image loaded (`G_SPILL`). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  k40 : kOf m ≤ 40
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W K m) (stack + K + 8)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rOf m) (16 * kOf m)
  rNw : NoWrap (rOf m) (16 * kOf m)
  rW : Apart (rOf m) (16 * kOf m) (W K m) (stack + K + 8)
  rG : Apart (rOf m) (16 * kOf m) base size
  rO : Apart (rOf m) (16 * kOf m) (outOf m) 24

/-- **`eq_table(r)`'s postcondition**: a vector of `2^k` elements, `eqTab r`, in a block fresh and added to the
registry; every other byte outside the header, the registry and the stack as it was; the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ lenAt m'.dmem (outOf m) = 2 ^ kOf m ∧
    vecV m'.dmem (outOf m) = eqTab (elV m.dmem (rOf m) (kOf m)) ∧
    Fresh m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    Adds m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end EqTab

/-! ## `eq_sums` -/

namespace EqSums

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def ptOf (m : MachineData) : BitVec 64 := reg m .rsi
def kOf (m : MachineData) : Nat := (reg m .rdx).toNat
def csOf (m : MachineData) : BitVec 64 := reg m .rcx
def ncOf (m : MachineData) : Nat := (reg m .r8).toNat

variable (K : Nat)

/-- **`eq_sums(point, columns)`'s precondition**: `k ≤ 40` coordinates, every column at least `2^k` words; the
output header, the point, the column headers and the columns data memory, the output apart from the rest, all apart
from the registry and the stack; the image loaded. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  k40 : kOf m ≤ 40
  len : ∀ c < ncOf m, 2 ^ kOf m ≤ colN m.dmem (csOf m) c
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W K m) (stack + K + 8)
  oG : Apart (outOf m) 24 base size
  /-- The inputs: the point, the headers, the columns' words read. -/
  inp : ∀ r ∈ (ptOf m, 16 * kOf m) :: (csOf m, 16 * ncOf m) ::
      (List.range (ncOf m)).map (fun c => (colP m.dmem (csOf m) c, 8 * colN m.dmem (csOf m) c)),
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 (W K m) (stack + K + 8) ∧ Apart r.1 r.2 base size ∧
      Apart r.1 r.2 (outOf m) 24

/-- **`eq_sums(point, columns)`'s postcondition**: a vector of one element per column, `eqSums point columns`, in a
block fresh and added to the registry; every other byte outside the header, the registry and the stack as it was;
the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ lenAt m'.dmem (outOf m) = ncOf m ∧
    vecV m'.dmem (outOf m) = eqSums (elV m.dmem (ptOf m) (kOf m)) (colsV m.dmem (csOf m) (ncOf m)) ∧
    Fresh m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    Adds m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end EqSums

end

end

end X86.Pilot.ConstraintsProveCallees
