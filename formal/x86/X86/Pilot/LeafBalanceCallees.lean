module

public import X86.Pilot.LeafBalanceModel
public import X86.Pilot.StackOpenDefs

/-!
# `prove_balance`'s unproved callees: their contracts

`prove_balance` calls a function no proof covers yet; its contract is a hypothesis of its proof, stated here over
`LeafBalanceModel` (`eq_table`'s is `EqTab`'s, `LeafBalanceEqTab`; `Formula::new`'s is `FmNew`'s;
`product_sumcheck`'s is `PSumDefs`'):

- `EqSums`: `primitives::multilinear::eq_sums(point, columns)` (`Multilinear_eq_sums`): a fresh vector, `eqSumsV`.

It takes `K` bytes of stack below its return address (`MallocKit.Stk K`). A `Block` is read as `BlkAt` gives it.
-/

namespace X86.Pilot.LeafBalanceCallees

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.CoordModel
open X86.Pilot.StackOpenDefs (esAt wsAt vecE at')

@[expose] public section

/-! ## Values in memory -/

section
variable [XHostV] [AllocModel]

/-- The `i`th element's pair of words: `(word, word)` at `p + 16 i`. -/
def pairAt (d : DataMem) (p : BitVec 64) (i : Nat) : Nat × Nat :=
  ((word d (at' p (16 * i))).toNat, (word d (at' p (16 * i + 8))).toNat)

/-- **A `Block` at `a`** (80 bytes): `owner` (an `Option<usize>`, its tag byte at 0, the value at 8), `coords` (a
`Vec<Coord>` at 16: capacity, pointer, length), `kappa` at 64, `rows` at 72; the coordinates' bytes satisfy `Y`. -/
structure BlkAt (d : DataMem) (Y : BitVec 64 → Prop) (a : BitVec 64) (b : Blk) : Prop where
  owner : match b.owner with
    | none => (d.get? a).getD 0 = 0
    | some o => (d.get? a).getD 0 ≠ 0 ∧ (word d (at' a 8)).toNat = o
  nc : lenAt d (at' a 16) = b.coords.length
  csY : NoWrap (ptrAt d (at' a 16)) (32 * b.coords.length) ∧
    ∀ i < 32 * b.coords.length, Y (at' (ptrAt d (at' a 16)) i)
  cs : ∀ i (h : i < b.coords.length), CoordAt d Y (at' (ptrAt d (at' a 16)) (32 * i)) b.coords[i]
  kappa : (word d (at' a 64)).toNat = b.kappa
  rows : (word d (at' a 72)).toNat = b.rows

/-- The bytes a callee only reads: data memory, not wrapping, apart from its stack, the registry and `n` bytes at
`o` (its output). -/
def RdC (K : Nat) (m : MachineData) (o : BitVec 64) (n : Nat) (a : BitVec 64) (k : Nat) : Prop :=
  Mapped m.dmem a k ∧ NoWrap a k ∧ Apart a k (W K m) (stack + K + 8) ∧ Apart a k base size ∧ Apart a k o n

/-- An output's `n` bytes at `o`: data memory, not wrapping, apart from the stack and the registry. -/
def OutC (K : Nat) (m : MachineData) (o : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem o n ∧ NoWrap o n ∧ Apart o n (W K m) (stack + K + 8) ∧ Apart o n base size

/-- A fresh vector's block at `v` (`e`-byte elements) added to the registry. -/
def FreshV (d d' : DataMem) (v : BitVec 64) (e : Nat) : Prop :=
  Fresh d d' (ptrAt d' v) (blkAt d' v e) ∧ (blkAt d' v e ≠ 0 → Adds d d' (ptrAt d' v) (blkAt d' v e))

end

/-! ## `eq_sums` -/

namespace EqSums

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def pOf (m : MachineData) : BitVec 64 := reg m .rsi
def kOf (m : MachineData) : Nat := (reg m .rdx).toNat
def cP (m : MachineData) : BitVec 64 := reg m .rcx
def cN (m : MachineData) : Nat := (reg m .r8).toNat
/-- Column `i`: its header (pointer, length) at `cP + 16 i`. -/
def colP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (at' (cP m) (16 * i))
def colN (m : MachineData) (i : Nat) : Nat := (word m.dmem (at' (cP m) (16 * i + 8))).toNat
def colsOf (m : MachineData) : List (List (BitVec 64)) :=
  (List.range (cN m)).map fun i => wsAt m.dmem (colP m i) (colN m i)

section
variable [XHostV] [AllocModel] (K : Nat)

/-- **`eq_sums(point, columns)`'s precondition**: `k ≤ 40` coordinates, the column headers and the columns read
only, the output header, the image. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  k40 : kOf m ≤ 40
  out : OutC K m (outOf m) 24
  p : RdC K m (outOf m) 24 (pOf m) (16 * kOf m)
  hs : RdC K m (outOf m) 24 (cP m) (16 * cN m)
  cs : ∀ i < cN m, RdC K m (outOf m) 24 (colP m i) (8 * colN m i)

/-- **`eq_sums`' postcondition**: a vector of one sum per column, `eqSumsV`, in a fresh block. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ vecE m'.dmem (outOf m) = eqSumsV (esAt m.dmem (pOf m) (kOf m)) (colsOf m) ∧
    FreshV m.dmem m'.dmem (outOf m) 16 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end

end EqSums

end

end X86.Pilot.LeafBalanceCallees
