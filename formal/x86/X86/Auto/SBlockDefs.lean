module

public import X86.Auto.ViewSpec
public import X86.Pilot.XmulXAt
public import X86.Pilot.XmulXAtF128
public import X86.Pilot.WhirRow8
public import X86.Pilot.Memcpy
public import X86.Pilot.Memset

/-!
# `Sequences::block` (`Block_6b0bc3d6`): the contract as views

`block(&self, m, j, h, out)` (RDI `self`: the tag, then the variant's words; RSI `m`, RDX `j`, RCX `h`, R8 `out`, 64
`F64`s): the block `h` of lane `2 m + j` (`Lanes`: copied from the lane's row, or zero past it), of `X F` for the
stack's lane `2 m` (`StackXf`: `x_at::<F64>` of each coefficient), or of its limb `j` for a folded `X F` (`FoldedXf`:
`x_at::<F128>` of each, limb `j`). `row(v, n, l)` is the `n` elements from `l n`, or the empty slice when the range is
reversed or past the end. `PreV`: the frame (`x_at::<F128>`'s window and the return slot), `self` (a region of the
cuts, never written) and `out` owned, the variant's cells and `CONSTANTS` read-only; the products of the row index
and the width below `2^60`, `j` at most one.
`PostV`: only the frame below the return slot and `out` written, each word the model's.
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.XmulXAt (T hAt xAt)
open X86.Pilot.XmulXAtF128 (xAt2)

@[expose] public section

section
variable [XHostV] [AllocModel]

def selfP (m : MachineData) : BitVec 64 := reg m .rdi
def mI (m : MachineData) : Nat := (reg m .rsi).toNat
def jI (m : MachineData) : Nat := (reg m .rdx).toNat
def hI (m : MachineData) : Nat := (reg m .rcx).toNat
def outP (m : MachineData) : BitVec 64 := reg m .r8
/-- The `self` words. -/
def sw (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (selfP m + BitVec.ofNat 64 (8 * i))
def tagN (m : MachineData) : Nat := (sw m 0).toNat
/-- `Lanes` and `StackXf`: the width `n`, the words and their count; `FoldedXf`: the `Folded`'s words. -/
def wP (m : MachineData) : BitVec 64 := sw m 2
def wN (m : MachineData) : Nat := (sw m 3).toNat
def fP (m : MachineData) : BitVec 64 := sw m 1
def fw (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (fP m + BitVec.ofNat 64 (8 * i))
def cP (m : MachineData) : BitVec 64 := fw m 1
def cN (m : MachineData) : Nat := (fw m 2).toNat

/-- The rows' width, the row index and the table's length by the variant. -/
def rowN (m : MachineData) : Nat := if tagN m ≤ 1 then (sw m 1).toNat else (fw m 4).toNat
def rowL (m : MachineData) : Nat := if tagN m = 0 then jI m + 2 * mI m else 2 * mI m
def rowLen (m : MachineData) : Nat := if tagN m ≤ 1 then wN m else cN m
def rowBase (m : MachineData) : BitVec 64 := if tagN m ≤ 1 then wP m else cP m
def esz (m : MachineData) : Nat := if tagN m ≤ 1 then 8 else 16
/-- `row`: past the end (or reversed), the empty slice. -/
def rowBad (m : MachineData) : Bool := decide (rowLen m < (rowL m + 1) * rowN m)
def rp (m : MachineData) : BitVec 64 :=
  if rowBad m then 8#64 else rowBase m + BitVec.ofNat 64 (esz m * (rowL m * rowN m))
def rl (m : MachineData) : Nat := if rowBad m then 0 else rowN m
/-- The `h`'s first coefficient. -/
def atN (m : MachineData) : Nat := 64 * hI m

/-- Word `i` of the output. -/
def outV (m : MachineData) (i : Nat) : BitVec 64 :=
  if tagN m = 0 then
    (if atN m + 64 ≤ rl m then word m.dmem (rp m + BitVec.ofNat 64 (8 * (atN m + i))) else 0)
  else if tagN m = 1 then xAt m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + i))
  else if jI m = 0 then (xAt2 m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + i))).1
  else (xAt2 m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + i))).2

def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 200

/-- The frame, `self` (a region of the cuts, never written), `out`. -/
def own (m : MachineData) : List Rng := [(W m, 208), (selfP m, 32), (outP m, 512)]
def shape (m : MachineData) : List Rng :=
  if tagN m ≤ 1 then [(wP m, 8 * wN m)] else [(fP m, 40), (cP m, 16 * cN m)]
def ro (m : MachineData) : List Rng := shape m ++ [(T, 1536)]

structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : 200 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  tag : tagN m ≤ 2
  nz : rowBase m ≠ 0
  lLt : rowL m < 2 ^ 60
  row : (rowL m + 1) * rowN m < 2 ^ 60
  hLt : hI m < 2 ^ 50
  j1 : jI m ≤ 1
  rowT : tagN m ≤ 1 → 0 < wN m → Apart (wP m) (8 * wN m) T 1536
  colT : 2 ≤ tagN m → 0 < cN m → Apart (cP m) (16 * cN m) T 1536

def PostV (m m' : MachineData) : Prop :=
  PostN m m' [(W m, 200), (outP m, 512)] ∧ ∀ i < 64, word m'.dmem (outP m + BitVec.ofNat 64 (8 * i)) = outV m i

/-- The `StackXf` variant. -/
structure PreV1 (m : MachineData) : Prop where
  v : PreV m
  t1 : tagN m = 1

end

end

end X86.Auto.SBlock
