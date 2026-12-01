module

public import X86.Auto.ViewSpec
public import X86.Auto.ViewVec
public import X86.Auto.ViewSlice
public import X86.Pilot.CovModel

/-!
# `Vec<usize>::dedup_by_key` for `sorted_firsts`: the contract as views

`order.dedup_by_key(|i| &claims[*i])` (`Dedup_by_afb84cc7`, `RDI` the `&mut Vec<usize>`'s header, `RSI` and `RDX` the
claims' base and count): each index is compared with the last one kept by the 64 bytes of its claim. `PreV`: the
frame (pushes and return slot), the header and the block owned, the claims read-only; every index below the count,
the indices distinct (the caller has it: `order_by_key`'s order is a permutation, `CovModel.orderByKey_nodup`).
`PostV`: only the pushes' slots, the items and
the length word written; the header is the vector of `dedup (eqK m) (L m)`, `CovModel.dedup` over the indices.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V

@[expose] public section

section
variable [XHostV] [AllocModel]

def hdrOf (m : MachineData) : BitVec 64 := reg m .rdi
def clOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def vp (m : MachineData) : BitVec 64 := ptrAt m.dmem (hdrOf m)
def vcap (m : MachineData) : Nat := capAt m.dmem (hdrOf m)
def vlen (m : MachineData) : Nat := lenAt m.dmem (hdrOf m)
/-- The pushes' slots, from RSP down. -/
def W (m : MachineData) : BitVec 64 := rspOf m - 24#64

/-- The owned cells: the frame with the return slot, the header, the block. -/
def own (m : MachineData) : List Rng := [(W m, 32), (hdrOf m, 24), (vp m, 8 * vcap m)]
/-- The claims. -/
def ro (m : MachineData) : List Rng := [(clOf m, 64 * nOf m)]
/-- The cells written before the return: the pushes' slots and the items. -/
def wrC (m : MachineData) : List Rng := [(W m, 24), (vp m, 8 * vlen m)]

/-- Item `i` of the vector, as an index. -/
def idx (m : MachineData) (i : Nat) : Nat := (word m.dmem (vp m + BitVec.ofNat 64 (8 * i))).toNat
/-- The 64 bytes of claim `a`. -/
def key (m : MachineData) (a : Nat) : List UInt8 := bytesOf m.dmem (clOf m + BitVec.ofNat 64 (64 * a)) 64
/-- Two indices with the same claim. -/
def eqK (m : MachineData) (a b : Nat) : Bool := key m a == key m b
/-- The vector's indices. -/
def L (m : MachineData) : List Nat := lst (idx m) (vlen m)
/-- **`dedup_by_key`**: the first of each run of equal claims, each compared with the last one kept. -/
def out (m : MachineData) : List Nat := CovModel.dedup (eqK m) (L m)

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : 24 ≤ (rspOf m).toNat
  nz : vp m ≠ 0
  le : vlen m ≤ vcap m
  n58 : nOf m < 2 ^ 58
  lt : ∀ i < vlen m, idx m i < nOf m
  nd : (L m).Nodup

/-- **The postcondition as views.** -/
def PostV (m m' : MachineData) : Prop :=
  PostN m m' (wrC m ++ [(hdrOf m + 16#64, 8)]) ∧
    VecV RustStd.Dec.word m'.dmem (hdrOf m) (vp m) (vcap m) (out m).length fun i => BitVec.ofNat 64 ((out m).getD i 0)

end

end

end X86.Auto.DedupBy
