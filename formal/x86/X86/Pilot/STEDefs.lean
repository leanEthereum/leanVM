module

public import X86.Pilot.ADCallees
public import X86.Pilot.STEWalks

/-!
# `Hints::extend`: the model, the contract

`extend(&mut self, other: &mut Hints)` (`crates/aggregation/src/hints.rs`): for each of `other`'s streams in order,
`self.stream(name).append(entries)`: the stream named so (a new empty one at the end if there is none, `Hints::stream`)
takes the entries' 24-byte headers (`grow_amortized` to room, `memcpy`), `other`'s stream is left empty. The binary
takes `other`'s streams as a slice: RSI its 48-byte entries, RDX their count; `o` is `other`'s header, a ghost of the
contract (RSI and RDX its pointer and length).

`hApp hs name es`: `es` appended to stream `name`, a new stream at the end if there is none; `hExt hs os`: `os`'s
streams appended in order.
-/

namespace X86.Pilot.STE

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.ADModel X86.Pilot.SampleVecModel

@[expose] public section

/-- `self.stream(name).append(es)`. -/
def hApp (hs : List Strm) (name : List UInt8) (es : List (List V)) : List Strm :=
  match hs.findIdx? (·.1 == name) with
  | some i => hs.modify i fun s => (s.1, s.2 ++ es)
  | none => hs ++ [(name, es)]

/-- **`Hints::extend`**: `os`'s streams appended in order. -/
def hExt (hs os : List Strm) : List Strm := os.foldl (fun acc s => hApp acc s.1 s.2) hs

/-- `other` after: each stream's entries moved out. -/
def hEmpty (os : List Strm) : List Strm := os.map fun s => (s.1, [])

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def opOf (m : MachineData) : BitVec 64 := reg m .rsi
def onOf (m : MachineData) : Nat := (reg m .rdx).toNat

variable [AllocModel] (K : Nat)

/-- **`Hints::extend`'s precondition**, `other`'s header at `o`: the hints at RDI are `hs`, at `o` are `os` (RSI and RDX
`o`'s pointer and length); both headers and both block lists pairwise apart, apart from the window and the registry;
the names short and the counts far from overflow. -/
structure Pre (o : BitVec 64) (hs os : List Strm) (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  self : HintsAt m.dmem (selfOf m) hs
  other : HintsAt m.dmem o os
  op : ptrAt m.dmem o = opOf m
  on : lenAt m.dmem o = onOf m
  sep : Sep ((selfOf m, 24) :: (o, 24) :: hBlksOf m.dmem (selfOf m) hs ++ hBlksOf m.dmem o os ++
    [(W K m, stack + K + 8), (base, size)])
  hMap : Mapped m.dmem (selfOf m) 24 ∧ NoWrap (selfOf m) 24
  oMap : Mapped m.dmem o 24 ∧ NoWrap o 24
  fit : hs.length + os.length < 2 ^ 32 ∧ (∀ s ∈ hs ++ os, s.1.length < 2 ^ 32) ∧
    (∀ s ∈ hs, s.2.length < 2 ^ 32) ∧ (∀ s ∈ os, s.2.length < 2 ^ 32) ∧
    (hs.map fun s => s.2.length).sum + (os.map fun s => s.2.length).sum < 2 ^ 32

/-- The blocks both hints own at `m`. -/
def oldBlks (o : BitVec 64) (hs os : List Strm) (m : MachineData) : List (BitVec 64 × Nat) :=
  hBlksOf m.dmem (selfOf m) hs ++ hBlksOf m.dmem o os

/-- **`Hints::extend`'s postcondition**: the hints at RDI are `hExt hs os`, at `o` are `os` emptied; both block lists
the old blocks' bytes or bytes that were not data memory, with both headers pairwise apart; every byte outside both
headers, the old blocks, the registry, the window and bytes not data memory as it was; data memory outside the old
blocks kept. -/
def Post (o : BitVec 64) (hs os : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (selfOf m) (hExt hs os) ∧ HintsAt m'.dmem o (hEmpty os) ∧
    Sep ((selfOf m, 24) :: (o, 24) :: hBlksOf m'.dmem (selfOf m) (hExt hs os) ++ hBlksOf m'.dmem o (hEmpty os)) ∧
    (∀ r ∈ hBlksOf m'.dmem (selfOf m) (hExt hs os) ++ hBlksOf m'.dmem o (hEmpty os), ∀ i < r.2,
      InAny (oldBlks o hs os m) (r.1 + BitVec.ofNat 64 i) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (selfOf m) 24 q ∨ InRange o 24 q ∨ InAny (oldBlks o hs os m) q ∨
      InRange base size q ∨ InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none) ∧
    SavedOut m m' (InAny (oldBlks o hs os m))

end

end X86.Pilot.STE
