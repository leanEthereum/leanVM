module

public import X86.Pilot.LayoutOfEntBnd5
public import X86.Pilot.LayoutOfFinE

/-!
# `cpu::layout::layout_of`: the entry's cuts

`boundary_blocks`' contract as the entry uses it (`BPost`: `Boundary.PostAp` with the result's buffer nonzero). One
side's result at a frame header (`BSide`: the model's blocks, the header, the four blocks owned, fresh at the entry,
pairwise apart). The cuts: back from `boundary_blocks(false)` (`B34`), back from `boundary_blocks(true)` (`B41`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

/-- `boundary_blocks`' label. -/
def bbL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu6layout15boundary_blocks"

section
variable [AllocModel] [XHostV]

/-- `boundary_blocks`' postcondition, its blocks pairwise apart, the result's buffer nonzero. -/
def BPost (m m' : MachineData) : Prop :=
  ∃ G : Nat → BitVec 64, Boundary.PostG m m' G ∧
    Boundary.blocks.Pairwise (fun p q => Apart (G p.1) p.2 (G q.1) q.2) ∧ G 28 ≠ 0

/-- **One side's boundary blocks** at the frame header `v`, ghosts `G`: the model's blocks, the header (capacity 3,
the blocks at `G 28`), the four blocks live, data memory, not wrapping, off the registry, fresh at the entry, pairwise
apart. -/
structure BSide (m : MachineData) (G : Nat → BitVec 64) (v : BitVec 64) (b : Bool) (d : DataMem) : Prop where
  blks : BlocksAt d (YB G) v (boundary b (lbOf m) (lmOf m) (fpcOf m))
  cap : capAt d v = 3
  ptr : PushKit.ptrAt d v = G 28
  len : lenAt d v = 3
  nz : G 28 ≠ 0
  own : ∀ q ∈ Boundary.blocks, live d (G q.1) = some q.2 ∧ Mapped d (G q.1) q.2 ∧ NoWrap (G q.1) q.2 ∧
    Apart (G q.1) q.2 base size ∧ ∀ i < q.2, m.dmem.get? (G q.1 + BitVec.ofNat 64 i) = none
  ap : Boundary.blocks.Pairwise fun p q => Apart (G p.1) p.2 (G q.1) q.2

/-- What the entry's cuts keep of the entry: the frame, the function's writes so far, the registry. -/
structure EK (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = F m
  cf : CallFrame m (F m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

/-- **Back from `boundary_blocks(false)`** (34). -/
structure B34 (k : Nat) (m : MachineData) (G : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 34)
  ek : EK m st
  fw : WordsAt st.data.dmem (F m) (fwsE m)
  push : BSide m G (F m + 272#64) false st.data.dmem
  rbx : reg st.data .rbx = lbOf m
  r14 : reg st.data .r14 = lmOf m
  r15 : reg st.data .r15 = 0

/-- **Back from `boundary_blocks(true)`** (41). -/
structure B41 (k : Nat) (m : MachineData) (G G' : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  ek : EK m st
  fw : WordsAt st.data.dmem (F m) (fws m)
  push : BSide m G (F m + 272#64) false st.data.dmem
  pull : BSide m G' (F m + 296#64) true st.data.dmem
  ap : ∀ q ∈ Boundary.blocks, ∀ q' ∈ Boundary.blocks, Apart (G q.1) q.2 (G' q'.1) q'.2
  r15 : reg st.data .r15 = 0

end

end

end X86.Pilot.LayoutOf
