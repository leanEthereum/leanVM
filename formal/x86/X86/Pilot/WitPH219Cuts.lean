module

public import X86.Pilot.WitPH209
public import X86.Pilot.WitPHWalks219

/-!
# `Witness::prove`'s head: the word weights' copy (219 to 265), its cuts

`word_weights` copies every 64th entry of `slot_weights` (frame 8224) into a new block `p` of `2 ^ slot_log`
entries, then frees `slot_weights`. `CK p`: what the copy's cuts keep (`HK`, the transcript, `K209`, `slot_weights`,
the block, the owned blocks, RBX, R13 the count, R14, R15 `slot_weights`' pointer). The cuts: `M236` (back from
`malloc`), `M240` (the first entry copied), `L250 t` (the loop's head, `t` entries copied), `M259` (all copied).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)
open X86.Pilot.EqTableSerial (toV)

@[expose] public section

/-- `2 ^ slot_log`, the word weights' count, as a number. -/
def cn (m : MachineData) : Nat := 2 ^ (shapeOf m).slotLog

/-- The first claim's word weights. -/
def wwL (m : MachineData) (seg rl : List V) : List V := wordWeightsM (shapeOf m) (firstM (instOf m) seg rl)

/-- `slot_weights`' entries for the first claim. -/
def swOf (m : MachineData) (seg rl : List V) : List V := swL (shapeOf m) (firstM (instOf m) seg rl)

theorem swOf_length (m : MachineData) (seg rl : List V) : (swOf m seg rl).length = 64 * cn m := by
  simp [swOf, swL, cn]

theorem wwL_length (m : MachineData) (seg rl : List V) : (wwL m seg rl).length = cn m := by
  simp [wwL, wordWeightsM, cn]

/-- **A word weight** is `slot_weights`' entry 64 times its index. -/
theorem wwL_getD {m : MachineData} {seg rl : List V} {i : Nat} (hi : i < cn m) :
    (wwL m seg rl).getD i 0 = (swOf m seg rl).getD (64 * i) 0 := by
  unfold cn at hi
  simp only [wwL, swOf, wordWeightsM, swL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range (show 64 * i < 64 * 2 ^ (shapeOf m).slotLog by omega), Option.map_some, Option.getD_some]

section
variable [AllocModel]

/-- **A block of `n` bytes at `p` the call allocated**: nonzero, live, data memory, not wrapping, apart from the
registry. -/
structure NB (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  lv : live d p = some n
  map : Mapped d p n
  nw : NoWrap p n
  g : Apart p n base size
  fr : FreshB m p n

end

section
variable (C : Callees) (R : Rep C) [XHost] [AllocModel]

/-- **What the copy's cuts keep**, the new block at `p`. -/
structure CK (K : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (st : MachineState) : Prop where
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K209 m seg rl st.data.dmem
  sw : OwnV m st.data.dmem (ab m 8224) (swOf m seg rl)
  blk : NB m st.data.dmem p (cn m * 16)
  ob : OwnB m st.data.dmem (old m st.data.dmem)
    [(p, cn m * 16), vb st.data.dmem (ab m 8224), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)]
  rbx : reg st.data .rbx = ilen m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (cn m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 576460752303423488
  r15 : reg st.data .r15 = fw m st.data.dmem 8232

/-- **Cut 236**, back from `malloc`: the block in RAX, `slot_weights`' length in R12. -/
structure M236 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 236)
  ck : CK C R K m seg rl p st
  rax : reg st.data .rax = p
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * cn m)

/-- **Cut 240**, the first entry copied. -/
structure M240 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 240)
  ck : CK C R K m seg rl p st
  wr : ∀ i < 1, eAt st.data.dmem p i = (wwL m seg rl).getD i 0
  rax : reg st.data .rax = p
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * cn m)

/-- **Cut 250 at turn `t`**, `t` entries copied: RAX and RCX 8 past the next entries, RDX `t`, R12 the bytes left
less 16. -/
structure L250 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 250)
  ck : CK C R K m seg rl p st
  lo : 1 ≤ t
  lt : t < cn m
  wr : ∀ i < t, eAt st.data.dmem p i = (wwL m seg rl).getD i 0
  w128 : fw m st.data.dmem 128 = p
  rax : reg st.data .rax = p + BitVec.ofNat 64 (16 * t + 8)
  rcx : reg st.data .rcx = fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t + 8)
  rdx : reg st.data .rdx = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (1024 * (cn m - t) + 1008)

/-- **Cut 259**, every entry copied, the count in RDX. -/
structure M259 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 259)
  ck : CK C R K m seg rl p st
  wr : ∀ i < cn m, eAt st.data.dmem p i = (wwL m seg rl).getD i 0
  w128 : fw m st.data.dmem 128 = p
  rdx : reg st.data .rdx = BitVec.ofNat 64 (cn m)

end

end

end X86.Pilot.WitPHead
