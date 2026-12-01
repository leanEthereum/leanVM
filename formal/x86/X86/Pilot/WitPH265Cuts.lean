module

public import X86.Pilot.WitPH219A
public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym

/-!
# `Witness::prove`'s head: the chunks' slices and `eq_sums` (265 to 324), the cuts

`output_words` cuts the committed words into `2 ^ slot_log` chunks of `2 ^ n_log` words, their slices
(`&[F64]` headers, pointer and length) in a new block `p`, then calls `eq_sums`. `SB xs`: what the cuts keep
(`HK`, the transcript, `K209`, the word weights, the owned blocks, `xs` those allocated here). The cuts: `M280`
(the count checked, frame 416 written), `M281` (frame 120), `M287 p` (back from `malloc`), `L308 p t` (the loop's
head, `t` slices written), `M317 p` (all written).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)

@[expose] public section

/-- `2 ^ n_log`, a chunk's words, as a number. -/
def nv (m : MachineData) : Nat := 2 ^ (shapeOf m).nLog

/-- Slice `i`'s words: the pointer, the length. -/
def SlAt (m : MachineData) (d : DataMem) (p : BitVec 64) (i : Nat) : Prop :=
  word d (p + BitVec.ofNat 64 (16 * i)) = cmP m + BitVec.ofNat 64 (8 * nv m * i) ∧
    word d (p + BitVec.ofNat 64 (16 * i + 8)) = nn m

section
variable (C : Callees) (R : Rep C) [XHostV] [AllocModel]

/-- **What the slices' cuts keep**, `xs` the blocks allocated since 265. -/
structure SB (K : Nat) (m : MachineData) (seg rl : List V) (xs : List (BitVec 64 × Nat)) (st : MachineState) :
    Prop where
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K209 m seg rl st.data.dmem
  wws : OwnS m st.data.dmem (cnt m) (fw m st.data.dmem 128) (cnt m) (wwL m seg rl)
  ob : OwnB m st.data.dmem (old m st.data.dmem)
    (xs ++ [(fw m st.data.dmem 128, cn m * 16), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)])

/-- **Cut 280**, the count checked, `2 ^ slot_log` at 416. -/
structure M280 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 280)
  sb : SB C R K m seg rl [] st
  rbx : reg st.data .rbx = ilen m
  rcx : reg st.data .rcx = nn m
  rdx : reg st.data .rdx = cnt m
  r12 : reg st.data .r12 = cnt m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nv m * cn m)
  w416 : fw m st.data.dmem 416 = cnt m

/-- **Cut 281**, `2 ^ n_log` at 120. -/
structure M281 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 281)
  sb : SB C R K m seg rl [] st
  rbx : reg st.data .rbx = ilen m
  rdx : reg st.data .rdx = cnt m
  r12 : reg st.data .r12 = cnt m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nv m * cn m)
  w416 : fw m st.data.dmem 416 = cnt m
  w120 : fw m st.data.dmem 120 = nn m

/-- **Cut 287**, back from `malloc`: the slices' block in RAX. -/
structure M287 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 287)
  sb : SB C R K m seg rl [(p, cn m * 16)] st
  blk : NB m st.data.dmem p (cn m * 16)
  rax : reg st.data .rax = p
  r12 : reg st.data .r12 = cnt m
  r14 : reg st.data .r14 = cnt m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nv m * cn m)
  w416 : fw m st.data.dmem 416 = cnt m
  w120 : fw m st.data.dmem 120 = nn m

/-- **Cut 308 at turn `t`**, `t` slices written: RAX 8 past the next, RDX the next chunk, R15 the words left. -/
structure L308 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 308)
  sb : SB C R K m seg rl [(p, cn m * 16)] st
  blk : NB m st.data.dmem p (cn m * 16)
  w416 : fw m st.data.dmem 416 = cnt m
  w120 : fw m st.data.dmem 120 = nn m
  w424 : fw m st.data.dmem 424 = cnt m
  lt : t < cn m
  wr : ∀ i < t, SlAt m st.data.dmem p i
  rax : reg st.data .rax = p + BitVec.ofNat 64 (16 * t + 8)
  rbx : reg st.data .rbx = nn m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (nv m * 8)
  rdx : reg st.data .rdx = cmP m + BitVec.ofNat 64 (8 * nv m * t)
  r8 : reg st.data .r8 = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = cnt m
  r13 : reg st.data .r13 = p
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nv m * (cn m - t))

/-- **Cut 317**, every slice written. -/
structure M317 (K k : Nat) (m : MachineData) (seg rl : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 317)
  sb : SB C R K m seg rl [(p, cn m * 16)] st
  blk : NB m st.data.dmem p (cn m * 16)
  w416 : fw m st.data.dmem 416 = cnt m
  w120 : fw m st.data.dmem 120 = nn m
  w424 : fw m st.data.dmem 424 = cnt m
  wr : ∀ i < cn m, SlAt m st.data.dmem p i
  rbx : reg st.data .rbx = nn m
  r8 : reg st.data .r8 = BitVec.ofNat 64 (cn m)
  r12 : reg st.data .r12 = cnt m
  r13 : reg st.data .r13 = p

end

end

end X86.Pilot.WitPHead
