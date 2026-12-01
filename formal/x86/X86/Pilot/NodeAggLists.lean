module

public import X86.Pilot.NodeAggKit3
public import X86.Pilot.NodeAggStepDa2

/-!
# `Node::__aggregate_with`: a child's claim lists (141), the interface

From the cut at 141 (`ILists`) walk `w141` reaches the call of `claim_lists(704, child)` (`AtCall`: the cut's facts and
the call's machine); back from it at 146 (`At146`) child `i`'s two vectors lie in the frame at 704 and 728 (`NewAt`:
`ListsAt`'s facts for one child); walk `w146` copies them into the lists' block, to 141 or past the last child to 174.
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- The frame words at 141. -/
def ws141 (m : MachineData) (B : BitVec 64) : List (Nat × BitVec 64) :=
  (32, rxH m) :: (48, rsH m) :: (80, outOf m) :: (384, reg m .rcx) :: (392, B) :: (400, 0) :: ws66 m

/-- **At `claim_lists`' call**: the cut state `st`'s facts (the lists' block at `B`), the call's machine `d` after
`w141` (its frame, RSP, the arguments, the registers it keeps). -/
structure AtCall (K : Nat) (m : MachineData) (i : Nat) (B : BitVec 64) (st : MachineState) (d : MachineData) :
    Prop where
  bd : Body K m st
  lt : i < nCh m
  f1 : SameOutside st.data.dmem d.dmem (InLim m [(0, 24, 32)])
  k1 : Kept st.data.dmem d.dmem
  sp : rspOf d = R0 m + BitVec.ofNat 64 24
  rdi : d.regs.get64 .rdi = fa m 704
  rsi : d.regs.get64 .rsi = chA m i
  df : d.df = st.data.df
  r13 : d.regs.get64 .r13 = B
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (48 * i)
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (48 * nCh m)
  r15 : d.regs.get64 .r15 = chA m i
  rbp : d.regs.get64 .rbp = fa m 704
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  ws : WordsAt st.data.dmem (G m) (ws141 m B)
  ne : (st.data.dmem.get? (fa m 6)).getD 0 = 1
  da : daFr m st.data.dmem = daRoot m
  blk : Blk m st.data.dmem B (48 * nCh m)
  ls : ListsAt m st.data.dmem B (nCh m) i

/-- **Child `i`'s two fresh vectors** in the frame at 704 and 728: capacity their length, holding the child's claims,
their blocks apart from `B`'s and the earlier lists' and from each other, none of their bytes data memory at the
entry. -/
structure NewAt (m : MachineData) (d : DataMem) (B : BitVec 64) (n i : Nat) : Prop where
  vec : ∀ v ∈ [fa m 704, fa m 728], VecAt d v 64 ∧ capAt d v = lenAt d v
  val : claimsV d (fa m 704) = (childOf m i).xmss ∧ claimsV d (fa m 728) = (childOf m i).sphincs
  sep : Sep ((B, 48 * n) :: (lBlks d B i ++ [blkR d (fa m 704) 64, blkR d (fa m 728) 64]))
  new : ∀ r ∈ [blkR d (fa m 704) 64, blkR d (fa m 728) 64], ∀ t < r.2,
    m.dmem.get? (r.1 + BitVec.ofNat 64 t) = none

/-- **Back from `claim_lists` (146).** -/
structure At146 (k K : Nat) (m : MachineData) (i : Nat) (B : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 146)
  bd : Body K m st
  lt : i < nCh m
  r13 : st.data.regs.get64 .r13 = B
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (48 * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * nCh m)
  r15 : st.data.regs.get64 .r15 = chA m i
  rbp : st.data.regs.get64 .rbp = fa m 704
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  ws : WordsAt st.data.dmem (G m) (ws141 m B)
  ne : (st.data.dmem.get? (fa m 6)).getD 0 = 1
  da : daFr m st.data.dmem = daRoot m
  blk : Blk m st.data.dmem B (48 * nCh m)
  ls : ListsAt m st.data.dmem B (nCh m) i
  nw : NewAt m st.data.dmem B (nCh m) i

omit [XHostV] [AllocModel] in
/-- Child `i`'s vectors' blocks are read-only ranges. -/
theorem roL_x {m : MachineData} {i : Nat} (hi : i < nCh m) : blkR m.dmem (chA m i) 64 ∈ roL m :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

omit [XHostV] [AllocModel] in
theorem roL_s {m : MachineData} {i : Nat} (hi : i < nCh m) : blkR m.dmem (chA m i + 24#64) 64 ∈ roL m :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

omit [XHostV] [AllocModel] in
theorem roL_c {m : MachineData} : (chP m, 160 * nCh m) ∈ roL m := by simp [roL]

end

end X86.Pilot.NodeAggStepLists
