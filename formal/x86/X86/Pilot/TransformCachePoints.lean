module

public import X86.Pilot.TransformCacheKit

/-!
# `transform_in_cache`, the points of a turn

Turn `j` of the loop splits the block's last `2 hJ` words, `c`, at layer `layer + j`, index `x`: the head (`Head`),
back from `twiddle` (`AtTw`), from `butterfly` (`AtBf`), from the recursive call (`AtRec`). Each keeps the words done
(`done`), what the rest of the model computes from `c` (`cur`), the caller's frame and the bytes written.
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

variable [XHostV]

structure Head (k : Nat) (m : MachineData) (j : Nat) (x : BitVec 64) (c : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 16)
  lt : j < rOf m
  rbx : st.data.regs.get64 .rbx = x
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (2 * hJ m j)
  rbp : st.data.regs.get64 .rbp = blkAt m (oJ m j)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (layOf m + j)
  r15 : st.data.regs.get64 .r15 = selfOf m
  rsp : rspOf st.data = Bm m + BitVec.ofNat 64 16
  cf : CallFrame m (Bm m) (ws m) st.data
  done : ∀ i < oJ m j, word st.data.dmem (blkAt m i) = T m i
  blk : ∀ i < 2 * hJ m j, word st.data.dmem (blkAt m (oJ m j + i)) = c i
  cur : ∀ i < 2 * hJ m j, T m (oJ m j + i) = tic (tw m) (nnOf m) (rOf m - j) (layOf m + j) x c i
  frame : SameOutside m.dmem st.data.dmem (Xm m)

structure AtTw (k : Nat) (m : MachineData) (j : Nat) (x : BitVec 64) (c : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 27)
  lt : j < rOf m
  rax : st.data.regs.get64 .rax = tw m (layOf m + j) x
  rbx : st.data.regs.get64 .rbx = x
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (hJ m j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (hJ m j)
  rbp : st.data.regs.get64 .rbp = blkAt m (oJ m j)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (layOf m + j)
  r15 : st.data.regs.get64 .r15 = selfOf m
  rsp : rspOf st.data = Bm m + BitVec.ofNat 64 16
  cf : CallFrame m (Bm m) (ws m) st.data
  bot : word st.data.dmem (Bm m + BitVec.ofNat 64 32) = blkAt m (oJ m j + hJ m j)
  done : ∀ i < oJ m j, word st.data.dmem (blkAt m i) = T m i
  blk : ∀ i < 2 * hJ m j, word st.data.dmem (blkAt m (oJ m j + i)) = c i
  cur : ∀ i < 2 * hJ m j, T m (oJ m j + i) = tic (tw m) (nnOf m) (rOf m - j) (layOf m + j) x c i
  frame : SameOutside m.dmem st.data.dmem (Xm m)

structure AtBf (k : Nat) (m : MachineData) (j : Nat) (x : BitVec 64) (c : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 34)
  lt : j < rOf m
  rbx : st.data.regs.get64 .rbx = x
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (hJ m j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (hJ m j)
  rbp : st.data.regs.get64 .rbp = blkAt m (oJ m j)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (layOf m + j)
  r15 : st.data.regs.get64 .r15 = selfOf m
  rsp : rspOf st.data = Bm m + BitVec.ofNat 64 16
  cf : CallFrame m (Bm m) (ws m) st.data
  bot : word st.data.dmem (Bm m + BitVec.ofNat 64 32) = blkAt m (oJ m j + hJ m j)
  done : ∀ i < oJ m j, word st.data.dmem (blkAt m i) = T m i
  top : ∀ i < hJ m j, word st.data.dmem (blkAt m (oJ m j + i)) =
    fwdU (c i) (c (i + hJ m j)) (tw m (layOf m + j) x)
  btm : ∀ i < hJ m j, word st.data.dmem (blkAt m (oJ m j + hJ m j + i)) =
    fwdV (c i) (c (i + hJ m j)) (tw m (layOf m + j) x)
  cur : ∀ i < 2 * hJ m j, T m (oJ m j + i) = tic (tw m) (nnOf m) (rOf m - j) (layOf m + j) x c i
  frame : SameOutside m.dmem st.data.dmem (Xm m)

structure AtRec (k : Nat) (m : MachineData) (j : Nat) (x : BitVec 64) (c : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 43)
  lt : j < rOf m
  rbx : st.data.regs.get64 .rbx = x
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nnOf m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (hJ m j)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (layOf m + j + 1)
  r15 : st.data.regs.get64 .r15 = selfOf m
  rsp : rspOf st.data = Bm m + BitVec.ofNat 64 16
  cf : CallFrame m (Bm m) (ws m) st.data
  bot : word st.data.dmem (Bm m + BitVec.ofNat 64 32) = blkAt m (oJ m j + hJ m j)
  done : ∀ i < oJ m j, word st.data.dmem (blkAt m i) = T m i
  top : ∀ i < hJ m j, word st.data.dmem (blkAt m (oJ m j + i)) = tic (tw m) (nnOf m) (rOf m - j - 1)
    (layOf m + j + 1) (x + x) (fun i => fwdU (c i) (c (i + hJ m j)) (tw m (layOf m + j) x)) i
  btm : ∀ i < hJ m j, word st.data.dmem (blkAt m (oJ m j + hJ m j + i)) =
    fwdV (c i) (c (i + hJ m j)) (tw m (layOf m + j) x)
  cur : ∀ i < 2 * hJ m j, T m (oJ m j + i) = tic (tw m) (nnOf m) (rOf m - j) (layOf m + j) x c i
  frame : SameOutside m.dmem st.data.dmem (Xm m)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The frame, mapped and not wrapping, at any point. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (Bm m) 96 ∧ NoWrap (Bm m) 96 := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact ⟨(hpre.kMap.shift (by omega)).of_kept hk, hpre.kNw.shift (by omega) (by omega)⟩

/-- A word of the block, outside the frame. -/
theorem blk_notIn {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < lenOf m) {o n : Nat} (hon : o + n ≤ 96) :
    ∀ j < 8, ¬InRange (Bm m + BitVec.ofNat 64 o) n (blkAt m i + BitVec.ofNat 64 j) := by
  intro j hj
  have k0 := hpre.kNw
  have b0 := hpre.bNw
  have bk := hpre.bk
  unfold NoWrap at k0 b0
  unfold Apart at bk
  unfold blkAt Bm
  range_omega

/-- A frame range is in what the function may write. -/
theorem frame_Xm {m : MachineData} (hpre : Pre m) {o n : Nat} (hon : o + n ≤ 88) (hn : 0 < n) {p : BitVec 64}
    (h : InRange (Bm m + BitVec.ofNat 64 o) n p) : Xm m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  refine .inr ?_
  unfold Bm at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact h.widen (by omega) (hpre.kNw.mono (by omega)) hn

end

end X86.Pilot.TransformCache
