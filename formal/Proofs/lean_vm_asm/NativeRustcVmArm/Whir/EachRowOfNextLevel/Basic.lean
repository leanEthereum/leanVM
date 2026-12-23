module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Exec
public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Model
public import NativeRustcVmArm.Whir.RowsMove
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Frame
public import NativeRustcVmArm.Transcript.FrameRun

/-! The 2240-byte frame retains the index and challenges' slice alongside the saved
registers. Only the leaf, lanes and three temporary slots are mutable within the body. -/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeVm.Model
open NativeRustcVm (Region EWAt WordAt)

@[expose] public section

abbrev F := frameBytes
abbrev N := eachRowNextStack
abbrev fb (m : MachineData) := NativeRustcVmArm.Transcript.frameBase m F
abbrev loc (m : MachineData) (o : Nat) := off (fb m) o
abbrev rg (m : MachineData) (r : XReg) := (m.regs.getXReg r).toBitVec
abbrev nr (m : MachineData) := m.regs.X2.toNat
abbrev leafAddr (m : MachineData) := loc m 40
abbrev laneAddr (m : MachineData) := loc m 552
abbrev foldAddr (m : MachineData) := loc m 2096
abbrev prodAddr (m : MachineData) := loc m 2120
abbrev queryAddr (m : MachineData) (j : Nat) := off m.regs.X1.toBitVec (8 * j)

def keptSlots : List (Nat × XReg) := [(16, .X0), (24, .X4), (32, .X5)] ++ slots

def outs (m : MachineData) : List Region := [⟨bat m, 24⟩, ⟨pow m, 24⟩]

abbrev FR (m0 d : MachineData) := Frame m0 F N keptSlots (outs m0) d
abbrev envAt (m0 d : MachineData) (rs : List (BitVec 64 × Nat) := []) :=
  EachRow.frameEnv m0 d F rs

structure Ptrs (m0 d : MachineData) : Prop where
  x21 : rg d .X21 = rg m0 .X3
  x24 : rg d .X24 = lam m0
  x25 : rg d .X25 = pow m0
  x28 : rg d .X28 = bat m0
  x29 : rg d .X29 = loc m0 2088

structure Acc (m0 d : MachineData) (b w : EW) : Prop where
  batAt : EWAt d.dmem (bat m0) b
  powAt : EWAt d.dmem (pow m0) w

structure Inv (rows : RowsW) (m0 : MachineData) (j : Nat) (d : MachineData) (b w : EW) : Prop where
  frame : FR m0 d
  ptrs : Ptrs m0 d
  x22 : rg d .X22 = queryAddr m0 j
  x27 : rg d .X27 = BitVec.ofNat 64 (8 * (nr m0 - j))
  lt : j < nr m0
  acc : Acc m0 d b w
  model : remaining rows m0 j (b, w) = remaining rows m0 0 (0, 1)

abbrev Done [Host] (rows : RowsW) (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ EachRowNextPost rows m0 st.data

abbrev Inputs (a : Region) (q : BitVec 64) (m0 : MachineData) : List Region :=
  [⟨lam m0, 24⟩, ⟨rg m0 .X6, 24⟩, ⟨rg m0 .X3, rowsBytes⟩, a, ⟨q, 8 * queryCap⟩,
    ⟨rg m0 .X1, 8 * nr m0⟩, ⟨rg m0 .X4, 24 * m0.regs.X5.toNat⟩]

structure Ctx (a : Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData) : Prop where
  stk : StackOk m0 N
  row : RowsAt m0.dmem (rg m0 .X3) a q rows
  rin : WhirIn m0 (rg m0 .X3) rowsBytes N
  ain : WhirIn m0 a.addr a.size N
  pin : WhirIn m0 q (8 * queryCap) N
  qin : WhirIn m0 (rg m0 .X1) (8 * nr m0) N
  alph : SliceOk m0 m0.regs.X4 m0.regs.X5 N
  env : WhirIn m0 (rg m0 .X6) 24 N
  bin : WhirIn m0 (bat m0) 24 N
  win : WhirIn m0 (pow m0) 24 N
  lin : WhirIn m0 (lam m0) 24 N
  bw : Apart (bat m0) 24 (pow m0) 24
  init : Acc m0 m0 0 1
  disj : ∀ o ∈ [bat m0, pow m0], ∀ r ∈ Inputs a q m0, Apart o 24 r.addr r.size

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 d d' : MachineData}

theorem ctx (h : EachRowNextPre a q rows m0) : Ctx a q rows m0 := by
  obtain ⟨⟨hs, hr, hri, ha, hp, hq, hal, he⟩, hb, hw, hl, hbw, h0, h1, hd⟩ := h
  exact ⟨hs, hr, hri, ha, hp, hq, hal, he, hb, hw, hl, hbw, ⟨h0, h1⟩, hd⟩

theorem frame_le : F ≤ N := by native_decide

theorem frame_nw (h : StackOk m0 N) : NoWrap (fb m0) F := (frame_ok h frame_le).2.1

theorem mapFrame (h : StackOk m0 N) (hk : Kept m0.dmem d.dmem) : Mapped d.dmem (fb m0) F :=
  fun i hi ↦ hk _ ((frame_ok h frame_le).1 i hi)

theorem frameApart (h : StackOk m0 N) {p : BitVec 64} {n : Nat} (ha : OffStack m0 p n N) :
    Apart p n (fb m0) F := NativeRustcVmArm.Transcript.apart_frame ha h.2.1 frame_le

theorem wfFrame (h : StackOk m0 N) (hk : Kept m0.dmem d.dmem) : (envAt m0 d).WF :=
  Env.wf_of ⟨⟨mapFrame h hk, frame_nw h⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem wfInput (h : StackOk m0 N) (f : FR m0 d) {p : BitVec 64} {n : Nat} (hin : WhirIn m0 p n N) :
    (envAt m0 d [(p, n)]).WF := EachRow.frameWf_arg f h frame_le hin

theorem frameMatch [Labels] (h : StackOk m0 N) (f : FR m0 d) : Match (envAt m0 d) frameS d :=
  EachRow.frameMatch f h frame_le (by native_decide)

theorem oneMatch [Labels] (h : StackOk m0 N) (f : FR m0 d) {p : BitVec 64} {n : Nat} {r : XReg}
    (hx : rg d r = p) :
    Match (envAt m0 d [(p, n)]) (init [(F, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]) d :=
  EachRow.frameMatch_arg f h frame_le (by native_decide) (by simpa using hx)

theorem queryLen (h : Ctx a q rows m0) : 8 * nr m0 ≤ 2 ^ 64 := by
  have hn := h.qin.1.2
  change (rg m0 .X1).toNat + 8 * nr m0 ≤ 2 ^ 64 at hn
  omega

theorem inputSame (h : Ctx a q rows m0) (f : FR m0 d) (r : Region) (hr : r ∈ Inputs a q m0)
    (hin : WhirIn m0 r.addr r.size N) : NativeRustcVm.Layout.Same m0.dmem d.dmem r.addr r.size := by
  refine f.get?_arg h.stk hin fun w hw ↦ ?_
  simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨NativeRustcVmArm.Transcript.Apart.symm' (h.disj _ (by left) r hr), h.bin.1.2⟩
  · exact ⟨NativeRustcVmArm.Transcript.Apart.symm' (h.disj _ (by right; left) r hr), h.win.1.2⟩

theorem rowsKeep (h : Ctx a q rows m0) (f : FR m0 d) : RowsAt d.dmem (rg m0 .X3) a q rows := by
  have hr := inputSame h f ⟨rg m0 .X3, rowsBytes⟩ (by simp [Inputs]) h.rin
  have ha := inputSame h f a (by simp [Inputs]) h.ain
  have hq := inputSame h f ⟨q, 8 * queryCap⟩ (by simp [Inputs]) h.pin
  refine Levels.rowsAt_move h.row (fun i hi v hv ↦ ?_) ha hq
  intro j hj
  rw [off_add, hr (8 * i + j) (by
    rw [length_wordBytes] at hj
    change 8 * i + j < 48
    omega)]
  change m0.dmem.get? (off (rg m0 .X3) (8 * i + j)) = _
  rw [← off_add]
  exact hv j hj

theorem savedBits (h : Saved d d') (r : XReg) (hr : calleeSaved r = true) : rg d' r = rg d r :=
  congrArg UInt64.toBitVec (h.1 r hr)

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
