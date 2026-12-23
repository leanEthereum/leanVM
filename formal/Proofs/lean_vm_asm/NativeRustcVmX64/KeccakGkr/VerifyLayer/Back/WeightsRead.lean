module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsMul

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm (EWAt WordAt ewOf)
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Arrays (ewAt_of_writes ewArg_xor)

@[expose] public section

abbrev laneVal (lp : Array EW) (i : Nat) := (laneEq lp).getD i 0
abbrev laneShift (lp : Array EW) (i delta : Nat) := laneVal lp (shiftedLane i delta)

structure LaneCarry (m : MachineData) (lp : Array EW) (i : Nat) (d : MachineData) : Prop where
  ptr : reg d .r13 = off (wScratch m) (1536 * i)
  lo : reg d .r15 = (laneVal lp i).c0.toBitVec
  mid : WordAt d.dmem (off (wBase m) 96) (laneVal lp i).c1
  hi : WordAt d.dmem (off (wBase m) 40) (laneVal lp i).c2
  laneIdx : WordAt d.dmem (off (wBase m) 48) i.toUInt64
  count : WordAt d.dmem (off (wBase m) 56) (1600 - 64 * i).toUInt64

structure LaneFirst (m : MachineData) (lp : Array EW) (b : EW) (i : Nat) (d : MachineData) : Prop where
  carry : LaneCarry m lp i d
  tmp : reg d .r14 = off (wBase m) 16
  beta : reg d .rbx = off (wBase m) 552
  fst : EWAt d.dmem (off (wBase m) 16) (b * laneShift lp i 3)
  row0 : reg d .rbp = (laneShift lp i 4).c0.toBitVec
  row1 : reg d .r12 = (laneShift lp i 4).c1.toBitVec
  row2 : WordAt d.dmem (off (wBase m) 104) (laneShift lp i 4).c2

def laneTerm (lp : Array EW) (b : EW) (i : Nat) : EW :=
  b * (laneShift lp i 4 + b * laneShift lp i 3)

end

public section

variable [Host] {m : MachineData} {k : Nat} {lp : Array EW} {b : EW} {before : DataMem}

private theorem lane66 (hp : Placed code k) (g : Geo m) (hS : StackOk m verifyLayerStack)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hIn : WInputs m lp b before) (i : Fin 25) {d : MachineData}
    (h : WRun m before lp b (64 * i.val) d) (hhd : LaneHead m d i.val) {R : MachineState → Prop}
    (cont : ∀ d', WRun m before lp b (64 * i.val) d' → LaneFirst m lp b i d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b67Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b66Offset)⟩ := by
  obtain ⟨he, hmid, hw, hr, hW, hmiss64⟩ := lane_cert i
  let ret := (Host.addrOf (k + b66Offset + b66.length)).toBitVec
  have hm : Match (wEnv m d ret) (laneS i) d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.body.rsp, hhd.lane, hhd.count, trivial⟩ trivial trivial trivial
  refine weights_local_block g hS h.body (blk hp b66_in_code (by simp [b66])) he (fun _ _ ↦ rfl)
    hm hmid hw fun st hs hpc hb hloc hmap hfr ↦ ?_
  have get : ∀ {r : Reg64} {v : Sym}, (r,v) ∈ [(.rdi, .reg .r14), (.rsi, .ptr 0 552),
      (.rdx, .ptr 0 (laneSlot (shiftedLane i 3))), (.rbx, .ptr 0 552), (.r14, .reg .r14),
      (.r13, .reg .r13), (.r15, wLoad (laneSlot i)), (.rbp, wLoad (laneSlot (shiftedLane i 4))),
      (.r12, wLoad (laneSlot (shiftedLane i 4) + 8))] → reg st.data r = v.eval (wEnv m d ret) :=
    fun hx ↦ hs.regs _ _ (hr _ hx)
  have hd : reg st.data .rdi = off (wBase m) 16 := (get (v := .reg .r14) (by simp)).trans hhd.tmp
  have hx : reg st.data .rsi = off (wBase m) 552 := get (v := .ptr 0 552) (by simp)
  have hy : reg st.data .rdx = off (wBase m) (laneSlot (shiftedLane i 3)) := by
    have hh := get (r := .rdx) (v := .ptr 0 (laneSlot (shiftedLane i 3))) (by simp)
    exact hh.trans (congrArg (wBase m + ·) (BitVec.ofInt_natCast 64 _))
  have hi := i.isLt
  have h3 := shiftedLane_lt hi 3
  have h4 := shiftedLane_lt hi 4
  have hbeta := (wLocal_frame g hloc (o := 552) (n := 24) (by native_decide) (by native_decide)).bytes (h.beta g hIn)
    (by rw [NativeRustcVm.length_ewBytes])
  have h3at := (wLocal_frame g hloc (o := laneSlot (shiftedLane i 3)) (n := 24)
    (by unfold laneSlot; omega) (by unfold laneSlot; omega)).bytes (h.lane g hIn (i := shiftedLane i 3) (by omega))
    (by rw [NativeRustcVm.length_ewBytes])
  obtain ⟨ha0, ha1, ha2⟩ := wReadEW (ret := ret) (h.lane g hIn (i := i) (by omega))
  obtain ⟨hf0, hf1, hf2⟩ := wReadEW (ret := ret) (h.lane g hIn (i := shiftedLane i 4) (by omega))
  refine weights_call_mul g hS hmul hb hpc hd (.inl rfl) (hx ▸ local_operand (by native_decide) (by native_decide))
    (hy ▸ local_operand (by unfold laneSlot; omega) (by unfold laneSlot; omega))
    fun st' hpc' hb' hv hsv hloc' hfr' ↦ ?_
  rw [hx, hy, NativeRustcVm.ewOf_of_ewAt hbeta, NativeRustcVm.ewOf_of_ewAt h3at] at hv
  have keep : ∀ q, 40 ≤ q → q + 8 ≤ 3928 → FrSame m st.data.dmem st'.data.dmem q 8 :=
    fun q hq hq' ↦ hfr' q 8 (by omega) hq' (.inr (by omega))
  have hw64 := (hfr 64 8 (by native_decide) hmiss64).trans (keep 64 (by native_decide) (by native_decide))
  have h' := h.localStep g hb' (fun p hp ↦ (hloc' _ hp).trans (hloc _ hp))
    (fun p hp ↦ hsv.2 _ (hmap _ hp)) hw64 (by omega)
  have sav : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r := fun r hr ↦ hsv.1 r hr
  have mid := wStore hs (o := 96) (hW (96, wLoad (laneSlot i + 8)) (by simp)) (by native_decide) ha1
  have high := wStore hs (o := 40) (hW (40, wLoad (laneSlot i + 16)) (by simp)) (by native_decide) ha2
  have laneIdx : WordAt st.data.dmem (off (wBase m) 48) i.val.toUInt64 :=
    wStore hs (hW (48, .lit i.val) (by simp)) (by native_decide) rfl
  have count : WordAt st.data.dmem (off (wBase m) 56) (1600 - 64 * i.val).toUInt64 :=
    wStore hs (hW (56, .lit (1600 - 64 * i.val)) (by simp)) (by native_decide) rfl
  have hi4 := wStore hs (o := 104) (hW (104, wLoad (laneSlot (shiftedLane i 4) + 16)) (by simp)) (by native_decide) hf2
  have hpos : st'.pc = Host.addrOf (k + b67Offset) := by
    simpa only [Nat.add_assoc, show b66Offset + b66.length = b67Offset from rfl] using hpc'
  have hh := cont st'.data h' ⟨⟨(sav .r13 rfl).trans ((get (v := .reg .r13) (by simp)).trans hhd.dst),
    (sav .r15 rfl).trans ((get (v := wLoad (laneSlot i)) (by simp)).trans ha0),
    (keep 96 (by native_decide) (by native_decide)).word mid (by native_decide),
    (keep 40 (by native_decide) (by native_decide)).word high (by native_decide),
    (keep 48 (by native_decide) (by native_decide)).word laneIdx (by native_decide),
    (keep 56 (by native_decide) (by native_decide)).word count (by native_decide)⟩,
    (sav .r14 rfl).trans ((get (v := .reg .r14) (by simp)).trans hhd.tmp),
    (sav .rbx rfl).trans (get (v := .ptr 0 552) (by simp)), hv,
    (sav .rbp rfl).trans ((get (v := wLoad (laneSlot (shiftedLane i 4))) (by simp)).trans hf0),
    (sav .r12 rfl).trans ((get (v := wLoad (laneSlot (shiftedLane i 4) + 8)) (by simp)).trans hf1),
    (keep 104 (by native_decide) (by native_decide)).word hi4 (by native_decide)⟩
  simpa only [← hpos] using hh

private theorem lane67 (hp : Placed code k) (g : Geo m) (hS : StackOk m verifyLayerStack)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hIn : WInputs m lp b before) {i : Nat} (hi : i < 25) {d : MachineData}
    (h : WRun m before lp b (64 * i) d) (hF : LaneFirst m lp b i d) {R : MachineState → Prop}
    (cont : ∀ d', WRun m before lp b (64 * i) d' → LaneCarry m lp i d' →
      EWAt d'.dmem (off (wBase m) 16) (laneTerm lp b i) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b68Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b67Offset)⟩ := by
  let ret := (Host.addrOf (k + b67Offset + b67.length)).toBitVec
  have hm : Match (wEnv m d ret) bodyS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ trivial trivial trivial
  refine weights_local_block g hS h.body (o := 0) (blk hp b67_in_code (by simp [b67])) e67 (fun _ _ ↦ rfl)
    hm (by native_decide) (by native_decide) fun st hs hpc hb hloc hmap hfr ↦ ?_
  have hd : reg st.data .rdi = off (wBase m) 16 := (hs.regs .rdi (.reg .r14) rfl).trans hF.tmp
  have hx : reg st.data .rsi = off (wBase m) 552 := (hs.regs .rsi (.reg .rbx) rfl).trans hF.beta
  have hy : reg st.data .rdx = off (wBase m) 72 := hs.regs .rdx (.ptr 0 72) rfl
  have hbeta := (wLocal_frame g hloc (o := 552) (n := 24) (by native_decide) (by native_decide)).bytes (h.beta g hIn)
    (by rw [NativeRustcVm.length_ewBytes])
  obtain ⟨hf0, hf1, hf2⟩ := wReadEW (ret := ret) hF.fst
  have h4z : ewArg
      ((wXor (.reg .rbp) (wLoad 16)).eval (wEnv m d ret))
      ((wXor (.reg .r12) (wLoad 24)).eval (wEnv m d ret))
      ((wXor (wLoad 104) (wLoad 32)).eval (wEnv m d ret)) = laneShift lp i 4 + b * laneShift lp i 3 := by
    have hf4 := wRead (ret := ret) hF.row2
    simp only [wXor, Sym.eval, NativeRustcVmX64.Arrays.xor_eval]
    change ewArg (reg d .rbp ^^^ (wEnv m d ret).load 0 16 8)
      (reg d .r12 ^^^ (wEnv m d ret).load 0 24 8)
      ((wEnv m d ret).load 0 104 8 ^^^ (wEnv m d ret).load 0 32 8) = _
    rw [hF.row0, hF.row1, show (wEnv m d ret).load 0 104 8 = _ from hf4,
      show (wEnv m d ret).load 0 16 8 = _ from hf0, show (wEnv m d ret).load 0 24 8 = _ from hf1,
      show (wEnv m d ret).load 0 32 8 = _ from hf2, ewArg_xor]
    rfl
  have hsum : EWAt st.data.dmem (off (wBase m) 72) (laneShift lp i 4 + b * laneShift lp i 3) := by
    rw [← h4z]
    exact ewAt_of_writes hs (r := 0) (o := 72) rfl (by native_decide) (by native_decide)
      (by native_decide) (by native_decide)
  refine weights_call_mul g hS hmul hb hpc hd (.inl rfl) (hx ▸ local_operand (by native_decide) (by native_decide))
    (hy ▸ local_operand (by native_decide) (by native_decide)) fun st' hpc' hb' hv hsv hloc' hfr' ↦ ?_
  rw [hx, hy, NativeRustcVm.ewOf_of_ewAt hbeta, NativeRustcVm.ewOf_of_ewAt hsum] at hv
  have keep : ∀ q ∈ ([40, 48, 56, 64, 96] : List Nat), FrSame m d.dmem st'.data.dmem q 8 := by
    intro q hq
    have hbd : 8 ≤ q ∧ q + 8 ≤ 3928 ∧ (q + 8 ≤ 16 ∨ 40 ≤ q) :=
      (show ∀ x ∈ [40,48,56,64,96], 8 ≤ x ∧ x + 8 ≤ 3928 ∧ (x + 8 ≤ 16 ∨ 40 ≤ x) from by native_decide) q hq
    have hk : ∀ x ∈ [40,48,56,64,96], missB x 8 (NativeRustcVmX64.Arrays.after b67 bodyS) = true := by
      rw [NativeRustcVmX64.Arrays.after_eq e67]
      native_decide
    exact (hfr q 8 hbd.2.1 (by simpa only [NativeRustcVmX64.Arrays.after_eq e67] using hk q hq)).trans
      (hfr' q 8 hbd.1 hbd.2.1 hbd.2.2)
  have h' := h.localStep g hb' (fun p hp ↦ (hloc' _ hp).trans (hloc _ hp))
    (fun p hp ↦ hsv.2 _ (hmap _ hp)) (keep 64 (by simp)) (by omega)
  have hpos : st'.pc = Host.addrOf (k + b68Offset) := by
    simpa only [Nat.add_assoc, show b67Offset + b67.length = b68Offset from rfl] using hpc'
  have hh := cont st'.data h' ⟨(hsv.1 .r13 rfl).trans ((hs.regs .r13 (.reg .r13) rfl).trans hF.carry.ptr),
    (hsv.1 .r15 rfl).trans ((hs.regs .r15 (.reg .r15) rfl).trans hF.carry.lo),
    (keep 96 (by simp)).word hF.carry.mid (by native_decide),
    (keep 40 (by simp)).word hF.carry.hi (by native_decide),
    (keep 48 (by simp)).word hF.carry.laneIdx (by native_decide),
    (keep 56 (by simp)).word hF.carry.count (by native_decide)⟩ hv
  simpa only [← hpos] using hh

theorem weights_lane (hp : Placed code k) (g : Geo m) (hS : StackOk m verifyLayerStack)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hIn : WInputs m lp b before) (i : Fin 25) {d : MachineData}
    (h : WRun m before lp b (64 * i.val) d) (hHd : LaneHead m d i.val) {R : MachineState → Prop}
    (cont : ∀ d', WRun m before lp b (64 * i.val) d' → SliceHead m d' i.val 0 (laneFactor lp b i.val) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b69Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b66Offset)⟩ := by
  refine lane66 hp g hS hmul hIn i h hHd fun d₁ h₁ hA ↦ ?_
  refine lane67 hp g hS hmul hIn i.isLt h₁ hA fun d₂ h₂ hB ht ↦ ?_
  have hm : Match (wEnv m d₂) bodyS d₂ :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h₂.body.rsp, trivial⟩ trivial trivial trivial
  refine weights_local_block g hS h₂.body (o := 8) (blk hp b68_in_code (by simp [b68])) e68 (by intro l h; cases h)
    hm (by native_decide) (by native_decide) fun st hs hpc hb hloc hmap hfr ↦ ?_
  have he := h₂.localStep g hb hloc hmap (hfr 64 8 (by native_decide) (by native_decide)) (by have := i.isLt; omega)
  obtain ⟨he0, he1, he2⟩ := wReadEW (ret := 0) ht
  have hl : ewArg (reg st.data .r15) (reg st.data .r12) (reg st.data .r14) = laneFactor lp b i := by
    change ewArg (st.data.regs.get64 .r15) (st.data.regs.get64 .r12) (st.data.regs.get64 .r14) = _
    rw [hs.regs .r15 _ rfl, hs.regs .r12 _ rfl, hs.regs .r14 _ rfl]
    simp only [Sym.eval, NativeRustcVmX64.Arrays.xor_eval]
    change ewArg (reg d₂ .r15 ^^^ (wEnv m d₂).load 0 16 8)
      ((wEnv m d₂).load 0 96 8 ^^^ (wEnv m d₂).load 0 24 8)
      ((wEnv m d₂).load 0 40 8 ^^^ (wEnv m d₂).load 0 32 8) = _
    rw [hB.lo, show (wEnv m d₂).load 0 96 8 = _ from wRead hB.mid,
      show (wEnv m d₂).load 0 40 8 = _ from wRead hB.hi,
      show (wEnv m d₂).load 0 16 8 = _ from he0, show (wEnv m d₂).load 0 24 8 = _ from he1,
      show (wEnv m d₂).load 0 32 8 = _ from he2, ewArg_xor]
    rfl
  have hpos : st.pc = Host.addrOf (k + b69Offset) := by
    simpa only [PcOk, Nat.add_assoc, show b68Offset + b68.length = b69Offset from rfl] using hpc
  have hrbx : reg st.data .rbx = zScratch m := (hs.regs .rbx (wLoad 64) rfl).trans
    ((wRead h₂.zptr).trans (UInt64.toBitVec_ofBitVec _))
  have hh := cont st.data he ⟨(hs.regs .r13 (.reg .r13) rfl).trans hB.ptr, hrbx,
    hs.regs .rbp (.lit 0) rfl, hl, (hfr 48 8 (by native_decide) (by native_decide)).word hB.laneIdx (by native_decide),
    (hfr 56 8 (by native_decide) (by native_decide)).word hB.count (by native_decide)⟩
  simpa only [← hpos] using hh

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
