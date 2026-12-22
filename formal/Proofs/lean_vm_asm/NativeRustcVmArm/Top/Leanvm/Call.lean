module

public import NativeRustcVmArm.Top.Leanvm.VPre

/-! The wrapper's 48-byte frame, call to `verify`, and epilogue. -/

namespace NativeRustcVmArm.Top.Leanvm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LeanvmVerify NativeVm
open NativeRustcVm (InAny WordAt WordsAt Region)
open NativeRustcVm.Top (Checks workAreaBytes)

set_option linter.concreteInstances false

private theorem frameWF {m st : MachineData} (hs : StackOk m leanvmVerifyStack)
    (hk : Kept m.dmem st.dmem) : (Env.ofMachine st [(frameOf m, 48)]).WF := by
  refine Env.wf_of ⟨⟨Mapped.kept (frame_mapped hs) hk, ?_⟩, trivial⟩ (by simp)
  exact (frame_end hs).trans_le (Nat.le_of_lt m.regs.SP.toBitVec.isLt)

private theorem frameRegions {m : MachineData} (hs : StackOk m leanvmVerifyStack) :
    RegionsOk [(48, true)] [(frameOf m, 48)] := by
  have hf := frame_end hs
  have ha : m.regs.SP.toBitVec.toNat % 16 = 0 := hs.1
  exact ⟨rfl, fun _ ↦ by omega, trivial⟩

private theorem frameTop (m : MachineData) : m.regs.SP.toBitVec = frameOf m + BitVec.ofInt 64 48 := by
  rw [frameOf, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, BitVec.sub_add_cancel]

private theorem xreg [Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    {r : XReg} {v : Sym} (h : Match (Env.ofMachine m rs) S st)
    (hs : S.reg r = some v) : (st.regs.getXReg r).toBitVec = v.eval (Env.ofMachine m rs) :=
  h.regs r _ hs

private theorem callState [Labels] {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {m st dst : MachineData} (hs : StackOk m leanvmVerifyStack)
    (hr : Ready a bytes words pub m st) (hx30 : st.regs.X30 = m.regs.X30)
    (hm : Match (Env.ofMachine st [(frameOf m, 48)]) (after b12 allocS) dst) :
    CallState a bytes words pub m dst := by
  have hwf := frameWF hs hr.saved.2.2
  have hF := frame_end hs
  have hS := stack_end hs
  have hsize := stack_size
  have wr : ∀ {o r}, (o, r) ∈ pubWords → o + 8 ≤ 48 → ∀ {w : UInt64}, st.regs.getXReg r = w →
      WordAt dst.dmem (frameOf m + BitVec.ofNat 64 o) w := by
    intro o r hp ho w hw
    unfold WordAt
    rw [wordBytes_byteOf, ← hw]
    exact hm.bytesAt_write (r := 0) rfl ho (b12_pub (o, r) hp)
  have hf : SlotsAt dst.dmem (frameOf m) m slots := by
    intro p hp
    have he : p = (32, .X30) := by simpa [slots] using hp
    subst p
    have hw := hm.bytesAt_write (r := 0) rfl (show 32 + 8 ≤ 48 by native_decide) (b12_slots _ hp)
    change st.regs.getXReg .X30 = m.regs.getXReg .X30 at hx30
    simpa only [Sym.eval, Env.ofMachine, hx30] using hw
  have hkeep : ∀ r, calleeSaved r = true → (after b12 allocS).reg r = some (.reg r) := by
    intro r hr
    cases r <;> first | rfl | contradiction
  have hbody : Body m 48 slots (InStack m leanvmVerifyStack) dst := by
    refine ⟨?_, hf, fun r hcal _ ↦ (UInt64.toBitVec_inj.mp (xreg hm (hkeep r hcal))).trans
      (hr.saved.1 r hcal), fun q hq ↦ ?_, hr.mem ▸ hm.kept hwf⟩
    · have hsp := hm.sp
      change dst.regs.SP.toBitVec = frameOf m + BitVec.ofInt 64 0 at hsp
      change dst.regs.SP.toBitVec = frameOf m
      simpa only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hsp
    · rw [← hr.mem]
      refine hm.sameOutside hwf q fun hW ↦ hq ?_
      have hn := written_sub (r := 0) (lo := 0) (hi := 48) rfl
        (fun w hw ↦ ⟨(b12_mem w hw).1, Nat.zero_le _, (b12_mem w hw).2⟩) hW
      have hb := stack_nat hs
      unfold InStack
      omega
  have copied : ∀ r, (after b12 allocS).reg r = some (.reg r) →
      dst.regs.getXReg r = st.regs.getXReg r := fun r h ↦ UInt64.toBitVec_inj.mp (xreg hm h)
  refine ⟨hbody, (copied .X0 rfl).trans hr.program, (copied .X1 rfl).trans hr.count, ?_,
    (copied .X3 rfl).trans hr.proof, (copied .X4 rfl).trans hr.length,
    (copied .X5 rfl).trans hr.work, ?_⟩
  · have h2 := xreg hm (r := .X2) (v := .ptr 0 0) rfl
    change dst.regs.X2.toBitVec = frameOf m + BitVec.ofInt 64 0 at h2
    simpa only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using h2
  · refine NativeRustcVm.wordsAt_iff.mpr fun i hi ↦ ?_
    have hi4 : i < 4 := by simpa using hi
    interval_cases i
    · exact wr (r := .X9) (by simp [pubWords]) (by native_decide) hr.pub0
    · exact wr (r := .X10) (by simp [pubWords]) (by native_decide) hr.pub1
    · exact wr (r := .X11) (by simp [pubWords]) (by native_decide) hr.pub2
    · exact wr (r := .X12) (by simp [pubWords]) (by native_decide) hr.pub3

private theorem stackWrites {a : Entry.Areas} {m : MachineData} (hs : StackOk m leanvmVerifyStack) {q : BitVec 64}
    (hq : InStack m leanvmVerifyStack q) :
    InAny [⟨a.work.toBitVec, workAreaBytes⟩, stackR m leanvmVerifyStack] q :=
  ⟨stackR m leanvmVerifyStack, List.mem_cons_of_mem _ List.mem_cons_self, (inRange_below hs.2.1).2 hq⟩

private theorem afterVerify [Labels] {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {m st dst : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m)
    (hchk : Checks a bytes.length words.length)
    (hc : CallState a bytes words pub m st) (hpost : VerifyPost bytes st dst) :
    Body m 48 slots (InAny [⟨a.work.toBitVec, workAreaBytes⟩, stackR m leanvmVerifyStack]) dst := by
  have hs := hpre.1
  have hF := frame_end hs
  have hS := stack_end hs
  have hsb := stack_nat hs
  have hV := callee_nat hs hc.body.sp
  have hv : leanvmVerifyStack = verifyStack + 48 := by simp [leanvmVerifyStack, Nat.add_comm]
  have hW := offStack_work hpre hchk.1
  have wN : NativeRustcVm.NoWrap a.work.toBitVec workAreaBytes :=
    NativeRustcVm.noWrap_of_fits (hpre.2.2.1.checked hchk.1 hchk.2).fitWork
  have hk : SlotsIn slots 32 48 := by simp [SlotsIn, slots]
  apply (hc.body.mono (fun _ hp ↦ stackWrites hs hp)).call hk
    (by have h := hs.2.1; rw [stack_size] at h; exact Nat.le_trans (by decide : 48 ≤ 19248) h)
    hpost.2.1 hpost.2.2
  intro q hq
  rw [hc.work] at hq
  simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false] at hq
  rcases hq with hq | hq
  · refine ⟨⟨_, List.mem_cons_self, hq⟩, ?_⟩
    change NativeRustcVm.InRange a.work.toBitVec workAreaBytes q at hq
    have hq' := (NativeRustcVm.inRange_iff wN).1 hq
    unfold NativeRustcVm.Apart at hW
    omega
  · change NativeRustcVm.InRange (stackBelow st verifyStack) verifyStack q at hq
    have hn : NativeRustcVm.NoWrap (stackBelow st verifyStack) verifyStack := by
      unfold NativeRustcVm.NoWrap
      have := m.regs.SP.toBitVec.isLt
      omega
    have hq' := (NativeRustcVm.inRange_iff hn).1 hq
    exact ⟨stackWrites hs (by unfold InStack; omega), by omega⟩

private theorem modelLong {words : List UInt64} (h : 5 ≤ words.length) (pub : Vector UInt64 4)
    (bytes : List UInt8) : Model.verify words pub bytes = Model.verifyProgram ⟨words.toArray⟩ pub bytes := by
  simp [Model.verify, Model.Program.new, Model.programHeader, h]

private theorem trunc_okWord (b : Bool) :
    UnOp.apply .trunc .W32 (okWord b).toBitVec = (okWord b).toBitVec := by cases b <;> rfl

variable [Host] {k : Nat}

/-- Allocate the frame, run the real `verify` call, and restore the caller's SP and X30. -/
public theorem callVerify (hp : Placed code k)
    (hver : ∀ a bytes, Spec (Labels.label NativeRustcVmArm.Vm.Verify.entryLabel) (VerifyPre a bytes) (VerifyPost bytes))
    {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64} {pub : Vector UInt64 4}
    {m : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hr : Ready a bytes words pub m st.data)
    (hchk : Checks a bytes.length words.length) (hN : 5 ≤ words.length) (hx30 : st.data.regs.X30 = m.regs.X30) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ LeanvmVerifyPost a bytes words pub m s.data) st := by
  have hs := hpre.1
  have hwf := frameWF hs hr.saved.2.2
  have hm : Match (Env.ofMachine st.data [(frameOf m, 48)]) allocS st.data :=
    match_ofMachine (frameRegions hs) (by rw [hr.saved.2.1]; exact frameTop m)
      trivial trivial trivial trivial
  refine exec_at (hb hp b12_in_code (by native_decide)) run_b12 hwf hpc hm fun s hms hpcs ↦ ?_
  have hc := callState hs hr hx30 (by rw [after_eq run_b12]; exact hms)
  obtain ⟨hvp, hprog⟩ := verifyPre hpre hchk hN hc
  refine call_then hpcs (hver _ bytes) hvp fun t hpct hpost ↦ ?_
  have ht := afterVerify hpre hchk hc hpost
  have hresult := hpost.1 pub (by rw [hc.publicPtr]; exact hc.publicWords)
  rw [hprog, ← modelLong hN] at hresult
  have hwft := frameWF hs ht.kept
  have hmt : Match (Env.ofMachine t.data [(frameOf m, 48)]) frameS t.data :=
    match_ofMachine (frameRegions hs) (by
      change t.data.regs.SP.toBitVec = frameOf m + BitVec.ofInt 64 0
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ht.sp)
      trivial trivial trivial trivial
  refine exec_at (hb hp b13_in_code (by native_decide)) run_b13 hwft
    (hpct.trans (by rw [Nat.add_assoc, b12_next])) hmt fun u hmu hpcu ↦ ?_
  refine exec_at (hb hp b14_in_code (by native_decide)) run_b14 hwft
    ((show u.pc = _ from hpcu).trans (by rw [Nat.add_assoc, b13_next])) hmu fun v hmv hpcv ↦ ?_
  have hmv' : Match (Env.ofMachine t.data [(frameOf m, 48)]) (after b14 (after b13 frameS)) v.data := by
    rw [after_eq run_b14]; exact hmv
  obtain ⟨hsv, hret, hmem⟩ := ht.ret hmv' hwft (by simp [slots]) b14_restores.1 b14_restores.2
  refine .done _ ⟨(show v.pc = retOf v.data from hpcv).trans hret, ?_, hmem ▸ ht.same, hsv⟩
  have hx := xreg hmv (r := .X0) (v := .un .trunc .W32 (.reg .X0)) rfl
  change v.data.regs.X0.toBitVec = UnOp.apply .trunc .W32 t.data.regs.X0.toBitVec at hx
  rw [hresult, trunc_okWord] at hx
  rw [ite_eq_left hchk]
  exact UInt64.toBitVec_inj.mp hx

end NativeRustcVmArm.Top.Leanvm
