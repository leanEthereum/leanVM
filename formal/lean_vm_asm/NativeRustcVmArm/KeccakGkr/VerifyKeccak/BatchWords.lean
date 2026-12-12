module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.BatchPre
public import NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.Code.Vm.Dot.Names
public import NativeRustcVm.Arrays.EqKernel

/-! The word kernel and its two dot products with the virtual columns. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (scratchBytes)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

theorem subSlice (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {r : Region} (hr : r ∈ outputs m0 ∨ r ∈ inputs a inst values m0)
    {o n N : Nat} (hle : o + n ≤ r.size) (hn : 0 < n) (hN : N ≤ 3648) :
    Readable m (off r.addr o) n ∧ OffStack m (off r.addr o) n N := by
  have ha := mainAreas hp
  have hm := KeccakGkr.Areas.ok ha hr
  have hw : r.Ok m.dmem := ⟨fun i hi ↦ hb.kept _ (hm.1 i hi), hm.2⟩
  have hap : Apart r.addr r.size (stackBelow m N) N :=
    hb.apart hp.1.2.1 (hr.elim (KeccakGkr.Areas.apart_stack ha)
      (fun hr ↦ (KeccakGkr.Areas.stack_rs ha hr).symm)) (by rw [stack_eq]; omega)
  have hno : r.addr.toNat + r.size ≤ 2 ^ 64 := hm.2
  have haddr := r.addr.isLt
  have hcalc : (off r.addr o).toNat = r.addr.toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  refine ⟨KeccakGkr.sub_ok hw hle, NativeRustcVm.Apart.mono hap ?_ ?_ le_rfl le_rfl⟩
  · rw [hcalc]; omega
  · rw [hcalc]; omega

omit [Host] in
private theorem slice_val {m : MachineData} {p n : UInt64} {xs : Array EW}
    (h : EWsAt m.dmem p.toBitVec xs.toList) (hn : xs.size = n.toNat) :
    slice m p n = xs := by
  unfold slice
  rw [← hn, ← Array.length_toList (xs := xs), NativeRustcVm.ewsOf_of_ewsAt h, Array.toArray_toList]

private theorem frameRead (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) :
    Readable m (loc m0 40) 112 ∧ OffStack m (loc m0 40) 112 eqKernelStack := by
  have ho := sampleOut hp.1 (mainAreas hp) hb
  obtain ⟨hmap, hno, _, _, _, _⟩ := ho
  have hsp := body_stack hp.1 hb (n := eqKernelStack) (by decide)
  have hbase := hb.sp
  have hn := hp.1.2.1
  rw [stack_eq] at hn
  have hb' := base_toNat (m0 := m0) (F := 2576) (by omega)
  have ho' : (loc m0 40).toNat = (base m0 2576).toNat + 40 :=
    NativeRustcVm.toNat_add_ofNat (by rw [hb']; have := m0.regs.SP.toNat_lt; omega)
  have hsp' : m.regs.SP.toNat = (base m0 2576).toNat := congrArg BitVec.toNat hbase
  refine ⟨⟨hmap, hno⟩, .inr ?_⟩
  unfold stackBelow
  rw [NativeRustcVm.toNat_sub_ofNat hsp.2.1, UInt64.toNat_toBitVec,
    Nat.sub_add_cancel hsp.2.1, ho', hsp']
  exact Nat.le_add_right _ _

private theorem keepTs (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) {st : MachineData}
    {N : Nat} {sj : TState} {R : BitVec 64 → Prop} (hn : N ≤ 3648)
    (hts : TStateAt m.dmem (tA m0) a sj) (hs : SameOutside m.dmem st.dmem R) (hk : Kept m.dmem st.dmem)
    (hr : ∀ q, R q → InRange (stackBelow m N) N q ∨ InRange (off (scA m0) 142336) 2048 q) :
    TStateAt st.dmem (tA m0) a sj := by
  have ha := mainAreas hp
  have it : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ia : a ∈ inputs a inst values m0 := by simp [inputs]
  have ic : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ht := (KeccakGkr.Areas.ok ha (.inl it)).2
  have hap := (KeccakGkr.Areas.ok ha (.inr ia)).2
  have hc := (KeccakGkr.Areas.ok ha (.inl ic)).2
  have hsk := base_noWrap (body_stack hp.1 hb hn).2.1
  have hle : 2576 + N ≤ verifyKeccakStack := by rw [stack_eq]; omega
  apply hts.frame hk _ hs
  intro q hq
  rcases hr q hq with hq | hq
  · refine ⟨?_, ?_⟩ <;> intro H
    · exact NativeRustcVm.Apart.not_inRange (hb.apart hp.1.2.1 (KeccakGkr.Areas.apart_stack ha it) hle) ht hsk H hq
    · exact NativeRustcVm.Apart.not_inRange (hb.apart hp.1.2.1 (KeccakGkr.Areas.stack_rs ha ia).symm hle) hap hsk H hq
  · have hq' := NativeRustcVm.InRange.of_sub hq hc (by decide : 142336 + 2048 ≤ scratchBytes)
    refine ⟨?_, ?_⟩ <;> intro H
    · have htc : Apart (tA m0) tstateBytes (scA m0) scratchBytes :=
        KeccakGkr.Areas.apart_ws ha (i := 0) (j := 1) (by simp [outputs]) (by simp [outputs]) (by decide)
      exact NativeRustcVm.Apart.not_inRange htc ht hc H hq'
    · exact NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.apart_rs ha ic ia).symm hap hc H hq'

/-- The entire word kernel is materialized in the tail of the scratch. -/
theorem wordKernel (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hk : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hb : Body m0 m) (hr : BatchRegs m0 m) {xs : Array EW} (hn : xs.size = 7) {sj : TState}
    (hxs : EWsAt m.dmem (loc m0 40) xs.toList) (hts : TStateAt m.dmem (tA m0) a sj)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → BatchRegs m0 m' → m'.regs.X0 = 1 → m'.regs.X27 = 142336 →
      EWsAt m'.dmem (off (scA m0) 142336) (eqKernel xs).toList → TStateAt m'.dmem (tA m0) a sj →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have ha := mainAreas hpre
  have hwf := body_wf hpre.1 ha hb
  refine exec_then (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf (body_match hpre.1 hb)
    fun st hm hpc ↦ ?_
  have hf := body_step hpre.1 hb hwf hm rfl rfl
  have hd : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hr' : BatchRegs m0 st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X19 _ rfl)).trans hr.x19
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X20 _ rfl)).trans hr.x20
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X21 _ rfl)).trans hr.x21
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X22 _ rfl)).trans hr.x22
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X23 _ rfl)).trans hr.x23
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X24 _ rfl)).trans hr.x24
      | exact (UInt64.toBitVec_inj.mp (hm.regs .X25 _ rfl)).trans hr.x25
  have r0 : st.data.regs.X0.toBitVec = loc m0 40 := hm.regs .X0 _ rfl
  have r1 : st.data.regs.X1.toNat = 7 := congrArg UInt64.toNat (UInt64.toBitVec_inj.mp (hm.regs .X1 _ rfl))
  have r2 : st.data.regs.X2.toBitVec = off (scA m0) 142336 := by
    have h := hm.regs .X2 (.bin .add .W64 (.reg .X19) (.lit 142336)) rfl
    have r19 : m.regs.getXReg .X19 = m0.regs.X6 := hr.x19
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, r19] at h
    exact h
  have r3 : st.data.regs.X3.toNat = 128 := congrArg UInt64.toNat (UInt64.toBitVec_inj.mp (hm.regs .X3 _ rfl))
  have r27 : st.data.regs.X27 = 142336 := UInt64.toBitVec_inj.mp (hm.regs .X27 _ rfl)
  simp only [PcOk, Nat.add_assoc, b2_next] at hpc
  refine hf.leafAt hpre.1.2.1 (N' := eqKernelStack) (by decide) (by simp) slots_fit
    (fun _ h ↦ body_outside hpre.1 ha h) hk hpc ?_ ?_ ?_
  · unfold EqKernelPre SliceOk
    rw [r0, r1, r2, r3]
    have hScratch : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
    have hrx := subSlice hpre hf (.inl hScratch) (o := 142336) (n := 2048) (by change _ ≤ scratchBytes; decide)
      (by decide) (N := eqKernelStack) (by decide)
    have hfr := frameRead hpre hf
    refine ⟨body_stack hpre.1 hf (by decide), by decide, hfr, hrx, ?_⟩
    have hfa := apart_frame hpre.1.2.1 (by decide : 2576 ≤ verifyKeccakStack)
      (KeccakGkr.Areas.apart_stack ha hScratch)
    have hs := hpre.1.2.1
    rw [stack_eq] at hs
    have hm := (KeccakGkr.Areas.ok ha (.inl hScratch)).2
    exact KeccakGkr.Apart.sub hfa hm (base_noWrap (by omega))
      (by decide : 142336 + 2048 ≤ scratchBytes) (by decide : 40 + 112 ≤ 2576) (by decide) (by decide) |>.symm
  · intro st' ⟨_, hh, hs⟩
    unfold Changes at hh
    rw [r2, r3] at hh
    refine ⟨NativeRustcVm.SameOutside.mono hh (fun q hq ↦ ?_), hs⟩
    rcases hq with hq | hq
    · exact .inr ⟨⟨scA m0, scratchBytes⟩, by simp [outputs],
        NativeRustcVm.InRange.of_sub hq (KeccakGkr.Areas.ok ha (.inl (by simp [outputs]))).2
          (by change _ ≤ scratchBytes; decide)⟩
    · exact .inl hq
  · intro st' hf' ⟨hok, hm', hs⟩ hsaved
    unfold Changes at hm'
    rw [r2, r3] at hm'
    have hx : slice st.data st.data.regs.X0 st.data.regs.X1 = xs :=
      slice_val (by rw [hd, r0]; exact hxs) (hn.trans r1.symm)
    rw [r1, r2, r3, hx] at hok
    obtain ⟨h0, _, he⟩ : st'.regs.X0 = 1 ∧ st'.regs.X1.toNat = 128 ∧
        EWsAt st'.dmem (off (scA m0) 142336) (eqKernel xs).toList := hok
    have ht := keepTs hpre hf (by decide : eqKernelStack ≤ 3648) (hd.symm ▸ hts) hm' hs.2.2
      (fun q hq ↦ hq.elim Or.inr Or.inl)
    exact cont st' hf' (hr'.kept hsaved) h0 ((hsaved .X27 rfl).trans r27) he ht

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
