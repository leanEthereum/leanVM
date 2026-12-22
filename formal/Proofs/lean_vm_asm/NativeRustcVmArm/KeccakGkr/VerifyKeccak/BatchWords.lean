module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.BatchPre
public import Bridge.NativeRustcVmArm.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names

/-! Materialize the word weights, the powers of the batching challenge, in the scratch area. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (scratchBytes wordWeightsOff)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)

@[expose] public def wordWeightsA (m : MachineData) : BitVec 64 := off (scA m) wordWeightsOff

public section

variable {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

/-- A slice of a main input/output region is readable by a callee. -/
theorem subSlice [Labels] (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {r : Region} (hr : r ∈ outputs m0 ∨ r ∈ inputs a inst values m0)
    {o n N : Nat} (hle : o + n ≤ r.size) (hn : 0 < n) (hN : 3648 + N ≤ verifyKeccakStack) :
    Readable m (off r.addr o) n ∧ OffStack m (off r.addr o) n N := by
  have ha := mainAreas hp
  have hm := KeccakGkr.Areas.ok ha hr
  have hw : r.Ok m.dmem := ⟨fun i hi ↦ hb.kept _ (hm.1 i hi), hm.2⟩
  have hap : Apart r.addr r.size (stackBelow m N) N :=
    hb.apart hp.1.2.1 (hr.elim (KeccakGkr.Areas.apart_stack ha)
      (fun hr ↦ (KeccakGkr.Areas.stack_rs ha hr).symm)) hN
  have hno : r.addr.toNat + r.size ≤ 2 ^ 64 := hm.2
  have hcalc : (off r.addr o).toNat = r.addr.toNat + o := NativeRustcVm.toNat_add_ofNat (by omega)
  exact ⟨KeccakGkr.sub_ok hw hle, NativeRustcVm.Apart.mono hap (by rw [hcalc]; omega)
    (by rw [hcalc]; omega) le_rfl le_rfl⟩

/-- Read back a represented slice without changing its model value. -/
theorem slice_val {m : MachineData} {p n : UInt64} {xs : Array EW}
    (h : EWsAt m.dmem p.toBitVec xs.toList) (hn : xs.size = n.toNat) : slice m p n = xs := by
  unfold slice
  rw [← hn, ← Array.length_toList (xs := xs), NativeRustcVm.ewsOf_of_ewsAt h, Array.toArray_toList]

/-- The selected frame slot denotes its numeric pointer. -/
theorem framePtr [Labels] {S : SState} {d : MachineData} {r : XReg} {o : Nat}
    (hm : Match (bodyEnv m0 m) S d) (hr : S.reg r = some (.ptr 0 (o : Int))) :
    (d.regs.getXReg r).toBitVec = loc m0 o := by
  rw [hm.regs r _ hr]
  change base m0 3648 + BitVec.ofInt 64 (o : Int) = base m0 3648 + BitVec.ofNat 64 o
  rw [BitVec.ofInt_natCast]

/-- A call confined to the frame, its own stack and the word weights keeps the transcript. -/
theorem keepTs [Labels] (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) {st : MachineData}
    {N : Nat} {sj : TState} {R : BitVec 64 → Prop} (hn : 3648 + N ≤ verifyKeccakStack)
    (hts : TStateAt m.dmem (tA m0) a sj) (hs : SameOutside m.dmem st.dmem R) (hk : Kept m.dmem st.dmem)
    (hr : ∀ q, R q → InRange (stackBelow m N) N q ∨ InRange (base m0 3648) 3648 q ∨
      InRange (wordWeightsA m0) 1512 q) : TStateAt st.dmem (tA m0) a sj := by
  have ha := mainAreas hp
  have it : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ia : a ∈ inputs a inst values m0 := by simp [inputs]
  have ic : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ht := (KeccakGkr.Areas.ok ha (.inl it)).2
  have hap := (KeccakGkr.Areas.ok ha (.inr ia)).2
  have hc := (KeccakGkr.Areas.ok ha (.inl ic)).2
  have hsk := base_noWrap (body_stack hp.1 hb hn).2.1
  apply hts.frame hk _ hs
  intro q hq
  rcases hr q hq with hq | hq | hq
  · exact ⟨fun h ↦ NativeRustcVm.Apart.not_inRange (hb.apart hp.1.2.1 (KeccakGkr.Areas.apart_stack ha it) hn) ht hsk h hq,
      fun h ↦ NativeRustcVm.Apart.not_inRange (hb.apart hp.1.2.1 (KeccakGkr.Areas.stack_rs ha ia).symm hn) hap hsk h hq⟩
  · have hq := frame_in hp.1 hq
    have hsn := base_noWrap hp.1.2.1
    exact ⟨fun h ↦ NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.apart_stack ha it) ht hsn h hq,
      fun h ↦ NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.stack_rs ha ia).symm hap hsn h hq⟩
  · have hq' := NativeRustcVm.InRange.of_sub hq hc (by decide : wordWeightsOff + 1512 ≤ scratchBytes)
    have htc : Apart (tA m0) tstateBytes (scA m0) scratchBytes :=
      KeccakGkr.Areas.apart_ws ha (i := 0) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
    exact ⟨fun h ↦ NativeRustcVm.Apart.not_inRange htc ht hc h hq',
      fun h ↦ NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.apart_rs ha ic ia).symm hap hc h hq'⟩

variable [Host] {k : Nat}

/-- The word weights are materialized in the tail of the scratch. -/
theorem wordPowers (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hpow : Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hb : Body m0 m) (hr : BatchRegs m0 m) {x : EW} {sj : TState}
    (hx : NativeRustcVm.EWAt m.dmem (loc m0 8) x) (hts : TStateAt m.dmem (tA m0) a sj)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → BatchRegs m0 m' → m'.regs.X26.toNat = wordWeightsOff →
      EWsAt m'.dmem (wordWeightsA m0) (powers x (keccakOutputWords + keccakInputWords)).toList →
      TStateAt m'.dmem (tA m0) a sj → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have ha := mainAreas hpre
  have hwf := body_wf hpre.1 hb
  refine exec_then (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf (body_match hpre.1 hb) fun st hm hpc ↦ ?_
  have hf := body_step hpre.1 hb hwf hm rfl rfl (by native_decide)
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
  have r0 : st.data.regs.X0.toBitVec = loc m0 8 := framePtr hm (r := .X0) rfl
  have r1 : st.data.regs.X1.toBitVec = wordWeightsA m0 := by
    have h := hm.regs .X1 _ rfl
    have r19 : m.regs.getXReg .X19 = m0.regs.X6 := hr.x19
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, r19] at h
    exact h
  have r2 : st.data.regs.X2.toNat = keccakOutputWords + keccakInputWords :=
    congrArg UInt64.toNat (UInt64.toBitVec_inj.mp (hm.regs .X2 _ rfl))
  have r26 : st.data.regs.X26.toNat = wordWeightsOff := congrArg UInt64.toNat (UInt64.toBitVec_inj.mp (hm.regs .X26 _ rfl))
  have hScratch : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hsc : wordWeightsOff + 24 * (keccakOutputWords + keccakInputWords) ≤ scratchBytes := by native_decide
  simp only [PcOk, Nat.add_assoc, b2_next] at hpc
  refine hf.leafAt hpre.1.2.1 (N' := powersStack) (by native_decide) keep_cs slots_fit
    (fun _ h ↦ body_outside hpre.1 ha h) hpow hpc ?_ ?_ ?_
  · unfold PowersPre SliceOk
    rw [r0, r1, r2]
    have hfa := apart_frame hpre.1.2.1 frame_le (KeccakGkr.Areas.apart_stack ha hScratch)
    have hn := frame_le.trans hpre.1.2.1
    have hm := (KeccakGkr.Areas.ok ha (.inl hScratch)).2
    exact ⟨body_stack hpre.1 hf (by native_decide),
      subSlice hpre hf (.inl hScratch) (o := wordWeightsOff) (by exact hsc) (by native_decide) (by native_decide),
      loc_ok hpre.1 hf (by native_decide), loc_offStack hpre.1 hf (by native_decide) (by native_decide),
      (KeccakGkr.Apart.sub hfa hm (base_noWrap hn) hsc (by decide : 8 + 24 ≤ 3648) (by native_decide) (by native_decide)).symm⟩
  · intro st' ⟨_, hh, hs⟩
    unfold Changes at hh
    rw [r1, r2] at hh
    refine ⟨NativeRustcVm.SameOutside.mono hh (fun q hq ↦ ?_), hs⟩
    rcases hq with hq | hq
    · exact .inr ⟨⟨scA m0, scratchBytes⟩, hScratch,
        NativeRustcVm.InRange.of_sub hq (KeccakGkr.Areas.ok ha (.inl hScratch)).2 hsc⟩
    · exact .inl hq
  · intro st' hf' ⟨hok, hm', hs⟩ hsaved
    unfold Changes at hm'
    rw [r1, r2] at hm'
    rw [r0, r1, r2, NativeRustcVm.ewOf_of_ewAt (hd ▸ hx)] at hok
    have ht := keepTs hpre hf (by decide : 3648 + powersStack ≤ verifyKeccakStack) (hd.symm ▸ hts) hm' hs.2.2
      (fun _ hq ↦ hq.elim (fun h => Or.inr (Or.inr h)) Or.inl)
    exact cont st' hf' (hr'.kept hsaved) ((congrArg UInt64.toNat (hsaved .X26 rfl)).trans r26) hok ht

end
end NativeRustcVmArm.KeccakGkr.VerifyKeccak
