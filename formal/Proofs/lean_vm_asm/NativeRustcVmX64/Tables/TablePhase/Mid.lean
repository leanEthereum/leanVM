module

public import NativeRustcVmX64.Tables.TablePhase.Tail
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Powers.Names

/-! # `table_phase`: the five powers and the target dot product (x86-64) -/

namespace NativeRustcVmX64.Tables.TablePhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Vm.TablePhase
open NativeRustcVmX64.Bus.Gkr (Fr)
open NativeRustcVm.Bus (BusWAt busBytes)
open NativeRustcVm (EWAt WordAt ewsOf InRange)
open NativeRustcVmX64.Arrays (eval_add eval_lit ewsAt_congr wordAt_congr)

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {bus : BusResultW}
  {m0 : MachineData} {k : Nat}

theorem mid1 (hp : Placed code k)
    (hpow : Spec (Labels.label NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hsum : ∀ a s heights bus, Spec (Labels.label NativeRustcVmX64.Vm.TableSumcheck.entryLabel)
      (TableSumcheckPre a s heights bus) (TableSumcheckPost a s heights bus))
    (h : TablePhasePre a s L bus m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (fr : St m0 8 st.data)
    (r12 : reg st.data .r12 = reg m0 .rdi) (r15 : reg st.data .r15 = reg m0 .rsi)
    (rbx : reg st.data .rbx = reg m0 .rdx) (rbp : reg st.data .rbp = off (stackBelow m0 240) 144)
    (hev : WordAt st.data.dmem (off (stackBelow m0 240) 16) (UInt64.ofBitVec (reg m0 .rcx)))
    (hxi : EWAt st.data.dmem (off (stackBelow m0 240) 144) s.sponge.squeeze.1)
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TablePhasePost a s L bus m0 st'.data) st := by
  have p := pre_parts h
  have c := ctx h N_ge
  have hfnw : NativeRustcVm.NoWrap (stackBelow m0 240) 240 := c.noWrap_frame.mono (by decide)
  set P := powers s.sponge.squeeze.1 5
  have hP5 : P.size = 5 := size_powers _ _
  obtain ⟨hmid, h0, hw, hslot, hregs⟩ := after_eq run_b1 ▸ ok_b1
  refine blk h fr (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hmid h0 hpc
    fun st1 fr1 hm hs hpc1 ↦ ?_
  have hwf := wfF h fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
  have edi : reg st1.data .rdi = off (stackBelow m0 240) 144 :=
    (hm.regs _ _ (hregs (.rdi, .reg .rbp) (by simp))).trans rbp
  have esi : reg st1.data .rsi = off (stackBelow m0 240) 24 :=
    (hm.regs _ _ (hregs (.rsi, .ptr 0 24) (by simp))).trans (eval_ptr0 24)
  have edx : (reg st1.data .rdx).toNat = 5 :=
    congrArg BitVec.toNat (show reg st1.data .rdx = 5#64 from hm.regs _ _ (hregs (.rdx, .lit 5) (by simp)))
  have hxi1 : NativeRustcVm.ewOf st1.data.dmem (reg st1.data .rdi) = s.sponge.squeeze.1 := by
    rw [edi]
    apply NativeRustcVm.ewOf_of_ewAt
    intro j hj
    have hj' : j < 24 := by rwa [NativeRustcVm.length_ewBytes] at hj
    rw [off_add, keep_hi hwf hm (writesIn_of_mid hmid) hw (by omega) (by omega), ← off_add]
    exact hxi j hj
  have hev1 := NativeRustcVmX64.Arrays.wordAt_keep hm (r := 0) (o := 16) rfl (by decide) hslot hev
  have hts1 := tstate_keep h hts (hm.kept hwf) hs fun _ hq ↦ .inl (frame_in h hq)
  have hle : 240 + powersStack ≤ N := by decide
  have hat : At m0 240 st1.data := at_call h fr1 (o := 0) (by decide)
  have hpre : PowersPre st1.data := by
    have hI := local_in h hat hle (o := 144) (n := 24) (by decide) (by decide)
    have hO := local_in h hat hle (o := 24) (n := 120) (by decide) (by decide)
    refine ⟨c.stackOk hat hle, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [esi, edx]; exact ⟨hO.1, hO.2.1⟩
    · unfold EWResultOk; rw [edi]; exact ⟨hI.1, hI.2.1⟩
    · unfold EWResultApart; rw [edi, esi, edx]; exact local_apart h (by decide) (by decide) (by decide)
  refine Fr.call p.1 N_ge (c := 0) (lo := 24) (len := 120) (by decide) hle
    (fun p hp ↦ let hs := call_slots p hp; ⟨hs.1, by omega, hs.2.2⟩) (by decide)
    (fun _ ↦ outs_not_frame h) (X := NativeRustcVm.InRange (off (stackBelow m0 240) 24) 120) (fun _ hq ↦ .inr hq)
    hpow fr1 hpc1 hpre (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [esi, edx] at hq'; exact hq'.elim .inr .inl, hq.2.2⟩) fun m2 fr2 hq hs2 hcs2 ↦ ?_
  obtain ⟨hpw2, -, hsv2⟩ := hq
  rw [esi, edx, hxi1] at hpw2
  have hev2 := wordAt_congr hev1 (local_keep h hat hle hs2 (o := 16) (n := 8) (by decide) (by decide)
    (fun _ hq ↦ NativeRustcVm.Apart.not_inRange (local_apart h (by decide) (by decide) (by decide))
      ((local_out h hat hle (o := 24) (n := 120) (by decide) (by decide)).2.1)
      ((local_out h hat hle (o := 16) (n := 8) (by decide) (by decide)).2.1) hq))
  have hts2 := tstate_keep h hts1 hsv2.2 hs2 fun _ hq ↦ hq.elim
    (fun hq ↦ .inl (c.inRange_callee hat hle hq).1)
    (fun hq ↦ .inl (frame_in h (inRange_of_off hfnw (o := 24) (l := 120) (by decide) hq)))
  have r14₂ : reg m2 .r14 = off (stackBelow m0 240) 72 :=
    (hcs2 .r14 rfl).trans ((hm.regs _ _ (hregs (.r14, .ptr 0 72) (by simp))).trans (eval_ptr0 72))
  have r13₂ : reg m2 .r13 = off (stackBelow m0 240) 24 :=
    (hcs2 .r13 rfl).trans ((hm.regs _ _ (hregs (.r13, .ptr 0 24) (by simp))).trans (eval_ptr0 24))
  have rbx₂ : reg m2 .rbx = reg m0 .rdx :=
    (hcs2 .rbx rfl).trans ((hm.regs _ _ (hregs (.rbx, .reg .rbx) (by simp))).trans rbx)
  have r12₂ : reg m2 .r12 = reg m0 .rdi :=
    (hcs2 .r12 rfl).trans ((hm.regs _ _ (hregs (.r12, .reg .r12) (by simp))).trans r12)
  have r15₂ : reg m2 .r15 = reg m0 .rsi :=
    (hcs2 .r15 rfl).trans ((hm.regs _ _ (hregs (.r15, .reg .r15) (by simp))).trans r15)
  obtain ⟨hmid3, h03, hw3, hregs3⟩ := after_eq run_b2 ▸ ok_b2
  refine blk h fr2 (st := ⟨m2, _⟩) (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hmid3 h03 rfl
    fun st3 fr3 hm3 hs3 hpc3 ↦ ?_
  have hwf3 := wfF h fr2 (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec)
  have e3di : reg st3.data .rdi = off (stackBelow m0 240) 168 :=
    (hm3.regs _ _ (hregs3 (.rdi, .ptr 0 168) (by simp))).trans (eval_ptr0 168)
  have e3si : reg st3.data .rsi = off (stackBelow m0 240) 72 :=
    (hm3.regs _ _ (hregs3 (.rsi, .reg .r14) (by simp))).trans r14₂
  have e3dx : (reg st3.data .rdx).toNat = 3 :=
    congrArg BitVec.toNat (show reg st3.data .rdx = 3#64 from hm3.regs _ _ (hregs3 (.rdx, .lit 3) (by simp)))
  have e38 : (reg st3.data .r8).toNat = 3 :=
    congrArg BitVec.toNat (show reg st3.data .r8 = 3#64 from hm3.regs _ _ (hregs3 (.r8, .lit 3) (by simp)))
  have hBusOff : NativeRustcVm.Bus.busTotalsOff = 143936 := by decide +kernel
  have e3cx : reg st3.data .rcx = off (reg m0 .rdx) NativeRustcVm.Bus.busTotalsOff := by
    rw [hBusOff, show reg st3.data .rcx = _ from hm3.regs _ _
      (hregs3 (.rcx, .bin .add .W64 (.reg .rbx) (.lit 143936)) (by simp)), eval_add, eval_lit]
    exact congrArg (· + BitVec.ofNat 64 143936) rbx₂
  have hpw3 : NativeRustcVm.EWsAt st3.data.dmem (off (stackBelow m0 240) 24) P.toList :=
    ewsAt_congr hpw2 fun j hj ↦ by
      rw [off_add]; exact keep_hi hwf3 hm3 (writesIn_of_mid hmid3) hw3 (by omega) (by simp [hP5] at hj; omega)
  have hev3 : WordAt st3.data.dmem (off (stackBelow m0 240) 16) (UInt64.ofBitVec (reg m0 .rcx)) :=
    wordAt_congr hev2 fun j hj ↦ by
      rw [off_add]; exact keep_hi hwf3 hm3 (writesIn_of_mid hmid3) hw3 (by omega) (by omega)
  have hB := NativeRustcVm.Tables.BusWAt.of_same p.2.2.2.2.2.2.2.2.2.2.2
    (same_in h fr3 p.2.2.2.2.2.2.2.2.2.2.1)
  have hle3 : 240 + dotStack ≤ N := by decide
  have hat3 : At m0 240 st3.data := at_call h fr3 (o := 0) (by decide)
  have hpre3 : DotPre st3.data := by
    have hO := local_in h hat3 hle3 (o := 168) (n := 24) (by decide) (by decide)
    have hI := local_in h hat3 hle3 (o := 72) (n := 72) (by decide) (by decide)
    have hbt := ReadIn.sub p.2.2.2.2.2.2.2.2.2.2.1 (o := NativeRustcVm.Bus.busTotalsOff) (k := 72)
      (by decide +kernel) (by decide +kernel)
    have hB3 := readIn_call h fr3 (o := 0) (by decide) hle3 hbt
    refine ⟨c.stackOk hat3 hle3, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [e3si, e3dx]; exact ⟨hI.1, hI.2.1⟩
    · unfold SliceOk; rw [e3cx, e38]; exact ⟨hB3.1, hB3.2.1⟩
    · unfold EWResultOk; rw [e3di]; exact ⟨hO.1, hO.2.1⟩
    · unfold EWResultApart; rw [e3di, e3si, e3dx]; exact local_apart h (by decide) (by decide) (by decide)
    · unfold EWResultApart; rw [e3di, e3cx, e38]
      exact Apart.symm' (c.apart_of_stack hbt.2.1 (o := 168) (k := 24) (by decide))
  refine Fr.call p.1 N_ge (c := 0) (lo := 168) (len := 24) (by decide) hle3 call_slots (by decide)
    (fun _ ↦ outs_not_frame h) (X := NativeRustcVm.InRange (off (stackBelow m0 240) 168) 24) (fun _ hq ↦ .inr hq)
    hdot fr3 hpc3 hpre3 (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [e3di] at hq'; exact hq'.elim .inr .inl, hq.2.2⟩) fun m4 fr4 hq4 hs4 hcs4 ↦ ?_
  have htarget := hq4.1
  have hd := hpw3.drop 2
  rw [off_add] at hd
  have htot := NativeRustcVm.ewsOf_of_ewsAt hB.totals
  rw [show bus.totals.toList.length = 3 by simp [hB.totals_size]] at htot
  unfold slice at htarget
  rw [e3di, e3si, e3dx, e3cx, e38, ewsOf_take hd (by simp [hP5]),
    List.take_of_length_le (by simp [hP5]), extract_drop hP5, htot, Array.toArray_toList] at htarget
  have hts3 := tstate_keep h hts2 (hm3.kept hwf3) hs3 fun _ hq ↦ .inl (frame_in h hq)
  have hts4 := tstate_keep h hts3 hq4.2.2.2 hs4 fun _ hq ↦ hq.elim
    (fun hq ↦ .inl (c.inRange_callee hat3 hle3 hq).1)
    (fun hq ↦ .inl (frame_in h (inRange_of_off hfnw (o := 168) (l := 24) (by decide) hq)))
  have hkeep4 {o n : Nat} (ho : 8 ≤ o) (hon : o + n ≤ 168) :=
    local_keep h hat3 hle3 hs4 (o := o) (n := n) ho (by omega) fun _ hq ↦
      NativeRustcVm.Apart.not_inRange (local_apart h (i := 168) (n := 24) (j := o) (k := n)
        (by decide) (by omega) (by omega))
        ((local_out h hat3 hle3 (o := 168) (n := 24) (by decide) (by decide)).2.1)
        ((local_out h hat3 hle3 ho (by omega)).2.1) hq
  have hpw4 := ewsAt_congr hpw3 fun j hj ↦ hkeep4 (o := 24) (n := 120) (by decide) (by decide)
    j (by simp [hP5] at hj; omega)
  have hev4 := wordAt_congr hev3 (hkeep4 (o := 16) (n := 8) (by decide) (by decide))
  refine tail3 hp hsum h (st := ⟨m4, _⟩) rfl fr4 ?_ ?_ ?_ ?_ ?_ ?_ hev4 hpw4 htarget hts4
  · exact (hcs4 .r12 rfl).trans ((hm3.regs _ _ (hregs3 (.r12, .reg .r12) (by simp))).trans r12₂)
  · exact (hcs4 .r15 rfl).trans ((hm3.regs _ _ (hregs3 (.r15, .reg .r15) (by simp))).trans r15₂)
  · exact (hcs4 .rbx rfl).trans ((hm3.regs _ _ (hregs3 (.rbx, .reg .rbx) (by simp))).trans rbx₂)
  · exact (hcs4 .r13 rfl).trans ((hm3.regs _ _ (hregs3 (.r13, .reg .r13) (by simp))).trans r13₂)
  · exact (hcs4 .r14 rfl).trans ((hm3.regs _ _ (hregs3 (.r14, .reg .r14) (by simp))).trans r14₂)
  · exact (hcs4 .rbp rfl).trans ((hm3.regs _ _ (hregs3 (.rbp, .ptr 0 168) (by simp))).trans (eval_ptr0 168))

end
end NativeRustcVmX64.Tables.TablePhase
