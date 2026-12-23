module

public import NativeRustcVmX64.Sumcheck.RoundPoly.None

/-! # Dispatch on the equality option and read the equality branch's tail -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck NativeRustcVmX64.Vm.TStateSumcheckRoundPoly
open NativeRustcVmX64.Bus.Gkr (Fr written_fb)
open NativeRustcVmX64.Tables.ColumnClaims
open NativeRustcVmX64.Arrays (eval_load eval_add eval_lit)
open NativeRustcVm (EWAt EWsAt WordAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {e : Option EW} {m0 : MachineData} {k : Nat}

private theorem some_entry {v : EW} (hp : Placed code k) (h : RoundPolyPre a s x (some v) m0)
    (hrs : ReadTailSpec) (hsum : SumSpec) (hmul : MulSpec) {st : MachineState}
    (hf : RF m0 8 st.data) (hpc : st.pc = Host.addrOf (k + b1Offset))
    (rbx : reg st.data .rbx = msgAt m0) (r13 : reg st.data .r13 = tAt m0)
    (r14 : reg st.data .r14 = reg m0 .rsi) (r15 : reg st.data .r15 = cAt m0)
    (rcx : reg st.data .rcx = eAt m0) (ht : TStateAt st.data.dmem (tAt m0) a s) :
    Eventually (step1 Host.exe) (Goal m0 a s x (some v)) st := by
  have c := ctx_of h
  have hlo := count_lo h
  have hhi := count_hi h
  have hon : 24 + 24 * (cnt m0 - 1) ≤ M := by change _ ≤ 120; omega
  obtain ⟨hmid, hw, hr⟩ := after_eq run_b1 ▸ ok_b1
  refine local_block h hf (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hmid
    (fun w hw' ↦ let hb := hw w hw'; ⟨hb.1, le_trans hb.2 (by native_decide)⟩) hpc
    fun st1 hf1 hm hs hp1 ↦ ?_
  have edi : reg st1.data .rdi = tAt m0 := (hm.regs _ _ (hr (.rdi, .reg .r13) (by simp))).trans r13
  have esi : reg st1.data .rsi = off (msgAt m0) 24 := by
    rw [show reg st1.data .rsi = _ from hm.regs _ _ (hr (.rsi, .bin .add .W64 (.reg .rbx) (.lit 24)) (by simp)),
      eval_add, eval_lit]
    exact congrArg (· + 24#64) rbx
  have hbp : reg st1.data .rbp = off (msgAt m0) 24 := by
    rw [show reg st1.data .rbp = _ from hm.regs _ _ (hr (.rbp, .bin .add .W64 (.reg .rbx) (.lit 24)) (by simp)),
      eval_add, eval_lit]
    exact congrArg (· + 24#64) rbx
  have hn (r : Reg64) (he : st1.data.regs.get64 r = (Sym.bin .sub .W64 (.reg .r14) (.lit 1)).eval
      (env m0 st.data [] (Host.addrOf (k+b1Offset+b1.length)).toBitVec)) : (reg st1.data r).toNat = cnt m0 - 1 := by
    unfold NativeRustcX64.reg
    rw [he]
    change (reg st.data .r14 - 1#64).toNat = _
    rw [r14, BitVec.toNat_sub_of_le]
    · rfl
    · change 1 ≤ cnt m0; omega
  have edx := hn .rdx (hm.regs _ _ (hr (.rdx, .bin .sub .W64 (.reg .r14) (.lit 1)) (by simp)))
  have e14 := hn .r14 (hm.regs _ _ (hr (.r14, .bin .sub .W64 (.reg .r14) (.lit 1)) (by simp)))
  have e12 : reg st1.data .r12 = eAt m0 := (hm.regs _ _ (hr (.r12, .reg .rcx) (by simp))).trans rcx
  have e15 : reg st1.data .r15 = cAt m0 := (hm.regs _ _ (hr (.r15, .reg .r15) (by simp [keep]))).trans r15
  have ebx : reg st1.data .rbx = msgAt m0 := (hm.regs _ _ (hr (.rbx, .reg .rbx) (by simp [keep]))).trans rbx
  have ht1 := pure_tstate h ht (hm.kept (wf_frame h hf)) hs fun _ hq ↦ .inl (c.inRange_frame hq)
  refine readTail h hrs hf1 hp1 hon (by native_decide) edi esi edx ht1 fun d2 hf2 ha2 hx2 ht2 _ hcs2 ↦ ?_
  refine checkTail hp h (st := ⟨d2,_⟩) hf2 ha2 b2_in_code (by native_decide) (.inl rfl) rfl
    fun st3 hf3 hd3 hc3 hp3 ↦ ?_
  cases hrr : (readScalars (cnt m0 - 1)).run s with
  | none =>
    refine fail hp h hf3 (by rw [hrr] at hp3; exact hp3) ?_
    unfold result
    rw [roundPoly_some_run, hrr]; rfl
  | some out =>
    obtain ⟨xs,sf⟩ := out
    have ht3 : TStateAt st3.data.dmem (tAt m0) a sf := by rw [hd3]; exact ht2 xs sf hrr
    have hx3 : EWsAt st3.data.dmem (off (msgAt m0) 24) xs.toList := by rw [hd3]; exact hx2 xs sf hrr
    refine some_finish hp h hsum hmul hf3 (by rw [hrr] at hp3; exact hp3) ?_ ?_ ?_ ?_ ?_ hrr ht3 hx3
    · exact (hc3 .rbx (by native_decide)).trans ((hcs2 .rbx rfl).trans ebx)
    · exact (hc3 .r15 (by native_decide)).trans ((hcs2 .r15 rfl).trans e15)
    · exact (hc3 .r12 (by native_decide)).trans ((hcs2 .r12 rfl).trans e12)
    · exact (hc3 .rbp (by native_decide)).trans ((hcs2 .rbp rfl).trans hbp)
    · exact (congrArg BitVec.toNat ((hc3 .r14 (by native_decide)).trans (hcs2 .r14 rfl))).trans e14

theorem entry (hp : Placed code k) (h : RoundPolyPre a s x e m0)
    (hrs : ReadFirstSpec) (hrt : ReadTailSpec) (hsum : SumSpec) (hmul : MulSpec) :
    Eventually (step1 Host.exe) (Goal m0 a s x e) ⟨m0, Labels.label entryLabel⟩ := by
  let E := env m0 m0 [(eAt m0,8)] (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let tag : UInt64 := if e.isSome then 1 else 0
  have ht : WordAt m0.dmem (eAt m0) tag := by
    have hh := (optionOk h).1
    cases e with
    | none => exact hh
    | some _ => exact hh.1
  have hn : NativeRustcVm.NoWrap (eAt m0) 32 := (optionOk h).2.1
  have hOff : OffStack m0 (eAt m0) 8 N := by
    have hh := (optionOk h).2.2.1
    unfold OffStack Apart at hh ⊢
    omega
  have hMap : NativeRustcVm.Mapped m0.dmem (eAt m0) 8 :=
    NativeRustcVm.length_wordBytes tag ▸ NativeRustcVm.BytesAt.mapped ht
  have hwf : E.WF := wf_area h (fun _ hh ↦ hh) hMap (hn.mono (by native_decide)) hOff
  have hm0 : Match E entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨off_frame_F.symm.trans (eval_ptr0 F).symm, trivial⟩ trivial trivial
      ⟨by
        change reg m0 .rcx = E.base 1 + BitVec.ofInt 64 0
        rw [Env.base_eq (b := eAt m0) (n := 8) rfl]
        change eAt m0 = eAt m0 + 0#64
        exact (BitVec.add_zero _).symm, trivial⟩
  have htest : tagZero.eval E = !e.isSome := by
    have h01 : tag = 0 ∨ tag = 1 := by cases e <;> first | exact .inl rfl | exact .inr rfl
    have he := load1_of_tag (env := E) (r := 1) (o := 0) h01 (by
      rw [Env.base_eq (b := eAt m0) (n := 8) rfl]
      change WordAt m0.dmem (off (eAt m0) 0) tag
      rwa [off_zero])
    show (CmpOp.apply .eq .W8 (E.load 1 0 1) 0#64) = _
    rw [he]
    cases e <;> rfl
  obtain ⟨S, hb0, hpro, hw, hr⟩ := ok_b0.run
  refine exec_at (b0_in_code.trans hp.1 (by simp [b0])) hb0 hwf (fun _ hh ↦ by cases hh)
    (hp.label entry_at) hm0 fun st1 hm hp1 ↦ ?_
  have hf1 : RF m0 8 st1.data := Fr.of_prologue h.1 F_le hwf hm hpro slots_le slots_cs (fun w hw' ↦ (hw w hw').1)
  have hs : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fb m0) F) :=
    fun _ hq ↦ hm.get?_mem0 hwf fun hw' ↦ hq (written_fb h.1 F_le hw hw')
  have ht1 := pure_tstate h h.2.2.1 (hm.kept hwf) hs fun _ hq ↦ .inl ((ctx_of h).inRange_frame hq)
  have hbx : reg st1.data .rbx = msgAt m0 := hm.regs _ _ (hr (.rbx, .reg .r8) (by simp))
  have h13 : reg st1.data .r13 = tAt m0 := hm.regs _ _ (hr (.r13, .reg .rdi) (by simp))
  have h14 : reg st1.data .r14 = reg m0 .rsi := hm.regs _ _ (hr (.r14, .reg .rsi) (by simp))
  have h15 : reg st1.data .r15 = cAt m0 := hm.regs _ _ (hr (.r15, .reg .rdx) (by simp))
  have hcx : reg st1.data .rcx = eAt m0 := hm.regs _ _ (hr (.rcx, .reg .rcx) (by simp [keep]))
  cases e with
  | none => exact none_entry hp h hrs hrt hsum hf1 (by simp only [PcOk, htest] at hp1; exact hp1) hbx h13 h14 h15 ht1
  | some v => exact some_entry hp h hrt hsum hmul hf1 (by simp only [PcOk, htest] at hp1; exact hp1) hbx h13 h14 h15 hcx ht1

end
end NativeRustcVmX64.Sumcheck.RoundPoly
