module

public import NativeRustcVmX64.Sumcheck.RoundPoly.Some

/-! # The ordinary round polynomial: read the constant, then the remaining tail -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck NativeRustcVmX64.Vm.TStateSumcheckRoundPoly
open NativeRustcVmX64.Bus.Gkr (Fr written_fb written_fb1_iv)
open NativeRustcVmX64.Tables.ColumnClaims
open NativeRustcVmX64.Arrays (eval_load eval_add eval_lit ewAt_of_writes ewsAt_congr)
open NativeRustcVm (EWAt EWsAt WordAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {m0 : MachineData} {k : Nat}

private theorem keep_msg_stack (h : RoundPolyPre a s x none m0) {d d' : DataMem}
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (stackBelow m0 N) N))
    {o n : Nat} (hon : o + n ≤ M) :
    ∀ j < n, d'.get? (off (msgAt m0) o + BitVec.ofNat 64 j) = d.get? (off (msgAt m0) o + BitVec.ofNat 64 j) :=
  msg_keep h hs hon fun _ hq hq' ↦ stack_not_msg h hq (inRange_of_off (msgOk h).2.1 hon hq')

private theorem none_finish (hp : Placed code k) (h : RoundPolyPre a s x none m0) (hsum : SumSpec)
    {st : MachineState} (hf : RF m0 8 st.data) (hpc : st.pc = Host.addrOf (k + b10Offset))
    (rbx : reg st.data .rbx = msgAt m0) (r15 : reg st.data .r15 = cAt m0)
    (r12 : reg st.data .r12 = off (msgAt m0) 48) (r14 : (reg st.data .r14).toNat = cnt m0 - 2)
    {v : EW} {xs : Array EW} {si sf : TState} (hfirst : readScalar.run s = some (v, si))
    (htail : (readScalars (cnt m0 - 2)).run si = some (xs, sf))
    (ht : TStateAt st.data.dmem (tAt m0) a sf) (hv : EWAt st.data.dmem (msgAt m0) v)
    (hx : EWsAt st.data.dmem (off (msgAt m0) 48) xs.toList) :
    Eventually (step1 Host.exe) (Goal m0 a s x none) st := by
  have c := ctx_of h
  have hsz := readScalars_size htail
  have hlo := count_lo h
  have hhi := count_hi h
  have hon : 48 + 24 * xs.size ≤ M := by change _ ≤ 120; omega
  obtain ⟨hmid, hw, hregs⟩ := after_eq run_b10 ▸ ok_b10
  have hcf := claimOk h
  have hwf := wf_area h hf.frame.kept hcf.1.mapped hcf.2.1 hcf.2.2.1
    (ret := (Host.addrOf (k + b10Offset + b10.length)).toBitVec)
  refine block h hf (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hwf
    (match_area (by native_decide) hf r15) hmid hpc
    (fun q hq ↦ written_fb h.1 F_le (fun w hw' ↦ let hb := hw w hw'; ⟨hb.1, le_trans hb.2 (by native_decide)⟩) hq)
    (fun _ hq ↦ .inl hq) fun st1 hf1 hm hs hpc1 ↦ ?_
  have hc := lanes_of_load (claim_kept h hf) hm (hregs (.r13, .load 1 0 8) (by simp))
    (hregs (.rbp, .load 1 8 8) (by simp)) (hregs (.r15, .load 1 16 8) (by simp))
  have e1di : reg st1.data .rdi = off (fb m0) 16 :=
    (hm.regs _ _ (hregs (.rdi, .ptr 0 16) (by simp))).trans (eval_ptr0 16)
  have e1si : reg st1.data .rsi = off (msgAt m0) 48 :=
    (hm.regs _ _ (hregs (.rsi, .reg .r12) (by simp))).trans r12
  have e1dx : (reg st1.data .rdx).toNat = xs.size :=
    (congrArg BitVec.toNat (show reg st1.data .rdx = reg st.data .r14 from
      hm.regs _ _ (hregs (.rdx, .reg .r14) (by simp)))).trans (r14.trans hsz.symm)
  have e1rbx : reg st1.data .rbx = msgAt m0 :=
    (hm.regs _ _ (hregs (.rbx, .reg .rbx) (by simp [keep]))).trans rbx
  have hs₁ := NativeRustcVm.SameOutside.mono hs (fun _ ↦ c.inRange_frame)
  have ht1 := pure_tstate h ht (hm.kept hwf) hs₁ fun _ hq ↦ .inl hq
  have hx1 := ewsAt_congr hx fun j hj ↦ keep_msg_stack h hs₁ hon j (by simpa using hj)
  refine callSum h hsum hf1 hpc1 (by native_decide) hon e1di e1si e1dx hx1 fun d2 hf2 hsum2 hcs2 hk2 hs2 ↦ ?_
  have ht2 := pure_tstate h ht1 hk2 hs2 fun _ hq ↦ .inl hq
  have hx2 := ewsAt_congr hx1 fun j hj ↦ keep_msg_stack h hs2 hon j (by simpa using hj)
  have hs₁₂ := NativeRustcVm.SameOutside.mono (hs₁.trans hs2) (fun _ hq ↦ hq.elim id id)
  have hv2 : EWAt d2.dmem (msgAt m0) v := by
    apply ew_keep hv
    simpa only [off_zero] using keep_msg_stack h hs₁₂ (o := 0) (n := 24) (by native_decide)
  obtain ⟨hm11, hw11, hr11, hwv⟩ := after_eq run_b11 ▸ ok_b11
  refine writeCoeff hp h (st := ⟨d2, _⟩) hf2 ((hcs2 .rbx rfl).trans e1rbx) (hc.keep hcs2)
    (by native_decide) hsum2 b11_in_code (by native_decide) rfl run_b11 hm11 hw11
    (hr11 (.rax, .bin .merge .W8 (.reg .rax) (.lit 1)) (by simp)) hwv
    fun st3 hf3 hp3 ha3 hc3 hk3 hs3 ↦ ?_
  have hres : result m0 s x none = some (#[v, x + sumE xs] ++ xs, sf) := by
    unfold result
    simp only [roundPoly_none_run, hfirst, Option.bind_some, htail]
  have hno : NativeRustcVm.NoWrap (off (msgAt m0) 24) 24 :=
    NativeRustcVm.NoWrap.sub (msgOk h).2.1 (by native_decide)
  have hx3 := ewsAt_congr hx2 fun j hj ↦ msg_keep h hs3 hon (fun _ hq ↦
    NativeRustcVm.Apart.not_inRange (msg_apart h (i := 24) (n := 24) (j := 48) (l := 24 * xs.size)
      (Or.inl (by native_decide)) (by native_decide) (by native_decide)) hno (NativeRustcVm.NoWrap.sub (msgOk h).2.1 hon) hq)
      j (by simpa using hj)
  have hv3 : EWAt st3.data.dmem (msgAt m0) v := by
    apply ew_keep hv2
    simpa only [off_zero] using msg_keep h hs3 (o := 0) (n := 24) (by native_decide) fun _ hq ↦
      NativeRustcVm.Apart.not_inRange (msg_apart h (i := 24) (n := 24) (j := 0) (l := 24)
        (Or.inr (by native_decide)) (by native_decide) (by native_decide)) hno
        (NativeRustcVm.NoWrap.sub (msgOk h).2.1 (by native_decide)) hq
  have ht3 := pure_tstate h ht2 hk3 hs3 fun _ hq ↦ .inr
    (inRange_of_off (msgOk h).2.1 (o := 24) (l := 24) (by native_decide) hq)
  refine finish hp h hf3 hp3 (by rw [hres]; exact ha3) ?_ ?_
  · intro ys su hq
    rw [hres] at hq; cases hq
    rw [Array.toList_append, NativeRustcVm.ewsAt_append]
    exact ⟨(NativeRustcVm.ewsAt_append (xs := [v]) (ys := [x + sumE xs])).mpr
      ⟨NativeRustcVm.ewsAt_singleton.mpr hv3, NativeRustcVm.ewsAt_singleton.mpr hc3⟩, hx3⟩
  · intro ys su hq
    rw [hres] at hq; cases hq
    exact ht3

private theorem none_tail (hp : Placed code k) (h : RoundPolyPre a s x none m0)
    (hrs : ReadTailSpec) (hsum : SumSpec) {st : MachineState} (hf : RF m0 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b8Offset))
    (rbx : reg st.data .rbx = msgAt m0) (r13 : reg st.data .r13 = tAt m0)
    (r14 : reg st.data .r14 = reg m0 .rsi) (r15 : reg st.data .r15 = cAt m0)
    {v : EW} {si : TState} (hr : readScalar.run s = some (v, si))
    (ht : TStateAt st.data.dmem (tAt m0) a si) (hv : EWAt st.data.dmem (off (fb m0) 24) v) :
    Eventually (step1 Host.exe) (Goal m0 a s x none) st := by
  have c := ctx_of h
  have hlo := count_lo h
  have hhi := count_hi h
  have hon : 48 + 24 * (cnt m0 - 2) ≤ M := by change _ ≤ 120; omega
  obtain ⟨hmid, hw, hregs, hwr⟩ := after_eq run_b8 ▸ ok_b8
  let R := fun q ↦ NativeRustcVm.InRange (fb m0) F q ∨ NativeRustcVm.InRange (msgAt m0) 24 q
  have hwf := wf_msg h hf (ret := (Host.addrOf (k + b8Offset + b8.length)).toBitVec)
  refine block h hf (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hwf
    (match_area (r := .rbx) (by native_decide) hf rbx) hmid hpc (R := R) ?_
    (fun _ hq ↦ hq.elim .inl (fun hq ↦ .inr (.inl (inRange_mono hq (by native_decide))))) fun st1 hf1 hm hs hpc1 ↦ ?_
  · intro q hq
    have hb := written_fb1_iv (lo := 0) (hi := 24) h.1 F_le (fun w hw' ↦
      (hw w hw').imp (fun h ↦ ⟨h.1, le_trans h.2 (by native_decide)⟩) id) (by native_decide) (msgOk h).2.1 hq
    simpa only [off_zero, Nat.sub_zero] using hb
  · have e1di : reg st1.data .rdi = tAt m0 := (hm.regs _ _ (hregs (.rdi, .reg .r13) (by simp))).trans r13
    have e1si : reg st1.data .rsi = off (msgAt m0) 48 := by
      rw [show reg st1.data .rsi = _ from hm.regs _ _ (hregs (.rsi, .bin .add .W64 (.reg .rbx) (.lit 48)) (by simp)),
        eval_add, eval_lit]
      exact congrArg (· + 48#64) rbx
    have e1r12 : reg st1.data .r12 = off (msgAt m0) 48 := by
      rw [show reg st1.data .r12 = _ from hm.regs _ _ (hregs (.r12, .bin .add .W64 (.reg .rbx) (.lit 48)) (by simp)),
        eval_add, eval_lit]
      exact congrArg (· + 48#64) rbx
    have hn (r : Reg64) (he : st1.data.regs.get64 r =
        (Sym.bin .add .W64 (.lit (2^64-2)) (.reg .r14)).eval
          (env m0 st.data [(msgAt m0,M)] (Host.addrOf (k+b8Offset+b8.length)).toBitVec)) :
        (reg st1.data r).toNat = cnt m0 - 2 := by
      unfold NativeRustcX64.reg
      rw [he, eval_add, eval_lit]
      change (((-2 : BitVec 64) + reg st.data .r14).toNat) = _
      rw [r14, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le]
      · rfl
      · exact hlo
    have e1dx := hn .rdx (hm.regs _ _ (hregs (.rdx, .bin .add .W64 (.lit (2^64-2)) (.reg .r14)) (by simp)))
    have e1r14 := hn .r14 (hm.regs _ _ (hregs (.r14, .bin .add .W64 (.lit (2^64-2)) (.reg .r14)) (by simp)))
    have e1rbx : reg st1.data .rbx = msgAt m0 :=
      (hm.regs _ _ (hregs (.rbx, .reg .rbx) (by simp [keep]))).trans rbx
    have e1r15 : reg st1.data .r15 = cAt m0 :=
      (hm.regs _ _ (hregs (.r15, .reg .r15) (by simp [keep]))).trans r15
    obtain ⟨hl, hm', hh⟩ := NativeRustcVm.ewAt_iff.mp hv
    rw [off_add] at hm' hh
    let rs := [(fb m0,F+8), (msgAt m0,M)]
    let ret := (Host.addrOf (k+b8Offset+b8.length)).toBitVec
    have e0 := load_ofMachine (rs := rs) (vs := fun _ ↦ 0) (ret := ret) (r := 0) (o := 24) rfl hl
    have e1 := load_ofMachine (rs := rs) (vs := fun _ ↦ 0) (ret := ret) (r := 0) (o := 32) rfl hm'
    have e2 := load_ofMachine (rs := rs) (vs := fun _ ↦ 0) (ret := ret) (r := 0) (o := 40) rfl hh
    have hv1 := ewAt_of_writes hm (r := 1) (o := 0) rfl (by native_decide) hwr.1 hwr.2.1 hwr.2.2
    let E := env m0 st.data [(msgAt m0,M)] ret
    change EWAt st1.data.dmem (off (msgAt m0) 0) (ewArg (E.load 0 24 8) (E.load 0 32 8) (E.load 0 40 8)) at hv1
    rw [show E.load 0 24 8 = _ from e0, show E.load 0 32 8 = _ from e1,
      show E.load 0 40 8 = _ from e2, off_zero] at hv1
    have hv1' : EWAt st1.data.dmem (msgAt m0) v := by cases v; exact hv1
    have ht1 := pure_tstate h ht (hm.kept hwf) hs fun _ hq ↦ hq.elim
      (fun hq ↦ .inl (c.inRange_frame hq)) (fun hq ↦ .inr (inRange_mono hq (by native_decide)))
    refine readTail h hrs hf1 hpc1 hon (by native_decide) e1di e1si e1dx ht1 fun d2 hf2 ha2 hx2 ht2 hs2 hcs2 ↦ ?_
    refine checkTail hp h (st := ⟨d2,_⟩) hf2 ha2 b9_in_code (by native_decide) (.inr rfl) rfl
      fun st3 hf3 hd3 hc3 hp3 ↦ ?_
    cases hrr : (readScalars (cnt m0 - 2)).run si with
    | none =>
      refine fail hp h hf3 (by rw [hrr] at hp3; exact hp3) ?_
      unfold result
      simp only [roundPoly_none_run, hr, Option.bind_some, hrr]; rfl
    | some out =>
      obtain ⟨xs,sf⟩ := out
      have ht3 : TStateAt st3.data.dmem (tAt m0) a sf := by rw [hd3]; exact ht2 xs sf hrr
      have hx3 : EWsAt st3.data.dmem (off (msgAt m0) 48) xs.toList := by rw [hd3]; exact hx2 xs sf hrr
      have hv2 : EWAt d2.dmem (msgAt m0) v := by
        apply ew_keep hv1'
        have hall : ∀ q, NativeRustcVm.InRange (msgAt m0) 24 q → NativeRustcVm.InRange (msgAt m0) M q :=
          fun _ hq ↦ inRange_mono hq (by native_decide)
        have hno : NativeRustcVm.NoWrap (msgAt m0) 24 := NativeRustcVm.NoWrap.mono (msgOk h).2.1 (by native_decide)
        have hneq := msg_apart h (i := 48) (n := 24 * (cnt m0 - 2)) (j := 0) (l := 24)
          (Or.inr (by native_decide)) (by native_decide) (by native_decide)
        simpa only [off_zero] using msg_keep h hs2 (o := 0) (n := 24) (by native_decide) (fun _ hq hp ↦ by
          rw [off_zero] at hp
          rcases hq with hstk | hz | ht
          · exact stack_not_msg h (c.inRange_callee (at_call h hf1) (by decide : F+readScalarsStack ≤ N) hstk).1 (hall _ hp)
          · rw [off_zero] at hneq
            exact NativeRustcVm.Apart.not_inRange hneq (NativeRustcVm.NoWrap.sub (msgOk h).2.1 hon) hno hz hp
          · exact NativeRustcVm.Apart.not_inRange (Apart.symm' (msgOk h).2.2.1)
              c.fp.1.2 (msgOk h).2.1 ht (hall _ hp))
      refine none_finish hp h hsum hf3 (by rw [hrr] at hp3; exact hp3) ?_ ?_ ?_ ?_ hr hrr ht3 ?_ hx3
      · exact (hc3 .rbx (by native_decide)).trans ((hcs2 .rbx rfl).trans e1rbx)
      · exact (hc3 .r15 (by native_decide)).trans ((hcs2 .r15 rfl).trans e1r15)
      · exact (hc3 .r12 (by native_decide)).trans ((hcs2 .r12 rfl).trans e1r12)
      · exact (congrArg BitVec.toNat ((hc3 .r14 (by native_decide)).trans (hcs2 .r14 rfl))).trans e1r14
      · rw [hd3]; exact hv2

/-- The ordinary branch first reads the constant coefficient as an option in its frame. -/
theorem none_entry (hp : Placed code k) (h : RoundPolyPre a s x none m0)
    (hrs : ReadFirstSpec) (hrt : ReadTailSpec) (hsum : SumSpec) {st : MachineState}
    (hf : RF m0 8 st.data) (hpc : st.pc = Labels.label label_3)
    (rbx : reg st.data .rbx = msgAt m0) (r13 : reg st.data .r13 = tAt m0)
    (r14 : reg st.data .r14 = reg m0 .rsi) (r15 : reg st.data .r15 = cAt m0)
    (ht : TStateAt st.data.dmem (tAt m0) a s) : Eventually (step1 Host.exe) (Goal m0 a s x none) st := by
  have c := ctx_of h
  obtain ⟨hmid, hw, hr⟩ := after_eq run_b6 ▸ ok_b6
  refine local_block h hf (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hmid
    (fun w hw' ↦ let hb := hw w hw'; ⟨hb.1, le_trans hb.2 (by native_decide)⟩)
    (hpc.trans (hp.label label_3_at)) fun st1 hf1 hm hs hp1 ↦ ?_
  have hle : F + readScalarStack ≤ N := by native_decide
  have hat := at_call h hf1
  have edi : reg st1.data .rdi = off (fb m0) 16 :=
    (hm.regs _ _ (hr (.rdi, .ptr 0 16) (by simp))).trans (eval_ptr0 16)
  have esi : reg st1.data .rsi = tAt m0 := (hm.regs _ _ (hr (.rsi, .reg .r13) (by simp))).trans r13
  have ht1 := pure_tstate h ht (hm.kept (wf_frame h hf)) hs fun _ hq ↦ .inl (c.inRange_frame hq)
  have hpre : ReadScalarPre a s st1.data := by
    unfold ReadScalarPre
    rw [edi, esi]
    exact ⟨c.stackOk hat hle, c.rcAt hat hle, ht1, c.tstateOk hat hle,
      c.outOk_frame hat hle (by native_decide) (by native_decide),
      got_call h hf1 hle (got_apart_frame (got h) h.1 (by simp) (ob := 16) (len := 32) F_le (by native_decide))⟩
  refine Fr.call h.1 F_le (c := 0) (lo := 16) (len := 32) (by native_decide) hle
    (fun p hp ↦ let hb := call_slots p hp; ⟨hb.1, by omega, hb.2.2⟩) (by native_decide)
    (fun _ ↦ outs_not_frame h) (X := fun q ↦ NativeRustcVm.InRange (off (fb m0) 16) 32 q ∨
      NativeRustcVm.InRange (tAt m0) tstateBytes q)
    (fun _ hq ↦ hq.elim .inr (fun hq ↦ .inl (.inr hq))) (hrs a s) hf1 hp1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [edi, esi] at hq'; exact hq'.elim (fun ho ↦ .inr (.inl ho))
        fun hq' ↦ hq'.elim (fun ht ↦ .inr (.inr ht)) .inl, hq.2.2.2⟩) fun d2 hf2 hq _ hcs2 ↦ ?_
  obtain ⟨hov, hnt, -, -⟩ := hq
  rw [edi] at hov
  rw [esi] at hnt
  obtain ⟨S, hb7, hmid7, hmem7, hk7⟩ := ok_b7.run
  refine local_block h hf2 (st := ⟨d2,_⟩) (b7_in_code.trans hp.1 (by simp [b7])) hb7 hmid7
    (by intro w hw; rw [hmem7] at hw; cases hw) rfl fun st3 hf3 hm3 _ hp3 ↦ ?_
  have hd3 := hm3.dmem_eq (wf_frame h hf2) hmem7
  have hreg : ∀ r, calleeSaved r = true → reg st3.data r = reg st1.data r := fun r hr ↦
    (hk7.reg_eq hm3 (by
      intro hm'
      have he := List.mem_singleton.mp hm'
      subst r
      cases hr)).trans (hcs2 r hr)
  let E := env m0 d2 [] (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  have htag {w : UInt64} (hw : w = 0 ∨ w = 1) (ht : WordAt d2.dmem (off (fb m0) 16) w) :
      E.load 0 16 4 = BitVec.ofNat 64 w.toNat :=
    load4_of_tag hw (by rw [Env.base_eq (b := fb m0) (n := F+8) rfl]; exact ht)
  change st3.pc = (if scalarBad.eval E then Labels.label label_5 else Host.addrOf (k+b7Offset+b7.length)) at hp3
  cases hrr : readScalar.run s with
  | none =>
    have hbad : scalarBad.eval E = true := by
      have hh := htag (w := 0) (.inl rfl) (by rw [hrr] at hov; exact hov)
      change Bool.not (CmpOp.apply .eq .W32 (E.load 0 16 4) 1#64) = true
      rw [hh]; rfl
    have hp' : st3.pc = Labels.label label_5 := by rw [hbad] at hp3; exact hp3
    refine fail hp h hf3 hp' ?_
    unfold result
    rw [roundPoly_none_run, hrr]; rfl
  | some out =>
    obtain ⟨v, si⟩ := out
    have hopt : WordAt d2.dmem (off (fb m0) 16) 1 ∧ EWAt d2.dmem (off (fb m0) 24) v := by
      rw [hrr] at hov
      exact ⟨hov.1, by simpa only [off_add] using hov.2⟩
    have hbad : scalarBad.eval E = false := by
      have hh := htag (w := 1) (.inr rfl) hopt.1
      change Bool.not (CmpOp.apply .eq .W32 (E.load 0 16 4) 1#64) = false
      rw [hh]; rfl
    have hp' : st3.pc = Host.addrOf (k + b8Offset) := by rw [hbad] at hp3; exact hp3
    refine none_tail hp h hrt hsum hf3 hp' ?_ ?_ ?_ ?_ hrr ?_ ?_
    · exact (hreg .rbx rfl).trans ((hm.regs _ _ (hr (.rbx, .reg .rbx) (by simp [keep]))).trans rbx)
    · exact (hreg .r13 rfl).trans ((hm.regs _ _ (hr (.r13, .reg .r13) (by simp [keep]))).trans r13)
    · exact (hreg .r14 rfl).trans ((hm.regs _ _ (hr (.r14, .reg .r14) (by simp [keep]))).trans r14)
    · exact (hreg .r15 rfl).trans ((hm.regs _ _ (hr (.r15, .reg .r15) (by simp [keep]))).trans r15)
    · rw [hd3]; exact hnt v si hrr
    · rw [hd3]; exact hopt.2

end
end NativeRustcVmX64.Sumcheck.RoundPoly
