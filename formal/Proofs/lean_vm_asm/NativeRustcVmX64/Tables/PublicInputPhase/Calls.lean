module

public import NativeRustcVmX64.Tables.PublicInputPhase.Words
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PushClaim.Names

namespace NativeRustcVmX64.Tables.PublicInputPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVmX64.Bus.Gkr (Fr)
open NativeRustcVmX64.Tables.ColumnClaims (RegsAre)
open NativeRustcVm.Layout (Same ClaimsWAt claimsBytes claimCap pointCap)
open NativeRustcVm (EWAt)

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {cs : Array ColumnClaimW} {m0 : MachineData}

theorem claims_keep (h : PublicInputPhasePre a s L pub cs m0) {d d' : DataMem}
    {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → NativeRustcVm.InRange (stackBelow m0 N) N q) {cs' : Array ColumnClaimW}
    (hc : ClaimsWAt d (reg m0 .rcx) cs') : ClaimsWAt d' (reg m0 .rcx) cs' := by
  have c := ctx h N_ge
  have ho := (pre_parts h).2.2.2.2.1
  refine NativeRustcVm.Tables.ClaimsWAt.of_same hc fun j hj ↦ hs _ fun hq ↦ ?_
  exact NativeRustcVm.Apart.not_inRange_add ho.2.2.2.2.1 ho.2.1 c.noWrap_stack hj
    (inRange_mono (hR _ hq) (by omega))

theorem load_pub (h : PublicInputPhasePre a s L pub cs m0) {o : Nat} {d : MachineData}
    (fr : St m0 o d) {ret : BitVec 64} {i : Nat} (hi : i < 4) :
    UInt64.ofBitVec ((frameEnv m0 d F [(reg m0 .rdx, 32)] (fun _ ↦ 0) ret).load 1 (8 * i) 8) =
      pub[i] := by
  have p := pre_parts h
  have hw : NativeRustcVm.WordsAt d.dmem (reg m0 .rdx) pub.toList :=
    NativeRustcVm.Tables.WordsAt.of_same p.2.2.2.2.2.2.2.2.2.2 (same_in h fr p.2.2.2.2.2.2.2.2.2.1)
      (by simp)
  have hi' : i < pub.toList.length := by simpa
  rw [NativeRustcVmX64.Arrays.load8_eq, Env.base_eq (b := reg m0 .rdx) (n := 32) rfl,
    Env.ofMachine_mem0, UInt64.ofBitVec_toBitVec, NativeRustcVm.wordOf_of_wordAt (hw.getElem hi')]
  simp

omit [Labels] in
theorem le_mle : F + mleStack ≤ N := by native_decide
omit [Labels] in
theorem le_push : F + pushClaimStack ≤ N := by native_decide

/-- Restrict a call's output to its certified local window. -/
theorem local_in (h : PublicInputPhasePre a s L pub cs m0) {o n : Nat} (hle : o + n ≤ F)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (off (fb m0) o) n q) :
    NativeRustcVm.InRange (stackBelow m0 N) N q :=
  frame_in h (inRange_of_off ((ctx h N_ge).noWrap_frame.mono (by omega)) hle hq)

end

public section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {cs : Array ColumnClaimW} {m0 : MachineData}

/-- The specialisation of `Fr.call` to an output local and no non-stack writes. -/
theorem callLocal (h : PublicInputPhasePre a s L pub cs m0) {lo len Nc : Nat}
    (hle : F + Nc ≤ N) (hEnd : lo + len ≤ 856)
    {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {st : MachineState} {next : Int64}
    {R : MachineState → Prop} (fr : St m0 0 st.data) (hpc : st.pc = Labels.label l ∧ retOf st.data = next)
    (hpre : P st.data)
    (hpost : ∀ m', Q st.data m' → Changes st.data m' Nc (off (fb m0) lo) len ∧ Saved st.data m')
    (cont : ∀ m', St m0 8 m' → Q st.data m' →
      NativeRustcVm.SameOutside st.data.dmem m'.dmem
        (fun q ↦ NativeRustcVm.InRange (stackBelow st.data Nc) Nc q ∨
          NativeRustcVm.InRange (off (fb m0) lo) len q) →
      (∀ r, calleeSaved r = true → reg m' r = reg st.data r) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  refine Fr.call (pre_parts h).1 N_ge (c := 0) (lo := lo) (len := len) (by omega)
    (by simpa using hle) (fun p hp ↦ ⟨Nat.zero_le _, hEnd.trans (slots_hi p hp), slots_le p hp⟩)
    (hEnd.trans (by native_decide)) (fun _ hq ↦ outs_not_frame h hq) (fun _ hq ↦ .inr hq)
    hspec fr hpc hpre (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hpost m' hq).1 (fun _ p ↦ p.symm),
      (hpost m' hq).2⟩) cont

end

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {cs : Array ColumnClaimW} {m0 : MachineData}

public theorem mleStep (h : PublicInputPhasePre a s L pub cs m0) {st : MachineState}
    (fr : St m0 8 st.data) (hr15 : reg st.data .r15 = reg m0 .rdx) {ch : EW}
    (hch : EWAt st.data.dmem (off (fb m0) 64) ch) {i : Nat} (hi : i < 2) {r : Reg64}
    {D : List Directive} {kk : Nat} {S' : SState} (hk : D.IsInfixAt Host.prog kk)
    (hx : exec D pubS = some (S', .call NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel))
    (hmid : MidOk F 0 slots S' = true) (hin0 : In0 S') (hregs : RegsAre S' (mleRegs r))
    (hwr : WrW S' (mleWords i)) (hskip : ∀ w ∈ S'.mem, w.off + w.n ≤ 64 ∨ 88 ≤ w.off)
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hpc : st.pc = Host.addrOf kk) {R : MachineState → Prop}
    (cont : ∀ st1 st2 : MachineState, Match (frameEnv m0 st.data F [(reg m0 .rdx, 32)] (fun _ ↦ 0)
        (Host.addrOf (kk + D.length)).toBitVec) S' st1.data →
      st2.pc = Host.addrOf (kk + D.length) → St m0 8 st2.data →
      EWAt st2.data.dmem (off (fb m0) 88) (limbValue pub ch i) →
      EWAt st2.data.dmem (off (fb m0) 64) ch →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ j, 112 ≤ j → j < 856 → st2.data.dmem.get? (off (fb m0) j) = st1.data.dmem.get? (off (fb m0) j)) →
      NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (NativeRustcVm.InRange (stackBelow m0 N) N) →
      Kept st.data.dmem st2.data.dmem →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  refine blkPub h fr hr15 hk hx hmid hin0 hpc fun st1 fr1 hm hs1 hpc1 ↦ ?_
  have hwf := wfPub h fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (kk + D.length)).toBitVec)
  have hdi : reg st1.data .rdi = off (fb m0) 88 :=
    (hm.regs _ _ (hregs (.rdi, .ptr 0 88) (by simp [mleRegs]))).trans (eval_ptr0 88)
  have hdx : reg st1.data .rdx = off (fb m0) 16 :=
    (hm.regs _ _ (hregs (.rdx, .ptr 0 16) (by simp [mleRegs]))).trans (eval_ptr0 16)
  have h8 : reg st1.data .r8 = off (fb m0) 64 :=
    (hm.regs _ _ (hregs (.r8, .ptr 0 64) (by simp [mleRegs]))).trans (eval_ptr0 64)
  have hsi : reg st1.data .rsi = 2#64 := hm.regs _ _ (hregs (.rsi, .lit 2) (by simp [mleRegs]))
  have hcx : reg st1.data .rcx = 2#64 := hm.regs _ _ (hregs (.rcx, .lit 2) (by simp [mleRegs]))
  have h9 : reg st1.data .r9 = 1#64 := hm.regs _ _ (hregs (.r9, .lit 1) (by simp [mleRegs]))
  have hword := fun (o : Nat) (v : Sym) (hv : (o, v) ∈ mleWords i) (ho : o + 8 ≤ F + 8) ↦
    wordW (m0 := m0) hm ho (hwr (o, v) hv)
  have ha0 := hword 16 (.load 1 (8 * i) 8) (by simp [mleWords]) (by native_decide)
  have ha1 := hword 40 (.load 1 (8 * i + 16) 8) (by simp [mleWords]) (by native_decide)
  rw [NativeRustcVmX64.Arrays.eval_load, load_pub h fr (by omega)] at ha0
  rw [NativeRustcVmX64.Arrays.eval_load, show 8 * i + 16 = 8 * (2 + i) by omega,
    load_pub h fr (by omega)] at ha1
  have hv0 : EWAt st1.data.dmem (off (fb m0) 16) (EW.ofK pub[i]!) := by
    refine ewAt_words ?_ ?_ ?_
    · change NativeRustcVm.WordAt _ _ pub[i]!
      simpa only [getElem!_pos pub i (by omega)] using ha0
    · rw [off_off]; exact hword 24 (.lit 0) (by simp [mleWords]) (by native_decide)
    · rw [off_off]; exact hword 32 (.lit 0) (by simp [mleWords]) (by native_decide)
  have hv1 : EWAt st1.data.dmem (off (off (fb m0) 16) 24) (EW.ofK pub[2 + i]!) := by
    rw [off_off]
    refine ewAt_words ?_ ?_ ?_
    · change NativeRustcVm.WordAt _ _ pub[2 + i]!
      simpa only [getElem!_pos pub (2 + i) (by omega)] using ha1
    · rw [off_off]; exact hword 48 (.lit 0) (by simp [mleWords]) (by native_decide)
    · rw [off_off]; exact hword 56 (.lit 0) (by simp [mleWords]) (by native_decide)
  have hc : EWAt st1.data.dmem (off (fb m0) 64) ch := by
    refine NativeRustcVm.Layout.EWAt.of_same hch (n := 24) (fun j hj ↦ ?_) (by native_decide)
    rw [off_add]
    exact word_block_keep hwf hm (writesIn_of_mid hmid) (by unfold F; omega)
      fun w hw ↦ (hskip w hw).imp (by omega) (by omega)
  have hat := at_call h fr1
  have hO := local_out h hat le_mle (o := 88) (n := 24) (by native_decide) (by native_decide)
  have hV := local_out h hat le_mle (o := 16) (n := 48) (by native_decide) (by native_decide)
  have hC := local_out h hat le_mle (o := 64) (n := 24) (by native_decide) (by native_decide)
  have hpre : MleOfMultilinearEvalPre st1.data := by
    unfold MleOfMultilinearEvalPre SliceOk EWResultOk EWResultApart
    rw [hdi, hsi, hdx, hcx, h8, h9]
    exact ⟨(ctx h N_ge).stackOk hat le_mle, rfl, by native_decide,
      ⟨⟨hV.1, hV.2.1⟩, hV.2.2.2.2.1⟩, ⟨⟨hC.1, hC.2.1⟩, hC.2.2.2.2.1⟩,
      ⟨⟨hO.1, hO.2.1⟩, hO.2.2.2.2.1⟩,
      locals_apart h (by native_decide) (by native_decide) (.inr (by native_decide)),
      locals_apart h (by native_decide) (by native_decide) (.inr (by native_decide))⟩
  refine callLocal h le_mle (by decide : 88 + 24 ≤ 856) hmle fr1 hpc1 hpre
    (fun m' hp ↦ ⟨by rw [← hdi]; exact hp.2.1, hp.2.2⟩)
    fun m2 fr2 hpost hs2 hcs2 ↦ ?_
  refine cont st1 ⟨m2, _⟩ hm rfl fr2 ?_ ?_ hcs2 ?_ ?_ (fun p hp ↦ hpost.2.2.2 p (hm.kept hwf p hp))
  · have hv := hpost.1
    rw [hdi, hdx, hcx, h8, h9, ewAt_slice_two hv0 hv1, ewAt_slice_one hc] at hv
    simpa only [limbValue] using hv
  · refine NativeRustcVm.Layout.EWAt.of_same hc
      (local_keep h hat le_mle hs2 (o := 64) (n := 24) (by native_decide) (by native_decide) (fun q hq hq' ↦ ?_)) (by native_decide)
    exact NativeRustcVm.Apart.not_inRange
      (locals_apart h (by native_decide) (by native_decide) (.inr (by native_decide))) hO.2.1 hC.2.1 hq hq'
  · intro j hj hj'
    have hK := local_keep h hat le_mle hs2 (o := 112) (n := 744) (by native_decide) (by native_decide)
      (fun q hq hq' ↦ NativeRustcVm.Apart.not_inRange (locals_apart h (by native_decide) (by native_decide) (.inl (by native_decide)))
        hO.2.1 (local_out h hat le_mle (o := 112) (n := 744) (by native_decide) (by native_decide)).2.1 hq hq')
    simpa only [off_add, show 112 + (j - 112) = j by omega] using hK (j - 112) (by omega)
  · exact (hs1.trans hs2).mono fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact frame_in h hq
      · exact callee_in h hat le_mle hq
      · exact local_in h (by native_decide) hq


/-- A claim's value, either the evaluator's 24-byte local or the pinned read-only zero. -/
public structure ClaimArg (m0 m : MachineData) (b : BitVec 64) (v : EW) : Prop where
  value : EWAt m.dmem b v
  noWrap : NoWrap b 24
  offRet : Apart b 24 (fb m0) 8
  offClaims : Apart (reg m0 .rcx) claimsBytes b 24
  offCallee : ∀ d, At m0 F d → OffStack d b 24 pushClaimStack

public theorem local_claimArg (h : PublicInputPhasePre a s L pub cs m0) {m : MachineData} {v : EW}
    (hv : EWAt m.dmem (off (fb m0) 88) v) : ClaimArg m0 m (off (fb m0) 88) v := by
  have c := ctx h N_ge
  have hn := c.noWrap_frame
  change (fb m0).toNat + (F + 8) ≤ 2 ^ 64 at hn
  have hret := locals_apart h (o := 88) (n := 24) (p := 0) (l := 8)
    (by native_decide) (by native_decide) (.inr (by native_decide))
  rw [off_zero] at hret
  exact ⟨hv, by unfold NoWrap; rw [toNat_off (by unfold F at hn; omega)]; unfold F at hn; omega,
    hret, c.apart_of_stack (pre_parts h).2.2.2.2.1.2.2.2.2.1 (by native_decide),
    fun _ hat ↦ c.apart_frame_callee hat le_push (by native_decide) (by native_decide)⟩

public theorem zero_claimArg (h : PublicInputPhasePre a s L pub cs m0) {m : MachineData}
    (fr : St m0 8 m) : ClaimArg m0 m (rodataAddr .zero) 0 := by
  obtain ⟨hr, ht, hc⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hz : EWAt m0.dmem (rodataAddr .zero) 0 := NativeRustcVm.RodataAt.zero hr
  have hn : NoWrap (rodataAddr .zero) 24 := RodataAt.noWrap hr .zero
  have hs : Apart (rodataAddr .zero) 24 (stackBelow m0 N) (N + 8) := RodataAt.apart hr .zero
  have hclaims : Apart (reg m0 .rcx) claimsBytes (rodataAddr .zero) 24 := hc .zero
  have hread : ReadIn m0 (rodataAddr .zero) 24 N (wsOf m0) := by
    refine ⟨⟨hz.mapped, hn⟩, hs, ?_⟩
    intro b hb
    simp only [wsOf, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Apart.symm' (ht .zero)
    · exact Apart.symm' hclaims
  have hret := (ctx h N_ge).apart_of_stack hs (o := 0) (k := 8) (by native_decide)
  rw [off_zero] at hret
  exact ⟨NativeRustcVm.Layout.EWAt.of_same hz (same_in h fr hread) (by native_decide), hn, hret,
    hclaims, fun _ hat ↦ (ctx h N_ge).apart hat le_push hs⟩

public theorem pushStep (h : PublicInputPhasePre a s L pub cs m0) {st : MachineState}
    (fr : St m0 8 st.data) {cs' : Array ColumnClaimW} {ch v : EW} {b : BitVec 64}
    (hcl : ClaimsWAt st.data.dmem (reg m0 .rcx) cs') (hpt : PtW m0 st.data.dmem ch 0)
    (hv : ClaimArg m0 st.data b v) (hrbx : reg st.data .rbx = reg m0 .rcx)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (max (vcOf L) 1))
    {col : Nat} (hcol : col < 2 ^ 64) {sym : Sym} {D : List Directive} {kk : Nat} {S' : SState}
    (hk : D.IsInfixAt Host.prog kk)
    (hx : exec D (stO 8) = some (S', .call NativeRustcVmX64.Vm.PushClaim.entryLabel))
    (hmid : MidOk F 0 slots S' = true) (hsmall : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 8)
    (hregs : RegsAre S' (pushRegs col sym))
    (harg : sym.eval (frameEnv m0 st.data F [] (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec) = b)
    (hpush : ∀ cs, Spec (Labels.label NativeRustcVmX64.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    (hpc : st.pc = Host.addrOf kk) {R : MachineState → Prop}
    (cont : ∀ st1 st2 : MachineState, Match (frameEnv m0 st.data F [] (fun _ ↦ 0)
        (Host.addrOf (kk + D.length)).toBitVec) S' st1.data →
      st2.pc = Host.addrOf (kk + D.length) → St m0 8 st2.data →
      (if cs'.size < claimCap then boolRet st2.data = 1 ∧ ClaimsWAt st2.data.dmem (reg m0 .rcx)
          (cs'.push ⟨col, pt ch (vcOf L), v⟩) else boolRet st2.data = 0) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ j, 64 ≤ j → j < 856 → st2.data.dmem.get? (off (fb m0) j) = st.data.dmem.get? (off (fb m0) j)) →
      NativeRustcVm.SameOutside st.data.dmem st2.data.dmem
        (fun q ↦ NativeRustcVm.InRange (stackBelow m0 N) N q ∨
          NativeRustcVm.InRange (reg m0 .rcx) claimsBytes q) →
      Kept st.data.dmem st2.data.dmem → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  refine blk h fr hk hx hmid (fun w hw ↦ (hsmall w hw).1) hpc fun st1 fr1 hm hs1 hpc1 ↦ ?_
  have hwf := wfF h fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (kk + D.length)).toBitVec)
  have e1di : reg st1.data .rdi = reg m0 .rcx :=
    (hm.regs _ _ (hregs (.rdi, .reg .rbx) (by simp [pushRegs]))).trans hrbx
  have e1dx : reg st1.data .rdx = off (fb m0) 112 :=
    (hm.regs _ _ (hregs (.rdx, .ptr 0 112) (by simp [pushRegs]))).trans (eval_ptr0 112)
  have e1cx : reg st1.data .rcx = BitVec.ofNat 64 (max (vcOf L) 1) :=
    (hm.regs _ _ (hregs (.rcx, .reg .r14) (by simp [pushRegs]))).trans hr14
  have e1si : (reg st1.data .rsi).toNat = col := by
    rw [show reg st1.data .rsi = BitVec.ofNat 64 col from hm.regs _ _ (hregs (.rsi, .lit col) (by simp [pushRegs])),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcol]
  have e18 : reg st1.data .r8 = b := (hm.regs _ _ (hregs (.r8, sym) (by simp [pushRegs]))).trans harg
  have p := pre_parts h
  have hvc := p.2.2.2.2.2.2.2.2.1
  have e1cxn : (reg st1.data .rcx).toNat = max (vcOf L) 1 := by rw [e1cx, BitVec.toNat_ofNat]; omega
  have ho := p.2.2.2.2.1
  have hat := at_call h fr1
  have c := ctx h N_ge
  have hout := local_out h hat le_push (o := 112) (n := 24 * max (vcOf L) 1) (by native_decide) (by unfold F; omega)
  have hcl1 := claims_keep h hs1 (fun _ hq ↦ frame_in h hq) hcl
  have hk1 := hm.kept hwf
  have hval : EWAt st1.data.dmem b v := by
    refine NativeRustcVm.Layout.EWAt.of_same hv.value (n := 24) (fun j hj ↦ ?_) (by native_decide)
    exact sameOutside_low hwf hm (r := 0) (hi := 8) rfl (by native_decide) hsmall _
      (NativeRustcVm.Apart.not_inRange_add hv.offRet hv.noWrap (c.noWrap_frame.mono (by native_decide)) hj)
  have hpt1 : PtW m0 st1.data.dmem ch 0 := hpt.keep fun j hj hj' ↦
    word_block_keep hwf hm (writesIn_of_mid hmid) (by unfold F; omega)
      fun w hw ↦ .inl ((hsmall w hw).2.trans (by omega))
  have hpre : PushClaimPre cs' st1.data := by
    unfold PushClaimPre SliceOk EWArgOk
    rw [e1di, e1dx, e1cxn, e18]
    exact ⟨c.stackOk hat le_push, hcl1, ⟨Mapped.keeps ho.1 fr1.frame.kept, ho.2.1⟩,
      c.apart hat le_push ho.2.2.2.2.1, ⟨⟨hout.1, hout.2.1⟩, hout.2.2.2.2.1⟩,
      c.apart_of_stack ho.2.2.2.2.1 (by unfold F; omega), ⟨hval.mapped, hv.noWrap, hv.offCallee _ hat⟩, hv.offClaims⟩
  refine Fr.call p.1 N_ge (c := 0) (lo := 0) (len := 0) (by omega) (by simpa using le_push)
    (fun p hp ↦ ⟨Nat.zero_le _, Nat.zero_le _, slots_le p hp⟩) (by omega)
    (fun _ hq ↦ outs_not_frame h hq) (X := NativeRustcVm.InRange (reg m0 .rcx) claimsBytes)
    (fun _ hq ↦ .inl (.inr hq)) (hpush cs') fr1 hpc1 hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun q hq' ↦ by
      rw [e1di] at hq'; exact hq'.symm), hq.2.2⟩)
    fun m2 fr2 hpost hs2 hcs2 ↦ ?_
  have hpointCap : (reg st1.data .rcx).toNat ≤ pointCap := by rw [e1cxn]; unfold pointCap; omega
  have hres := hpost.1
  simp only [hpointCap, and_true] at hres
  rw [e1di, e1si, e18, NativeRustcVm.ewOf_of_ewAt hval, e1dx, e1cx,
    slice_pt hpt1 (by omega) (by omega), pt_max] at hres
  refine cont st1 ⟨m2, _⟩ hm rfl fr2 hres hcs2 ?_ ?_ (fun p hp ↦ hpost.2.2.2 p (hk1 p hp))
  · intro j hj hj'
    have hlocal := local_out h hat le_push (o := 64) (n := 792) (by native_decide) (by native_decide)
    have hK := local_keep h hat le_push hs2 (o := 64) (n := 792) (by native_decide) (by native_decide)
      (fun q hq hq' ↦ NativeRustcVm.Apart.not_inRange
        (c.apart_of_stack ho.2.2.2.2.1 (by native_decide)) ho.2.1 hlocal.2.1 hq hq')
    have hkeep : m2.dmem.get? (off (fb m0) j) = st1.data.dmem.get? (off (fb m0) j) := by
      simpa only [off_add, show 64 + (j - 64) = j by omega] using hK (j - 64) (by omega)
    exact hkeep.trans
      (word_block_keep hwf hm (writesIn_of_mid hmid) (by unfold F; omega)
        fun w hw ↦ .inl ((hsmall w hw).2.trans (by omega)))
  · exact (hs1.trans hs2).mono fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl (frame_in h hq)
      · exact .inl (callee_in h hat le_push hq)
      · exact .inr hq

end

end NativeRustcVmX64.Tables.PublicInputPhase
