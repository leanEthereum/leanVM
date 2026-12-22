module

public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfGkrStep.Names
public import NativeRustcVmArm.Bus.GkrStep.Frame

/-! Sample the combiner, evaluate the initial claim, and run the GKR sumcheck. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr NativeRustcVm.Sumcheck
open NativeRustcVm (EWAt EWsAt wordOf ewOf)

public section

abbrev HFr (m0 : MachineData) := Fr m0 2096 gkrStepStack slots keep (InRange m0.regs.X0.toBitVec tstateBytes)

private theorem HFr.full {m0 m : MachineData} (hf : HFr m0 m) : SFr m0 m where
  sp := hf.sp
  keep := hf.keep
  slots := hf.slots
  same := NativeRustcVm.SameOutside.mono hf.same fun _ hz ↦ hz.elim .inl (.inr ∘ .inl)
  kept := hf.kept

private structure Route (m0 m : MachineData) : Prop where
  step : m.regs.getXReg .X19 = m0.regs.X1
  state : m.regs.getXReg .X20 = m0.regs.X2
  transcript : m.regs.getXReg .X21 = m0.regs.X0

private theorem Route.call {m0 m m' : MachineData} (hr : Route m0 m)
    (hc : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : Route m0 m' :=
  ⟨(hc .X19 rfl).trans hr.step, (hc .X20 rfl).trans hr.state, (hc .X21 rfl).trans hr.transcript⟩

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

private theorem state_head (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : HFr m0 m) :
    GkrStateWAt m.dmem m0.regs.X2.toBitVec g0 := by
  have hg := pre_gs h
  have ho := pre_gk h
  have hs : NativeRustcVm.Layout.Same m0.dmem m.dmem m0.regs.X2.toBitVec gkrStateBytes :=
    Bus.Fr.bytes_eq hf h.1 ho.2.1 ho.2.2.2.2.1 fun _ hj ↦
      (p_apart h (NativeRustcVm.inRange_add hj (by native_decide))).1
  refine ⟨hg.values_size, NativeRustcVm.Layout.BytesAt.of_same hg.values hs ?_, ?_⟩
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hg.values_size]
    native_decide
  · exact NativeRustcVm.Layout.BufEWAt.of_same hg.point (hs.sub (o := 72) (k := 1520) (by native_decide)) (by native_decide)

private theorem keep_local {m m' : MachineData} {N o n i : Nat} {bs : List UInt8}
    (h : GkrStepPre a s0 g0 m0) (hf : SFr m0 m) (hle : 2096 + N ≤ gkrStepStack)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨
      InRange m0.regs.X0.toBitVec tstateBytes q ∨ InRange (loc m0 o) n q))
    (hon : o + n ≤ 2096) (hi : i + bs.length ≤ 2096)
    (hd : i + bs.length ≤ o ∨ o + n ≤ i) (hb : NativeRustcVm.BytesAt m.dmem (loc m0 i) bs) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 i) bs := by
  have hN := h.1.2.1
  refine Bus.Gkr.keep_frame hf.sp (by omega) hs hi (fun j hj hq ↦ ?_) hb
  rcases hq with hq | hq
  · exact tstate_not_frame (ctx h) hq (NativeRustcVm.inRange_add (show i + j < 2096 by omega) (by omega))
  · exact Bus.Gkr.not_loc (by omega) hon (show i + j < 2096 by omega) (by omega) hq

private theorem loaded_word {m : MachineData} {o : Nat} {x : UInt64}
    (hw : NativeRustcVm.WordAt m.dmem (loc m0 o) x) :
    (envF m0 m).load 0 o 8 = x.toBitVec := by
  rw [Tables.load8, Env.base_eq (rfl : (envF m0 m).regions[0]? = some (base m0 2096, 2096))]
  change (wordOf m.dmem (loc m0 o)).toBitVec = x.toBitVec
  rw [NativeRustcVm.wordOf_of_wordAt hw]

private theorem finish_head (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {m : MachineData} (hf : HFr m0 m) (ha : Args m0 g0.point.size m)
    {c : EW} (hξ : EWAt m.dmem (loc m0 1976) c)
    {R : Option ((Array EW × EW) × TState)}
    (hR : run0 s0 g0 m0 = R.bind fun r ↦ gkrChildren m0.regs.X1.toNat c r.1.2 r.1.1 r.2)
    (ho : SumcheckOut m.dmem m0.regs.X0.toBitVec a (loc m0 1544) (loc m0 32) R)
    (hn : ∀ xs cl s, R = some ((xs, cl), s) → xs.size = g0.point.size)
    (cont : ∀ m c cl xs s, AtChildren a s0 g0 m0 c cl xs s m →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  refine Bus.Gkr.Fr.runBlock h.1 N_ge rfl hf (b3_in_code.trans hp.1 (by simp [b3])) run_b3 rfl rfl
    (by native_decide) (by native_decide) fun st hf3 hd3 hm3 hpc3 ↦ ?_
  have ha3 : Args m0 g0.point.size st.data := ha.block hm3 (by native_decide)
  have htag : ∀ z : UInt64, NativeRustcVm.WordAt m.dmem (loc m0 1544) z →
      (SBool.cmp .eq .W64 (.load 0 1544 8) (.lit 0)).eval (envF m0 m) = decide (z.toNat = 0) := by
    intro z hz
    simp only [SBool.eval, Sym.eval, loaded_word (m0 := m0) hz]
    exact Tables.cmp_eq_lit _ _ (by native_decide)
  change st.pc = if (SBool.cmp .eq .W64 (.load 0 1544 8) (.lit 0)).eval (envF m0 m) then
    Labels.label label_14 else Host.addrOf (k + b4Offset) at hpc3
  cases hr : R with
  | none =>
    have h0 : NativeRustcVm.WordAt m.dmem (loc m0 1544) 0 := by simpa [hr, SumcheckOut, OptEWAt] using ho.1
    have hpc : st.pc = Labels.label label_14 := by simpa [htag 0 h0] using hpc3
    have hp14 : Labels.label label_14 = Host.addrOf (k + b29Offset) := hp.label label_14_at
    exact Bus.Gkr.at_pc (hpc.trans hp14) (fail_spec hp h (HFr.full hf3) (by simp [hR, hr]))
  | some p =>
    obtain ⟨⟨xs, cl⟩, s⟩ := p
    have h1 : NativeRustcVm.WordAt m.dmem (loc m0 1544) 1 ∧ EWAt m.dmem (loc m0 1552) cl := by
      simpa only [hr, Option.map_some, OptEWAt, off, NativeRustcVm.addr_add_add] using ho.1
    have hp3 : st.pc = Host.addrOf (k + b4Offset) := by simpa [htag 1 h1.1] using hpc3
    refine Bus.Gkr.at_pc hp3 (Bus.Gkr.Fr.runBlock h.1 N_ge rfl hf3
      (b4_in_code.trans hp.1 (by simp [b4])) run_b4 rfl rfl (by native_decide) (by native_decide)
      fun stz hfz hdz hmz hpcz ↦ ?_)
    have eq0 : stz.data.regs.X0.toBitVec = loc m0 1544 := reg_loc (r := .X0) (o := 1544) hmz rfl
    have eq2 : stz.data.regs.X2.toNat = 288 := reg_nat (r := .X2) (n := 288) hmz rfl (by native_decide)
    have hcl := (NativeRustcVm.ewAt_iff.mp h1.2)
    have hclz : ClaimRegs cl stz.data := by
      have hd : st.data.dmem = m.dmem := hd3
      have load (o : Nat) (x : UInt64) (hx : NativeRustcVm.WordAt m.dmem (loc m0 o) x) :
          (envF m0 st.data).load 0 o 8 = x.toBitVec := loaded_word (m0 := m0) (by rwa [hd])
      refine ⟨UInt64.toBitVec_inj.mp ((hmz.regs .X28 _ rfl).trans (load 1552 cl.c0 hcl.1)),
        UInt64.toBitVec_inj.mp ((hmz.regs .X27 _ rfl).trans (load 1560 cl.c1 (by simpa only [add_loc] using hcl.2.1))),
        UInt64.toBitVec_inj.mp ((hmz.regs .X26 _ rfl).trans (load 1568 cl.c2 (by simpa only [add_loc] using hcl.2.2)))⟩
    have ha_z : Args m0 g0.point.size stz.data := ha3.block hmz (by native_decide)
    refine Tables.memset_call (o := 1544) (n := 288) hms h.1 hfz N_ge keep_callee (by native_decide) (by native_decide)
      (fun _ hz ↦ tstate_not_frame (ctx h) hz) hpcz eq0 eq2 fun mz hfmz _ hcs hsz hkz ↦ ?_
    have hxsize := hn xs cl s hr
    have hξz : EWAt mz.dmem (loc m0 1976) c := by
      refine NativeRustcVm.BytesAt.of_sameOutside (by rw [hdz, hd3]; exact hξ) hsz fun i hi ↦ ?_
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [add_loc]
      exact Bus.Gkr.not_loc (by have := h.1.2.1; have := N_ge; omega) (by native_decide)
        (show 1976 + i < 2096 by omega) (.inr (by omega))
    have hxs : EWsAt mz.dmem (loc m0 32) xs.toList := by
      refine NativeRustcVm.BytesAt.of_sameOutside (by rw [hdz, hd3]; exact ho.2.1 xs cl s hr) hsz fun i hi ↦ ?_
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hxsize] at hi
      have hcap : g0.point.size ≤ 63 := by have := pre_size h; change _ ≤ 63 at this; omega
      rw [add_loc]
      exact Bus.Gkr.not_loc (by have := h.1.2.1; have := N_ge; omega) (by native_decide)
        (show 32 + i < 2096 by omega) (.inl (by omega))
    have hts : TStateAt mz.dmem m0.regs.X0.toBitVec a s := by
      refine (show TStateAt stz.data.dmem m0.regs.X0.toBitVec a s by rw [hdz, hd3]; exact ho.2.2 (xs, cl) s hr).frame hkz
        (fun _ hz ↦ frame_not_tstate (ctx h) (loc_in h (by native_decide) hz)) hsz
    exact cont mz c cl xs s ⟨HFr.full hfmz, by rw [hxsize]; exact ha_z.call hcs, hclz.call hcs,
      by rw [hxsize]; exact pre_size h, hξz, hxs, hts, by rw [hR, hr]; rfl⟩

private theorem sum_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hsc : ∀ s c pt, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel)
      (SumcheckGkrPre a s c pt) (SumcheckGkrPost a s c pt))
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {m : MachineData} (hf : HFr m0 m) (hr : Route m0 m)
    (hξ : EWAt m.dmem (loc m0 1976) s0.sponge.squeeze.1)
    (hi : EWAt m.dmem (loc m0 8) (polyEval g0.values s0.sponge.squeeze.1))
    (hts : TStateAt m.dmem m0.regs.X0.toBitVec a { s0 with sponge := s0.sponge.squeeze.2 })
    (cont : ∀ m c cl xs s, AtChildren a s0 g0 m0 c cl xs s m →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  let n := g0.point.size
  let count := 2 ^ m0.regs.X1.toNat + 1
  have hn : n ≤ 63 := by have := pre_size h; change _ ≤ 63 at this; omega
  have hwf := wf_p h hf.full
  have hm : Match (envP m0 m) frG m :=
    Bus.Gkr.match_frameW h.1 N_ge rfl hf.sp (congrArg UInt64.toBitVec hr.state)
  refine exec_then (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf hm fun st hm2 hpc2 ↦ ?_
  have hmem : ∀ w ∈ (Bus.after b2 frG).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 1544 := by
    have hz : (Bus.after b2 frG).mem.all (fun w ↦ decide (w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 1544)) = true := by
      rw [Bus.after_eq run_b2]; native_decide
    exact fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp hz w hw)
  rw [Bus.after_eq run_b2] at hmem
  have hf2 : HFr m0 st.data := Bus.Fr.block hf h.1.2.1 N_ge hm2 hwf rfl
    (fun w hw ↦ ⟨(hmem w hw).1, by have := (hmem w hw).2.2; omega, fun p hp ↦
      .inl (le_trans (hmem w hw).2.2 (le_trans (by native_decide) (slots_ge p hp).1))⟩)
    (fun _ h ↦ False.elim (List.not_mem_nil h)) slots_le
  have hκ (o : Nat) (v : EW) (ho : o + 24 ≤ 2096) (hod : o + 24 ≤ 32 ∨ 1544 ≤ o)
      (he : EWAt m.dmem (loc m0 o) v) : EWAt st.data.dmem (loc m0 o) v := by
    refine Bus.Gkr.keep_block (sizes := [2096, 1592]) hm2 hwf rfl (r := 0) rfl ho ?_ ?_ he
    · intro w hw
      obtain ⟨r, l, u⟩ := hmem w hw
      exact .inl ⟨r, by omega⟩
    · rw [NativeRustcVm.length_ewBytes]
  have hξ2 := hκ 1976 _ (by native_decide) (by native_decide) hξ
  have hi2 := hκ 8 _ (by native_decide) (by native_decide) hi
  have hts2 : TStateAt st.data.dmem m0.regs.X0.toBitVec a { s0 with sponge := s0.sponge.squeeze.2 } :=
    hts.frame (hm2.kept hwf) (fun _ hz ↦ frame_not_tstate (ctx h) hz)
      (NativeRustcVm.SameOutside.mono (hm2.sameOutside hwf) fun _ hz ↦
        Bus.Written.inRange (r := 0) rfl (ctx h).noWrap_fr
          (fun w hw ↦ ⟨(hmem w hw).1, by have := (hmem w hw).2.2; omega⟩) hz)
  have hpoint := (state_head h hf).point
  have hload : (envP m0 m).load 1 72 8 = n.toUInt64.toBitVec := by
    rw [Tables.load8, Env.base_eq (rfl : (envP m0 m).regions[1]? = some (m0.regs.X2.toBitVec, 1592))]
    exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt hpoint.2.1)
  have hnword : n.toUInt64.toNat = n := Tables.toNat_toUInt64 (by omega)
  have hcmp : CmpOp.ult.apply .W64 n.toUInt64.toBitVec (BitVec.ofNat 64 64) = true := by
    rw [Tables.cmp_ult_lit _ _ (by native_decide), hnword]; exact decide_eq_true (by omega)
  have hsel (r : XReg) (hv : (Bus.after b2 frG).reg r = some
      (.ite (.cmp .ult .W64 (.load 1 72 8) (.lit 64)) (.load 1 72 8) (.lit 0))) :
      (st.data.regs.getXReg r).toNat = n := by
    rw [Bus.after_eq run_b2] at hv
    have he := hm2.regs r _ hv
    simp only [Sym.eval, SBool.eval, hload, hcmp, ↓reduceIte] at he
    exact (congrArg BitVec.toNat he).trans hnword
  have hr19 : st.data.regs.getXReg .X19 = m0.regs.X1 := (reg_of (r' := .X19) hm2 rfl).trans hr.step
  have hr20 : st.data.regs.getXReg .X20 = m0.regs.X2 := UInt64.toBitVec_inj.mp (by
    rw [hm2.regs .X20 _ rfl]; simp [Sym.eval])
  have hr21 : st.data.regs.getXReg .X21 = m0.regs.X0 := (reg_of (r' := .X21) hm2 rfl).trans hr.transcript
  have hr23 : (st.data.regs.getXReg .X23).toNat = 2 ^ m0.regs.X1.toNat := by
    have he := hm2.regs .X23 _ rfl
    simp only [Sym.eval, Env.ofMachine_regs] at he
    rw [hr.step, lsl_one _ (pre_step h)] at he
    exact (congrArg BitVec.toNat he).trans (by
      rcases arity_cases (pre_step h) with h2 | h4 <;> first | rw [h2]; native_decide | rw [h4]; native_decide)
  have hr24 : (st.data.regs.getXReg .X24).toBitVec = dst m0 80 := by
    rw [hm2.regs .X24 _ rfl]; simp [Sym.eval, dst]
  have ha2 : Args m0 n st.data := ⟨hr19, hr20, hr21, hsel .X22 rfl, hr23, hr24, reg_loc hm2 rfl⟩
  have e0 : st.data.regs.X0.toBitVec = loc m0 1544 := reg_loc (r := .X0) (o := 1544) hm2 rfl
  have e1 : st.data.regs.X1 = m0.regs.X0 := (reg_of (r := .X1) (r' := .X21) hm2 rfl).trans hr.transcript
  have e2 : st.data.regs.X2.toBitVec = loc m0 8 := reg_loc (r := .X2) (o := 8) hm2 rfl
  have e3 : st.data.regs.X3.toNat = count := by
    have he := hm2.regs .X3 _ rfl
    simp only [Sym.eval, Env.ofMachine_regs] at he
    rw [hr.step, orr_one _ (pre_step h)] at he
    exact (congrArg BitVec.toNat he).trans (by
      unfold count; rcases arity_cases (pre_step h) with h2 | h4 <;> first | rw [h2]; native_decide | rw [h4]; native_decide)
  have e4 : st.data.regs.X4.toBitVec = dst m0 80 := by
    rw [show st.data.regs.X4 = st.data.regs.getXReg .X4 from rfl, hm2.regs .X4 _ rfl]
    simp [Sym.eval, SBool.eval, hload, hcmp, dst]
  have e5 : st.data.regs.X5.toNat = n := hsel .X5 rfl
  have e6 : st.data.regs.X6.toBitVec = loc m0 32 := reg_loc (r := .X6) (o := 32) hm2 rfl
  have e7 : st.data.regs.X7.toNat = n := hsel .X7 rfl
  let cl := polyEval g0.values s0.sponge.squeeze.1
  let sq := { s0 with sponge := s0.sponge.squeeze.2 }
  have hat := at_ h hf2.full
  have hch : 32 + 24 * n ≤ 1544 := by omega
  have hp0 := pre_gk h
  have hpSub := (ctx h).outOk_sub hat le_sc hp0
  have hpBytes : 80 + 24 * n ≤ gkrStateBytes := by rw [gkrStateBytes_eq]; omega
  have hpoint2 := (state_head h hf2).point.2.2
  have hpnw : m0.regs.X2.toBitVec.toNat + gkrStateBytes ≤ 2 ^ 64 := hpSub.2.1
  have hpa : (dst m0 80).toNat = m0.regs.X2.toBitVec.toNat + 80 :=
    NativeRustcVm.toNat_add_ofNat (by rw [gkrStateBytes_eq] at hpnw; omega)
  have subP {x l} (ha : Apart m0.regs.X2.toBitVec gkrStateBytes x l) : Apart (dst m0 80) (24 * n) x l :=
    NativeRustcVm.Apart.mono ha (by rw [hpa]; omega) (by rw [hpa]; omega) (Nat.le_refl _) (Nat.le_refl _)
  have hpre : SumcheckGkrPre a sq cl g0.point st.data := by
    unfold SumcheckGkrPre SumcheckOk SumcheckPointOk
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    have hc : 2 ≤ count ∧ count ≤ maxCount := by
      unfold count; rcases arity_cases (pre_step h) with h2 | h4
      · rw [h2]; native_decide
      · rw [h4]; native_decide
    refine ⟨⟨(ctx h).stackOk hat le_sc, (ctx h).rcAt hat le_sc, hts2, (ctx h).tstateOk hat le_sc,
      hc.1, hc.2, (ctx h).outOk hat le_sc (by native_decide), (ctx h).outOk hat le_sc (by omega),
      loc_apart h (by native_decide) (by omega) (.inr hch), hi2, (ctx h).outOk hat le_sc (by native_decide),
      loc_apart h (by native_decide) (by native_decide) (.inl (by native_decide)), loc_apart h (by native_decide) (by omega) (.inl (by native_decide))⟩,
      rfl, ?_⟩
    refine ⟨by simpa only [off, dst, NativeRustcVm.addr_add_add] using hpoint2,
      NativeRustcVm.NoWrap.sub hpSub.2.1 hpBytes, ?_, ?_, ?_, ?_⟩
    · exact subP hpSub.2.2.2.2.1
    · exact subP hpSub.2.2.1
    · exact subP ((ctx h).apart_of_stack (by omega) hp0.2.2.2.2.1).symm
    · exact subP ((ctx h).apart_of_stack (by native_decide) hp0.2.2.2.2.1).symm
  let W := fun q ↦ InRange m0.regs.X0.toBitVec tstateBytes q ∨ InRange (loc m0 8) 1568 q
  have hblockEnd : b2Offset + b2.length = b3Offset := by native_decide
  have hnext : k + b2Offset + b2.length = k + b3Offset := by rw [Nat.add_assoc, hblockEnd]
  have hpc2' : st.pc = Labels.label NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel ∧
      retOf st.data = Host.addrOf (k + b3Offset) := by
    change st.pc = Labels.label NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel ∧
      retOf st.data = Host.addrOf (k + b2Offset + b2.length) at hpc2
    rwa [hnext] at hpc2
  refine Bus.Gkr.Fr.callLocal (o := 8) (n := 1568) (X := W) hf2 h.1.2.1 le_sc keep_callee
    (by native_decide) (by native_decide) (fun _ hz ↦ tstate_not_frame (ctx h) hz) (fun _ hz ↦ hz)
    (hsc sq cl g0.point) hpc2' hpre ?_ fun ms hf3 hq hcs hs ↦ ?_
  · intro m' hq
    obtain ⟨hsm, hsv⟩ := hq.2
    rw [e0, e1, e2, e6, e7] at hsm
    have hm (o l : Nat) (h8 : 8 ≤ o) (hh : o + l ≤ 1576) {q : BitVec 64}
        (hq : InRange (loc m0 o) l q) : InRange (loc m0 8) 1568 q := by
      have ha : (loc m0 8).toNat = m0.regs.SP.toNat - 2096 + 8 := (ctx h).frame_toNat (by native_decide)
      have hb : (loc m0 o).toNat = m0.regs.SP.toNat - 2096 + o := (ctx h).frame_toNat (by omega)
      exact NativeRustcVm.InRange.mono hq ((ctx h).noWrap_frame (by omega)) ((ctx h).noWrap_frame (by native_decide))
        (by rw [ha, hb]; omega) (by rw [ha, hb]; omega)
    refine ⟨NativeRustcVm.SameOutside.mono hsm fun _ hz ↦ ?_, hsv⟩
    exact hz.elim (fun h ↦ .inr (.inr (hm 1544 32 (by native_decide) (by native_decide) h))) fun hz ↦
      hz.elim (fun h ↦ .inr (.inr (hm 32 (24*n) (by native_decide) (by omega) h))) fun hz ↦
        hz.elim (fun h ↦ .inr (.inr (hm 8 24 (by native_decide) (by native_decide) h))) fun hz ↦ hz.elim (.inr ∘ .inl) .inl
  · let r := (sumcheckFn cl count (g0.point[·]?) n).run sq
    have hqout : SumcheckOut ms.dmem m0.regs.X0.toBitVec a (loc m0 1544) (loc m0 32) r := by
      have hh := hq.1
      rwa [e0, e1, e3, e6, e7] at hh
    have hξ3 := keep_local h hf2.full le_sc hs (by native_decide) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (.inr (by native_decide)) hξ2
    have hrun : run0 s0 g0 m0 = r.bind fun x ↦ gkrChildren m0.regs.X1.toNat s0.sponge.squeeze.1 x.1.2 x.1.1 x.2 := by
      rw [run0, gkrStep_run']; rfl
    have hsizes (xs : Array EW) (cl' : EW) (s : TState) (hh : r = some ((xs, cl'), s)) : xs.size = n :=
      sumcheckFn_size cl count (g0.point[·]?) n (s := sq) hh
    exact finish_head hp h hms hf3 (ha2.call hcs) hξ3 hrun hqout hsizes cont

/-- The prologue and the three initial calls. -/
theorem head_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hsc : ∀ s c pt, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel)
      (SumcheckGkrPre a s c pt) (SumcheckGkrPost a s c pt))
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (cont : ∀ m c cl xs s, AtChildren a s0 g0 m0 c cl xs s m →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hwf := Bus.wf_env0 h.1 (F := 2096) N_ge
  have hm := Bus.match_entry h.1 (F := 2096) N_ge rfl
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun st hm0 hpc ↦ ?_
  have hmem : ∀ w ∈ (Bus.after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 2096 := by
    rw [Bus.after_eq run_b0]; native_decide
  rw [Bus.after_eq run_b0] at hmem
  have hf : HFr m0 st.data := Fr.ofPrologue h.1.2.1 N_ge hm0 hwf rfl (by native_decide) slots_le hmem
    (fun _ h ↦ False.elim (List.not_mem_nil h))
  have ht := (pre_ts h).frame (hm0.kept hwf) (fun _ hz ↦ frame_not_tstate (ctx h) hz)
    (NativeRustcVm.SameOutside.mono (hm0.sameOutside hwf) fun _ hz ↦
      Bus.Written.inRange (r := 0) rfl (ctx h).noWrap_fr hmem hz)
  have r0 : Route m0 st.data := ⟨reg_of (r := .X19) (r' := .X1) hm0 rfl,
    reg_of (r := .X20) (r' := .X2) hm0 rfl, reg_of (r := .X21) (r' := .X0) hm0 rfl⟩
  refine Tables.squeeze_call (o := 1976) (ctx h) hsq hf (fun _ hz ↦ (ctx h).not_rc_tstate hz) le_sq keep_callee
    (by native_decide) (by native_decide) (fun _ hz ↦ tstate_not_frame (ctx h) hz) (fun _ hz ↦ hz) hpc
    (reg_loc (r := .X0) (o := 1976) hm0 rfl) (congrArg UInt64.toBitVec (reg_of hm0 (r := .X1) (r' := .X0) rfl)) ht
    fun mq hfq hts hξ hcs _ ↦ ?_
  refine Bus.Gkr.Fr.runBlock h.1 N_ge rfl hfq (b1_in_code.trans hp.1 (by simp [b1])) run_b1 rfl rfl
    (by native_decide) (by native_decide) fun stp hfp hdp hmp hpcp ↦ ?_
  have e0 : stp.data.regs.X0.toBitVec = loc m0 8 := reg_loc (r := .X0) (o := 8) hmp rfl
  have e1 : stp.data.regs.X1 = m0.regs.X2 := (reg_of (r := .X1) (r' := .X20) hmp rfl).trans ((r0.call hcs).state)
  have e2 : stp.data.regs.X2.toNat = 3 := reg_nat (r := .X2) (n := 3) hmp rfl (by native_decide)
  have e3 : stp.data.regs.X3.toBitVec = loc m0 1976 := reg_loc (r := .X3) (o := 1976) hmp rfl
  have rq := r0.call hcs
  have r1 : Route m0 stp.data := ⟨(reg_of (r := .X19) (r' := .X19) hmp rfl).trans rq.step,
    (reg_of (r := .X20) (r' := .X20) hmp rfl).trans rq.state,
    (reg_of (r := .X21) (r' := .X21) hmp rfl).trans rq.transcript⟩
  have c := ctx h
  have hat := at_ h (HFr.full hfp)
  have hg := c.outOk_sub hat le_pe (pre_gk h)
  have hgSub : Readable stp.data m0.regs.X2.toBitVec 72 :=
    ⟨fun i hi ↦ hg.1 i (by have := gkrStateBytes_eq; omega), NativeRustcVm.NoWrap.mono hg.2.1 (by native_decide)⟩
  have hpe0 : PolyEvalPre stp.data := by
    unfold PolyEvalPre SliceOk
    rw [e0, e1, e2, e3]
    have ho := wk h (HFr.full hfp) le_pe (o := 8) (n := 24) (by native_decide)
    have hq := wk h (HFr.full hfp) le_pe (o := 1976) (n := 24) (by native_decide)
    refine ⟨c.stackOk hat le_pe, by native_decide, ⟨hgSub, NativeRustcVm.Apart.mono hg.2.2.2.2.1
      (Nat.le_refl _) (by have := gkrStateBytes_eq; omega) (Nat.le_refl _) (Nat.le_refl _)⟩,
      ho.1, ho.2, hq.1, hq.2, ?_, loc_apart h (by native_decide) (by native_decide) (.inl (by native_decide))⟩
    exact NativeRustcVm.Apart.mono (c.apart_of_stack (o := 8) (k := 24) (by native_decide) (pre_gk h).2.2.2.2.1)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by have := gkrStateBytes_eq; omega)
  refine Bus.Gkr.Fr.callLocal (o := 8) (n := 24) (X := InRange (loc m0 8) 24) hfp h.1.2.1 le_pe keep_callee
    (by native_decide) (by native_decide) (fun _ hz ↦ tstate_not_frame c hz) (fun _ hz ↦ .inr hz)
    hpe hpcp hpe0 ?_ fun mp hfp' hqp hcs' hsp ↦ ?_
  · rintro _ ⟨-, hs, hsv⟩
    rw [e0] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun _ hz ↦ hz.elim .inr .inl, hsv⟩
  · have hv := (state_head h hfp).values
    have hs3 := NativeRustcVm.ewsOf_of_ewsAt hv
    rw [show g0.values.toList.length = 3 by simp [(state_head h hfp).values_size]] at hs3
    have hξpre : EWAt stp.data.dmem (loc m0 1976) s0.sponge.squeeze.1 := by rwa [hdp]
    have hi := hqp.1
    unfold slice at hi
    rw [e0, e1, e2, e3, hs3, NativeRustcVm.ewOf_of_ewAt hξpre] at hi
    have hi' : EWAt mp.dmem (loc m0 8) (polyEval g0.values s0.sponge.squeeze.1) := by simpa using hi
    have hξp := keep_local h (HFr.full hfp) le_pe (NativeRustcVm.SameOutside.mono hsp fun _ hz ↦
        hz.elim .inl (.inr ∘ .inr)) (by native_decide) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (.inr (by native_decide)) hξpre
    exact sum_spec hp h hsc hms hfp' (r1.call hcs') hξp hi'
      (keep_ts h (HFr.full hfp) le_pe (by native_decide) hqp.2.2.2.2 hsp (by rwa [hdp])) cont

end

end NativeRustcVmArm.Bus.GkrStep
