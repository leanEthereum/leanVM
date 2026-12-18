module

public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableSumcheck.Names
public import NativeRustcVmArm.Tables.TablePhase.Facts
public import NativeRustcVm.Tables.Phase

/-! `table_phase` after sampling its challenge and initializing the powers buffer. -/

namespace NativeRustcVmArm.Tables.TablePhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TablePhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVm.Layout (LayoutWAt layoutBytes)
open NativeRustcVm.Bus (BusWAt busBytes busBytes_eq busTotalsOff busTotalsOff_eq)
open NativeRustcVmArm.Sumcheck (Ctx At)
open NativeRustcVm (EWAt EWsAt ewOf)

@[expose] public section

abbrev loc (m0 : MachineData) (o : Nat) : BitVec 64 := base m0 224 + BitVec.ofNat 64 o

def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange m0.regs.X0.toBitVec tstateBytes q ∨ InRange m0.regs.X3.toBitVec tableEvalsBytes q

abbrev PhaseFrame (m0 : MachineData) := Fr m0 224 tablePhaseStack slots keep (outs m0)

abbrev Goal [Labels] (a : NativeRustcVm.Region) (s : TState) (L : LayoutW) (bus : BusResultW)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ TablePhasePost a s L bus m0 st.data

end

public section

theorem N_ge : 224 ≤ tablePhaseStack := by unfold tablePhaseStack; omega

/-- The modeled transcript through a step that writes only in the function's stack. -/
theorem tstate_keep [Labels] {m0 : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {N F : Nat}
    (c : Ctx m0 t a N F) {R : BitVec 64 → Prop} (hR : ∀ q, R q → InRange (stackBelow m0 N) N q)
    {d d' : DataMem} {s : TState} (hts : TStateAt d t a s) (hk : Kept d d')
    (hs : SameOutside d d' R) : TStateAt d' t a s := by
  have hnw : NoWrap (stackBelow m0 N) N := by
    unfold NoWrap; rw [c.stk]; have := c.spN; have := Sumcheck.Ctx.sp_lt m0; omega
  exact hts.frame hk (fun q hq ↦ ⟨NativeRustcVm.Apart.not_inRange c.tok.1.symm hnw c.fp.1.2 (hR q hq),
    NativeRustcVm.Apart.not_inRange c.tok.2.1.symm hnw c.fp.2.1.2 (hR q hq)⟩) hs

theorem local_in_stack [Labels] {m0 : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region}
    {N o n : Nat} (c : Ctx m0 t a N 224) (ho : o + n ≤ 224) {q : BitVec 64}
    (hq : InRange (loc m0 o) n q) : InRange (stackBelow m0 N) N q :=
  c.inRange_frame (NativeRustcVm.InRange.of_sub hq c.noWrap_fr ho)

/-- Callee-saved registers used to route the compiler's pointers. -/
structure Args (m0 m : MachineData) : Prop where
  out : m.regs.getXReg .X19 = m0.regs.X3
  bus : m.regs.getXReg .X20 = m0.regs.X2
  layout : m.regs.getXReg .X21 = m0.regs.X1
  transcript : m.regs.getXReg .X22 = m0.regs.X0

private theorem args_callee : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], calleeSaved r = true := by decide

private theorem args_mid : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], r ∈ mids := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [mids]

private theorem Args.keep {m0 m m' : MachineData} (h : Args m0 m)
    (he : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], m'.regs.getXReg r = m.regs.getXReg r) : Args m0 m' :=
  ⟨(he .X19 (by simp)).trans h.out, (he .X20 (by simp)).trans h.bus,
    (he .X21 (by simp)).trans h.layout, (he .X22 (by simp)).trans h.transcript⟩

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {bus : BusResultW}
  {m0 : MachineData}

private theorem exit_phase (hp : Placed code k) (hS : StackOk m0 tablePhaseStack) {m : MachineData}
    (hfr : PhaseFrame m0 m)
    (hpost : m.regs.X0 = okWord ((tablePhase L bus).run s).isSome ∧
      (∀ x s', (tablePhase L bus).run s = some (x, s') →
        TableEvalsAt m.dmem m0.regs.X3.toBitVec x) ∧
      NextAt m.dmem m0.regs.X0.toBitVec a ((tablePhase L bus).run s)) :
    Eventually (step1 Host.exe) (Goal a s L bus m0) ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hwf := Bus.wf_frame hS N_ge hfr.kept
  have hm := Bus.match_frame hS N_ge rfl hfr.sp
  refine exec_then (b5_in_code.trans hp.1 (by simp [b5])) run_b5 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hok, hmem, h0⟩ := ok_b5
  rw [Bus.after_eq run_b5] at hok hmem h0
  obtain ⟨hret, hsv⟩ := hfr.exit hm' hwf hok
  have hd := hm'.dmem_eq hwf hmem
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hret],
    (Bus.Gkr.reg_of hm' h0).trans hpost.1, by rw [hd]; exact hpost.2.1,
    by rw [hd]; exact hpost.2.2, ?_, hsv⟩
  rw [hd]
  exact NativeRustcVm.SameOutside.mono hfr.same fun _ h ↦
    h.elim (.inr ∘ .inr) fun h ↦ h.elim .inl (.inr ∘ .inl)

/-- Compute the powers and target, then run `table_sumcheck` and restore the caller's frame. -/
theorem tail (hp : Placed code k)
    (hpow : Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hsum : ∀ a s heights bus, Spec (Labels.label NativeRustcVmArm.Vm.TableSumcheck.entryLabel)
      (TableSumcheckPre a s heights bus) (TableSumcheckPost a s heights bus))
    (hpre : TablePhasePre a s L bus m0) {m : MachineData} (hf : PhaseFrame m0 m)
    (hx : Args m0 m) (h23 : (m.regs.getXReg .X23).toBitVec = loc m0 32)
    (hξ : EWAt m.dmem (loc m0 8) s.sponge.squeeze.1)
    (hts : TStateAt m.dmem m0.regs.X0.toBitVec a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (Goal a s L bus m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  obtain ⟨hS, hrc, hT, hts0, htok, heo, hRt, hRe, hLin, hL, hBin, hB⟩ := hpre
  have hN := hS.2.1
  have c : Ctx m0 m0.regs.X0.toBitVec a tablePhaseStack 224 := Bus.Gkr.ctx_of hS hrc hts0 htok N_ge rfl
  have hor : ∀ q, outs m0 q → ¬InRange rcAddr 192 q := fun _ h ↦
    h.elim c.not_rc_tstate (Bus.Gkr.out_not_rc c heo)
  have hof : ∀ q, outs m0 q → ¬InRange (base m0 224) 224 q := fun _ h ↦
    h.elim (Bus.Gkr.tstate_not_frame c) (Bus.Gkr.out_not_frame c heo)
  have hrod : ∀ q, outs m0 q → ∀ t : NativeRustcVm.Data.Item, ¬InRange (rodataAddr t) t.bytes.length q :=
    fun _ h t ↦ h.elim (fun h ↦ not_rodata hts0.footprint.1.2 hRt (fun t ↦ (hT t).2.1) h t)
      (fun h ↦ not_rodata heo.2.1 hRe (fun t ↦ (hT t).2.1) h t)
  have hin : ∀ {x : BitVec 64} {n : Nat}, ReadIn m0 x n tablePhaseStack
      [⟨m0.regs.X0.toBitVec, tstateBytes⟩, ⟨m0.regs.X3.toBitVec, tableEvalsBytes⟩] →
      ∀ j < n, ¬outs m0 (x + BitVec.ofNat 64 j) := fun {x n} h _ hj ho ↦ ho.elim
    (Bus.not_inRange_of_apart (h.2.2 ⟨m0.regs.X0.toBitVec, tstateBytes⟩ (List.mem_cons_self ..))
      h.1.2 hts0.footprint.1.2 hj)
    (Bus.not_inRange_of_apart (h.2.2 ⟨m0.regs.X3.toBitVec, tableEvalsBytes⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      h.1.2 heo.2.1 hj)
  -- Call `powers` on the sampled challenge, with its outputs at offsets 32 through 151.
  have hle_p : 224 + powersStack ≤ tablePhaseStack := by unfold tablePhaseStack; omega
  refine Bus.Gkr.Fr.runBlock hS N_ge rfl hf (b2_in_code.trans hp.1 (by simp [b2])) run_b2 rfl rfl
    (by decide) (by decide) fun stp hfp hdp hmp hpcp ↦ ?_
  obtain ⟨hkp, gp0, gp1, gp2⟩ := ok_b2
  rw [Bus.after_eq run_b2] at hkp gp0 gp1 gp2
  have ep0 : stp.data.regs.X0.toBitVec = loc m0 8 := reg_ptr hmp gp0
  have ep1 : stp.data.regs.X1.toBitVec = loc m0 32 := reg_ptr hmp gp1
  have ep2 : stp.data.regs.X2.toNat = 5 := by
    exact congrArg BitVec.toNat (Bus.Gkr.reg_lit hmp gp2)
  have hpowPre : PowersPre stp.data := by
    unfold PowersPre SliceOk
    rw [ep0, ep1, ep2]
    have h8 := Bus.local_ok (o := 8) (n := 24) hS hle_p (by decide) hfp.kept hfp.sp
    have h32 := Bus.local_ok (o := 32) (n := 120) hS hle_p (by decide) hfp.kept hfp.sp
    refine ⟨hfp.stackOk hS rfl hle_p, h32, h8.1, h8.2, ?_⟩
    change (loc m0 8).toNat + 24 ≤ (loc m0 32).toNat ∨ (loc m0 32).toNat + 24 * 5 ≤ (loc m0 8).toNat
    have h8n : (loc m0 8).toNat = m0.regs.SP.toNat - 224 + 8 := c.frame_toNat (by decide)
    have h32n : (loc m0 32).toNat = m0.regs.SP.toNat - 224 + 32 := c.frame_toNat (by decide)
    rw [h8n, h32n]
    omega
  have hatp := Bus.Gkr.Fr.at_ c hfp hor
  refine Bus.Gkr.Fr.callLocal (o := 32) (n := 120) (X := InRange (loc m0 32) 120)
    hfp hN hle_p keep_callee (fun p h ↦ ⟨by have := (slots_hi p h).1; omega, (slots_hi p h).2⟩)
    (by decide) hof (fun _ h ↦ .inr h) hpow hpcp hpowPre ?_
    fun mp hfpw qp hcsp hsp ↦ ?_
  · rintro _ ⟨-, h, hs⟩
    rw [ep1, ep2] at h
    exact ⟨NativeRustcVm.SameOutside.mono h fun _ h ↦ h.elim .inr .inl, hs⟩
  · have hξp : ewOf stp.data.dmem stp.data.regs.X0.toBitVec = s.sponge.squeeze.1 := by
      rw [hdp, ep0]; exact NativeRustcVm.ewOf_of_ewAt hξ
    let P := powers s.sponge.squeeze.1 5
    have hP5 : P.size = 5 := size_powers _ _
    have hpw : EWsAt mp.dmem (loc m0 32) P.toList := by
      have h := qp.1
      rwa [ep1, ep2, hξp] at h
    have htsp : TStateAt mp.dmem m0.regs.X0.toBitVec a { s with sponge := s.sponge.squeeze.2 } :=
      tstate_keep c (fun _ h ↦ h.elim (fun h ↦ c.inRange_stack hatp hle_p h) (local_in_stack c (by decide)))
        (by rwa [hdp]) qp.2.2.2.2 hsp
    have hxp := hx.keep fun r hr ↦ (hcsp r (args_callee r hr)).trans
      (Bus.Gkr.reg_of hmp (reg_keep hkp (args_mid r hr)))
    have h23p : (mp.regs.getXReg .X23).toBitVec = loc m0 32 := by
      rw [hcsp .X23 rfl, Bus.Gkr.reg_of hmp (reg_keep hkp (by simp [mids])), h23]
    -- Dot the form powers against the bus totals, writing the target at offset 152.
    have hle_d : 224 + dotStack ≤ tablePhaseStack := by unfold tablePhaseStack; omega
    refine Bus.Gkr.Fr.runBlock hS N_ge rfl hfpw (b3_in_code.trans hp.1 (by simp [b3])) run_b3 rfl rfl
      (by decide) (by decide) fun std hfd hdd hmd hpcd ↦ ?_
    obtain ⟨hkd, gd0, gd1, gd2, gd3, gd4⟩ := ok_b3
    rw [Bus.after_eq run_b3] at hkd gd0 gd1 gd2 gd3 gd4
    have ed0 : std.data.regs.X0.toBitVec = loc m0 152 := reg_ptr hmd gd0
    have ed1 : std.data.regs.X1.toBitVec = loc m0 80 := by
      rw [show std.data.regs.X1 = std.data.regs.getXReg .X1 from rfl, reg_add hmd gd1,
        h23p, loc, NativeRustcVm.addr_add_add]
    have ed2 : std.data.regs.X2.toNat = 3 := congrArg BitVec.toNat (Bus.Gkr.reg_lit hmd gd2)
    have ed3 : std.data.regs.X3.toBitVec = m0.regs.X2.toBitVec + BitVec.ofNat 64 busTotalsOff := by
      rw [show std.data.regs.X3 = std.data.regs.getXReg .X3 from rfl, reg_add hmd gd3, hxp.bus, busTotalsOff_eq]
    have ed4 : std.data.regs.X4.toNat = 3 := congrArg BitVec.toNat (Bus.Gkr.reg_lit hmd gd4)
    have hbt := ReadIn.fr hfd hS hle_d (ReadIn.sub (k := 72) (o := busTotalsOff) hBin
      (by rw [busTotalsOff_eq, busBytes_eq]; decide) (by rw [busTotalsOff_eq, busBytes_eq]; decide))
    have hdotPre : DotPre std.data := by
      unfold DotPre SliceOk
      rw [ed0, ed1, ed2, ed3, ed4]
      have h80 := Bus.local_ok (o := 80) (n := 72) hS hle_d (by decide) hfd.kept hfd.sp
      have h152 := Bus.local_ok (o := 152) (n := 24) hS hle_d (by decide) hfd.kept hfd.sp
      exact ⟨hfd.stackOk hS rfl hle_d, h80, ⟨hbt.1, hbt.2.1⟩, h152.1, h152.2⟩
    have hatd := Bus.Gkr.Fr.at_ c hfd hor
    refine Bus.Gkr.Fr.callLocal (o := 152) (n := 24) (X := InRange (loc m0 152) 24)
      hfd hN hle_d keep_callee slots_hi (by decide) hof (fun _ h ↦ .inr h) hdot hpcd hdotPre ?_
      fun md hd qd hcsd hsd ↦ ?_
    · rintro _ ⟨-, h, hs⟩
      rw [ed0] at h
      exact ⟨NativeRustcVm.SameOutside.mono h fun _ h ↦ h.elim .inr .inl, hs⟩
    · have hP5l : P.toList.length = 5 := by simpa using hP5
      have htk : (P.toList.take 2).length = 2 := by simp [hP5]
      have hdr : (P.toList.drop 2).length = 3 := by simp [hP5]
      have hsplit : EWsAt std.data.dmem (loc m0 32) (P.toList.take 2) ∧
          EWsAt std.data.dmem (loc m0 80) (P.toList.drop 2) := by
        have h := hpw
        rw [← List.take_append_drop 2 P.toList, NativeRustcVm.ewsAt_append, htk] at h
        rw [hdd]
        simpa only [loc, NativeRustcVm.addr_add_add] using h
      have hB_d := BusWAt.of_same hB (same_in hfd hS hBin.1.2 hBin.2.1 (hin hBin))
      have htot := NativeRustcVm.ewsOf_of_ewsAt hB_d.totals
      rw [show bus.totals.toList.length = 3 by simp [hB_d.totals_size]] at htot
      change NativeRustcVm.ewsOf std.data.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 busTotalsOff) 3 =
        bus.totals.toList at htot
      have htarget : EWAt md.dmem (loc m0 152) (dot (P.extract 2 5) bus.totals) := by
        have hfp := NativeRustcVm.ewsOf_of_ewsAt hsplit.2
        rw [hdr] at hfp
        have h := qd.1
        unfold slice at h
        rwa [ed0, ed1, ed2, ed3, ed4, hfp, htot, extract_drop hP5] at h
      have hpwd : EWsAt md.dmem (loc m0 32) P.toList := by
        refine Bus.Gkr.keep_frame hfd.sp (by omega) hsd ?_ ?_ (by rwa [hdd])
        · rw [NativeRustcVm.length_ewsBytes, hP5l]; decide
        · intro i hi
          rw [NativeRustcVm.length_ewsBytes, hP5l] at hi
          exact Bus.Gkr.not_loc (by omega) (by decide) (show 32 + i < 224 by omega) (.inl (by omega))
      have htsd : TStateAt md.dmem m0.regs.X0.toBitVec a { s with sponge := s.sponge.squeeze.2 } :=
        tstate_keep c (fun _ h ↦ h.elim (fun h ↦ c.inRange_stack hatd hle_d h) (local_in_stack c (by decide)))
          (by rwa [hdd]) qd.2.2.2.2 hsd
      have hxd := hxp.keep fun r hr ↦ (hcsd r (args_callee r hr)).trans
        (Bus.Gkr.reg_of hmd (reg_keep hkd (args_mid r hr)))
      have h23d : (md.regs.getXReg .X23).toBitVec = loc m0 32 := by
        rw [hcsd .X23 rfl, Bus.Gkr.reg_of hmd (reg_keep hkd (by simp [mids])), h23p]
      -- The table sumcheck takes pointers to the two power slices and to the target.
      have hle_s : 224 + tableSumcheckStack ≤ tablePhaseStack := by unfold tablePhaseStack; omega
      refine Bus.Gkr.Fr.runBlock hS N_ge rfl hd (b4_in_code.trans hp.1 (by simp [b4])) run_b4 rfl rfl
        (by decide) (by decide) fun stq hfq hdq hmq hpcq ↦ ?_
      obtain ⟨gq0, gq1, gq2, gq3, gq4, gq5, gq6⟩ := ok_b4
      rw [Bus.after_eq run_b4] at gq0 gq1 gq2 gq3 gq4 gq5 gq6
      have eq0 : stq.data.regs.X0 = m0.regs.X0 := (Bus.Gkr.reg_of hmq gq0).trans hxd.transcript
      have eq1 : stq.data.regs.X1.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 32 := by
        rw [show stq.data.regs.X1 = stq.data.regs.getXReg .X1 from rfl, reg_add hmq gq1, hxd.layout]
      have eq2 : stq.data.regs.X2 = m0.regs.X2 := (Bus.Gkr.reg_of hmq gq2).trans hxd.bus
      have eq3 : stq.data.regs.X3.toBitVec = loc m0 32 := reg_ptr hmq gq3
      have eq4 : stq.data.regs.X4.toBitVec = loc m0 80 := by
        rw [show stq.data.regs.X4 = stq.data.regs.getXReg .X4 from rfl, reg_add hmq gq4, h23d,
          loc, NativeRustcVm.addr_add_add]
      have eq5 : stq.data.regs.X5.toBitVec = loc m0 152 := reg_ptr hmq gq5
      have eq6 : stq.data.regs.X6 = m0.regs.X3 := (Bus.Gkr.reg_of hmq gq6).trans hxd.out
      have hatq := Bus.Gkr.Fr.at_ c hfq hor
      have hLq := LayoutWAt.of_same hL (same_in hfq hS hLin.1.2 hLin.2.1 (hin hLin))
      have hBq := BusWAt.of_same hB (same_in hfq hS hBin.1.2 hBin.2.1 (hin hBin))
      let outRegions : List NativeRustcVm.Region :=
        [⟨m0.regs.X0.toBitVec, tstateBytes⟩, ⟨m0.regs.X3.toBitVec, tableEvalsBytes⟩]
      let sumRegions := outRegions ++ [⟨loc m0 152, 24⟩]
      have hread : ∀ {x n}, ReadIn m0 x n tablePhaseStack outRegions →
          ReadIn stq.data x n tableSumcheckStack sumRegions := by
        intro x n hi
        have h := ReadIn.fr hfq hS hle_s hi
        refine ⟨h.1, h.2.1, fun w hw ↦ ?_⟩
        simp only [sumRegions, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact h.2.2 w hw
        · exact (c.apart_of_stack (o := 152) (k := 24) (by decide) hi.2.1).symm
      have hlocal : ∀ {o n}, o + n ≤ 152 → ReadIn stq.data (loc m0 o) n tableSumcheckStack sumRegions := by
        intro o n ho
        have h := Bus.local_ok hS hle_s (show o + n ≤ 224 by omega) hfq.kept hfq.sp
        refine ⟨h.1, h.2, fun w hw ↦ ?_⟩
        simp only [sumRegions, outRegions, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact c.apart_of_stack (by omega) htok.1
        · exact c.apart_of_stack (by omega) heo.2.2.2.2.1
        · have ho' : (loc m0 o).toNat = m0.regs.SP.toNat - 224 + o := c.frame_toNat (by omega)
          have ht' : (loc m0 152).toNat = m0.regs.SP.toNat - 224 + 152 := c.frame_toNat (by decide)
          exact .inl (by change (loc m0 o).toNat + n ≤ (loc m0 152).toNat; rw [ho', ht']; omega)
      let s' := { s with sponge := s.sponge.squeeze.2 }
      have hqout : OutOk stq.data stq.data.regs.X0.toBitVec a stq.data.regs.X6.toBitVec tableEvalsBytes
          tableSumcheckStack := by
        rw [eq0, eq6]
        exact c.outOk_sub (Nc := tableSumcheckStack) hatq hle_s heo
      have hqpre : TableSumcheckPre a s' L.tableLogHeights bus stq.data := by
        refine ⟨hfq.stackOk hS rfl hle_s, c.rcAt hatq hle_s, tablesAt_fr hfq hS hle_s hT hrod,
          by rw [eq0, hdq]; exact htsd, by rw [eq0]; exact c.tstateOk hatq hle_s,
          hqout, by rw [eq0]; exact hRt, by rw [eq6]; exact hRe,
          (by rw [eq5]; exact fun item ↦ c.apart_of_stack (by decide) (hT item).2.2),
          ?_, by rw [eq1]; exact hLq.heightsAt, ?_, by rwa [eq2], ?_, ?_, ?_, ?_⟩
        · rw [eq0, eq6, eq5, eq1]
          exact hread (ReadIn.sub hLin (by decide) (by decide))
        · rw [eq0, eq6, eq5, eq2]; exact hread hBin
        · rw [eq0, eq6, eq5, eq3]; exact hlocal (by decide)
        · rw [eq0, eq6, eq5, eq4]; exact hlocal (by decide)
        · rw [eq0, eq5]; exact c.outOk hatq hle_s (by decide)
        · rw [eq5, eq6]; exact c.apart_of_stack (by decide) heo.2.2.2.2.1
      refine Bus.Gkr.Fr.callLocal (o := 152) (n := 24)
        (X := fun q ↦ outs m0 q ∨ InRange (loc m0 152) 24 q)
        hfq hN hle_s keep_callee slots_hi (by decide) hof (fun _ h ↦ h)
        (hsum a s' L.tableLogHeights bus) hpcq hqpre ?_ fun mq hq qq _ _ ↦ ?_
      · rintro _ ⟨-, -, -, h, hs⟩
        rw [eq0, eq6, eq5] at h
        refine ⟨NativeRustcVm.SameOutside.mono h fun _ h ↦ ?_, hs⟩
        exact h.elim (.inr ∘ .inl ∘ .inl) fun h ↦ h.elim
          (.inr ∘ .inl ∘ .inr) fun h ↦ h.elim (.inr ∘ .inr) .inl
      · have hsplit := hpwd
        rw [← List.take_append_drop 2 P.toList, NativeRustcVm.ewsAt_append, htk] at hsplit
        have hcp : arrE stq.data stq.data.regs.X3 2 = P.extract 0 2 := by
          have h := NativeRustcVm.ewsOf_of_ewsAt hsplit.1
          rw [htk] at h
          rw [arrE, eq3, hdq, h, extract_take]
        have hfp : arrE stq.data stq.data.regs.X4 3 = P.extract 2 5 := by
          have hsplit' : EWsAt md.dmem (loc m0 80) (P.toList.drop 2) := by
            simpa only [loc, NativeRustcVm.addr_add_add] using hsplit.2
          have h := NativeRustcVm.ewsOf_of_ewsAt hsplit'
          rw [hdr] at h
          rw [arrE, eq4, hdq, h, extract_drop hP5]
        have ht : ewOf stq.data.dmem stq.data.regs.X5.toBitVec = dot (P.extract 2 5) bus.totals := by
          rw [eq5, hdq]; exact NativeRustcVm.ewOf_of_ewAt htarget
        obtain ⟨q0, q1, q2, -, -⟩ := qq
        rw [hcp, hfp, ht, ← tablePhase_run L bus s] at q0 q1 q2
        rw [eq6] at q1
        rw [eq0] at q2
        exact exit_phase hp hS hq ⟨q0, q1, q2⟩

end

end NativeRustcVmArm.Tables.TablePhase
