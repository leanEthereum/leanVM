module

public import NativeRustcVmArm.Tables.ColumnClaims.Setup
public import NativeRustcVmArm.Arrays.Common
import NativeRustcVmArm.Bus.Frame

/-!
# Entering and leaving an ARM table scan

Each count check either skips the empty table or reaches its point setup with the selected value slice. At the end of the function all paths share one epilogue.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.TableColumnClaims
open NativeRustcVm.Tables
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap)

@[expose] public section

abbrev Goal [Labels] (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW) (m0 : MachineData)
    (st : MachineState) : Prop := st.pc = retOf m0 ∧ TableColumnClaimsPost ev cs m0 st.data

end

public section

private theorem eval_ite_ult [Labels] (env : Env) (c : Sym) (v : Nat) (a b : Sym) :
    (Sym.ite (.cmp .ult .W64 c (.lit v)) a b).eval env =
      if CmpOp.ult.apply .W64 (c.eval env) (BitVec.ofNat 64 v) then a.eval env else b.eval env := by
  simp only [Sym.eval, SBool.eval]
  exact if_congr Iff.rfl rfl rfl

private theorem count_eval [Labels] {m : MachineData} {fb e : BitVec 64}
    {ev : Array (Array EW × Array EW)} {i : Nat} (hev : TableEvalsAt m.dmem e ev) (hi : i < 6) :
    let env := Env.ofMachine m [(fb, 80), (e, lit% tableEvalsBytes)]
    (countAddr i).eval env = e + BitVec.ofNat 64 (lit% tableEvalBytes * i + 736) ∧
      (countBytes i).eval env = BitVec.ofNat 64 (24 * (valsOf ev i).size) := by
  let env := Env.ofMachine m [(fb, 80), (e, lit% tableEvalsBytes)]
  have hv : (valsOf ev i).size ≤ lit% widthCap := vals_le hev hi
  have hw := count_at hev hi
  rw [tableEvalBytes_eq, show valuesOff = 728 from rfl] at hw
  have wv : (valueCount i).eval env = (valsOf ev i).size.toUInt64.toBitVec := by
    rw [Bus.load_r1, NativeRustcVm.wordOf_of_wordAt hw]
  have nv : ((valsOf ev i).size.toUInt64).toBitVec.toNat = (valsOf ev i).size :=
    toNat_toUInt64 (by omega)
  have cv : CmpOp.ult.apply .W64 (valsOf ev i).size.toUInt64.toBitVec (BitVec.ofNat 64 lit% (widthCap + 1)) = true := by
    rw [cmp_ult_lit _ _ (by decide), toNat_toUInt64 (by omega), decide_eq_true (by omega)]
  refine ⟨?_, ?_⟩
  · rw [eval_ite_ult, wv, cv]
    simp only [eq_self, ite_true]
    show e + BitVec.ofInt 64 ((lit% tableEvalBytes * i + 736 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
  · rw [eval_ite_ult, wv, cv]
    simp only [eq_self, ite_true, Sym.eval, BinOp.apply, low_W64, ext_W64, Arrays.lsl3]
    rw [show (Env.ofMachine m [(fb, 80), (e, lit% tableEvalsBytes)]).load 1 (lit% tableEvalBytes * i + 728) 8 =
      (valsOf ev i).size.toUInt64.toBitVec from wv]
    congr 1
    rw [show UnOp.apply (.shift .LSL 1) .W64 (valsOf ev i).size.toUInt64.toBitVec =
      (valsOf ev i).size.toUInt64.toBitVec <<< (1 : Nat) by
        simp only [UnOp.apply, shiftW, low_W64, ext_W64],
      BitVec.toNat_add, BitVec.toNat_shiftLeft, nv, Nat.shiftLeft_eq]
    omega

private theorem point_eval [Labels] {m : MachineData} {fb e : BitVec 64}
    {ev : Array (Array EW × Array EW)} {i : Nat} (hev : TableEvalsAt m.dmem e ev) (hi : i < 6) :
    let env := Env.ofMachine m [(fb, 80), (e, lit% tableEvalsBytes)]
    (pointAddr i).eval env = e + BitVec.ofNat 64 (lit% tableEvalBytes * i + 8) ∧
      ((pointLength i).eval env).toNat = (ptOf ev i).size := by
  let env := Env.ofMachine m [(fb, 80), (e, lit% tableEvalsBytes)]
  have hv := pt_le hev hi
  have hw := ptCount_at hev hi
  rw [tableEvalBytes_eq] at hw
  have wv : (pointCount i).eval env = (ptOf ev i).size.toUInt64.toBitVec := by
    rw [Bus.load_r1, NativeRustcVm.wordOf_of_wordAt hw]
  have nv : ((ptOf ev i).size.toUInt64).toBitVec.toNat = (ptOf ev i).size :=
    toNat_toUInt64 (by omega)
  have cv : CmpOp.ult.apply .W64 (ptOf ev i).size.toUInt64.toBitVec (BitVec.ofNat 64 31) = true := by
    rw [cmp_ult_lit _ _ (by decide), toNat_toUInt64 (by omega), decide_eq_true (by omega)]
  refine ⟨?_, ?_⟩
  · rw [eval_ite_ult, wv, cv]
    simp only [eq_self, ite_true]
    show e + BitVec.ofInt 64 ((lit% tableEvalBytes * i + 8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
  · rw [eval_ite_ult, wv, cv]
    simp only [eq_self, ite_true]
    exact nv

section
variable [Host] {k i j ja js je : Nat} {R : Regs} {ev : Array (Array EW × Array EW)}
  {cs : Array ColumnClaimW} {m0 : MachineData} {Q : MachineState → Prop}

private theorem table_match (hS : StackOk m0 tableColumnClaimsStack) {m : MachineData}
    (hf : InFrame m0 m) (h20 : m.regs.getXReg .X20 = m0.regs.X0) :
    Match (Env.ofMachine m [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)]) setS m := by
  have hm := Bus.match_frame2 (r := .X20) (n := lit% tableEvalsBytes) hS F_le rfl hf.sp
  rwa [h20] at hm

/-- Read the point slice of a nonempty table and initialize the scan. -/
theorem point_step (P : PointBlock k R i ja js) (hpre : TableColumnClaimsPre ev cs m0) (hi : i < 6)
    {m : MachineData} (h : PrefixAt ev cs m0 i 0 m) (h20 : m.regs.getXReg .X20 = m0.regs.X0)
    (ha : (m.regs.getXReg R.a).toBitVec = valueAddr m0 i 0)
    (hn : (m.regs.getXReg R.n).toBitVec = BitVec.ofNat 64 (24 * (valsOf ev i).size))
    (cont : ∀ m', LoopAt R ev cs m0 i 0 m' →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + js)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + ja)⟩ := by
  have hS := hpre.1
  have hin := hpre.2.1
  rw [tableEvalsBytes_eq] at hin
  have hwf := Bus.wf_frame2 hS F_le h.fr.kept hin.1 hin.2.1
  have hm := table_match hS h.fr h20
  obtain ⟨hq, hk, hp, hl, hc⟩ := P.ok
  refine P.block.runRead h.fr hm hwf rfl hq (hk.sub fun r hr ↦ by simp [hr]) (fun st hf hd hm' hpc ↦ ?_)
  have hr := Bus.KeepRegs.of_block' hm hm' hk
  obtain ⟨ep, el⟩ := point_eval (fb := base m0 80) (evals_in hpre h.fr) hi
  simp only [PcOk, P.target] at hpc
  refine Bus.Gkr.at_pc hpc (cont _ ⟨⟨hf, (hr _ (by simp)).trans h.x19, ?_, ?_, hd ▸ h.claims⟩,
    ?_, ?_, ?_, (hm'.regs _ _ hp).trans ep, ?_⟩)
  · intro hi'
    apply UInt64.toBitVec_inj.mp
    rw [hm'.regs _ _ (P.x20 hi')]
    show m0.regs.X0.toBitVec + BitVec.ofInt 64 0 = _
    simp
  · rw [hr _ (by simp)]; exact h.x25
  · rw [hr _ (by simp)]; exact ha
  · show (st.data.regs.getXReg R.c).toBitVec.toNat = _
    rw [hm'.regs _ _ hc]
    show (BitVec.ofNat 64 (globalColumnBasesW.getD i 0)).toNat = _
    exact NativeRustcVm.toNat_ofNat_of_lt (by have := base_le i; omega)
  · rw [hr _ (by simp), Nat.sub_zero]
    exact hn
  · show (st.data.regs.getXReg R.l).toBitVec.toNat = _
    rw [hm'.regs _ _ hl]
    exact el

private theorem take_count {m : MachineData} {st : MachineState} {S : SState} {e : Label}
    (hev : TableEvalsAt m.dmem m0.regs.X0.toBitVec ev) (hi : i < 6)
    (hm : Match (Env.ofMachine m [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)]) S st.data)
    (hshape : CountShape R i S) (h : PrefixAt ev cs m0 i 0 st.data)
    (hpc : PcOk (Env.ofMachine m [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)])
      (.cond (emptyTable i) e) (Host.addrOf (k + ja)) st)
    (he : Labels.label e = Host.addrOf (k + je))
    (hempty : ∀ m', PrefixAt ev cs m0 i (valsOf ev i).size m' →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + je)⟩)
    (hmore : 0 < (valsOf ev i).size →
      (st.data.regs.getXReg R.a).toBitVec = valueAddr m0 i 0 →
      (st.data.regs.getXReg R.n).toBitVec = BitVec.ofNat 64 (24 * (valsOf ev i).size) →
      Eventually (step1 Host.exe) Q ⟨st.data, Host.addrOf (k + ja)⟩) :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨ha, hn⟩ := count_eval (fb := base m0 80) hev hi
  have hv : (valsOf ev i).size ≤ lit% widthCap := vals_le hev hi
  have hc : (emptyTable i).eval (Env.ofMachine m [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)]) =
      decide ((valsOf ev i).size = 0) := by
    simp only [SBool.eval, hn, CmpOp.apply, low_W64, Bus.beq_toNat, BitVec.toNat_ofNat]
    rw [show ((Sym.lit 0).eval (Env.ofMachine m
      [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)])).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (show 24 * (valsOf ev i).size < 2 ^ 64 by omega), Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    omega
  by_cases hz : (valsOf ev i).size = 0
  · have hp := (Bus.pc_of_cond hpc).1 (by rw [hc, decide_eq_true hz])
    rw [he] at hp
    exact Bus.Gkr.at_pc hp (hempty _ (hz ▸ h))
  · have hp := (Bus.pc_of_cond hpc).2 (by rw [hc, decide_eq_false hz])
    exact Bus.Gkr.at_pc hp (hmore (by omega) ((hm.regs _ _ hshape.1).trans ha)
      ((hm.regs _ _ hshape.2).trans hn))

/-- Set up each table after the first. -/
theorem next (C : CountBlock k R (i + 1) j ja je) (P : PointBlock k R (i + 1) ja js)
    (hpre : TableColumnClaimsPre ev cs m0) (hi : i < 5) {m : MachineData}
    (h : PrefixAt ev cs m0 i (valsOf ev i).size m)
    (hempty : ∀ m', PrefixAt ev cs m0 (i + 1) (valsOf ev (i + 1)).size m' →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + je)⟩)
    (hmore : ∀ m', 0 < (valsOf ev (i + 1)).size → LoopAt R ev cs m0 (i + 1) 0 m' →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + js)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + j)⟩ := by
  have hS := hpre.1
  have hin := hpre.2.1
  rw [tableEvalsBytes_eq] at hin
  have hwf := Bus.wf_frame2 hS F_le h.fr.kept hin.1 hin.2.1
  have hm := table_match hS h.fr (h.x20 hi)
  obtain ⟨hq, hk, hs⟩ := C.ok
  refine C.block.runRead h.fr hm hwf rfl hq (hk.sub fun r hr ↦ by simp [hr]) (fun st hf hd hm' hpc ↦ ?_)
  have hr := Bus.KeepRegs.of_block' hm hm' hk
  have hx20 := (hr .X20 (by simp)).trans (h.x20 hi)
  have hcs := h.claims
  rw [show (valsOf ev i).size = (claimsOf ev i).length from (length_claimsOf i).symm, pre_next] at hcs
  have hh : PrefixAt ev cs m0 (i + 1) 0 st.data :=
    ⟨hf, (hr .X19 (by simp)).trans h.x19, fun _ ↦ hx20,
      by rw [hr .X25 (by simp)]; exact h.x25, hd ▸ hcs⟩
  exact take_count (evals_in hpre h.fr) (by omega) hm' hs hh hpc C.target hempty
    (fun hn ha hb ↦ point_step P hpre (by omega) hh hx20 ha hb (hmore · hn))

/-- Save the frame and set up table zero. -/
theorem entry (hp : Placed code k) (hpre : TableColumnClaimsPre ev cs m0)
    (hempty : ∀ m, PrefixAt ev cs m0 0 (valsOf ev 0).size m →
      Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + b8Offset)⟩)
    (hmore : ∀ m, 0 < (valsOf ev 0).size → LoopAt R04 ev cs m0 0 0 m →
      Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hpre' := hpre
  obtain ⟨hS, hin, hev, hcR, hcO, hcs, -, -⟩ := hpre'
  rw [tableEvalsBytes_eq] at hin
  have hwf := Bus.wf_frame2 hS F_le (m := m0) (fun _ h ↦ h) (a := m0.regs.X0.toBitVec)
    (n := lit% tableEvalsBytes) hin.1 hin.2.1
  have hm : Match (Env.ofMachine m0 [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)]) entryS m0 :=
    match_ofMachine (sregions := [(80, true), (lit% tableEvalsBytes, false)])
      (regions := [(base m0 80, 80), (m0.regs.X0.toBitVec, lit% tableEvalsBytes)])
      ⟨rfl, fun _ ↦ Bus.base_aligned hS F_le rfl, rfl, nofun, trivial⟩
      (Bus.env0_sp (F := 80) [(m0.regs.X0.toBitVec, lit% tableEvalsBytes)])
      ⟨by show m0.regs.X0.toBitVec = m0.regs.X0.toBitVec + BitVec.ofInt 64 0; simp, trivial⟩
      trivial trivial trivial
  let w := entryBlock hp
  refine exec_then w.inCode w.run hwf hm (fun st hm' hpc ↦ ?_)
  obtain ⟨hsp, hsl, hm0, hk, h19, h20, h25, hs⟩ := entryOk
  have hf0 : Fr m0 80 tableColumnClaimsStack slots keep (fun _ ↦ False) st.data :=
    Fr.ofPrologue hS.2.1 F_le hm' hwf hsp hsl slots_le hm0 hk
  have hf : InFrame m0 st.data := Bus.Fr.mono hf0 fun _ h ↦ h.elim
  have hx20 : st.data.regs.getXReg .X20 = m0.regs.X0 := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.regs _ _ h20]
    show m0.regs.X0.toBitVec + BitVec.ofInt 64 0 = _
    simp
  have hh : PrefixAt ev cs m0 0 0 st.data :=
    ⟨hf, Bus.Gkr.reg_of hm' h19, fun _ ↦ hx20, hm'.regs _ _ h25, by
      rw [pre_zero, show ([] : List ColumnClaimW).toArray = #[] from rfl, Array.append_empty]
      exact ClaimsWAt.of_same hcs (same_fr hf0 hS hcR.2 hcO)⟩
  rw [Nat.add_assoc, w.len] at hpc
  exact take_count hev (by decide) hm' hs hh hpc (hp.label (j := b8Offset) label_6_at) hempty
    (fun hn ha hb ↦ point_step (point0 hp) hpre (by decide) hh hx20 ha hb (hmore · hn))

/-- The shared epilogue keeps X0 and restores the frame. -/
theorem exit (hp : Placed code k) (hpre : TableColumnClaimsPre ev cs m0) {m : MachineData}
    (hf : InFrame m0 m)
    (h0 : m.regs.X0 = okWord (decide (cs.size + (tableColumnClaims ev).size ≤ claimCap)))
    (hc : cs.size + (tableColumnClaims ev).size ≤ claimCap →
      ClaimsWAt m.dmem m0.regs.X1.toBitVec (cs ++ tableColumnClaims ev)) :
    Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b49Offset)⟩ := by
  have hS := hpre.1
  have hwf := Bus.wf_frame hS F_le hf.kept
  have hm := Bus.match_frame hS F_le rfl hf.sp
  refine exec_then (b49_in_code.trans hp.1 (by simp [b49])) run_b49 hwf hm (fun st hm' hpc ↦ ?_)
  have hok : exitOk (Bus.after b49 sF) 80 slots keep = true ∧ (Bus.after b49 sF).mem = [] ∧
      (Bus.after b49 sF).reg .X0 = some (.reg .X0) := by rw [Bus.after_eq run_b49]; decide
  have hm'' : Match (Env.ofMachine m [(base m0 80, 80)]) (Bus.after b49 sF) st.data := by
    rw [Bus.after_eq run_b49]; exact hm'
  obtain ⟨hret, hsv⟩ := hf.exit hm'' hwf hok.1
  have hd := hm''.dmem_eq hwf hok.2.1
  have e0 : st.data.regs.X0 = m.regs.X0 := Bus.Gkr.reg_of hm'' hok.2.2
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hret], e0.trans h0,
    fun hfit ↦ hd ▸ hc hfit, ?_, hsv⟩
  show SameOutside m0.dmem st.data.dmem _
  rw [hd]
  exact NativeRustcVm.SameOutside.mono hf.same fun q hq ↦ hq.elim .inr .inl

/-- All six scans completed: X0 becomes one before entering the shared epilogue. -/
theorem success (hp : Placed code k) (hpre : TableColumnClaimsPre ev cs m0) {m : MachineData}
    (hf : InFrame m0 m) (hc : ClaimsWAt m.dmem m0.regs.X1.toBitVec (cs ++ tableColumnClaims ev)) :
    Eventually (step1 Host.exe) (Goal ev cs m0) ⟨m, Host.addrOf (k + b48Offset)⟩ := by
  let w : Window k b48Offset b49Offset sF .fall := Window.ofRun hp b48_in_code (by decide) run_b48 (by decide)
  have hok : Quiet w.result ∧ Preserves sF w.result keep ∧ w.result.reg .X0 = some (.lit 1) := by
    simp only [w, Window.result, Window.ofRun, Bus.after_eq run_b48]
    decide
  refine w.runRegs hpre.1 hf hok.1 hok.2.1 (fun st hf' hd hm hpc ↦ ?_)
  have hfit : cs.size + (tableColumnClaims ev).size ≤ claimCap := by simpa using hc.len_le
  have h0 : st.data.regs.X0 = okWord (decide (cs.size + (tableColumnClaims ev).size ≤ claimCap)) := by
    rw [decide_eq_true hfit]
    exact UInt64.toBitVec_inj.mp (Bus.Gkr.reg_lit hm hok.2.2)
  exact Bus.Gkr.at_pc hpc (exit hp hpre hf' h0 (fun _ ↦ hd ▸ hc))

end

end

end NativeRustcVmArm.Tables.ColumnClaims
