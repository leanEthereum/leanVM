module

public import NativeRustcVmArm.KeccakGkr.KeccakPhase.Exec
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.Bus.Common
public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVm.Transcript.Update

/-! `keccak_phase` borrows the point and values of the `KECCAK` table and calls `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakPhase

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVmArm.Vm.KeccakPhase NativeRustcVm.Transcript
open LeanVM.Protocol.Verifier (opKeccak)
open NativeRustcVm (Region InAny)

private def slots : List (Nat × XReg) := [(16, .X30)]
private def keep : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]
private abbrev fb (m : MachineData) := base m 32
private abbrev evalRegion (m : MachineData) : Region :=
  ⟨m.regs.X2.toBitVec, NativeRustcVm.Tables.tableEvalsBytes⟩
private abbrev phaseFrame (m0 m : MachineData) : Prop :=
  Fr m0 32 keccakPhaseStack slots keep (InAny (keccakPhaseOutputs m0)) m

private theorem size_bits {n cap : Nat} (h : n ≤ cap) (hc : cap + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (cap + 1)) = true := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_true (by omega)

private theorem evalAddr_toNat {m : MachineData} {o : Nat}
    (h : NativeRustcVm.NoWrap m.regs.X2.toBitVec 15264) (ho : o < 15264) :
    (off m.regs.X2.toBitVec o).toNat = m.regs.X2.toBitVec.toNat + o := by
  unfold NativeRustcVm.NoWrap at h
  exact NativeRustcVm.toNat_add_ofNat (by omega)

private theorem call_areas [Labels] {m0 m : MachineData} {a : Region} {p v : Nat}
    (hs : StackOk m0 keccakPhaseStack)
    (ha : Areas m0 keccakPhaseStack (keccakPhaseOutputs m0) (keccakPhaseInputs a m0))
    (hf : phaseFrame m0 m) (hp : p ≤ 30) (hv : v ≤ 128) :
    Areas m verifyKeccakStack (keccakPhaseOutputs m0)
      [a, ewsRegion (off m0.regs.X2.toBitVec 12728) p, ewsRegion (off m0.regs.X2.toBitVec 13216) v,
        rcRegion, projectRegion, rhoRegion, outputWindowsRegion, inputWindowsRegion, ⟨fb m0, 8⟩] := by
  have hn := hs.2.1
  have hF : 32 ≤ keccakPhaseStack := by decide
  have hsb : stackBelow m verifyKeccakStack = stackBelow m0 keccakPhaseStack := stackBelow_eq hf.sp hn
  have he : (evalRegion m0).Ok m0.dmem := Areas.ok ha (Or.inr (by simp [keccakPhaseInputs]))
  have sub (n o : Nat) (h : o + 16 * n ≤ 15264) (ho : o < 15264) :
      (ewsRegion (off m0.regs.X2.toBitVec o) n).Ok m0.dmem ∧
        ∃ e ∈ keccakPhaseInputs a m0, e.addr.toNat ≤ (off m0.regs.X2.toBitVec o).toNat ∧
          (off m0.regs.X2.toBitVec o).toNat + 16 * n ≤ e.addr.toNat + e.size := by
    refine ⟨sub_ok he h, ⟨evalRegion m0, by simp [keccakPhaseInputs], ?_, ?_⟩⟩
    · rw [evalAddr_toNat he.2 ho]; exact Nat.le_add_right _ _
    · rw [evalAddr_toNat he.2 ho]; change _ ≤ m0.regs.X2.toBitVec.toNat + 15264; omega
  have read (r : Region) (hr : r ∈ [a, ewsRegion (off m0.regs.X2.toBitVec 12728) p,
      ewsRegion (off m0.regs.X2.toBitVec 13216) v, rcRegion, projectRegion, rhoRegion,
      outputWindowsRegion, inputWindowsRegion, (⟨fb m0, 8⟩ : Region)]) :
      r.Ok m0.dmem ∧ (r = ⟨fb m0, 8⟩ ∨ ∃ e ∈ keccakPhaseInputs a m0,
        e.addr.toNat ≤ r.addr.toNat ∧ r.addr.toNat + r.size ≤ e.addr.toNat + e.size) := by
    have same : ∀ e ∈ keccakPhaseInputs a m0, e.Ok m0.dmem ∧
        (e = ⟨fb m0, 8⟩ ∨ ∃ e' ∈ keccakPhaseInputs a m0,
          e'.addr.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ e'.addr.toNat + e'.size) :=
      fun e hm ↦ ⟨Areas.ok ha (Or.inr hm), Or.inr ⟨e, hm, le_rfl, le_rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact same _ (by simp [keccakPhaseInputs])
    · obtain ⟨hm, he⟩ := sub p 12728 (by omega) (by decide)
      exact ⟨hm, .inr he⟩
    · obtain ⟨hm, he⟩ := sub v 13216 (by omega) (by decide)
      exact ⟨hm, .inr he⟩
    · exact same rcRegion (by simp [keccakPhaseInputs])
    · exact same projectRegion (by simp [keccakPhaseInputs])
    · exact same rhoRegion (by simp [keccakPhaseInputs])
    · exact same outputWindowsRegion (by simp [keccakPhaseInputs])
    · exact same inputWindowsRegion (by simp [keccakPhaseInputs])
    · exact ⟨⟨NativeRustcVm.Mapped.mono (frame_mapped hs hF) (by decide : 8 ≤ 32),
        NativeRustcVm.NoWrap.mono (base_noWrap (by omega)) (by decide : 8 ≤ 32)⟩, Or.inl rfl⟩
  have shrink {r : Region} (hw : Apart (stackBelow m0 keccakPhaseStack) keccakPhaseStack r.addr r.size) :
      Apart (stackBelow m verifyKeccakStack) verifyKeccakStack r.addr r.size := by
    rw [hsb]
    exact NativeRustcVm.Apart.mono hw (by rfl) (by unfold keccakPhaseStack; omega) (by rfl) (by rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hok : r.Ok m0.dmem := (List.mem_append.mp hr).elim
      (fun hw ↦ Areas.ok ha (Or.inl hw)) (fun hr ↦ (read r hr).1)
    exact ⟨fun i hi ↦ hf.kept _ (hok.1 i hi), hok.2⟩
  · rw [NativeRustcVm.disjoint_cons_iff]
    exact ⟨fun w hw ↦ shrink (Areas.apart_stack ha hw).symm,
      (NativeRustcVm.disjoint_cons_iff.mp ha.2.1).2⟩
  · intro w hw r hr
    rcases (read r hr).2 with rfl | ⟨e, hm, h1, h2⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · show Apart (stackBelow m verifyKeccakStack) verifyKeccakStack (fb m0) 8
        unfold Apart
        rw [hsb, base_toNat (show 32 ≤ m0.regs.SP.toNat from by omega),
          show (stackBelow m0 keccakPhaseStack).toNat = m0.regs.SP.toNat - keccakPhaseStack
            from base_toNat hn]
        unfold keccakPhaseStack at *
        omega
      · exact NativeRustcVm.Apart.mono_right (apart_frame hn hF (Areas.apart_stack ha hw))
          (by rfl) (by change (fb m0).toNat + 8 ≤ (fb m0).toNat + 32; omega)
    · have hwe : Apart w.addr w.size e.addr e.size := by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact shrink (Areas.stack_rs ha hm)
        · exact Areas.apart_rs ha hw hm
      exact NativeRustcVm.Apart.mono_right hwe h1 h2

private theorem run_exit [Host] {k : Nat} {m0 m : MachineData} {R : MachineState → Prop}
    (hp : Placed code k) (hS : StackOk m0 keccakPhaseStack) (hf : phaseFrame m0 m)
    (cont : ∀ st, st.pc = retOf m0 → Saved m0 st.data → st.data.dmem = m.dmem →
      st.data.regs.X0 = m.regs.X0 → R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hF : 32 ≤ keccakPhaseStack := by decide
  have h32 : 32 ≤ m0.regs.SP.toNat := Nat.le_trans hF hS.2.1
  let env := Env.ofMachine m [(fb m0, 32)]
  have hwf : env.WF :=
    Arrays.wf_one (fun i hi ↦ hf.kept _ (frame_mapped hS hF i hi)) (base_noWrap h32)
  have hm : Match env exitS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF (by decide), trivial⟩
      (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_then (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf hm fun st hm hpc ↦ .done _ ?_
  obtain ⟨hr, hsv⟩ := hf.exit hm hwf (by decide)
  exact cont st (hpc.trans hr) hsv (hm.dmem_eq hwf rfl) (UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl))

public section

variable [Host] {k : Nat}

/-- `keccak_phase` meets its contract. -/
theorem keccakPhase_spec (hp : Placed code k)
    (hvk : ∀ a s inst values, Spec (Labels.label NativeRustcVmArm.Vm.VerifyKeccak.entryLabel)
      (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values)) :
    ∀ a s layout evals, Spec (Labels.label entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals) := by
  intro a s layout evals m0 hpre
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  obtain ⟨hS, hrc, hpj, hrh, how, hiw, hts, hev, hlog, hpsz, hmin, hfit, hA⟩ := hpre
  have hN := hS.2.1
  have hF : 32 ≤ keccakPhaseStack := by decide
  have hnw := base_noWrap (m0 := m0) (F := 32) (by omega)
  have he : (evalRegion m0).Ok m0.dmem := Areas.ok hA (Or.inr (by simp [keccakPhaseInputs]))
  have hap := apart_frame hN hF
    (Areas.stack_rs hA (r := evalRegion m0) (by simp [keccakPhaseInputs])).symm
  have h5 : 5 < evals.size := by rw [hev.1]; decide
  have hget : evals.getD opKeccak (#[], #[]) = evals[5] := by
    rw [show opKeccak = 5 from by decide +kernel, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h5, Option.getD_some]
  have hentry := hev.2 5 h5
  rw [← hget] at hentry
  have hrun : (keccakPhase layout evals).run s =
      (verifyKeccakWords m0.regs.X1.toNat (evals.getD opKeccak (#[], #[])).1
        (evals.getD opKeccak (#[], #[])).2).run s := by rw [hlog]; rfl
  generalize evals.getD opKeccak (#[], #[]) = e at hentry hrun hpsz hmin hfit
  obtain ⟨point, values⟩ := e
  obtain ⟨⟨hp30, hpn, hpv⟩, ⟨hv128, hvn, hvv⟩⟩ := hentry
  simp only [Array.length_toList] at hp30 hv128 hpn hvn
  have hpn' : NativeRustcVm.WordAt m0.dmem (off m0.regs.X2.toBitVec 12720) point.size.toUInt64 := hpn
  have hvn' : NativeRustcVm.WordAt m0.dmem (off m0.regs.X2.toBitVec 13208) values.size.toUInt64 := by
    rw [NativeRustcVm.addr_add_add] at hvn; exact hvn
  have hpv' : NativeRustcVm.EWsAt m0.dmem (off m0.regs.X2.toBitVec 12728) point.toList := by
    rw [NativeRustcVm.addr_add_add] at hpv; exact hpv
  have hvv' : NativeRustcVm.EWsAt m0.dmem (off m0.regs.X2.toBitVec 13216) values.toList := by
    rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at hvv; exact hvv
  let env := Env.ofMachine m0 [(fb m0, 32), (m0.regs.X2.toBitVec, 15264)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨frame_mapped hS hF, hnw⟩, he, trivial⟩
      (List.Pairwise.cons (fun e he ↦ by simp at he; subst he; exact hap.symm)
        (List.pairwise_singleton _ _))
  have hm0 : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF (by decide),
      ⟨rfl, ⟨fun h ↦ absurd h (by decide), trivial⟩⟩⟩
      (by show m0.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 32; exact base_add_eq.symm)
      ⟨by show m0.regs.X2.toBitVec = m0.regs.X2.toBitVec + BitVec.ofInt 64 0
          exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have lp : env.load 1 12720 8 = BitVec.ofNat 64 point.size := load_word hpn'
  have lv : env.load 1 13208 8 = BitVec.ofNat 64 values.size := load_word hvn'
  have hpl : (BitVec.ofNat 64 point.size).ult 31#64 = true := size_bits (cap := 30) hp30 (by decide)
  have hvl : (BitVec.ofNat 64 values.size).ult 129#64 = true := size_bits (cap := 128) hv128 (by decide)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm0 fun st hm hpc ↦ ?_
  have hf : phaseFrame m0 st.data :=
    Fr.ofPrologue hN hF hm hwf rfl (by decide) (by decide) (by decide) (by decide)
  have hs : SameOutside m0.dmem st.data.dmem (InRange (fb m0) 32) :=
    NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hq ↦
      Bus.Written.inRange (r := 0) rfl hnw (by decide) hq
  have x0 : st.data.regs.X0 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  have x1 : st.data.regs.X1 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm.regs .X1 _ rfl)
  have x2 : st.data.regs.X2.toBitVec = off m0.regs.X2.toBitVec 12728 := by
    rw [show st.data.regs.X2 = st.data.regs.getXReg .X2 from rfl, hm.regs .X2 _ rfl]
    sym_simp
    rw [lp, ite_eq_left hpl]
    rfl
  have x3 : st.data.regs.X3.toNat = point.size := by
    rw [← UInt64.toNat_toBitVec, show st.data.regs.X3 = st.data.regs.getXReg .X3 from rfl,
      hm.regs .X3 _ rfl]
    sym_simp
    rw [lp, ite_eq_left hpl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change point.size ≤ 30 at hp30; omega)
  have x4 : st.data.regs.X4.toBitVec = off m0.regs.X2.toBitVec 13216 := by
    rw [show st.data.regs.X4 = st.data.regs.getXReg .X4 from rfl, hm.regs .X4 _ rfl]
    sym_simp
    rw [lv, ite_eq_left hvl]
    rfl
  have x5 : st.data.regs.X5.toNat = values.size := by
    rw [← UInt64.toNat_toBitVec, show st.data.regs.X5 = st.data.regs.getXReg .X5 from rfl,
      hm.regs .X5 _ rfl]
    sym_simp
    rw [lv, ite_eq_left hvl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change values.size ≤ 128 at hv128; omega)
  have x6 : st.data.regs.X6 = m0.regs.X3 := UInt64.toBitVec_inj.mp (hm.regs .X6 _ rfl)
  have x7 : st.data.regs.X7 = m0.regs.X4 := UInt64.toBitVec_inj.mp (hm.regs .X7 _ rfl)
  have xo : keccakOutArg st.data = m0.regs.X5.toBitVec := by
    have hw := Sumcheck.Match.wordAt_write hm (b := fb m0) (sz := 32) rfl (r := 0) (o := 0)
      (v := .reg .X5) (by decide) (by decide)
    rw [NativeRustcVm.addr_add_zero] at hw
    unfold keccakOutArg
    rw [hf.sp, NativeRustcVm.wordOf_of_wordAt hw]
    rfl
  have keptBytes {r : Region} {bs : List UInt8} (hr : r ∈ keccakPhaseInputs a m0)
      (hlen : bs.length = r.size) (hh : BytesAt m0.dmem r.addr bs) : BytesAt st.data.dmem r.addr bs :=
    NativeRustcVm.BytesAt.of_sameOutside_apart hh hs
      (hlen.symm ▸ apart_frame hN hF (Areas.stack_rs hA hr).symm)
      (hlen.symm ▸ (Areas.ok hA (Or.inr hr)).2) hnw
  have hrc' : RcAt st.data verifyKeccakStack :=
    ⟨keptBytes (r := rcRegion) (by simp [keccakPhaseInputs]) (show _ = 192 from by decide +kernel) hrc.1,
      hrc.2.1, hf.apart hN hrc.2.2 le_rfl⟩
  have hts' : TStateAt st.data.dmem m0.regs.X0.toBitVec a s := by
    apply hts.frame (hm.kept hwf) _ hs
    intro q hq
    have hmem : (⟨m0.regs.X0.toBitVec, tstateBytes⟩ : Region) ∈ keccakPhaseOutputs m0 := by
      simp [keccakPhaseOutputs]
    have ha := Areas.ok hA (r := a) (Or.inr (by simp [keccakPhaseInputs]))
    exact ⟨NativeRustcVm.Apart.not_inRange
      (apart_frame hN hF (Areas.apart_stack hA hmem)).symm hnw (Areas.ok hA (Or.inl hmem)).2 hq,
      NativeRustcVm.Apart.not_inRange (apart_frame hN hF
        (Areas.stack_rs hA (r := a) (by simp [keccakPhaseInputs])).symm).symm hnw ha.2 hq⟩
  have preserve {o : Nat} {xs : Array EW} (hh : NativeRustcVm.EWsAt m0.dmem
      (off m0.regs.X2.toBitVec o) xs.toList) (ho : o < 15264) (he' : o + 16 * xs.size ≤ 15264) :
      NativeRustcVm.EWsAt st.data.dmem (off m0.regs.X2.toBitVec o) xs.toList := by
    apply NativeRustcVm.BytesAt.of_sameOutside_apart hh hs _ _ hnw
    · rw [NativeRustcVm.length_ewsBytes, Array.length_toList]
      have e := evalAddr_toNat he.2 ho
      exact NativeRustcVm.Apart.mono hap
        (by change m0.regs.X2.toBitVec.toNat ≤ _; rw [e]; omega)
        (by change _ ≤ m0.regs.X2.toBitVec.toNat + 15264; rw [e]; omega) (by rfl) (by rfl)
    · rw [NativeRustcVm.length_ewsBytes, Array.length_toList]
      exact NativeRustcVm.NoWrap.sub he.2 he'
  have hpv'' := preserve hpv' (by decide) (by change point.size ≤ 30 at hp30; omega)
  have hvv'' := preserve hvv' (by decide) (by change values.size ≤ 128 at hv128; omega)
  have hpre' : VerifyKeccakPre a s point values st.data := by
    refine ⟨hf.stackOk hS (by decide) le_rfl, hrc',
      keptBytes (r := projectRegion) (by simp [keccakPhaseInputs]) (show _ = 128 from by decide +kernel) hpj,
      keptBytes (r := rhoRegion) (by simp [keccakPhaseInputs]) (show _ = 100 from by decide +kernel) hrh,
      keptBytes (r := outputWindowsRegion) (by simp [keccakPhaseInputs]) rfl how,
      keptBytes (r := inputWindowsRegion) (by simp [keccakPhaseInputs]) rfl hiw, ?_,
      x3.symm, ?_, hmin, hp30, ?_, x5.symm, hfit, ?_, ?_⟩
    · rwa [x0]
    · rwa [x1]
    · exact x2.symm ▸ hpv''
    · exact x4.symm ▸ hvv''
    · rw [x0, x2, x4, x6, x7, xo, hf.sp]
      exact call_areas hS hA hf hp30 hv128
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.VerifyKeccak.entryLabel ∧
      retOf st.data = Host.addrOf (k + b1Offset) := by
    have hnext : k + b0Offset + b0.length = k + b1Offset := by rw [Nat.add_assoc, b0_next]
    simpa only [PcOk, hnext] using hpc
  have hoff : ∀ q, InAny (keccakPhaseOutputs m0) q →
      ¬ InRange (stackBelow m0 keccakPhaseStack) keccakPhaseStack q := by
    rintro q ⟨w, hw, hq⟩ hs
    exact NativeRustcVm.Apart.not_inRange (Areas.apart_stack hA hw)
      (Areas.ok hA (Or.inl hw)).2 (noWrap_stackBelow hS) hq hs
  refine Fr.leafAt hf hN (N' := verifyKeccakStack) le_rfl (by decide) (by decide)
    (fun q hq hfr ↦ hoff q hq
      (Arrays.inRange_stack (F := 0) hF hN (by simpa only [base, BitVec.sub_zero] using hfr)))
    (hvk a s point values) hpc' hpre' (fun m h ↦ ⟨?_, h.2.2.2⟩) (fun m hf' hq _ ↦ ?_)
  · apply NativeRustcVm.SameOutside.mono h.2.2.1
    intro q hq
    obtain ⟨w, hw, hq⟩ := hq
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hq
    · exact Or.inr ⟨w, by rwa [x0, x6, x7, xo] at hw, hq⟩
  · refine run_exit hp hS hf' fun st' hpc' hsaved hd hx ↦ ?_
    obtain ⟨hr, hok, -, -⟩ := hq
    rw [x1] at hr hok
    refine ⟨hpc', by rw [hx, hr, hrun], ?_, ?_, hsaved⟩
    · intro p v s' h
      rw [hrun] at h
      obtain ⟨ht', ho'⟩ := hok p v s' h
      rw [x0] at ht'
      rw [xo] at ho'
      rw [hd]
      exact ⟨ht', ho'⟩
    · unfold Writes
      rw [hd]
      apply NativeRustcVm.SameOutside.mono hf'.same
      intro q hq
      exact NativeRustcVm.inAny_cons_iff.mpr hq

end

end NativeRustcVmArm.KeccakGkr.KeccakPhase
