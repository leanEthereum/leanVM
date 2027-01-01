module

public import NativeRustcVmArm.KeccakGkr.KeccakPhase.Exec
public import NativeRustcVmArm.Spec.KeccakGkr
public import NativeRustcVmArm.Ring.Frame
import NativeVm.Equiv.LayoutBuild

/-! `keccak_phase` borrows the point and values of the `KECCAK` table and calls `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakPhase

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.KeccakPhase
open NativeRustcVmArm.Ring (load_word)
open LeanVM.Protocol.Verifier (opKeccak)
open NativeRustcVm (Region InAny)
open NativeRustcVm.Tables (tableEvalsBytes tableEvalsBytes_eq widthCap)

private abbrev evalRegion (m : MachineData) : Region :=
  ⟨m.regs.X2.toBitVec, NativeRustcVm.Tables.tableEvalsBytes⟩

private abbrev pointOff : Nat := NativeRustcVm.Tables.tableEvalBytes * opKeccak
private abbrev valuesOff : Nat := pointOff + NativeRustcVm.Tables.valuesOff

private theorem size_bits {n cap : Nat} (h : n ≤ cap) (hc : cap + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (cap + 1)) = true := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_true (by omega)

private theorem area_ok {m : MachineData} {n : Nat} {ws rs : List Region}
    (h : Areas m n ws rs) {r : Region} (hr : r ∈ ws ∨ r ∈ rs) :
    r.Ok m.dmem := h.1 r (List.mem_append.mpr hr)

private theorem call_areas [Labels] {m : MachineData} {a : Region} {p v : Nat}
    (ha : Areas m keccakPhaseStack (keccakPhaseOutputs m) (keccakPhaseInputs a m))
    (hp : p ≤ 30) (hv : v ≤ lit% widthCap) :
    Areas m verifyKeccakStack (keccakPhaseOutputs m)
      [a, ewsRegion (off m.regs.X2.toBitVec (pointOff + 8)) p,
        ewsRegion (off m.regs.X2.toBitVec (valuesOff + 8)) v, rcRegion, projectRegion,
        rhoRegion, embedRegion, yInvRegion, outputWindowsRegion, inputWindowsRegion] := by
  have he : (evalRegion m).Ok m.dmem := area_ok ha (Or.inr (by simp [keccakPhaseInputs]))
  have sub (n o : Nat) (ho : o < NativeRustcVm.Tables.tableEvalsBytes)
      (h : o + 24 * n ≤ NativeRustcVm.Tables.tableEvalsBytes) :
      (ewsRegion (off m.regs.X2.toBitVec o) n).Ok m.dmem ∧
        ∃ e ∈ keccakPhaseInputs a m, e.addr.toNat ≤ (off m.regs.X2.toBitVec o).toNat ∧
          (off m.regs.X2.toBitVec o).toNat + 24 * n ≤ e.addr.toNat + e.size := by
    have hn : m.regs.X2.toBitVec.toNat + NativeRustcVm.Tables.tableEvalsBytes ≤ 2 ^ 64 := he.2
    have eq : (off m.regs.X2.toBitVec o).toNat = m.regs.X2.toBitVec.toNat + o :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    refine ⟨⟨NativeRustcVm.Mapped.sub he.1 h, NativeRustcVm.NoWrap.sub he.2 h⟩,
      ⟨evalRegion m, by simp [keccakPhaseInputs], ?_, ?_⟩⟩
    · rw [eq]; exact Nat.le_add_right _ _
    · rw [eq]
      change m.regs.X2.toBitVec.toNat + o + 24 * n ≤
        m.regs.X2.toBitVec.toNat + NativeRustcVm.Tables.tableEvalsBytes
      omega
  have read (r : Region) (hr : r ∈ [a, ewsRegion (off m.regs.X2.toBitVec (pointOff + 8)) p,
      ewsRegion (off m.regs.X2.toBitVec (valuesOff + 8)) v, rcRegion, projectRegion, rhoRegion,
      embedRegion, yInvRegion, outputWindowsRegion, inputWindowsRegion]) :
      r.Ok m.dmem ∧ ∃ e ∈ keccakPhaseInputs a m, e.addr.toNat ≤ r.addr.toNat ∧
        r.addr.toNat + r.size ≤ e.addr.toNat + e.size := by
    have same : ∀ e ∈ keccakPhaseInputs a m, e.Ok m.dmem ∧
        ∃ e' ∈ keccakPhaseInputs a m, e'.addr.toNat ≤ e.addr.toNat ∧
          e.addr.toNat + e.size ≤ e'.addr.toNat + e'.size :=
      fun e hm ↦ ⟨area_ok ha (Or.inr hm), e, hm, le_rfl, le_rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact same _ (by simp [keccakPhaseInputs])
    · exact sub p 26608 (by rw [tableEvalsBytes_eq]; decide) (by rw [tableEvalsBytes_eq]; omega)
    · exact sub v 27336 (by rw [tableEvalsBytes_eq]; decide) (by rw [tableEvalsBytes_eq]; omega)
    · exact same _ (by simp [keccakPhaseInputs])
    · exact same _ (by simp [keccakPhaseInputs])
    · exact same _ (by simp [keccakPhaseInputs])
    · exact same _ (by simp [keccakPhaseInputs])
    · exact same _ (by simp [keccakPhaseInputs])
    · exact same _ (by simp [keccakPhaseInputs])
    · exact same _ (by simp [keccakPhaseInputs])
  refine ⟨?_, ha.2.1, ?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (fun hw ↦ area_ok ha (Or.inl hw)) (fun hr ↦ (read r hr).1)
  · intro w hw r hr
    obtain ⟨e, hm, h1, h2⟩ := (read r hr).2
    exact NativeRustcVm.Apart.mono_right (ha.2.2 w hw e hm) h1 h2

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
  obtain ⟨hS, hrc, hpj, hrh, hdata, how, hiw, hts, hev, hlog, hpsz, hmin, hfit, hA⟩ := hpre
  have he : (evalRegion m0).Ok m0.dmem := area_ok hA (Or.inr (by simp [keccakPhaseInputs]))
  have h5 : 5 < evals.size := by rw [hev.1, NativeVm.Model.nTables_eq_six]; decide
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
  obtain ⟨⟨hp30, hpn, hpv⟩, ⟨hvCap, hvn, hvv⟩⟩ := hentry
  simp only [Array.length_toList] at hp30 hvCap hpn hvn
  have hpn' : NativeRustcVm.WordAt m0.dmem (off m0.regs.X2.toBitVec pointOff) point.size.toUInt64 := hpn
  have hvn' : NativeRustcVm.WordAt m0.dmem (off m0.regs.X2.toBitVec valuesOff) values.size.toUInt64 := by
    rw [NativeRustcVm.addr_add_add] at hvn; exact hvn
  have hpv' : NativeRustcVm.EWsAt m0.dmem (off m0.regs.X2.toBitVec (pointOff + 8)) point.toList := by
    rw [NativeRustcVm.addr_add_add] at hpv; exact hpv
  have hvv' : NativeRustcVm.EWsAt m0.dmem (off m0.regs.X2.toBitVec (valuesOff + 8)) values.toList := by
    rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at hvv; exact hvv
  let env := Env.ofMachine m0 [(m0.regs.X2.toBitVec, lit% tableEvalsBytes)]
  have hr : Mapped m0.dmem m0.regs.X2.toBitVec lit% tableEvalsBytes ∧
    NoWrap m0.regs.X2.toBitVec lit% tableEvalsBytes := by
    have hm := he.1
    have hn := he.2
    change NativeRustcVm.Mapped m0.dmem m0.regs.X2.toBitVec NativeRustcVm.Tables.tableEvalsBytes at hm
    change NativeRustcVm.NoWrap m0.regs.X2.toBitVec NativeRustcVm.Tables.tableEvalsBytes at hn
    rw [tableEvalsBytes_eq] at hm hn
    exact ⟨hm, hn⟩
  have hwf : env.WF := Env.wf_of ⟨hr, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl
      ⟨by show m0.regs.X2.toBitVec = m0.regs.X2.toBitVec + BitVec.ofInt 64 0
          exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have lp : env.load 0 lit% pointOff 8 = BitVec.ofNat 64 point.size := load_word hpn'
  have lv : env.load 0 lit% valuesOff 8 = BitVec.ofNat 64 values.size := load_word hvn'
  have hpl : (BitVec.ofNat 64 point.size).ult 31#64 = true := size_bits (cap := 30) hp30 (by decide)
  have hvl : (BitVec.ofNat 64 values.size).ult (BitVec.ofNat 64 lit% (widthCap + 1)) = true :=
    size_bits (cap := lit% widthCap) hvCap (by decide)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm0 fun st hm hpc ↦ ?_
  have hd : st.data.dmem = m0.dmem := hm.dmem_eq hwf rfl
  have hs : Saved m0 st.data := Match.saved hm0 hm hwf rfl rfl
  have hx30 : st.data.regs.X30 = m0.regs.X30 :=
    Match.reg_eq hm0 hm (r := .X30) rfl rfl
  have x0 : st.data.regs.X0 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  have x1 : st.data.regs.X1 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm.regs .X1 _ rfl)
  have x2 : st.data.regs.X2.toBitVec = off m0.regs.X2.toBitVec (pointOff + 8) := by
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
  have x4 : st.data.regs.X4.toBitVec = off m0.regs.X2.toBitVec (valuesOff + 8) := by
    rw [show st.data.regs.X4 = st.data.regs.getXReg .X4 from rfl, hm.regs .X4 _ rfl]
    sym_simp
    rw [lv, ite_eq_left hvl]
    rfl
  have x5 : st.data.regs.X5.toNat = values.size := by
    rw [← UInt64.toNat_toBitVec, show st.data.regs.X5 = st.data.regs.getXReg .X5 from rfl,
      hm.regs .X5 _ rfl]
    sym_simp
    rw [lv, ite_eq_left hvl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change values.size ≤ lit% widthCap at hvCap; omega)
  have x6 : st.data.regs.X6 = m0.regs.X3 := UInt64.toBitVec_inj.mp (hm.regs .X6 _ rfl)
  have x7 : st.data.regs.X7 = m0.regs.X4 := UInt64.toBitVec_inj.mp (hm.regs .X7 _ rfl)
  have hpre' : VerifyKeccakPre a s point values st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, x3.symm, ?_, hmin, hp30, ?_, x5.symm, hfit, ?_, ?_⟩
    · simpa only [StackOk, keccakPhaseStack, hs.2.1, hd] using hS
    · simpa only [RcAt, stackBelow, keccakPhaseStack, hs.2.1, hd] using hrc
    · simpa only [ProjectAt, hd] using hpj
    · simpa only [RhoAt, hd] using hrh
    · simpa only [LayerDataAt, EmbedAt, hd] using hdata
    · simpa only [OutputWindowsAt, hd] using how
    · simpa only [InputWindowsAt, hd] using hiw
    · simpa only [x0, hd] using hts
    · rwa [x1]
    · simpa only [x2, hd] using hpv'
    · simpa only [x4, hd] using hvv'
    · simpa only [x0, x2, x4, x6, keccakOutArg, x7, keccakPhaseOutputs, Areas, stackRegion, stackBelow, hs.2.1, hd]
        using call_areas hA hp30 hvCap
  refine (Spec.apply (s := st) (hvk a s point values) hpc hpre').mono fun st' ⟨hpc', hr, hok, hw, hsv⟩ ↦ ?_
  rw [x1] at hr hok
  refine ⟨by simpa only [retOf, hx30] using hpc', by rw [hr, hrun], ?_, ?_, hs.trans hsv⟩
  · intro p v s' h
    rw [hrun] at h
    simpa only [x0, keccakOutArg, x7] using hok p v s' h
  · simpa only [Writes, stackRegion, stackBelow, keccakPhaseStack, keccakPhaseOutputs,
        hs.2.1, hd, x0, x6, keccakOutArg, x7]
      using hw

end

end NativeRustcVmArm.KeccakGkr.KeccakPhase
