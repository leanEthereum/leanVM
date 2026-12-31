module

public import NativeRustcVmArm.Bus.AccumulateSide.StartKit
public import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide.Names

/-! The first nonempty known-framework contribution: read the placement, evaluate its selector,
then multiply by the sum of the initial fingerprint and beta. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.AccumulateSide
open NativeRustcVm.Bus NativeRustcVm.Layout NativeVm.Model
open NativeRustcVm (EWAt wordOf)
open NativeRustcVm.Bus.AccumulateSide

set_option linter.concreteInstances false

private def firstValues (SL : BusLayoutW) (m : MachineData) : Nat → UInt64
  | 43 => (fpv m 0).c0 | 44 => (fpv m 0).c1 | 45 => (fpv m 0).c2
  | i => knownValues SL m 1 i

private theorem first_arg (SL : BusLayoutW) (m : MachineData) {i : Nat} (hi : i < 24) :
    firstValues SL m i = sv m i := by
  unfold firstValues
  split <;> try omega
  unfold knownValues
  split <;> try omega
  unfold frameworkValues
  split <;> first | rfl | omega

private def dBetaLo : List (Sym × Nat) := [(.reg .X21, 37), (.reg .X23, 38)]
private def dBeta : List (Sym × Nat) := dBetaLo ++ [(.reg .X20, 39)]
private def dFp : List (Sym × Nat) := [(.reg .X24, 43), (.reg .X25, 44), (.reg .X28, 45)]
/-- What the first product's blocks keep once `X25` is spilled. -/
private def dSpilled : List (Sym × Nat) :=
  [(.reg .X26, 18), (.reg .X29, 17), (.reg .X22, 19),
    (.load 0 160 8, 6), (.load 0 168 8, 7), (.load 0 104 8, 2),
    (.load 0 96 8, 12), (.load 0 112 8, 13), (.load 0 136 8, 1), (.load 0 144 8, 5),
    (.load 0 40 8, 0), (.load 0 152 8, 4)]
private def dCommon : List (Sym × Nat) := (.reg .X19, 14) :: (.load 0 128 8, 3) :: dSpilled
private def dB : List (Sym × Nat) :=
  dSpilled ++ [(.reg .X19, 14), (.reg .X25, 3), (.reg .X28, 14)] ++ dBeta
private def dC : List (Sym × Nat) := dB ++ [(.reg .X27, 8)]
private def dD : List (Sym × Nat) := dCommon ++ [(.reg .X27, 8)] ++ dBeta
private def dE : List (Sym × Nat) := (dCommon ++ dBeta) ++ ([(.reg .X27, 8)] ++ dFp)
private def dProduct : List (Sym × Nat) := knownCarry ++ [(.reg .X29, 17), (.reg .X22, 19)] ++ knownBeta

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

private theorem input_ew_load (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) {a : BitVec 64} {n o : Nat}
    (ha : (a, n) ∈ inputs m0 bl.length) (hn : 24 ≤ n) (ho : o + 8 ≤ 24) :
    (Sym.load 1 o 8).eval (Env.ofMachine m [(base m0 F, F), (a, 24)]) =
      (wordOf m0.dmem (a + BitVec.ofNat 64 o)).toBitVec := by
  rw [Sym.eval, load_eq_wordOf]
  change (wordOf m.dmem (a + BitVec.ofNat 64 o)).toBitVec = _
  rw [word_in h hf ha (by omega)]

private theorem read_ew_region (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) {a : BitVec 64} {n : Nat}
    (ha : (a, n) ∈ inputs m0 bl.length) (hn : 24 ≤ n) :
    (Env.ofMachine m [(base m0 F, F), (a, 24)]).WF := by
  have hr := (h.inputOk (a, n) ha).1
  have hw : a.toNat + n ≤ 2 ^ 64 := hr.1.2
  refine Bus.wf_frame2 h.stack (by decide) hf.kept ⟨fun i hi ↦ hr.1.1 i (by omega), ?_⟩ ?_
  · change a.toNat + 24 ≤ 2 ^ 64; omega
  · exact NativeRustcVm.Apart.mono hr.2 le_rfl (Nat.add_le_add_left hn _) le_rfl le_rfl

private theorem match_ew_region (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) {a : BitVec 64} {r : XReg}
    (hr : (m.regs.getXReg r).toBitVec = a) :
    Match (Env.ofMachine m [(base m0 F, F), (a, 24)])
      (init [(368, true), (24, false)] (.ptr 0 0) [(r, .ptr 1 0)]) m := by
  refine match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by decide) rfl, rfl, nofun, trivial⟩
    ?_ ⟨?_, trivial⟩ trivial trivial trivial
  · rw [hf.sp]; simp [Sym.eval]
  · simpa [Sym.eval] using hr

private theorem frame_word {m : MachineData} {o : Nat} {x : UInt64}
    (hx : NativeRustcVm.WordAt m.dmem (frameWord m0 o) x) :
    (Sym.load 0 o 8).eval (Env.ofMachine m (rs0 m0)) = x.toBitVec := load_word hx

private theorem reg_tval {m : MachineData} {rs : List (BitVec 64 × Nat)} {r : XReg} {x : UInt64}
    (h : (m.regs.getXReg r).toBitVec = x.toBitVec) : tval rs m (.reg r) = x :=
  UInt64.toBitVec_inj.mp h

omit [Host] in
private theorem product_eq : sel SL m0 0 * (betaA m0 + fpv m0 0) = kn SL m0 1 := by
  change _ = 0 + _
  rw [ew_zero_add]

private theorem from_fall {st : MachineState} {pc : Int64} {env : Env} {R : MachineState → Prop}
    (hpc : PcOk env .fall pc st) (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) :
    Eventually (step1 Host.exe) R st := by
  cases st
  simp only [PcOk] at hpc
  subst pc
  exact h

private theorem known_finish (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m3 : MachineData} (hf3 : St m0 (firstValues SL m0) dProduct m3)
    (hv3 : EWAt m3.dmem (frameWord m0 176) (kn SL m0 1))
    (hG3 : FormsAt m3.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (knownValues SL m0 1) knownFirstSlots m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + (if cK SL m0 = 1 then b10Offset else b4Offset))⟩) :
    Eventually (step1 Host.exe) R ⟨m3, Host.addrOf (k + b3Offset)⟩ := by
  have hwf3 := Bus.wf_frame h.stack (by decide : F ≤ N) hf3.fr.kept
  have hm3 := Bus.match_frame h.stack (by decide : F ≤ N) rfl hf3.fr.sp
  have hV : Holds (rs0 m0) (knownValues SL m0 1) dProduct m3 := Holds.congrV hf3.hd fun p hp ↦ by
    have hn : p.2 < 43 := List.all_eq_true.mp (show dProduct.all (fun p ↦ decide (p.2 < 43)) = true by decide) p hp
      |> of_decide_eq_true
    unfold firstValues
    split <;> first | omega | rfl
  refine exec_then (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf3 hm3 fun st4 hm4 hpc4 ↦ ?_
  have hf4 := Fr.ofBlock hf3.fr hm3 hm4 hwf3 rfl rfl rfl (ofBlock_keep (by decide))
  have hd4 : st4.data.dmem = m3.dmem := hm4.dmem_eq hwf3 rfl
  have K : KeepRegs [.X19, .X22, .X26, .X27, .X29] m3 st4.data := KeepRegs.of_block hm4 rfl
  have hcarry := Holds.keep hV (by decide) (fun p hp r hr ↦ K r (by
    have hc := List.all_eq_true.mp (show dProduct.all (fun p ↦ match p.1 with
      | .reg r => [.X19, .X22, .X26, .X27, .X29].contains r
      | _ => true) = true by decide) p hp
    rw [hr] at hc
    cases r <;> simp <;> exact Bool.noConfusion (show false = true from hc)))
    (fun _ _ _ _ _ _ ↦ by rw [hd4])
  have hregs : Holds (rs0 m0) (knownValues SL m0 1) knownRegs st4.data := by
    intro p hp
    rw [NativeRustcVm.ewAt_iff] at hv3
    simp only [knownRegs, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · change tval (rs0 m0) st4.data (.reg .X23) = (kn SL m0 1).c0
      exact reg_tval ((hm4.regs .X23 (.load 0 176 8) rfl).trans (frame_word (m0 := m0) (o := 176) hv3.1))
    · change tval (rs0 m0) st4.data (.reg .X20) = (kn SL m0 1).c1
      exact reg_tval ((hm4.regs .X20 (.load 0 184 8) rfl).trans (frame_word (m0 := m0) (o := 184) (by
        rw [show frameWord m0 184 = frameWord m0 176 + 8#64 from
          (NativeRustcVm.addr_add_add (base m0 F) 176 8).symm]
        exact hv3.2.1)))
    · change tval (rs0 m0) st4.data (.reg .X21) = (kn SL m0 1).c2
      exact reg_tval ((hm4.regs .X21 (.load 0 192 8) rfl).trans (frame_word (m0 := m0) (o := 192) (by
        rw [show frameWord m0 192 = frameWord m0 176 + 16#64 from
          (NativeRustcVm.addr_add_add (base m0 F) 176 16).symm]
        exact hv3.2.2)))
  have hout : St m0 (knownValues SL m0 1) knownFirstSlots st4.data :=
    ⟨hf4, Holds.append hcarry hregs⟩
  have hG4 : FormsAt st4.data.dmem m0.regs.X1.toBitVec Fm := by rw [hd4]; exact hG3
  have hreg := Holds.reg (r := .X22) (i := 19) hf3.hd
    (show (.reg .X22, 19) ∈ dProduct by decide)
  rw [first_arg SL m0 (by decide : 19 < 24)] at hreg
  have hx : (m3.regs.getXReg .X22).toNat = cK SL m0 := (congrArg UInt64.toNat hreg).trans (sv19 h)
  obtain ⟨ht, hn⟩ := pc_of_cond hpc4
  by_cases hc : cK SL m0 = 1
  · have hpc4' := ht (by rw [eval_eq_lit (hn := by decide), hx, hc]; decide)
    rw [hp.label (j := b10Offset) label_4_at] at hpc4'
    have hnext := cont st4.data hout hG4
    rw [ite_eq_left hc] at hnext
    cases st4 with | mk data pc =>
      simp only at hpc4'; subst pc; exact hnext
  · have hpc4' := hn (by rw [eval_eq_lit (hn := by decide), hx, decide_eq_false hc])
    have hnext := cont st4.data hout hG4
    rw [ite_eq_right hc] at hnext
    cases st4 with | mk data pc =>
      simp only at hpc4'; subst pc; exact hnext

private theorem known_product (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hf : St m0 (firstValues SL m0) dE m)
    (hs : EWAt m.dmem (frameWord m0 200) (sel SL m0 0))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (knownValues SL m0 1) knownFirstSlots m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + (if cK SL m0 = 1 then b10Offset else b4Offset))⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hwf := Bus.wf_frame h.stack (by decide : F ≤ N) hf.fr.kept
  have hm := Bus.match_frame h.stack (by decide : F ≤ N) rfl hf.fr.sp
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hf.fr hf.hd hwf hm rfl (by decide)
    (D' := dProduct) (E := []) (by decide) (by decide) (fun _ _ _ hp ↦ nomatch hp)
    fun st hm' hpc hst ↦ ?_
  have hst' : St m0 (firstValues SL m0) dProduct st.data := hst
  have hG' := keep_forms h (frameworkWrites h.stack hm' hwf (by decide)) hG
  have eq200 : SameOutside m.dmem st.data.dmem
      (fun q ↦ InRange (frameWord m0 224) 24 q ∨ InRange (frameWord m0 80) 48 q) := by
    apply NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf)
    intro q hq
    obtain ⟨w, hw, b, sz, hb, hlo, hhi⟩ := hq
    have hb' : w.r = 0 := (show ∀ w ∈ (after b2 sF).mem, w.r = 0 by decide) w hw
    rw [hb'] at hb
    cases hb
    have hbnd := (show ∀ w ∈ (after b2 sF).mem,
      (224 ≤ w.off ∧ w.off + w.n ≤ 637) ∨ (80 ≤ w.off ∧ w.off + w.n ≤ 128) by decide) w hw
    have hbase := base_toNat (m0 := m0) (F := F) (F_le h)
    have hsp := m0.regs.SP.toNat_lt
    have h224 : (frameWord m0 224).toNat = (base m0 F).toNat + 224 := NativeRustcVm.toNat_add_ofNat (by
      have hh : F = 368 := rfl; omega)
    have h80 : (frameWord m0 80).toNat = (base m0 F).toNat + 80 := NativeRustcVm.toNat_add_ofNat (by
      have hh : F = 368 := rfl; omega)
    rw [Sym.inRange_iff (by rw [h224]; have hh : F = 368 := rfl; omega),
      Sym.inRange_iff (by rw [h80]; have hh : F = 368 := rfl; omega), h224, h80]
    omega
  have hs' : EWAt st.data.dmem (frameWord m0 200) (sel SL m0 0) := by
    apply EWAt.of_same hs _ le_rfl
    apply Same.of_sameOutside eq200
    intro i hi he
    · have hbase := base_toNat (m0 := m0) (F := F) (F_le h)
      have hsp := m0.regs.SP.toNat_lt
      have hF : F = 368 := rfl
      have h224 : (frameWord m0 224).toNat = (base m0 F).toNat + 224 :=
        NativeRustcVm.toNat_add_ofNat (by omega)
      have h200i : (frameWord m0 200 + BitVec.ofNat 64 i).toNat = (base m0 F).toNat + 200 + i := by
        unfold frameWord
        rw [NativeRustcVm.addr_add_add, NativeRustcVm.toNat_add_ofNat (by omega)]; omega
      rcases he with he | he
      · rw [Sym.inRange_iff (by rw [h224]; omega), h224, h200i] at he
        omega
      · exact Bus.slot_not_local (F_le h) (by omega) (by omega) he
  have xorWord (rb rf : XReg) (o ib ip : Nat) (hb : (.reg rb, ib) ∈ dE) (hp : (.reg rf, ip) ∈ dE)
      (ho : o + 8 ≤ F) (hw : ∀ i < 8, findWrite 0 (o + i) (after b2 sF).mem =
        some (.bin .eor .W64 (.reg rb) (.reg rf), i)) :
      NativeRustcVm.WordAt st.data.dmem (frameWord m0 o) (firstValues SL m0 ib ^^^ firstValues SL m0 ip) := by
    have hw' := wordAt_write hm' (r := 0) (o := o) (v := .bin .eor .W64 (.reg rb) (.reg rf))
      rfl ho (by rw [← after_eq run_b2]; exact hw)
    simpa only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs,
      Holds.reg hf.hd hb, Holds.reg hf.hd hp, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] using hw'
  have hsum : EWAt st.data.dmem (frameWord m0 224) (betaA m0 + fpv m0 0) := by
    rw [NativeRustcVm.ewAt_iff, add_c0, add_c1, add_c2]
    exact ⟨xorWord .X21 .X24 224 37 43 (by decide) (by decide) (by decide) (by decide),
      by
        rw [show frameWord m0 224 + 8#64 = frameWord m0 232 from NativeRustcVm.addr_add_add _ _ _]
        exact xorWord .X23 .X25 232 38 44 (by decide) (by decide) (by decide) (by decide),
      by
        rw [show frameWord m0 224 + 16#64 = frameWord m0 240 from NativeRustcVm.addr_add_add _ _ _]
        exact xorWord .X20 .X28 240 39 45 (by decide) (by decide) (by decide) (by decide)⟩
  refine St.mulLocalFrame h hmul hst' (o := 176) (a := 200) (b := 224)
    (by decide) (by decide) (by decide) (by decide) hpc
    (hm'.regs .X0 _ rfl) (hm'.regs .X1 _ rfl) (hm'.regs .X2 _ rfl) hs' hsum
    fun m3 hf3 hv3 hc3 ↦ ?_
  have hG3 := keep_forms h (sameLocalCall h.stack hst'.fr.sp le_mul (by decide) hc3) hG'
  rw [product_eq] at hv3
  exact known_finish hp h hf3 hv3 hG3 cont

private theorem selector_cut_args {sc sd se : MachineData} {φ : BitVec 64}
    (hd : Match (Env.ofMachine sc [(base m0 F, F)]) (after b1d sF) sd)
    (he : Match (Env.ofMachine sd [(base m0 F, F), (φ, 24)]) (after b1e sFp) se)
    (p : LeanVM.Protocol.Verifier.Placement)
    (hs : (sc.regs.getXReg .X8).toNat = p.variableCount)
    (hi : (sc.regs.getXReg .X10).toNat = p.index)
    (hn : (sc.regs.getXReg .X28).toNat = (stackArg m0 48).toNat)
    (ha : (sd.regs.getXReg .X9).toBitVec = (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount))
    (hz : (sd.regs.getXReg .X12).toBitVec = 8#64) :
    SelectorArgs m0 se 200 p := by
  rw [after_eq run_b1d] at hd
  rw [after_eq run_b1e] at he
  have e1 : (sd.regs.getXReg .X1).toNat = (stackArg m0 48).toNat - p.variableCount := by
    rw [← UInt64.toNat_toBitVec, hd.regs .X1 (selectorCount (.reg .X28) (.reg .X8)) rfl,
      selectorCount, ev_satSub]
    simp only [Sym.eval, Env.ofMachine_regs, UInt64.toNat_toBitVec, hn, hs]
  refine ⟨he.regs .X0 (.ptr 0 200) rfl, ?_, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toNat (mov_reg he (r := .X1) (r' := .X1) rfl)).trans e1
  · change (se.regs.getXReg .X2).toBitVec.toNat = _
    rw [he.regs .X2 _ rfl]
    have d8 : sd.regs.getXReg .X8 = sc.regs.getXReg .X8 := mov_reg hd rfl
    have d10 := hd.regs .X10 (.bin .lsrv .W64 (.reg .X10) (.reg .X8)) rfl
    have hshr := ev_shr (Env.ofMachine sc [(base m0 F, F)]) (.reg .X10) (.reg .X8)
    simp only [Sym.eval, SBool.eval, CmpOp.apply, Sym.low_W64, Env.ofMachine_regs,
      UInt64.toNat_toBitVec, hs, hi] at hshr
    simpa only [Sym.eval, SBool.eval, CmpOp.apply, Sym.low_W64, Env.ofMachine_regs, d8, d10] using hshr
  · change (se.regs.getXReg .X3).toBitVec = _
    rw [he.regs .X3 (Sym.ite (.not .flagC) (.reg .X12) (.reg .X9)) rfl]
    have hfC := congrArg StatusFlags.c (hd.flagsEq rfl)
    simp only [SFlags.eval, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64, Env.ofMachine_regs,
      ult_toNat, UInt64.toNat_toBitVec, hn, hs] at hfC
    have hc : (Env.ofMachine sd [(base m0 F, F), (φ, 24)]).flags.c = sd.status.c := rfl
    simp only [Sym.eval, SBool.eval, Env.ofMachine_regs, hc, hfC, Bool.not_not, ha, hz, decide_eq_true_eq]
  · exact (congrArg UInt64.toNat (mov_reg he (r := .X4) (r' := .X1) rfl)).trans e1

private theorem first_selector_call (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {i : Nat} (hexe : b1e.IsInfixAt Host.prog i) {sc sd : MachineData}
    (hmd : Match (Env.ofMachine sc [(base m0 F, F)]) (after b1d sF) sd)
    (hf0 : 0 < SL.framework.size) (hn0 : 0 < nA m0)
    (hs : (sc.regs.getXReg .X8).toNat = (SL.framework[0]'hf0).variableCount)
    (hi : (sc.regs.getXReg .X10).toNat = (SL.framework[0]'hf0).index)
    (hn : (sc.regs.getXReg .X28).toNat = (stackArg m0 48).toNat)
    (ha : (sd.regs.getXReg .X9).toBitVec =
      (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * (SL.framework[0]'hf0).variableCount))
    (hz : (sd.regs.getXReg .X12).toBitVec = 8#64)
    (fd : St m0 (firstValues SL m0) dD sd) (hGd : FormsAt sd.dmem m0.regs.X1.toBitVec Fm)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (firstValues SL m0) dE m' →
      EWAt m'.dmem (frameWord m0 200) (sel SL m0 0) → FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i + b1e.length)⟩) :
    Eventually (step1 Host.exe) R ⟨sd, Host.addrOf i⟩ := by
  let φ := (stackArg m0 0).toBitVec
  have haφ : (φ, 24 * nA m0) ∈ inputs m0 bl.length := by
    unfold inputs
    exact List.mem_append_right _ (by simp [show (stackArg m0 8).toNat ≠ 0 from Nat.ne_of_gt hn0, φ])
  have hφsize : 24 ≤ 24 * nA m0 := by omega
  have hwfe := read_ew_region h fd.fr haφ hφsize
  have hme := match_ew_region h fd.fr (r := .X27) (by
    rw [Holds.reg fd.hd (show (.reg .X27, 8) ∈ dD by decide)])
  have hf₀ := (input_ew_load h fd.fr haφ hφsize (o := 0) (by decide)).trans
    (congrArg UInt64.toBitVec (fp_c0 (m0 := m0) (i := 0) hn0))
  have hf₁ := (input_ew_load h fd.fr haφ hφsize (o := 8) (by decide)).trans
    (congrArg UInt64.toBitVec (fp_c1 (m0 := m0) (i := 0) hn0))
  have hf₂ := (input_ew_load h fd.fr haφ hφsize (o := 16) (by decide)).trans
    (congrArg UInt64.toBitVec (fp_c2 (m0 := m0) (i := 0) hn0))
  refine St.run h.stack (A := 0) (rs := [(φ, 24)]) (sz := [368, 24]) rfl
    hexe run_b1e fd.fr (St.lift fd (by decide) 0 [(φ, 24)]) hwfe hme rfl (by decide)
    (D' := dCommon ++ dBeta) (E := [(.reg .X27, 8)] ++ dFp) (by decide) (by decide)
    ?_ fun se hme' hpce fe ↦ ?_
  · intro se hme' q hq
    simp only [dFp, List.singleton_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change tval _ se (.reg .X27) = stackArg m0 0
      exact reg_tval ((hme'.regs .X27 (.ptr 1 0) rfl).trans (show (Sym.ptr 1 0).eval _ = φ by
        simp [Sym.eval]))
    · change tval _ se (.reg .X24) = (fpv m0 0).c0
      exact reg_tval ((hme'.regs .X24 (.load 1 0 8) rfl).trans hf₀)
    · change tval _ se (.reg .X25) = (fpv m0 0).c1
      exact reg_tval ((hme'.regs .X25 (.load 1 8 8) rfl).trans hf₁)
    · change tval _ se (.reg .X28) = (fpv m0 0).c2
      exact reg_tval ((hme'.regs .X28 (.load 1 16 8) rfl).trans hf₂)
  · have hGe := keep_forms h (frameworkWrites h.stack hme' hwfe (by decide)) hGd
    have args := selector_cut_args (m0 := m0) (φ := φ)
      hmd (after_eq run_b1e ▸ hme') (SL.framework[0]'hf0) hs hi hn ha hz
    refine St.eqLocalFrame h he fe (o := 200) (by decide) (SL.framework[0]'hf0) (by decide) hpce
      args.out args.count args.index args.point args.length fun m' hf' hv hc ↦ ?_
    have hG' := keep_forms h (sameLocalCall h.stack fe.fr.sp le_ee (by decide) hc) hGe
    have hs0 : SL.framework.getD 0 default = SL.framework[0]'hf0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hf0, Option.getD_some]
    apply cont m' hf' _ hG'
    change EWAt _ _ (eqAbove (SL.framework.getD 0 default) (ptA m0))
    rw [hs0]; exact hv

private theorem first_selector (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hpos : 0 < cK SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) (hd : Holds (rsA m0) (sv m0) (DA ++ DA') m)
    (h26 : m.regs.X26 = sv m0 18) (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (firstValues SL m0) dE m' →
      EWAt m'.dmem (frameWord m0 200) (sel SL m0 0) → FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hf0 : 0 < SL.framework.size := Nat.lt_of_lt_of_le hpos (Nat.min_le_left ..)
  have hn0 : 0 < nA m0 := Nat.lt_of_lt_of_le hpos (Nat.min_le_right ..)
  let p := SL.framework[0]'hf0
  let V := firstValues SL m0
  let β := (stackArg m0 32).toBitVec
  have haβ : (β, 24) ∈ inputs m0 bl.length := by simp [β, inputs]
  have hin := b1_in_code.trans hp.1 (by simp [b1])
  rw [b1_split] at hin
  obtain ⟨habcd, hexe⟩ := hin.append
  obtain ⟨habc, hexd⟩ := habcd.append
  obtain ⟨hab, hexc⟩ := habc.append
  obtain ⟨hexa, hexb⟩ := hab.append
  have hwfa := wfFramework h hf.kept
  have hma := matchFramework h.stack hf.sp h26
  have d0 : Holds (fwRegions m0) V ((DA ++ DA') ++ [(.ptr 1 0, 18)]) m := by
    refine Holds.append (Holds.congrV (Holds.reg0 (rs' := fwRegions m0) hd (by decide) rfl) ?_) ?_
    · intro q hq
      exact (first_arg _ _ (of_decide_eq_true (List.all_eq_true.mp
        (show (DA ++ DA').all (fun p ↦ decide (p.2 < 24)) = true by decide) q hq))).symm
    · exact holds_one (by
        unfold tval
        simp only [Sym.eval, Env.base_ofMachine_eq, fwRegions, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero]
        change UInt64.ofBitVec (fwAddress m0) = firstValues SL m0 18
        rw [first_arg _ _ (by decide)]
        apply UInt64.toBitVec_inj.mp
        simp only [sv, UInt64.toBitVec_add]
        rfl)
  let dA := (DA ++ DA') ++ [(.reg .X26, 18)]
  have ⟨hws, hwi⟩ := frameworkWords h hf hf0
  refine St.run h.stack (A := 0) (rs := [(fwAddress m0, 64)]) (sz := [368, 64]) rfl
    hexa run_b1a hf d0 hwfa hma rfl (by decide) (D' := dA) (E := []) (by decide) (by decide)
    (fun _ _ _ hp ↦ nomatch hp) fun sa hma' hpca fa ↦ ?_
  have hGa := keep_forms h (frameworkWrites h.stack hma' hwfa (by decide)) hG
  have a8 : (sa.data.regs.getXReg .X8).toNat = p.variableCount :=
    (congrArg BitVec.toNat (hma'.regs .X8 _ rfl)).trans hws
  have a10 : (sa.data.regs.getXReg .X10).toNat = p.index :=
    (congrArg BitVec.toNat (hma'.regs .X10 _ rfl)).trans hwi
  have a27 : (sa.data.regs.getXReg .X27).toBitVec = (stackArg m0 40).toBitVec := by
    rw [Holds.reg fa.hd (show (.reg .X27, 13) ∈ dA ++ [] by decide)]; rfl
  have hwfb := read_ew_region h fa.fr haβ le_rfl
  have a19 : (sa.data.regs.getXReg .X19).toBitVec = β := by
    rw [Holds.reg fa.hd (show (.reg .X19, 12) ∈ dA ++ [] by decide)]; rfl
  have hmb := match_ew_region h fa.fr a19
  have hb₀ := input_ew_load h fa.fr haβ le_rfl (o := 0) (by decide)
  have hb₁ := input_ew_load h fa.fr haβ le_rfl (o := 8) (by decide)
  have hb₂ := input_ew_load h fa.fr haβ le_rfl (o := 16) (by decide)
  refine from_fall hpca ?_
  refine St.run h.stack (A := 0) (rs := [(β, 24)]) (sz := [368, 24]) rfl
    hexb run_b1b fa.fr (St.lift fa (by decide) 0 [(β, 24)]) hwfb hmb rfl (by decide)
    (D' := dSpilled ++ [(.reg .X19, 14), (.reg .X25, 3), (.reg .X28, 14)]) (E := dBeta) (by decide) (by decide)
    ?_ fun sb hmb' hpcb fb ↦ ?_
  · intro sb hmb' q hq
    simp only [dBeta, dBetaLo, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change tval _ sb (.reg .X21) = (betaA m0).c0
      have h0 : (wordOf m0.dmem (β + BitVec.ofNat 64 0)).toBitVec = (betaA m0).c0.toBitVec := by
        rw [add_zero']; rfl
      exact reg_tval ((hmb'.regs .X21 (.load 1 0 8) rfl).trans (hb₀.trans h0))
    · change tval _ sb (.reg .X23) = wordOf m0.dmem (β + BitVec.ofNat 64 8)
      exact reg_tval ((hmb'.regs .X23 (.load 1 8 8) rfl).trans hb₁)
    · change tval _ sb (.reg .X20) = wordOf m0.dmem (β + BitVec.ofNat 64 16)
      exact reg_tval ((hmb'.regs .X20 (.load 1 16 8) rfl).trans hb₂)
  · have hGb := keep_forms h (frameworkWrites h.stack hmb' hwfb (by decide)) hGa
    have b8 : (sb.data.regs.getXReg .X8).toNat = p.variableCount := by rw [mov_reg hmb' rfl, a8]
    have b10 : (sb.data.regs.getXReg .X10).toNat = p.index := by rw [mov_reg hmb' rfl, a10]
    have b9 : (sb.data.regs.getXReg .X9).toBitVec =
        (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount) := by
      have e := hmb'.regs .X9 _ rfl
      sym_simp at e
      simp only [Env.ofMachine_regs, a27] at e
      have hv : (sa.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 p.variableCount :=
        BitVec.eq_of_toNat_eq (by rw [UInt64.toNat_toBitVec, a8, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by rw [← a8]; exact UInt64.toNat_lt _)])
      rw [e, hv, BitVec.add_comm, ← BitVec.ofNat_mul, Nat.mul_comm p.variableCount 24]
    have b12 : (sb.data.regs.getXReg .X12).toBitVec = 8#64 := hmb'.regs .X12 _ rfl
    have hwfc := wfA h fb.fr.kept
    have hmc := matchA h fb.fr.sp
    have hload : (Env.ofMachine sb.data (rsA m0)).load 0 368 8 = (sv m0 8).toBitVec := by
      rw [load_eq_wordOf]
      change (wordOf sb.data.dmem (base m0 F + BitVec.ofNat 64 (F + 0))).toBitVec = _
      rw [base_args, word_in h fb.fr (a := m0.regs.SP.toBitVec) (n := 64) (o := 0)
        (by simp [inputs]) (by decide)]; rfl
    have hcIn : Holds (rsA m0) V (dB ++ [(.load 0 368 8, 8)]) sb.data :=
      Holds.append (St.lift fb (by decide) 64 []) (holds_one (by
        unfold tval; rw [Sym.eval, hload, UInt64.ofBitVec_toBitVec]; rfl))
    refine from_fall hpcb ?_
    refine St.run h.stack (A := 64) (rs := []) (sz := [432]) rfl
      hexc run_b1c fb.fr hcIn hwfc hmc rfl (by decide) (D' := dC) (E := []) (by decide) (by decide)
      (fun _ _ _ hp ↦ nomatch hp) fun sc hmc' hpcc fc ↦ ?_
    have hGc := keep_forms h (frameworkWrites h.stack hmc' hwfc (by decide)) hGb
    have c8 : (sc.data.regs.getXReg .X8).toNat = p.variableCount := by rw [mov_reg hmc' rfl, b8]
    have c10 : (sc.data.regs.getXReg .X10).toNat = p.index := by rw [mov_reg hmc' rfl, b10]
    have cn : (sc.data.regs.getXReg .X28).toNat = (stackArg m0 48).toNat := by
      rw [Holds.reg fc.hd (show (.reg .X28, 14) ∈ dC ++ [] by decide)]; rfl
    have hwfd := Bus.wf_frame h.stack (show F ≤ N by decide) fc.fr.kept
    have hmd := Bus.match_frame h.stack (show F ≤ N by decide) (by decide) fc.fr.sp
    refine from_fall hpcc ?_
    refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
      hexd run_b1d fc.fr fc.hd hwfd hmd rfl (by decide)
      (D' := dSpilled ++ [(.reg .X19, 14), (.reg .X27, 8)] ++ dBeta) (E := [(.load 0 128 8, 3)])
      (by decide) (by decide) ?_ fun sd hmd' hpcd fd ↦ ?_
    · intro sd hmd' q hq
      simp only [List.mem_singleton] at hq; subst q
      change tval (rs0 m0) sd (.load 0 128 8) = sv m0 3
      rw [tval_write hmd' rfl rfl (by decide) (v := .reg .X25)
        (by intro i hi; interval_cases i <;> rfl)]
      exact Holds.reg fc.hd (show (.reg .X25, 3) ∈ dC ++ [] by decide)
    · have hGd := keep_forms h (frameworkWrites h.stack hmd' hwfd (by decide)) hGc
      have d9 : (sd.data.regs.getXReg .X9).toBitVec =
          (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount) :=
        (congrArg UInt64.toBitVec ((mov_reg hmd' (r := .X9) (r' := .X9) rfl).trans
          (mov_reg hmc' (r := .X9) (r' := .X9) rfl))).trans b9
      have d12 : (sd.data.regs.getXReg .X12).toBitVec = 8#64 :=
        (congrArg UInt64.toBitVec ((mov_reg hmd' (r := .X12) (r' := .X12) rfl).trans
          (mov_reg hmc' (r := .X12) (r' := .X12) rfl))).trans b12
      refine from_fall hpcd ?_
      exact first_selector_call h he hexe (after_eq run_b1d ▸ hmd') hf0 hn0 c8 c10 cn d9 d12
        ⟨fd.fr, narrowDesc fd.hd (by decide)⟩ hGd cont

public section

/-- The nonempty known sum starts at the first selector product, independently of the
remaining number of known framework blocks. -/
theorem known_first (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpos : 0 < cK SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) (hd : Holds (rsA m0) (sv m0) (DA ++ DA') m)
    (h26 : m.regs.X26 = sv m0 18) (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (knownValues SL m0 1) knownFirstSlots m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + (if cK SL m0 = 1 then b10Offset else b4Offset))⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b1Offset)⟩ :=
  first_selector hp h he hpos hf hd h26 hG fun _ hf' hs hG' ↦ known_product hp h hmul hf' hs hG' cont

end
end NativeRustcVmArm.Bus.AccumulateSide
