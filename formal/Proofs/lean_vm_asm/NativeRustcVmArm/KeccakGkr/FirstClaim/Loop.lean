module

public import NativeRustcVmArm.KeccakGkr.FirstClaim.BitLoop

/-! Read the packed window records, update their bit weights, and advance to the next word. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt addr_add_add addr_add_zero)
open NativeRustcVm.Layout (Same WordAt.of_same)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

private theorem shift_left {s n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< s = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq]

private theorem shift6_record {n : Nat} (hn : n < 2 ^ 58) :
    evalUBFM (BitVec.ofNat 64 n) 58 57 = BitVec.ofNat 64 (64 * n) := by
  have h64 : n < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [evalUBFM, BitVec.take]
  norm_num [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt h64, Nat.mul_comm]
  rw [Nat.mod_eq_of_lt (show n < 288230376151711744 from hn), Nat.mul_comm]

private theorem natBV_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem natBV_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem scale24 (n : Nat) : BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private abbrev wave (m0 : MachineData) (o : Nat) := fbA m0 + BitVec.ofNat 64 o

private structure Ctx (m0 st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st

private theorem Ctx.of_block [Labels] {m0 st st' : MachineData} {env : Env} {S T : SState}
    (h : Ctx m0 st) (hm : Match env S st) (hm' : Match env T st') (hwf : env.WF)
    (hd : env.mem0 = st.dmem) (hk : keepsAll S T [] = true) : Ctx m0 st' := by
  refine ⟨h.body.of_block hm hm' hwf hd.symm all_slots hk, ?_⟩
  have hn : T.mem = [] := by
    simp only [keepsAll, Bool.and_eq_true, List.isEmpty_iff] at hk
    exact hk.2
  have he := (hm'.dmem_eq hwf hn).trans hd
  intro i hi
  rw [he]
  exact h.args i hi

private structure HeadAfter0 [Labels] (m0 : MachineData) (output : Array EW) (w : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  record : WordAt st.dmem (wave m0 64) (UInt64.ofBitVec (recordAddr w))
  next : WordAt st.dmem (wave m0 80) (w + 1).toUInt64
  cur : WordAt st.dmem (wave m0 88) w.toUInt64
  last : WordAt st.dmem (wave m0 96) (output.getD w 0).c2
  lo : st.regs.X28 = (output.getD w 0).c0
  hi : st.regs.X22 = (output.getD w 0).c1
  hi' : st.regs.X29 = (output.getD w 0).c1
  weights : ElemsAt st.dmem (wtsA m0) ((afterWin0 output w).getD · 0) 1600

private structure NextWord (m0 : MachineData) (output : Array EW) (w : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  next : WordAt st.dmem (wave m0 80) (w + 1).toUInt64
  weights : ElemsAt st.dmem (wtsA m0) ((weightsPrefix output (w + 1)).getD · 0) 1600

variable [Host] {inst segment output : Array EW} {m0 : MachineData} {k : Nat}

private theorem pair_wf (hpre : FirstClaimPre inst segment output m0) {st : MachineData}
    (hb : Body m0 st) {b : BitVec 64} {n : Nat} (hn : (⟨b, n⟩ : Region).Ok st.dmem)
    (hsep : Apart b n (fbA m0) 1344) : (Env.ofMachine st [(fbA m0, 1344), (b, n)]).WF := by
  obtain ⟨hm, hf⟩ := frame_word_ok hpre
  exact Env.wf_of ⟨⟨Mapped.kept' hm hb.kept, hf⟩, hn, trivial⟩
    (.cons (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact hsep.elim Or.inr Or.inl) (.cons nofun .nil))

private theorem frame_record (hpre : FirstClaimPre inst segment output m0) {w : Nat} (hw : w < 36)
    {st : MachineData} (hb : Body m0 st) :
    (Env.ofMachine st [(fbA m0, 1344), (recordAddr w, 64)]).WF :=
  pair_wf hpre hb (record_read hpre hb hw).1 (by
    have h := arg_local_apart' hpre (r := outputWindowsRegion) (by simp) (o := 64 * w) (l := 64)
      (by rw [output_region_size]; omega) (o' := 0) (n' := 1344) (by native_decide)
    simpa only [addr_add_zero, outputWindowsRegion, recordAddr] using h)

private theorem keep_local_block (hpre : FirstClaimPre inst segment output m0)
    {b : BitVec 64} {n o sz : Nat} {s st : MachineData} {S T : SState} (hc : Ctx m0 s)
    (hm : Match (Env.ofMachine s [(fbA m0, 1344), (b, n)]) S s)
    (hm' : Match (Env.ofMachine s [(fbA m0, 1344), (b, n)]) T st)
    (hwf : (Env.ofMachine s [(fbA m0, 1344), (b, n)]).WF) (hk : keepsRegs S T [] = true)
    (hfit : o + sz ≤ 1248) (hw : ∀ w ∈ T.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + sz)
    (hargs : ∀ p ∈ argSlots, p.1 + 8 ≤ o ∨ o + sz ≤ p.1) :
    Ctx m0 st ∧ SameOutside s.dmem st.dmem (InRange (wave m0 o) sz) := by
  have hn := (frame_word_ok hpre).2
  have hin : ∀ q, Written (Env.ofMachine s [(fbA m0, 1344), (b, n)]) T q → InRange (wave m0 o) sz q := by
    intro q hq
    have h := Written.inRange_sub (lo := o) (hi := o + sz) (r := 0) rfl hn (by omega) hw hq
    simpa only [Nat.add_sub_cancel_left] using h
  have hs : SameOutside s.dmem st.dmem (InRange (wave m0 o) sz) := fun q hq ↦
    hm'.sameOutside hwf q (fun hh ↦ hq (hin q hh))
  refine ⟨⟨hc.body.write_local hpre.1 (by native_decide) slots_le (by native_decide) (wsOff hpre) hm hm' hwf rfl
    all_slots hk (fun q hq ↦ Or.inr (inRange_mono (hin q hq) hfit)), ?_⟩, hs⟩
  exact hc.args.keep hpre hc.body (n := 0) (by native_decide) (by omega) hargs hs (fun _ hh ↦ .inr (.inr hh))

private theorem first_setup (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {w : Nat} (hw : w < 36) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset))
    (h : WInv m0 output w s.data) : Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + b7Offset) ∧
      BitInv .first m0 s'.data (weightsPrefix output w) (win0 w) (output.getD w 0) 0 s'.data ∧
      WordAt s'.data.dmem (wave m0 64) (UInt64.ofBitVec (recordAddr w)) ∧
      WordAt s'.data.dmem (wave m0 80) (w + 1).toUInt64 ∧ WordAt s'.data.dmem (wave m0 88) w.toUInt64) s := by
  obtain ⟨hlen, hroom, hto, -⟩ := window_fit w hw
  let env := Env.ofMachine s.data [(recordAddr w, 64)]
  obtain ⟨hrec, hbrec⟩ := record_read hpre h.body hw
  have hwf := wf_one hrec.1 hrec.2
  have haddr : (Sym.bin .add .W64 (.label NativeRustcVmArm.Vm.Symbols.rodata2Label) (shl 6 .X8)).eval env =
      env.base 0 + BitVec.ofInt 64 0 := by
    unfold shl
    sym_simp
    change outputWindowsAddr + (s.data.regs.X8.toBitVec <<< 6) = recordAddr w + 0#64
    rw [h.index, shift_left (by omega), BitVec.add_zero]
    rw [Nat.mul_comm]
    rfl
  have hm0 : Match env windowS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    trivial trivial trivial ⟨haddr, trivial⟩
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 hwf hpc hm0 fun s1 hm1 hpc1 ↦ ?_
  have hc1 := (Ctx.mk h.body h.args).of_block hm0 hm1 hwf rfl (by native_decide)
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  obtain ⟨ls, lf, ll, -⟩ := record_loads (env := env) (r := 0) rfl hbrec
  have hstart : env.load 0 8 8 + (env.load 0 0 8 <<< (6 : Nat)) = BitVec.ofNat 64 (firstBit (win0 w)) := by
    rw [ls, lf, shift_left (by have := hroom; unfold firstBit at this; omega), ← BitVec.ofNat_add]
    congr 1
    unfold firstBit
    omega
  have hbound : firstBit (win0 w) + (win0 w).len ≤ 1600 := hroom
  have h9 := hm1.regs .X9 _ rfl
  have h10 := hm1.regs .X10 _ rfl
  have h8 := hm1.regs .X8 _ rfl
  sym_simp at h9 h10 h8
  rw [hstart] at h9
  rw [hstart, ll, ← BitVec.ofNat_add] at h10
  rw [ll] at h8
  have h13 : s1.data.regs.X13.toBitVec = recordAddr w := (hm1.regs .X13 _ rfl).trans haddr
    |>.trans (BitVec.add_zero _)
  have h14 : s1.data.regs.X14.toBitVec = BitVec.ofNat 64 w := (hm1.regs .X14 _ rfl).trans h.index
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [hstart, ll, ← BitVec.ofNat_add, natBV_ult (by omega) (by omega), decide_eq_false (by omega)] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5 (Env.wf_nil _) hpc1 (match_nil _)
    fun s2 hm2 hpc2 ↦ ?_
  have hc2 := hc1.of_block (match_nil _) hm2 (Env.wf_nil _) rfl (by native_decide)
  have hd2 : s2.data.dmem = s1.data.dmem := hm2.dmem_eq (Env.wf_nil _) rfl
  have r2 := KeccakGkr.Match.regs_keep (match_nil _) hm2 [.X8, .X9, .X10, .X13, .X14] (by native_decide)
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  simp only [Env.ofMachine_regs, h10] at hpc2
  rw [natBV_ult (by omega) (by omega), decide_eq_true (by omega : firstBit (win0 w) + (win0 w).len < 1601)] at hpc2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
  let env2 := Env.ofMachine s2.data [(fbA m0, 1344), (recordAddr w, 64)]
  have wf2 := frame_record hpre hw hc2.body
  have mm2 : Match env2 firstSetupS s2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 1344) (by native_decide) rfl, rfl, nofun, trivial⟩
      (by rw [hc2.body.sp]; simp [Sym.eval])
      ⟨by change s2.data.regs.X13.toBitVec = recordAddr w + 0#64
          rw [BitVec.add_zero, show s2.data.regs.X13 = _ from r2 .X13 (by simp)]; exact h13,
        trivial⟩ trivial trivial trivial
  have hin6a : (b6.take 8).IsInfixAt b6 0 := ⟨b6.drop 8, (List.take_append_drop 8 b6).symm⟩
  refine exec_at ((hin6a.trans b6_in_code (by native_decide)).trans hp.1 (by native_decide)) e6a wf2 hpc2 mm2
    fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hc3, hs3⟩ := keep_local_block hpre hc2 mm2 hm3 wf2 (by native_decide) (o := 64) (sz := 8)
    (by native_decide) (by native_decide) (by native_decide)
  have hreg : WordAt s3.data.dmem (wave m0 64) (UInt64.ofBitVec (recordAddr w)) := by
    have h' := Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 64) (v := .ptr 1 0) rfl (by native_decide) (by native_decide)
    have hb : (Env.ofMachine s2.data [(fbA m0, 1344), (recordAddr w, 64)]).base 1 = recordAddr w := rfl
    simpa only [Sym.eval, hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using h'
  have hval0 : env2.load 0 56 8 = m0.regs.X4.toBitVec :=
    slot_load (env := env2) (r := 0) hc2.args (show (56, .X4) ∈ argSlots by simp [argSlots])
  have hval1 : env2.load 0 72 8 = wtsA m0 :=
    slot_load (env := env2) (r := 0) hc2.args (show (72, .X7) ∈ argSlots by simp [argSlots])
  have r14 : env2.regs .X14 = BitVec.ofNat 64 w :=
    (congrArg UInt64.toBitVec (r2 .X14 (by simp))).trans h14
  have r9 : env2.regs .X9 = BitVec.ofNat 64 (firstBit (win0 w)) :=
    (congrArg UInt64.toBitVec (r2 .X9 (by simp))).trans h9
  have r8 : env2.regs .X8 = BitVec.ofNat 64 (win0 w).len :=
    (congrArg UInt64.toBitVec (r2 .X8 (by simp))).trans h8
  let scalar := m0.regs.X4.toBitVec + BitVec.ofNat 64 (24 * w)
  have hscalar : s3.data.regs.X10.toBitVec = scalar := by
    rw [show s3.data.regs.X10.toBitVec = _ from hm3.regs .X10 _ rfl]
    sym_simp
    change env2.regs .X14 * 24#64 + env2.load 0 56 8 = scalar
    rw [r14, hval0, scale24, BitVec.add_comm]
  have hptr : s3.data.regs.X23.toBitVec = wtsA m0 + BitVec.ofNat 64 (24 * firstBit (win0 w)) := by
    rw [show s3.data.regs.X23.toBitVec = _ from hm3.regs .X23 _ rfl]
    sym_simp
    change env2.regs .X9 * 24#64 + env2.load 0 72 8 = _
    rw [r9, hval1, scale24, BitVec.add_comm]
  have hstop : s3.data.regs.X25.toBitVec =
      wtsA m0 + BitVec.ofNat 64 (24 * (firstBit (win0 w) + (win0 w).len)) := by
    rw [show s3.data.regs.X25.toBitVec = _ from hm3.regs .X25 _ rfl]
    sym_simp
    change env2.regs .X8 * 24#64 + (env2.regs .X9 * 24#64 + env2.load 0 72 8) = _
    rw [r8, r9, hval1, scale24, scale24, Nat.mul_add 24 (firstBit (win0 w)) (win0 w).len, ← addr_add_add]
    ac_rfl
  have hrot : s3.data.regs.X26.toBitVec = BitVec.ofNat 64 (win0 w).toBit := by
    exact (hm3.regs .X26 _ rfl).trans (record_loads (env := env2) (r := 1) rfl (by
      rw [show env2.mem0 = s.data.dmem from hd2.trans hd1]; exact hbrec)).2.2.2.1
  have hwr : ewsRegion m0.regs.X4.toBitVec keccakOutputWords ∈ rsOf m0 inst.size := by simp
  have hok := Areas.ok (pre_areas hpre) (Or.inr hwr)
  obtain ⟨hsmap, hsnw⟩ := sub_ok hok (o := 24 * w) (n := 24) (by change 24 * w + 24 ≤ 864; omega)
  have hap := arg_local_apart' hpre hwr (o := 24 * w) (l := 24)
    (by change 24 * w + 24 ≤ 864; omega) (o' := 0) (n' := 1344) (by native_decide)
  rw [addr_add_zero] at hap
  let env3 := Env.ofMachine s3.data [(fbA m0, 1344), (scalar, 24)]
  have wf3 : env3.WF := pair_wf hpre hc3.body ⟨Mapped.kept' hsmap hc3.body.kept, hsnw⟩ hap
  have mm3 : Match env3 firstScalarS s3.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 1344) (by native_decide) rfl, rfl, nofun, trivial⟩
      (by rw [hc3.body.sp]; simp [Sym.eval])
      ⟨by change s3.data.regs.X10.toBitVec = scalar + 0#64; rwa [BitVec.add_zero], trivial⟩
        trivial trivial trivial
  have hin6b : (b6.drop 8).IsInfixAt b6 8 := ⟨[], (List.append_nil _).symm⟩
  refine exec_at ((hin6b.trans b6_in_code (by native_decide)).trans hp.1 (by native_decide)) e6b wf3 hpc3 mm3
    fun s4 hm4 hpc4 ↦ .done _ ?_
  obtain ⟨hc4, hs4⟩ := keep_local_block hpre hc3 mm3 hm4 wf3 (by native_decide) (o := 80) (sz := 24)
    (by native_decide) (by native_decide) (by native_decide)
  have reg4 := local_keep' hpre hc3.body hreg (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (o' := 80) (n' := 24) (n := 0) (by native_decide) (by native_decide)
    (by rw [NativeRustcVm.length_wordBytes]; native_decide) hs4 (fun _ hh ↦ Or.inr (Or.inr hh))
  have h14' : env3.regs .X14 = BitVec.ofNat 64 w := (hm3.regs .X14 _ rfl).trans r14
  have next4 : WordAt s4.data.dmem (wave m0 80) (w + 1).toUInt64 := by
    have h' := Sumcheck.Match.wordAt_write hm4 (r := 0) (o := 80) (v := (.bin .add .W64 (.reg .X14) (.lit 1))) rfl (by native_decide) (by native_decide)
    convert h' using 1
    sym_simp
    change UInt64.ofNat (w + 1) = UInt64.ofBitVec (env3.regs .X14 + 1#64)
    rw [h14', ← BitVec.ofNat_add]
    rfl
  have cur4 : WordAt s4.data.dmem (wave m0 88) w.toUInt64 := by
    have h' := Sumcheck.Match.wordAt_write hm4 (r := 0) (o := 88) (v := (.reg .X14)) rfl (by native_decide) (by native_decide)
    convert h' using 1
    change UInt64.ofNat w = UInt64.ofBitVec (env3.regs .X14)
    rw [h14']; rfl
  have hsz : output.size = keccakOutputWords := hpre.2.2.2.2.2.2.2.2.1
  have hOut : NativeRustcVm.EWsAt m0.dmem m0.regs.X4.toBitVec output.toList :=
    hpre.2.2.2.2.2.2.2.2.2.1
  have hval := hc3.body.bytesAt (pre_areas hpre) hpre.1 hwr (o := 24 * w)
    (by rw [NativeRustcVm.length_ewBytes]; change 24 * w + 24 ≤ 864; omega)
    (ewsAt_getD hOut (show w < output.size by rwa [hsz]))
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env3) (r := 1) (o := 0) (by
    change NativeRustcVm.EWAt _ (scalar + 0#64) _; rwa [BitVec.add_zero])
  have last4 : WordAt s4.data.dmem (wave m0 96) (output.getD w 0).c2 := by
    have h' := Sumcheck.Match.wordAt_write hm4 (r := 0) (o := 96) (v := (.load 1 16 8)) rfl (by native_decide) (by native_decide)
    rw [show (Sym.load 1 16 8).eval env3 = _ from l2, UInt64.ofBitVec_toBitVec] at h'
    exact h'
  have hw' : (⟨wtsA m0, weightsBytes⟩ : Region) ∈ wsOf m0 := by simp
  have hold := ws_keep hpre hc2.body hw' (N := 1600) (n := 0) (o' := 64) (n' := 8) (by native_decide) (by native_decide)
    (show 24 * 1600 ≤ weightsBytes by native_decide) (by rw [hd2, hd1]; exact h.weights) hs3 (fun _ hh ↦ Or.inr hh)
  have hnew := ws_keep hpre hc3.body hw' (n := 0) (o' := 80) (n' := 24) (by native_decide) (by native_decide)
    (show 24 * 1600 ≤ weightsBytes by native_decide) hold hs4 (fun _ hh ↦ Or.inr hh)
  refine ⟨?_, ?_, reg4, next4, cur4⟩
  · simpa only [PcOk, b6Offset, b7Offset, show (b6.drop 8).length = 5 by native_decide, Nat.add_assoc] using hpc4
  · refine ⟨hc4.body, hc4.args, ?_, ?_, nofun, ?_, nofun, ?_, ?_, last4, nofun, ?_,
      (fun _ _ ↦ rfl), ?_⟩
    · change (s4.data.regs.getXReg .X23).toBitVec = _
      simpa only [Nat.add_zero] using (hm4.regs .X23 (.reg .X23) rfl).trans hptr
    · intro _; exact (hm4.regs .X25 (.reg .X25) rfl).trans hstop
    · simpa only [Pass.shift, Nat.add_zero] using (hm4.regs .X26 (.reg .X26) rfl).trans hrot
    · exact UInt64.toBitVec_inj.mp ((hm4.regs .X11 _ rfl).trans l0)
    · exact UInt64.toBitVec_inj.mp ((hm4.regs .X22 _ rfl).trans l1)
    · intro hh; exact (hh.elim (fun h ↦ h rfl) (by intro h; cases h)).elim
    · exact hnew


omit [Host] in
private theorem saved_word {d d' : DataMem} {o : Nat} {v : UInt64}
    (hs : Same d d' (wave m0 64) 32) (ho : 64 ≤ o) (hf : o + 8 ≤ 96)
    (h : WordAt d (wave m0 o) v) : WordAt d' (wave m0 o) v := by
  have hd := hs.sub (o := o - 64) (k := 8) (by omega)
  rw [addr_add_add, show 64 + (o - 64) = o by omega] at hd
  exact NativeRustcVm.Layout.WordAt.of_same h hd (by native_decide)

private theorem second_setup (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {w : Nat} (hw : w < 36) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b12Offset))
    (h : HeadAfter0 m0 output w s.data) (hone : s.data.regs.X27.toBitVec = 1#64) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b15Offset) ∧
      BitInv .second m0 s'.data (afterWin0 output w) (win1 w) (output.getD w 0) 0 s'.data ∧
      WordAt s'.data.dmem (wave m0 80) (w + 1).toUInt64) s := by
  obtain ⟨_, _, _, hfrom, _, hroom, _⟩ := window_fit w hw
  let env := Env.ofMachine s.data [(fbA m0, 1344), (recordAddr w, 64)]
  have hwf := frame_record hpre hw h.ctx.body
  have record := (record_read hpre h.ctx.body hw).2
  have al : env.load 0 64 8 = recordAddr w :=
    (load_word (env := env) (r := 0) h.record).trans (UInt64.toBitVec_ofBitVec _)
  have hm : Match env secondRecordS s.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 1344) (by native_decide) rfl, rfl, nofun, trivial⟩
    (by rw [h.ctx.body.sp]; simp [Sym.eval]) trivial trivial trivial
    ⟨by change env.load 0 64 8 = recordAddr w + 0#64; rwa [BitVec.add_zero], trivial⟩
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) e12 hwf hpc hm fun s1 hm1 hp1 ↦ ?_
  have c1 := h.ctx.of_block hm hm1 hwf rfl (by native_decide)
  have d1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  obtain ⟨_, _, _, _, ls, ll, _⟩ := record_loads (env := env) (r := 1) rfl record
  have hb : firstBit (win1 w) + (win1 w).len ≤ 1600 := hroom
  have hb' : (win1 w).slot < 2 ^ 58 := by
    unfold firstBit at hb
    omega
  have eval9 : evalUBFM (env.load 1 32 8) 58 57 = BitVec.ofNat 64 (firstBit (win1 w)) := by
    rw [ls, shift6_record hb', show firstBit (win1 w) = 64 * (win1 w).slot by
      unfold firstBit
      rw [hfrom, Nat.add_zero]]
  have r9 : s1.data.regs.X9.toBitVec = BitVec.ofNat 64 (firstBit (win1 w)) :=
    (hm1.regs .X9 _ rfl).trans (by sym_simp; exact eval9)
  have r8 : s1.data.regs.X8.toBitVec = BitVec.ofNat 64 (win1 w).len :=
    (hm1.regs .X8 _ rfl).trans ll
  have r10 : s1.data.regs.X10.toBitVec = BitVec.ofNat 64 (firstBit (win1 w) + (win1 w).len) := by
    rw [show s1.data.regs.X10.toBitVec = _ from hm1.regs .X10 _ rfl]
    sym_simp
    rw [eval9, ll, ← BitVec.ofNat_add]
  have r12 : s1.data.regs.X12.toBitVec = recordAddr w := (hm1.regs .X12 _ rfl).trans al
  simp only [PcOk] at hp1
  sym_simp at hp1
  rw [eval9, ll, ← BitVec.ofNat_add, natBV_ult (by omega) (by omega), decide_eq_false (by omega)] at hp1
  simp only [Bool.false_eq_true, ↓reduceIte] at hp1
  refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) e13 (Env.wf_nil _) hp1 (match_nil _)
    fun s2 hm2 hp2 ↦ ?_
  have c2 := c1.of_block (match_nil _) hm2 (Env.wf_nil _) rfl (by native_decide)
  have d2 : s2.data.dmem = s1.data.dmem := hm2.dmem_eq (Env.wf_nil _) rfl
  have kp1 := KeccakGkr.Match.regs_keep hm hm1 [.X22, .X27, .X28, .X29] (by native_decide)
  have kp2 := KeccakGkr.Match.regs_keep (match_nil _) hm2
    [.X8, .X9, .X12, .X22, .X27, .X28, .X29] (by native_decide)
  simp only [PcOk] at hp2
  sym_simp at hp2
  simp only [Env.ofMachine_regs, show (s1.data.regs.getXReg .X10).toBitVec = _ from r10] at hp2
  have hbv : firstBit (win1 w) + (win1 w).len < 2 ^ 64 := by omega
  rw [natBV_ult hbv (by decide : 1600 < 2 ^ 64),
    natBV_eq hbv (by decide : 1600 < 2 ^ 64)] at hp2
  have hfall : s2.pc = Host.addrOf (k + b14Offset) := by
    by_cases e : firstBit (win1 w) + (win1 w).len = 1600
    · simpa only [e, Nat.lt_irrefl, decide_false, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b13Offset, b13_length, b13Length, b14Offset] using hp2
    · have hh : firstBit (win1 w) + (win1 w).len < 1600 := lt_of_le_of_ne hb e
      simp only [hh, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp2
      exact hp2
  let env2 := Env.ofMachine s2.data [(fbA m0, 1344), (recordAddr w, 64)]
  have wf2 := frame_record hpre hw c2.body
  have mm2 : Match env2 secondSetupS s2.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 1344) (by native_decide) rfl, rfl, nofun, trivial⟩
    (by rw [c2.body.sp]; simp [Sym.eval])
    ⟨by change s2.data.regs.X12.toBitVec = recordAddr w + 0#64
        rw [BitVec.add_zero, show s2.data.regs.X12 = _ from kp2 .X12 (by simp)]
        exact r12, trivial⟩ trivial trivial trivial
  refine exec_at (b14_in_code.trans hp.1 (by simp [b14])) e14 wf2 hfall mm2 fun s3 hm3 hp3 ↦ .done _ ?_
  obtain ⟨c3, dm⟩ := keep_local_block hpre c2 mm2 hm3 wf2 (by native_decide) (o := 88) (sz := 8)
    (by native_decide) (by native_decide) (by native_decide)
  have kp3 := KeccakGkr.Match.regs_keep mm2 hm3 [.X22, .X27, .X28, .X29] (by native_decide)
  have hp7 : env2.load 0 72 8 = wtsA m0 :=
    slot_load (env := env2) (r := 0) c2.args (show (72, .X7) ∈ argSlots by simp [argSlots])
  have hn9 : env2.regs .X9 = BitVec.ofNat 64 (firstBit (win1 w)) :=
    (congrArg UInt64.toBitVec (kp2 .X9 (by simp))).trans r9
  have hn8 : env2.regs .X8 = BitVec.ofNat 64 (win1 w).len :=
    (congrArg UInt64.toBitVec (kp2 .X8 (by simp))).trans r8
  have hend : WordAt s3.data.dmem (wave m0 88)
      (UInt64.ofBitVec (wtsA m0 + BitVec.ofNat 64 (24 * (firstBit (win1 w) + (win1 w).len)))) := by
    have h' := Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 88) (v := (.bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 24))
      (.bin .add .W64 (.bin .mul .W64 (.reg .X9) (.lit 24)) (.load 0 72 8)))) rfl (by native_decide) (by native_decide)
    convert h' using 1
    sym_simp
    change UInt64.ofBitVec _ = UInt64.ofBitVec
      (env2.regs .X8 * 24#64 + (env2.regs .X9 * 24#64 + env2.load 0 72 8))
    rw [hn8, hn9, hp7, scale24, scale24, Nat.mul_add 24 (firstBit (win1 w)) (win1 w).len, ← addr_add_add]
    ac_rfl
  have keepW {o v} (h' : WordAt s.data.dmem (wave m0 o) v)
      (hf : o + 8 ≤ 1344) (ha : o + 8 ≤ 88 ∨ 96 ≤ o) : WordAt s3.data.dmem (wave m0 o) v :=
    local_keep' hpre c2.body (by rw [d2, d1]; exact h') (by rwa [NativeRustcVm.length_wordBytes])
      (n := 0) (by native_decide) (by native_decide) (by rwa [NativeRustcVm.length_wordBytes]) dm (fun _ hh ↦ .inr (.inr hh))
  have hw' : (⟨wtsA m0, weightsBytes⟩ : Region) ∈ wsOf m0 := by simp
  have hnew := ws_keep hpre c2.body hw' (n := 0) (N := 1600) (o' := 88) (n' := 8)
    (by native_decide) (by native_decide) (show 24 * 1600 ≤ weightsBytes by native_decide)
    (by rw [d2, d1]; exact h.weights) dm (fun _ hh ↦ Or.inr hh)
  have rs {r : XReg} (hr : r ∈ [.X22, .X27, .X28, .X29]) : s3.data.regs.getXReg r = s.data.regs.getXReg r :=
    (kp3 r hr).trans ((kp2 r (by simp_all only [List.mem_cons, List.not_mem_nil, or_false]; tauto)).trans (kp1 r hr))
  refine ⟨by simpa only [PcOk, b14Offset, b15Offset, b14_length, b14Length] using hp3,
    ⟨c3.body, c3.args, ?_, nofun, fun _ ↦ hend, ?_, ?_, (rs (r := .X28) (by simp)).trans h.lo,
      (rs (r := .X22) (by simp)).trans h.hi, keepW h.last (by native_decide) (by native_decide), nofun,
      fun _ ↦ (rs (r := .X29) (by simp)).trans h.hi', fun _ _ ↦ rfl, hnew⟩,
    keepW h.next (by native_decide) (by native_decide)⟩
  · rw [show s3.data.regs.X23.toBitVec = _ from hm3.regs .X23 _ rfl]
    sym_simp
    change env2.regs .X9 * 24#64 + env2.load 0 72 8 = _
    rw [hn9, hp7, scale24, BitVec.add_comm, Nat.add_zero]
  · change (s3.data.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 (win1 w).toBit
    rw [hm3.regs .X25 _ rfl]
    exact (record_loads (env := env2) (r := 1) rfl (by
      rw [show env2.mem0 = s.data.dmem from d2.trans d1]; exact record)).2.2.2.2.2.2
  · intro _
    exact (congrArg UInt64.toBitVec (rs (r := .X27) (by simp))).trans hone

private theorem second_or_done (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hkmul : KmulSpec) {w : Nat} (hw : w < 36) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b11Offset)) (h : HeadAfter0 m0 output w s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b3Offset) ∧
      NextWord m0 output w s'.data) s := by
  obtain ⟨_, _, _, _, hlen, hroom, hrot⟩ := window_fit w hw
  let env := Env.ofMachine s.data [(fbA m0, 1344)]
  have wf := body_wf hpre h.ctx.body
  have hm : Match env bodyS s.data := body_match hpre h.ctx.body
  have cur : env.load 0 88 8 = BitVec.ofNat 64 w := load_word h.cur
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) e11 wf hpc hm fun s1 hm1 hp1 ↦ ?_
  have c1 := h.ctx.of_block hm hm1 wf rfl (by native_decide)
  have d1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq wf rfl
  simp only [PcOk] at hp1
  sym_simp at hp1
  rw [cur] at hp1
  by_cases hh : twoWins w
  · have hc := (carry_second hw).2 hh
    simp only [CmpOp.apply, low_W64] at hc
    rw [hc] at hp1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp1
    have rs := KeccakGkr.Match.regs_keep hm hm1 [.X22, .X28, .X29] (by native_decide)
    have h1 : HeadAfter0 m0 output w s1.data :=
      ⟨c1, by rw [d1]; exact h.record, by rw [d1]; exact h.next,
        by rw [d1]; exact h.cur, by rw [d1]; exact h.last,
        (rs .X28 (by simp)).trans h.lo, (rs .X22 (by simp)).trans h.hi,
        (rs .X29 (by simp)).trans h.hi', by rw [d1]; exact h.weights⟩
    refine (second_setup hp hpre hw hp1 h1 (hm1.regs .X27 _ rfl)).bind fun s2 ⟨hp2, hi, hnext⟩ ↦ ?_
    have hs : (afterWin0 output w).size = 1600 :=
      (windowPrefix_size ..).trans (weightsPrefix_size output w)
    have hn : 0 < (win1 w).len := hlen.mpr hh
    refine (bit_loop .second hp hpre hkmul hs hroom hrot 0 (Nat.zero_le _)
      (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt hn))]; exact hp2) hi).bind
      fun s3 ⟨hp3, h3⟩ ↦ ?_
    refine exec_at (b19_in_code.trans hp.1 (by simp [b19])) e19 (Env.wf_nil _) hp3 (match_nil _)
      fun s4 hm4 hp4 ↦ .done _ ?_
    have hc4 := (Ctx.mk h3.body h3.args).of_block (match_nil _) hm4 (Env.wf_nil _) rfl (by native_decide)
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) rfl
    exact ⟨hp4.trans (hp.label (j := b3Offset) label_2_at), hc4, by
      rw [hd4]; exact saved_word h3.locals (by native_decide) (by native_decide) hnext, by
      rw [hd4, weightsPrefix_next output hw]; exact h3.weights⟩
  · have hc : CmpOp.apply .addC .W64 (BitVec.ofNat 64 w - 35#64) 6#64 = false :=
      Bool.eq_false_iff.mpr fun e ↦ hh ((carry_second hw).mp e)
    simp only [CmpOp.apply, low_W64] at hc
    rw [hc] at hp1
    simp only [Bool.not_false, ↓reduceIte] at hp1
    exact .done _ ⟨hp1.trans (hp.label (j := b3Offset) label_2_at), c1,
      (by rw [d1]; exact h.next), by rw [d1, weightsPrefix_next output hw,
        Nat.eq_zero_of_not_pos (mt hlen.mp hh)]; exact h.weights⟩

private theorem word_step (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hkmul : KmulSpec) {w : Nat} (hw : w < 36) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (h : WInv m0 output w s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + if w + 1 = 36 then b20Offset else b4Offset) ∧
      WInv m0 output (w + 1) s'.data) s := by
  obtain ⟨hlen, hroom, hrot, _⟩ := window_fit w hw
  refine (first_setup hp hpre hw hpc h).bind fun s1 ⟨hp1, h1, hrec, hnext, hcur⟩ ↦ ?_
  refine (bit_loop .first hp hpre hkmul (weightsPrefix_size output w) hroom hrot 0 (Nat.zero_le _)
    (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt hlen))]; exact hp1) h1).bind
    fun s2 ⟨hp2, h2⟩ ↦ ?_
  have hc : HeadAfter0 m0 output w s2.data :=
    ⟨⟨h2.body, h2.args⟩, saved_word h2.locals (by native_decide) (by native_decide) hrec,
      saved_word h2.locals (by native_decide) (by native_decide) hnext, saved_word h2.locals (by native_decide) (by native_decide) hcur,
      h2.last, h2.holdLo (Nat.ne_of_gt hlen), h2.hi, h2.holdHi (.inl (Nat.ne_of_gt hlen)), h2.weights⟩
  refine (second_or_done hp hpre hkmul hw hp2 hc).bind fun s3 ⟨hp3, h3⟩ ↦ ?_
  let env := Env.ofMachine s3.data [(fbA m0, 1344)]
  have wf := body_wf hpre h3.ctx.body
  have hm : Match env bodyS s3.data := body_match hpre h3.ctx.body
  have next : env.load 0 80 8 = BitVec.ofNat 64 (w + 1) := load_word h3.next
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 wf hp3 hm fun s4 hm4 hp4 ↦ .done _ ?_
  have hc4 := h3.ctx.of_block hm hm4 wf rfl (by native_decide)
  have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq wf rfl
  refine ⟨?_, hc4.body, hc4.args, (hm4.regs .X8 _ rfl).trans next, by rw [hd4]; exact h3.weights⟩
  simp only [PcOk] at hp4
  sym_simp at hp4
  rw [next, natBV_eq (by omega) (by decide : 36 < 2 ^ 64)] at hp4
  by_cases e : w + 1 = 36
  · simp only [e, decide_true, ↓reduceIte] at hp4 ⊢
    exact hp4.trans (hp.label (j := b20Offset) label_12_at)
  · simpa only [e, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
      b3Offset, b3_length, b3Length, b4Offset] using hp4

/-- All 36 output words contribute their exact packed window weights. -/
theorem w_loop (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0) (hkmul : KmulSpec) :
    ∀ w ≤ 36, ∀ {s : MachineState},
      s.pc = Host.addrOf (k + if w = 36 then b20Offset else b4Offset) →
      WInv m0 output w s.data →
      Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b20Offset) ∧
        Body m0 s'.data ∧ Args m0 s'.data ∧
        ElemsAt s'.data.dmem (wtsA m0) ((weightsPrefix output 36).getD · 0) 1600) s := by
  intro w hw
  induction e : 36 - w generalizing w with
  | zero =>
    have eq : w = 36 := by omega
    subst w
    intro s hpc h
    exact .done _ ⟨by simpa using hpc, h.body, h.args, h.weights⟩
  | succ n ih =>
    intro s hpc h
    have hw' : w < 36 := by omega
    exact (word_step hp hpre hkmul hw' (by simpa [Nat.ne_of_lt hw'] using hpc) h).bind fun _ ⟨hpc', h'⟩ ↦
      ih (w + 1) (by omega) (by omega) hpc' h'

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
