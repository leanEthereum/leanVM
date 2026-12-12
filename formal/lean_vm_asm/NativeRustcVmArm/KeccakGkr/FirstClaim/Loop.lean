module

public import NativeRustcVmArm.KeccakGkr.FirstClaim.BitLoop

/-! Read the two windows per word, update their bit weights, and advance to the next word. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region addr_add_add addr_add_zero)

@[expose] public section

private theorem shift_nat {s n : Nat} (hn : n < 2 ^ 64) :
    UnOp.apply (.shift .LSL s) .W64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low_W64, ext_W64, shiftW, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq]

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

private structure Ctx (m0 st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st

private theorem Ctx.of_block [Labels] {m0 st st' : MachineData} {env : Env} {S T : SState}
    (h : Ctx m0 st) (hm : Match env S st) (hm' : Match env T st') (hwf : env.WF)
    (hd : env.mem0 = st.dmem) (hk : keepsAll S T [] = true) : Ctx m0 st' := by
  refine ⟨h.body.of_block hm hm' hwf hd.symm all_slots hk, ?_⟩
  have hm0 : T.mem = [] := by
    simp only [keepsAll, Bool.and_eq_true, List.isEmpty_iff] at hk
    exact hk.2
  have he := (hm'.dmem_eq hwf hm0).trans hd
  intro i hi
  rw [he]
  exact h.args i hi

private theorem keep_dmem [Labels] {env : Env} {S : SState} {st : MachineData}
    (h : Match env S st) (hwf : env.WF) (hm : S.mem = []) : st.dmem = env.mem0 := h.dmem_eq hwf hm

private structure HeadAfter0 [Labels] (m0 : MachineData) (output : Array EW) (w : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  index : st.regs.X22.toBitVec = BitVec.ofNat 64 w
  next : st.regs.X23.toBitVec = BitVec.ofNat 64 (w + 1)
  record : st.regs.X24.toBitVec = recordAddr w
  one : st.regs.X21.toBitVec = 1#64
  lo : st.regs.X27 = (output.getD w 0).c0
  hi : st.regs.X28 = (output.getD w 0).c1
  weights : ElemsAt st.dmem (wtsA m0) ((afterWin0 output w).getD · 0) 1600

private structure NextWord (m0 : MachineData) (output : Array EW) (w : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  next : st.regs.X23.toBitVec = BitVec.ofNat 64 (w + 1)
  one : st.regs.X21.toBitVec = 1#64
  weights : ElemsAt st.dmem (wtsA m0) ((weightsPrefix output (w + 1)).getD · 0) 1600

variable [Host] {inst segment output : Array EW} {m0 : MachineData} {k : Nat}

private theorem frame_record (hpre : FirstClaimPre inst segment output m0) {w : Nat} (hw : w < 35)
    {st : MachineData} (hb : Body m0 st) (h24 : st.regs.X24.toBitVec = recordAddr w) :
    let env := Env.ofMachine st [(fbA m0, 944), (recordAddr w, 64)]
    env.WF ∧ Match env secondS st := by
  intro env
  have hrec := (record_read hpre hb hw).1
  obtain ⟨hm, hn, -⟩ := frame_ok hpre.1 (show 944 ≤ firstClaimStack by decide)
  have hap := arg_local_apart' hpre (r := outputWindowsRegion) (by simp) (o := 64 * w) (l := 64)
    (by rw [output_region_size]; omega) (o' := 0) (n' := 944) (by decide)
  rw [addr_add_zero] at hap
  have hwf : env.WF := Env.wf_of ⟨⟨Mapped.kept' hm hb.kept, hn⟩, hrec, trivial⟩
    (.cons (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hap.symm)
      (.cons nofun .nil))
  refine ⟨hwf, match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 944) (by decide) rfl,
    rfl, nofun, trivial⟩ (by rw [hb.sp]; simp [Sym.eval]) ?_ trivial trivial trivial⟩
  refine ⟨?_, trivial⟩
  show st.regs.X24.toBitVec = recordAddr w + 0#64
  rw [BitVec.add_zero]
  exact h24

private theorem first_setup (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {w : Nat} (hw : w < 35) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset))
    (h : WInv m0 output w s.data) : Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + b7Offset) ∧
      BitInv .first m0 s'.data (weightsPrefix output w) (win0 w) (output.getD w 0) 0 s'.data ∧
      s'.data.regs.X22.toBitVec = BitVec.ofNat 64 w ∧ s'.data.regs.X23.toBitVec = BitVec.ofNat 64 (w + 1) ∧
      s'.data.regs.X24.toBitVec = recordAddr w) s := by
  obtain ⟨hlen, hroom, hto, -⟩ := window_fit w hw
  let env := Env.ofMachine s.data [(recordAddr w, 64)]
  obtain ⟨hrec, hbrec⟩ := record_read hpre h.body hw
  have hwf := wf_one hrec.1 hrec.2
  have haddr : (Sym.bin .add .W64 (.label NativeRustcVmArm.Vm.Symbols.rodata0Label) (shl 6 .X22)).eval env =
      env.base 0 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 outputWindowsAddr (UnOp.apply (.shift .LSL 6) .W64 s.data.regs.X22.toBitVec) = _
    rw [h.index, shift_nat (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    change outputWindowsAddr + BitVec.ofNat 64 (w * 64) = recordAddr w + 0#64
    rw [BitVec.add_zero, Nat.mul_comm]
  have hm0 : Match env windowS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    trivial trivial trivial ⟨haddr, trivial⟩
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 hwf hpc hm0 fun s1 hm1 hpc1 ↦ ?_
  have hc1 := (Ctx.mk h.body h.args).of_block hm0 hm1 hwf rfl (by decide)
  have hd1 : s1.data.dmem = s.data.dmem := keep_dmem hm1 hwf rfl
  obtain ⟨ls, lf, ll, -⟩ := record_loads (env := env) (r := 0) rfl hbrec
  have hroom' : 64 * (win0 w).slot + (win0 w).fromBit + (win0 w).len ≤ 1600 := hroom
  have hslt : (win0 w).slot < 2 ^ 64 := by omega
  have hzeta : env.load 0 8 8 + (env.load 0 0 8 <<< (6 : Nat)) = BitVec.ofNat 64 (firstBit (win0 w)) := by
    rw [ls, lf, shift_left hslt, ← BitVec.ofNat_add]
    congr 1
    change (win0 w).fromBit + (win0 w).slot * 64 = 64 * (win0 w).slot + (win0 w).fromBit
    omega
  have h9 := hm1.regs .X9 _ rfl
  have h10 := hm1.regs .X10 _ rfl
  have h8 := hm1.regs .X8 _ rfl
  have h24 := hm1.regs .X24 _ rfl
  sym_simp at h9 h10 h8 h24
  rw [hzeta] at h9
  rw [hzeta, ll, ← BitVec.ofNat_add] at h10
  rw [ll] at h8
  have h24' : s1.data.regs.X24.toBitVec = recordAddr w := by
    show (s1.data.regs.getXReg .X24).toBitVec = _
    rw [h24, Env.ofMachine_regs, show (s.data.regs.getXReg .X22).toBitVec = _ from h.index,
      shift_left (by omega)]
    change outputWindowsAddr + BitVec.ofNat 64 (w * 64) = recordAddr w
    rw [Nat.mul_comm]
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [hzeta, ll, ← BitVec.ofNat_add, natBV_ult (by omega) (by omega), decide_eq_false (by omega)] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5 (Env.wf_nil _) hpc1 (match_nil _)
    fun s2 hm2 hpc2 ↦ ?_
  have hc2 := hc1.of_block (match_nil _) hm2 (Env.wf_nil _) rfl (by decide)
  have hd2 : s2.data.dmem = s1.data.dmem := keep_dmem hm2 (Env.wf_nil _) rfl
  have k2 := KeccakGkr.Match.regs_keep (match_nil _) hm2 [.X8, .X9, .X10, .X21, .X22, .X24] (by decide)
  have k1 := KeccakGkr.Match.regs_keep hm0 hm1 [.X21, .X22] (by decide)
  have h22 : s2.data.regs.X22.toBitVec = BitVec.ofNat 64 w := by
    rw [show s2.data.regs.X22 = _ from (k2 .X22 (by simp)).trans (k1 .X22 (by simp))]; exact h.index
  have h21 : s2.data.regs.X21.toBitVec = 1#64 := by
    rw [show s2.data.regs.X21 = _ from (k2 .X21 (by simp)).trans (k1 .X21 (by simp))]; exact h.one
  have h24'' : s2.data.regs.X24.toBitVec = recordAddr w := by
    rw [show s2.data.regs.X24 = _ from k2 .X24 (by simp)]; exact h24'
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  simp only [Env.ofMachine_regs, h10] at hpc2
  rw [natBV_ult (by omega) (by omega), decide_eq_true (by omega : firstBit (win0 w) + (win0 w).len < 1601)] at hpc2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
  let env2 := Env.ofMachine s2.data [(fbA m0, 944), (recordAddr w, 64)]
  obtain ⟨hwf2, hm2'⟩ := frame_record hpre hw hc2.body h24''
  have hb6a : (b6.take 3).IsInfixAt b6 0 := ⟨b6.drop 3, (List.take_append_drop 3 b6).symm⟩
  refine exec_at ((hb6a.trans b6_in_code (by decide)).trans hp.1 (by decide)) e6a hwf2 hpc2 hm2'
    fun s3 hm3 hpc3 ↦ ?_
  have hc3 := hc2.of_block hm2' hm3 hwf2 rfl (by decide)
  have hd3 : s3.data.dmem = s2.data.dmem := keep_dmem hm3 hwf2 rfl
  have k3 := KeccakGkr.Match.regs_keep hm2' hm3 [.X8, .X9, .X21, .X22, .X24] (by decide)
  have h8' : s3.data.regs.X8.toBitVec = BitVec.ofNat 64 (win0 w).len := by
    rw [show s3.data.regs.X8 = _ from (k3 .X8 (by simp)).trans (k2 .X8 (by simp))]; exact h8
  have h9' : s3.data.regs.X9.toBitVec = BitVec.ofNat 64 (firstBit (win0 w)) := by
    rw [show s3.data.regs.X9 = _ from (k3 .X9 (by simp)).trans (k2 .X9 (by simp))]; exact h9
  have h22' : s3.data.regs.X22.toBitVec = BitVec.ofNat 64 w := by
    rw [show s3.data.regs.X22 = _ from k3 .X22 (by simp)]; exact h22
  have hp0 : s3.data.regs.X10.toBitVec = m0.regs.X4.toBitVec :=
    (hm3.regs .X10 _ rfl).trans (hc2.args.load 8 (show 8 < 10 by decide))
  have hp1 : s3.data.regs.X11.toBitVec = wtsA m0 :=
    (hm3.regs .X11 _ rfl).trans (hc2.args.load 9 (show 9 < 10 by decide))
  have h23 : s3.data.regs.X23.toBitVec = BitVec.ofNat 64 (w + 1) := by
    have h' := hm3.regs .X23 _ rfl
    sym_simp at h'
    rw [show env2.regs .X22 = _ from h22, ← BitVec.ofNat_add] at h'
    exact h'
  have h29 : s3.data.regs.X29.toBitVec = BitVec.ofNat 64 (win0 w).toBit :=
    (hm3.regs .X29 _ rfl).trans (record_loads (env := env2) (r := 1) rfl
      (by rw [show env2.mem0 = s.data.dmem from hd2.trans hd1]; exact hbrec)).2.2.2.1
  let scalar := m0.regs.X4.toBitVec + BitVec.ofNat 64 (16 * w)
  let env3 := Env.ofMachine s3.data [(scalar, 16)]
  have hwr : ewsRegion m0.regs.X4.toBitVec 35 ∈ rsOf m0 inst.size := by simp
  have hok := Areas.ok (pre_areas hpre) (Or.inr hwr)
  obtain ⟨hmap, hn⟩ := sub_ok hok (o := 16 * w) (n := 16) (by change 16 * w + 16 ≤ 560; omega)
  have hwf3 : env3.WF := wf_one (Mapped.kept' hmap hc3.body.kept) hn
  have hAlias : (Sym.bin .add .W64 (.reg .X10) (shl 4 .X22)).eval env3 = env3.base 0 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 s3.data.regs.X10.toBitVec (UnOp.apply (.shift .LSL 4) .W64 s3.data.regs.X22.toBitVec) = _
    rw [hp0, h22', shift_nat (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    change m0.regs.X4.toBitVec + BitVec.ofNat 64 (w * 16) = scalar + 0#64
    rw [BitVec.add_zero, Nat.mul_comm]
  have hm3' : Match env3 scalarS s3.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial
    ⟨hAlias, trivial⟩
  have hb6b : (b6.drop 3).IsInfixAt b6 3 := ⟨[], (List.append_nil _).symm⟩
  refine exec_at ((hb6b.trans b6_in_code (by decide)).trans hp.1 (by decide)) e6b hwf3 hpc3 hm3'
    fun s4 hm4 hpc4 ↦ .done _ ?_
  have hc4 := hc3.of_block hm3' hm4 hwf3 rfl (by decide)
  have hd4 : s4.data.dmem = s3.data.dmem := keep_dmem hm4 hwf3 rfl
  have hOutSize : output.size = 35 := hpre.2.2.2.2.2.2.2.2.1
  have hOut : NativeRustcVm.EWsAt m0.dmem m0.regs.X4.toBitVec output.toList :=
    hpre.2.2.2.2.2.2.2.2.2.1
  have hval0 := ewsAt_getD hOut (show w < output.size by rw [hOutSize]; exact hw)
  have hval := hc3.body.bytesAt (pre_areas hpre) hpre.1 hwr (o := 16 * w)
    (by rw [NativeRustcVm.length_ewBytes]; change 16 * w + 16 ≤ 560; omega) hval0
  obtain ⟨l0, l1⟩ := load_ew (env := env3) (r := 0) (o := 0) (by
    show NativeRustcVm.EWAt _ (scalar + BitVec.ofNat 64 0) _; rwa [addr_add_zero])
  have k4 := KeccakGkr.Match.regs_keep hm3' hm4 [.X21, .X22, .X23, .X24, .X29] (by decide)
  have hx19 := hm4.regs .X19 _ rfl
  have hx25 := hm4.regs .X25 _ rfl
  sym_simp at hx19 hx25
  rw [show env3.regs .X11 = _ from hp1, show env3.regs .X9 = _ from h9', shift_left (by omega)] at hx19
  rw [show env3.regs .X11 = _ from hp1, show env3.regs .X9 = _ from h9', show env3.regs .X8 = _ from h8',
    shift_left (by omega), shift_left (by omega), addr_add_add] at hx25
  refine ⟨?_, ⟨hc4.body, hc4.args, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl, ?_⟩, ?_, ?_, ?_⟩
  · have hlen6 : (b6.drop 3).length = 4 := by decide
    simpa only [PcOk, b6Offset, b7Offset, hlen6, Nat.add_assoc] using hpc4
  · change (s4.data.regs.getXReg .X19).toBitVec = _
    simpa only [firstBit, Nat.add_zero, Nat.mul_comm, show (2 : Nat)^4 = 16 from rfl] using hx19
  · simpa only [Pass.stop, Nat.mul_add, Nat.mul_comm, Nat.add_comm,
      show (2 : Nat)^4 = 16 from rfl] using hx25
  · rw [Pass.shift, k4 .X29 (by simp)]; exact h29
  · rw [show s4.data.regs.X21 = _ from (k4 .X21 (by simp)).trans (k3 .X21 (by simp))]; exact h21
  · exact UInt64.toBitVec_inj.mp ((hm4.regs .X27 _ rfl).trans l0)
  · exact UInt64.toBitVec_inj.mp ((hm4.regs .X28 _ rfl).trans l1)
  · rw [hd4, hd3, hd2, hd1]; exact h.weights
  · rw [show s4.data.regs.X22 = _ from k4 .X22 (by simp)]; exact h22'
  · rw [show s4.data.regs.X23 = _ from k4 .X23 (by simp)]; exact h23
  · rw [show s4.data.regs.X24 = _ from (k4 .X24 (by simp)).trans (k3 .X24 (by simp))]; exact h24''

private theorem second_setup (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {w : Nat} (hw : w < 35) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b9Offset))
    (h : HeadAfter0 m0 output w s.data) : Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b3Offset) ∧ NextWord m0 output w s'.data) ∨
      (s'.pc = Host.addrOf (k + b13Offset) ∧ 29 ≤ w ∧
       BitInv .second m0 s'.data (afterWin0 output w) (win1 w) (output.getD w 0) 0 s'.data ∧
       s'.data.regs.X23.toBitVec = BitVec.ofNat 64 (w + 1))) s := by
  obtain ⟨-, -, -, hfrom, hnon, hroom, hto⟩ := window_fit w hw
  let env := Env.ofMachine s.data [(recordAddr w, 64)]
  obtain ⟨hrec, hmrec⟩ := record_read hpre h.ctx.body hw
  have hwf := wf_one hrec.1 hrec.2
  have hm0 : Match env recordS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by
      show s.data.regs.X24.toBitVec = recordAddr w + 0#64
      rw [BitVec.add_zero]; exact h.record, trivial⟩ trivial trivial trivial
  refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) e9 hwf hpc hm0 fun s1 hm1 hpc1 ↦ ?_
  have hc1 := h.ctx.of_block hm0 hm1 hwf rfl (by decide)
  have hd1 : s1.data.dmem = s.data.dmem := keep_dmem hm1 hwf rfl
  obtain ⟨-, -, -, -, ls, ll, -⟩ := record_loads (env := env) (r := 0) rfl hmrec
  have hroom' : 64 * (win1 w).slot + (win1 w).fromBit + (win1 w).len ≤ 1600 := hroom
  have hstart : evalUBFM (env.load 0 32 8) 58 57 = BitVec.ofNat 64 (firstBit (win1 w)) := by
    rw [ls, shift6_record (by omega)]
    congr 1
    change 64 * (win1 w).slot = 64 * (win1 w).slot + (win1 w).fromBit
    omega
  have h9 := hm1.regs .X9 _ rfl
  have h8 := hm1.regs .X8 _ rfl
  have h10 := hm1.regs .X10 _ rfl
  sym_simp at h9 h8 h10
  rw [hstart] at h9
  rw [ll] at h8
  rw [hstart, ll, ← BitVec.ofNat_add] at h10
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [hstart, ll, ← BitVec.ofNat_add, natBV_ult (by omega) (by omega), decide_eq_false (by omega)] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) e10 (Env.wf_nil _) hpc1 (match_nil _)
    fun s2 hm2 hpc2 ↦ ?_
  have hc2 := hc1.of_block (match_nil _) hm2 (Env.wf_nil _) rfl (by decide)
  have hd2 : s2.data.dmem = s1.data.dmem := keep_dmem hm2 (Env.wf_nil _) rfl
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  simp only [Env.ofMachine_regs, h10] at hpc2
  rw [natBV_ult (by omega) (by omega), natBV_eq (by omega) (by omega)] at hpc2
  have hbnd : (!decide (firstBit (win1 w) + (win1 w).len < 1600) &&
      !decide (firstBit (win1 w) + (win1 w).len = 1600)) = false := by
    rcases Nat.lt_or_eq_of_le hroom with hlt | he
    · rw [decide_eq_true hlt]
      rfl
    · rw [decide_eq_true he, Bool.not_true, Bool.and_false]
  rw [hbnd] at hpc2
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) e11 (Env.wf_nil _) hpc2 (match_nil _)
    fun s3 hm3 hpc3 ↦ ?_
  have hc3 := hc2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl (by decide)
  have hd3 : s3.data.dmem = s2.data.dmem := keep_dmem hm3 (Env.wf_nil _) rfl
  have k1 := KeccakGkr.Match.regs_keep hm0 hm1 [.X21,.X22,.X23,.X24,.X27,.X28] (by decide)
  have k2 := KeccakGkr.Match.regs_keep (match_nil _) hm2 [.X8,.X9,.X21,.X22,.X23,.X24,.X27,.X28] (by decide)
  have k3 := KeccakGkr.Match.regs_keep (match_nil _) hm3 [.X8,.X9,.X21,.X22,.X23,.X24,.X27,.X28] (by decide)
  have hx22 : s2.data.regs.X22.toBitVec = BitVec.ofNat 64 w := by
    rw [show s2.data.regs.X22 = _ from (k2 .X22 (by simp)).trans (k1 .X22 (by simp))]; exact h.index
  have hx23 : s3.data.regs.X23.toBitVec = BitVec.ofNat 64 (w + 1) := by
    rw [show s3.data.regs.X23 = _ from (k3 .X23 (by simp)).trans ((k2 .X23 (by simp)).trans (k1 .X23 (by simp)))]; exact h.next
  have hx21 : s3.data.regs.X21.toBitVec = 1#64 := by
    rw [show s3.data.regs.X21 = _ from (k3 .X21 (by simp)).trans ((k2 .X21 (by simp)).trans (k1 .X21 (by simp)))]; exact h.one
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  rw [Env.ofMachine_regs, show (s2.data.regs.getXReg .X22).toBitVec = _ from hx22,
    natBV_ult (a := w) (b := 29) (by omega) (by decide)] at hpc3
  by_cases hlt : w < 29
  · simp only [hlt, decide_true, ↓reduceIte] at hpc3
    have hz : (win1 w).len = 0 := by omega
    refine .done _ (.inl ⟨hpc3.trans (hp.label (j := b3Offset) label_3_at), hc3, hx23, hx21, ?_⟩)
    simp only [weightsPrefix_next output hw, hz]
    rw [hd3, hd2, hd1]
    exact h.weights
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    let env3 := Env.ofMachine s3.data [(fbA m0, 944), (recordAddr w, 64)]
    have hx24 : s3.data.regs.X24.toBitVec = recordAddr w := by
      rw [show s3.data.regs.X24 = _ from (k3 .X24 (by simp)).trans ((k2 .X24 (by simp)).trans (k1 .X24 (by simp)))]; exact h.record
    obtain ⟨hwf3, hm3'⟩ := frame_record hpre hw hc3.body hx24
    refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) e12 hwf3 hpc3 hm3' fun s4 hm4 hpc4 ↦ .done _ ?_
    have hc4 := hc3.of_block hm3' hm4 hwf3 rfl (by decide)
    have hd4 : s4.data.dmem = s3.data.dmem := keep_dmem hm4 hwf3 rfl
    have k4 := KeccakGkr.Match.regs_keep hm3' hm4 [.X21,.X23,.X27,.X28] (by decide)
    have hwts : env3.load 0 88 8 = wtsA m0 := hc3.args.load 9 (show 9 < 10 by decide)
    have hto' : env3.load 1 56 8 = BitVec.ofNat 64 (win1 w).toBit :=
      (record_loads (env := env3) (r := 1) rfl (by rw [show env3.mem0 = s.data.dmem from hd3.trans (hd2.trans hd1)]; exact hmrec)).2.2.2.2.2.2
    have hx8 : s3.data.regs.X8.toBitVec = BitVec.ofNat 64 (win1 w).len := by
      rw [show s3.data.regs.X8 = _ from (k3 .X8 (by simp)).trans (k2 .X8 (by simp))]; exact h8
    have hx9 : s3.data.regs.X9.toBitVec = BitVec.ofNat 64 (firstBit (win1 w)) := by
      rw [show s3.data.regs.X9 = _ from (k3 .X9 (by simp)).trans (k2 .X9 (by simp))]; exact h9
    have hx19 := hm4.regs .X19 _ rfl
    have hx22' := hm4.regs .X22 _ rfl
    sym_simp at hx19 hx22'
    rw [hwts, show env3.regs .X9 = _ from hx9, shift_left (by omega)] at hx19
    rw [hwts, show env3.regs .X9 = _ from hx9, show env3.regs .X8 = _ from hx8,
      shift_left (by omega), shift_left (by omega), addr_add_add] at hx22'
    refine .inr ⟨?_, by omega, ⟨hc4.body, hc4.args, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl, ?_⟩, ?_⟩
    · simpa only [PcOk, b12Offset, b12_length, b12Length, b13Offset] using hpc4
    · change (s4.data.regs.getXReg .X19).toBitVec = _
      simpa only [Nat.add_zero, Nat.mul_comm, show (2 : Nat)^4 = 16 from rfl] using hx19
    · simpa only [Pass.stop, Nat.mul_add, Nat.mul_comm, Nat.add_comm,
        show (2 : Nat)^4 = 16 from rfl] using hx22'
    · exact (hm4.regs .X24 _ rfl).trans hto'
    · rw [show s4.data.regs.X21 = _ from k4 .X21 (by simp)]; exact hx21
    · rw [show s4.data.regs.X27 = _ from (k4 .X27 (by simp)).trans ((k3 .X27 (by simp)).trans
        ((k2 .X27 (by simp)).trans (k1 .X27 (by simp))))]; exact h.lo
    · rw [show s4.data.regs.X28 = _ from (k4 .X28 (by simp)).trans ((k3 .X28 (by simp)).trans
        ((k2 .X28 (by simp)).trans (k1 .X28 (by simp))))]; exact h.hi
    · rw [hd4, hd3, hd2, hd1]; exact h.weights
    · rw [show s4.data.regs.X23 = _ from k4 .X23 (by simp)]; exact hx23

private theorem word_loop_step (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {w : Nat} (hw : w < 35) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset))
    (h : WInv m0 output w s.data) : Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + if w + 1 = 35 then b16Offset else b4Offset) ∧ WInv m0 output (w + 1) s'.data) s := by
  obtain ⟨hlen, hcap, hto, -, hnon, hcap', hto'⟩ := window_fit w hw
  refine (first_setup hp hpre hw hpc h).bind fun s1 ⟨hpc1, hI, hindex, hnext, hrecord⟩ ↦ ?_
  refine (bit_loop .first hp hpre hmul (weightsPrefix_size output w) hcap hto 0 (by omega)
    (by rw [ite_eq_right (show 0 ≠ (win0 w).len by omega)]; exact hpc1) hI).bind fun s2 ⟨hpc2, hJ⟩ ↦ ?_
  have hAfter : HeadAfter0 m0 output w s2.data :=
    ⟨⟨hJ.body, hJ.args⟩, (congrArg UInt64.toBitVec (hJ.keep .X22 (by simp [Pass.kept]))).trans hindex,
      (congrArg UInt64.toBitVec (hJ.keep .X23 (by simp [Pass.kept]))).trans hnext,
      (congrArg UInt64.toBitVec (hJ.keep .X24 (by simp [Pass.kept]))).trans hrecord, hJ.one, hJ.lo, hJ.hi, hJ.weights⟩
  have hstep : Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b3Offset) ∧
      NextWord m0 output w s'.data) s2 := by
    refine (second_setup hp hpre hw hpc2 hAfter).bind fun s3 hs3 ↦ ?_
    rcases hs3 with hs3 | ⟨hpc3, hge, hK, hn⟩
    · exact .done _ hs3
    · have hsize := (windowPrefix_size (weightsPrefix output w) (firstBit (win0 w)) (win0 w).toBit
        (win0 w).len (output.getD w 0)).trans (weightsPrefix_size output w)
      have hlen' := hnon.mpr hge
      refine (bit_loop .second hp hpre hmul hsize hcap' hto' 0 (by omega)
        (by rw [ite_eq_right (show 0 ≠ (win1 w).len by omega)]; exact hpc3) hK).bind fun s4 ⟨hpc4, hL⟩ ↦ ?_
      refine exec_at (b15_in_code.trans hp.1 (by simp [b15])) e15 (Env.wf_nil _) hpc4 (match_nil _)
        fun s5 hm5 hpc5 ↦ .done _ ?_
      have hc5 := (Ctx.mk hL.body hL.args).of_block (match_nil _) hm5 (Env.wf_nil _) rfl (by decide)
      have hd5 := keep_dmem hm5 (Env.wf_nil _) rfl
      simp only [PcOk] at hpc5
      refine ⟨hpc5.trans (hp.label (j := b3Offset) label_3_at), hc5, ?_, ?_, ?_⟩
      · rw [show s5.data.regs.X23 = _ from Match.reg_eq (match_nil _) hm5 (r := .X23) rfl rfl,
          hL.keep .X23 (by simp [Pass.kept])]; exact hn
      · rw [show s5.data.regs.X21 = _ from Match.reg_eq (match_nil _) hm5 (r := .X21) rfl rfl]; exact hL.one
      · rw [hd5, weightsPrefix_next output hw]; exact hL.weights
  refine hstep.bind fun s6 ⟨hpc6, hN⟩ ↦ ?_
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 (Env.wf_nil _) hpc6 (match_nil _)
    fun s7 hm7 hpc7 ↦ .done _ ?_
  have hc7 := hN.ctx.of_block (match_nil _) hm7 (Env.wf_nil _) rfl (by decide)
  have hd7 := keep_dmem hm7 (Env.wf_nil _) rfl
  have hX23 : (s6.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (w + 1) := hN.next
  simp only [PcOk] at hpc7
  sym_simp at hpc7
  rw [Env.ofMachine_regs, hX23, natBV_eq (a := w + 1) (b := 35) (by omega) (by decide)] at hpc7
  refine ⟨?_, hc7.body, hc7.args, (hm7.regs .X22 _ rfl).trans hX23, ?_, ?_⟩
  · by_cases hf : w + 1 = 35
    · simp only [hf, decide_true, ↓reduceIte] at hpc7 ⊢
      exact hpc7.trans (hp.label (j := b16Offset) label_13_at)
    · simpa [hf, b3Offset, b3_length, b3Length, b4Offset] using hpc7
  · rw [show s7.data.regs.X21 = _ from Match.reg_eq (match_nil _) hm7 (r := .X21) rfl rfl]; exact hN.one
  · rw [hd7]; exact hN.weights

/-- The window pass returns all 1600 bit weights at the entry's destination. -/
theorem w_loop (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ w ≤ 35, ∀ {s : MachineState},
    s.pc = Host.addrOf (k + if w = 35 then b16Offset else b4Offset) → WInv m0 output w s.data →
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b16Offset) ∧ Body m0 s'.data ∧
      Args m0 s'.data ∧ ElemsAt s'.data.dmem (wtsA m0) ((NativeVm.Model.keccakOutputWeights output).getD · 0) 1600) s := by
  intro w hw
  induction h : 35 - w generalizing w with
  | zero =>
    have he : w = 35 := by omega
    subst w
    intro s hpc hI
    refine .done _ ⟨by simpa using hpc, hI.body, hI.args, ?_⟩
    rw [keccakOutputWeights_wordsPrefix]
    exact hI.weights
  | succ n ih =>
    intro s hpc hI
    have hlt : w < 35 := by omega
    exact (word_loop_step hp hpre hmul hlt (by simpa [Nat.ne_of_lt hlt] using hpc) hI).bind
      fun _ ⟨hpc', hn⟩ ↦ ih (w + 1) (by omega) (by omega) hpc' hn

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
