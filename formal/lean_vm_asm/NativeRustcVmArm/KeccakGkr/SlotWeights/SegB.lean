module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.SegA

/-! Select the available segments, apply the 64 slice updates, and advance to the next lane. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm.KeccakGkr (slotLaneFactor slotLaneFactor_one slotLaneFactor_two slotRowPrefix)
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVmArm.Bus.Gkr (at_pc reg_of)

public section

variable {m0 m : MachineData} {segment segments weights slots : Array EW} {lane : Nat}

private theorem word_keep {m' : MachineData} (p : Lane m0 m segments weights slots lane)
    (hb : Body m0 m') (hd : m'.dmem = m.dmem) (hk : Bus.KeepRegs [.X19, .X20, .X21, .X29] m m') :
    Lane m0 m' segments weights slots lane :=
  p.keep hb (fun _ _ ↦ by rw [hd]) hk (hd.symm ▸ p.row)

private theorem xor_limbs (a b : EW) : (⟨b.c0 ^^^ a.c0, b.c1 ^^^ a.c1⟩ : EW) = a + b := by
  rw [UInt64.xor_comm b.c0, UInt64.xor_comm b.c1]
  rfl

private theorem reg_xor [Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') (r rl rh : XReg)
    (hr : S.reg r = some (.bin .eor .W64 (.reg rl) (.reg rh))) :
    m'.regs.getXReg r = m.regs.getXReg rl ^^^ m.regs.getXReg rh := by
  apply UInt64.toBitVec_inj.mp
  rw [hm.regs r _ hr, UInt64.toBitVec_xor]
  sym_simp
  simp only [Env.ofMachine_regs]

variable [Host] {k : Nat}

/-- The factor on the current lane, in X27 and X28 at `b9`. -/
theorem lane_factor (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (p : Lane m0 m segments weights slots lane) (hlane : lane < 25) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b9Offset) ∧
      Lane m0 st.data segments weights slots lane ∧
      (⟨st.data.regs.X27, st.data.regs.X28⟩ : EW) = slotLaneFactor segments slots lane)
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have hS := h.stack
  have hl : lane < slots.size := by rcases h.slotSizes with e | e <;> omega
  refine Bus.Gkr.Fr.runBlock hS frame_le rfl p.frame (b3_in_code.trans hp.1 (by simp [b3])) e3 rfl rfl rfl rfl
    fun st hb hd hm hpc ↦ ?_
  let env := Env.ofMachine m [(fb m0, 208)]
  have w72 := p.words (72, slots.size.toUInt64) (by simp [locals])
  have lc : env.load 0 72 8 = BitVec.ofNat 64 slots.size := load_word w72
  have hlt : SBool.eval env (.not (.cmp .ult .W64 (.load 0 72 8) (.lit 25))) = true := by
    sym_simp
    rw [lc]
    rcases h.slotSizes with e | e <;> rw [e] <;> decide
  dsimp only [env, fb] at hlt
  have hlabel : Labels.label ".LSlotWeights_4" = Host.addrOf (k + b5Offset) := hp.label label_4_at
  have hpc' : st.pc = Host.addrOf (k + b5Offset) := by simpa only [PcOk, hlt, ite_true, hlabel] using hpc
  have p' := word_keep p hb hd (Bus.KeepRegs.of_block hm rfl)
  refine at_pc hpc' ((first_factor hp h hmul p' hl).bind fun st1 ⟨pc1, p1, _, f1⟩ ↦ ?_)
  refine at_pc pc1 (Bus.Gkr.Fr.runBlock hS frame_le rfl p1.frame (b6_in_code.trans hp.1 (by simp [b6]))
    e6 rfl rfl rfl rfl fun st2 hb2 hd2 hm2 pc2 ↦ ?_)
  have p2 := word_keep p1 hb2 hd2 (Bus.KeepRegs.of_block hm2 rfl)
  have f2 : (⟨st2.data.regs.X27, st2.data.regs.X28⟩ : EW) = segments.getD 0 0 * slots.getD lane 0 := by
    change (⟨st2.data.regs.getXReg .X27, st2.data.regs.getXReg .X28⟩ : EW) = _
    rw [reg_of hm2 (r := .X27) (r' := .X0) rfl, reg_of hm2 (r := .X28) (r' := .X1) rfl]
    exact f1
  let env2 := Env.ofMachine st1.data [(fb m0, 208)]
  have w40 := p1.words (40, (slots.size - 25).toUInt64) (by simp [locals])
  have lc2 : env2.load 0 40 8 = BitVec.ofNat 64 (slots.size - 25) := load_word w40
  have hc : SBool.eval env2 (.cmp .ult .W64 (.load 0 40 8) (.lit 25)) = decide (slots.size = 25) := by
    sym_simp
    rw [lc2]
    rcases h.slotSizes with e | e <;> rw [e] <;> decide
  dsimp only [env2, fb] at hc
  have hlabel6 : Labels.label ".LSlotWeights_6" = Host.addrOf (k + b9Offset) := hp.label label_6_at
  have hnext6 : k + b6Offset + b6.length = k + b7Offset := by rw [Nat.add_assoc, b6_next]
  rcases h.slotSizes with he | he
  · have hx : decide (slots.size = 25) = true := decide_eq_true he
    have pc : st2.pc = Host.addrOf (k + b9Offset) := by simpa only [PcOk, hc, hx, ite_true, hlabel6] using pc2
    exact .done _ ⟨pc, p2, f2.trans (slotLaneFactor_one _ _ _ he).symm⟩
  · have hx : decide (slots.size = 25) = false := decide_eq_false (by rw [he]; decide)
    have pc : st2.pc = Host.addrOf (k + b7Offset) := by simpa only [PcOk, hc, hx, Bool.false_eq_true,
      ite_false, hnext6] using pc2
    refine at_pc pc ((second_factor hp h hmul p2 (by omega)).bind fun st3 ⟨pc3, p3, hkeep, f3⟩ ↦ ?_)
    refine at_pc pc3 (Bus.Gkr.Fr.runBlock hS frame_le rfl p3.frame (b8_in_code.trans hp.1 (by simp [b8]))
      e8 rfl rfl rfl rfl fun st4 hb4 hd4 hm4 pc4 ↦ ?_)
    have p4 := word_keep p3 hb4 hd4 (Bus.KeepRegs.of_block hm4 rfl)
    have fa : (⟨st3.data.regs.X27, st3.data.regs.X28⟩ : EW) = segments.getD 0 0 * slots.getD lane 0 := by
      change (⟨st3.data.regs.getXReg .X27, st3.data.regs.getXReg .X28⟩ : EW) = _
      rw [hkeep .X27 (by simp), hkeep .X28 (by simp)]
      exact f2
    refine .done _ ⟨by simpa only [PcOk, Nat.add_assoc, b8_next] using pc4, p4, ?_⟩
    change (⟨st4.data.regs.getXReg .X27, st4.data.regs.getXReg .X28⟩ : EW) = _
    rw [reg_xor hm4 .X27 .X0 .X27 rfl, reg_xor hm4 .X28 .X1 .X28 rfl]
    let a : EW := ⟨st3.data.regs.X27, st3.data.regs.X28⟩
    let b : EW := ewRet st3.data
    change (⟨b.c0 ^^^ a.c0, b.c1 ^^^ a.c1⟩ : EW) = _
    rw [xor_limbs, show a = _ from fa, show b = _ from f3, slotLaneFactor_two _ _ _ he]

/-- The remaining loop of this lane and the branch to the next lane or the epilogue. -/
theorem lane_step (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (p : Lane m0 m segments weights slots lane) (hlane : lane < 25) :
    Eventually (step1 Host.exe) (fun st ↦ Lane m0 st.data segments weights slots (lane + 1) ∧
      st.pc = Host.addrOf (k + (if lane + 1 = 25 then b13Offset else b3Offset)))
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  refine (lane_factor hp h hmul p hlane).bind fun st ⟨pc, p, f⟩ ↦ ?_
  refine at_pc pc (Bus.Gkr.Fr.runBlock h.stack frame_le rfl p.frame (b9_in_code.trans hp.1 (by simp [b9]))
    e9 rfl rfl rfl rfl fun st1 hb hd hm pc1 ↦ ?_)
  have h21 : st1.data.regs.X21.toBitVec = cell (wA m0) (64 * lane) :=
    (congrArg UInt64.toBitVec (reg_of hm (r := .X21) (r' := .X21) rfl)).trans p.x21
  have r20 : (st.data.regs.getXReg .X20).toBitVec.toNat = 1600 - 64 * lane := p.x20
  have r29 : (st.data.regs.getXReg .X29).toBitVec.toNat = lane := p.x29
  have x20 : st1.data.regs.X20.toNat = 1600 - 64 * (lane + 1) := by
    change (st1.data.regs.getXReg .X20).toBitVec.toNat = _
    rw [hm.regs .X20 _ rfl]
    sym_simp
    rw [NativeRustcVm.toNat_sub_ofNat (by simpa only [Env.ofMachine_regs, r20] using
      (show 64 ≤ 1600 - 64 * lane by omega)), Env.ofMachine_regs, r20]
    omega
  have x25 : st1.data.regs.X25.toBitVec = cell (wA m0) (64 * (lane + 1)) := by
    rw [show st1.data.regs.X25 = st1.data.regs.getXReg .X25 from rfl, hm.regs .X25 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, show (st.data.regs.getXReg .X21).toBitVec = _ from p.x21]
    change cell (wA m0) (64 * lane) + BitVec.ofNat 64 1024 = cell (wA m0) (64 * (lane + 1))
    rw [cell, cell, NativeRustcVm.addr_add_add]
    congr 2
  have x29 : st1.data.regs.X29.toNat = lane + 1 := by
    change (st1.data.regs.getXReg .X29).toBitVec.toNat = _
    rw [hm.regs .X29 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, BitVec.toNat_add, r29]
    change (lane + 1) % 2 ^ 64 = lane + 1
    exact Nat.mod_eq_of_lt (by omega)
  have b : Inner m0 st1.data segments weights slots lane 0 := by
    refine ⟨hb, (congrArg UInt64.toBitVec (reg_of hm (r := .X19) (r' := .X19) rfl)).trans p.x19, x20,
      h21, x25, congrArg BitVec.toNat (hm.regs .X26 _ rfl), ?_, x29, ?_⟩
    · change (⟨st1.data.regs.getXReg .X27, st1.data.regs.getXReg .X28⟩ : EW) = _
      rw [reg_of hm (r := .X27) (r' := .X27) rfl, reg_of hm (r := .X28) (r' := .X28) rfl]
      exact f
    · intro i hi
      rw [partialRow, ite_eq_right (Nat.not_lt_zero i), hd]
      exact p.row i hi
  have pc1' : st1.pc = Host.addrOf (k + b10Offset) := by simpa only [PcOk, Nat.add_assoc, b9_next] using pc1
  refine at_pc pc1' ((inner_loop hp h hmul hlane 64 0 st1.data (by omega) rfl b).bind
    fun st2 ⟨pc2, b2, hsame⟩ ↦ ?_)
  refine at_pc pc2 (Bus.Gkr.Fr.runBlock h.stack frame_le rfl b2.frame (b12_in_code.trans hp.1 (by simp [b12]))
    e12 rfl rfl rfl rfl fun st3 hb3 hd3 hm3 pc3 ↦ .done _ ?_)
  have r20' : (st2.data.regs.getXReg .X20).toBitVec.toNat = 1600 - 64 * (lane + 1) := b2.x20
  refine ⟨⟨hb3, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hd3]; exact keep_words (hd.symm ▸ p.words) hsame
  · exact (congrArg UInt64.toBitVec (reg_of hm3 (r := .X19) (r' := .X19) rfl)).trans b2.x19
  · exact (congrArg UInt64.toNat (reg_of hm3 (r := .X20) (r' := .X20) rfl)).trans r20'
  · exact (congrArg UInt64.toBitVec (reg_of hm3 (r := .X21) (r' := .X25) rfl)).trans b2.x25
  · exact (congrArg UInt64.toNat (reg_of hm3 (r := .X29) (r' := .X29) rfl)).trans b2.x29
  · intro j hj
    have hj' := b2.row j hj
    rw [partialRow, ite_eq_left hj] at hj'
    rw [hd3]; exact hj'
  · have hc : SBool.eval (Env.ofMachine st2.data [(base m0 208, 208)]) (.not (.cmp .eq .W64 (.reg .X20) (.lit 0))) =
        decide (lane + 1 ≠ 25) := by
      sym_simp
      rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]
      apply not_congr
      rw [← BitVec.toNat_inj, Env.ofMachine_regs, r20']
      change 1600 - 64 * (lane + 1) = 0 ↔ lane + 1 = 25
      omega
    have hnext : k + b12Offset + b12.length = k + b13Offset := by rw [Nat.add_assoc, b12_next]
    have hlabel : Labels.label ".LSlotWeights_2" = Host.addrOf (k + b3Offset) := hp.label label_2_at
    by_cases hdone : lane + 1 = 25
    · have hdec : decide (lane + 1 ≠ 25) = false := decide_eq_false (fun hne ↦ hne hdone)
      simp only [PcOk, hc, hdec, hnext, Bool.false_eq_true, ite_false] at pc3
      simpa only [hdone, ite_true] using pc3
    · have hdec : decide (lane + 1 ≠ 25) = true := decide_eq_true hdone
      simpa only [PcOk, hc, hdec, hlabel, hdone, ite_true, ite_false] using pc3

/-- Process the remaining lanes and stop at the epilogue. -/
theorem lane_loop (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ n lane (m : MachineData), lane < 25 → 25 - lane = n → Lane m0 m segments weights slots lane →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b13Offset) ∧
        Lane m0 st.data segments weights slots 25) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  intro n
  induction n with
  | zero => intro lane m h hn; omega
  | succ n ih =>
    intro lane m hl hn p
    refine (lane_step hp h hmul p hl).bind fun st ⟨q, pc⟩ ↦ ?_
    by_cases hdone : lane + 1 = 25
    · rw [hdone] at q
      exact .done _ ⟨by simpa only [hdone, ite_true] using pc, q⟩
    · have pc' : st.pc = Host.addrOf (k + b3Offset) := by simpa only [hdone, ite_false] using pc
      exact at_pc pc' (ih (lane + 1) st.data (by omega) (by omega) q)

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
