module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.Arrays.EqKernel.Loop

/-! The exact ARM `eq_kernel` callable proof. -/

namespace NativeRustcVmArm.Arrays.EqKernel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqKernel

public section

variable [Host] {k : Nat}

/-- Advance one coordinate, returning when the point cursor reaches its end. -/
theorem next (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelPre m0)
    (hle : 2 ^ np m0 ≤ len m0) {i : Nat} {s : MachineState} (hpc : s.pc = Host.addrOf (k + b10Offset))
    (hR : RInv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m0 s' ∨
      (s'.pc = Host.addrOf (k + b5Offset) ∧ OInv m0 (i + 1) s'.data)) s := by
  have h64 : np m0 < 64 := hpre.2.1
  have hlt := hR.lt
  refine exec_at (hb10 hp) run_b10 (Env.wf_nil _) hpc (match_nil _) fun s1 hm1 hpc1 ↦ ?_
  have bd1 := hR.body.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (after_eq run_b10 ▸ b10_keeps)
  have hdm1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have e1 (r : XReg) : s1.data.regs.getXReg r = s.data.regs.getXReg r := by
    cases r <;> exact Match.reg_eq (match_nil _) hm1 rfl rfl
  simp only [PcOk] at hpc1
  refine exec_at (hb4 hp) run_b4 (Env.wf_nil _) (hpc1.trans (lbl_4 hp)) (match_nil _) fun s2 hm2 hpc2 ↦ ?_
  have bd2 := bd1.of_block (match_nil _) hm2 (Env.wf_nil _) rfl (after_eq run_b4 ▸ b4_keeps)
  have hdm2 : s2.data.dmem = s.data.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hdm1
  have e2 : ∀ r ∈ [XReg.X19, .X20, .X21, .X23, .X25, .X26],
      s2.data.regs.getXReg r = s.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (match_nil _) hm2 rfl rfl).trans (e1 _)
  have hcoord : (s1.data.regs.getXReg .X22).toBitVec + 24#64 =
      pt m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [e1, show (s.data.regs.getXReg .X22).toBitVec = _ from hR.regs.coord,
      show 24 * (i + 1) = 24 * i + 24 by omega, NativeRustcVm.addr_add]
  have x22 : s2.data.regs.X22.toBitVec = pt m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    have h := hm2.regs .X22 _ rfl
    sym_simp at h
    exact h.trans hcoord
  have x27 : s2.data.regs.X27.toNat = 2 ^ (i + 1) := by
    have h := hm2.regs .X27 _ rfl
    simp only [Sym.eval, Env.ofMachine_regs, lsl1] at h
    change (s2.data.regs.getXReg .X27).toBitVec.toNat = _
    rw [h, e1, BitVec.toNat_ofNat, show (s.data.regs.getXReg .X27).toBitVec.toNat = 2 ^ i from hR.regs.width,
      Nat.pow_succ]
    have := Nat.pow_lt_pow_right (a := 2) (by native_decide) (show i + 1 < 64 by omega)
    rw [Nat.pow_succ] at this
    omega
  have x19 : s2.data.regs.X19.toNat = 2 ^ np m0 :=
    (congrArg UInt64.toNat (e2 .X19 (by simp))).trans hR.regs.size
  have x23 : s2.data.regs.X23 = 1 := (e2 .X23 (by simp)).trans hR.regs.success
  simp only [PcOk, b4_length, b4Length] at hpc2
  sym_simp at hpc2
  have hpc2' := pc_cond hpc2
  have hc : ((Env.ofMachine s1.data []).regs .X22 + 24#64 == (Env.ofMachine s1.data []).regs .X25)
      = true ↔ i + 1 = np m0 := by
    rw [beq_iff_eq]
    change (s1.data.regs.getXReg .X22).toBitVec + 24#64 = (s1.data.regs.getXReg .X25).toBitVec ↔ _
    rw [hcoord, e1, show (s.data.regs.getXReg .X25).toBitVec = _ from hR.regs.stop]
    constructor
    · intro h
      have h' := congrArg BitVec.toNat ((BitVec.add_right_inj (pt m0)).mp h)
      simp only [BitVec.toNat_ofNat] at h'
      have hn : 24 * np m0 < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h64 (by native_decide)) (by native_decide)
      have hi : 24 * (i + 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hlt)) hn
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn] at h'
      omega
    · intro h
      rw [h]
  by_cases hlast : i + 1 = np m0
  · refine Eventually.mono (finish hp hpre ((hpc2'.1 (hc.mpr hlast)).trans (lbl_9 hp)) bd2 ?_)
      fun _ h ↦ Or.inl h
    simp only [hle, ↓reduceIte]
    exact ⟨x23, x19, by rw [hdm2, ← hlast]; exact hR.ker⟩
  · refine .done _ (Or.inr ⟨hpc2'.2 (fun h ↦ hlast (hc.mp h)), bd2, by omega, ?_, by rw [hdm2]; exact hR.ker⟩)
    exact ⟨x19, (e2 .X20 (by simp)).trans hR.regs.capacity,
      (congrArg UInt64.toBitVec (e2 .X21 (by simp))).trans hR.regs.output, x22, x23,
      (congrArg UInt64.toBitVec (e2 .X25 (by simp))).trans hR.regs.stop,
      (e2 .X26 (by simp)).trans hR.regs.stride, x27⟩

/-- `eq_kernel` meets its exact callable contract. -/
theorem eqKernel_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) EqKernelPre EqKernelPost := by
  intro m0 hpre
  rw [lbl_entry hp]
  obtain ⟨hS, h64, -, ⟨⟨hmO, hnO⟩, hoO⟩, -⟩ := id hpre
  have hnO' : (out m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hnO
  have hc : (m0.regs.getXReg .X3).toBitVec.ult
      (1#64 <<< ((m0.regs.getXReg .X1).toBitVec.toNat % RegWidth.W64.bits)) =
      decide (len m0 < 2 ^ np m0) := by
    simp only [BitVec.ult, one_shl_toNat (m0.regs.getXReg .X1).toBitVec h64]
    rfl
  have h128 : 128 ≤ eqKernelStack := by native_decide
  obtain ⟨hmF, hnF, heF⟩ := frame_ok hS h128
  have hsp : m0.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 128 := by
    exact (BitVec.sub_add_cancel _ _).symm
  by_cases hle : 2 ^ np m0 ≤ len m0
  · have h24 : 24 ≤ 24 * len m0 := by have := Nat.one_le_two_pow (n := np m0); omega
    have hwf : (Env.ofMachine m0 [(fb m0, 128), (out m0, 24)]).WF := by
      refine Env.wf_of ⟨⟨hmF, hnF⟩, ⟨fun j hj ↦ hmO j (show j < 24 * len m0 by omega),
        show (out m0).toNat + 24 ≤ 2 ^ 64 by omega⟩, trivial⟩ ?_
      refine List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil)
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst e
      have hSle : eqKernelStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
      unfold OffStack Apart stackBelow at hoO
      rw [toNat_sub_ofNat hSle, eqKernelStack_eq] at hoO
      rw [eqKernelStack_eq] at hSle
      change (out m0).toNat + 24 * len m0 ≤ m0.regs.SP.toBitVec.toNat - 720 ∨
        m0.regs.SP.toBitVec.toNat - 720 + 720 ≤ (out m0).toNat at hoO
      show (fb m0).toNat + 128 ≤ (out m0).toNat ∨ (out m0).toNat + 24 ≤ (fb m0).toNat
      rw [heF]
      omega
    have hm : Match (Env.ofMachine m0 [(fb m0, 128), (out m0, 24)]) entryS m0 :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS h128 rfl, rfl, nofun, trivial⟩
        hsp ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
    refine exec_then (hb0 hp) run_b0e hwf hm fun s1 hm1 hpc1 ↦ ?_
    simp only [PcOk, b0_length, b0Length] at hpc1
    sym_simp at hpc1
    have hpc1 := (pc_cond hpc1).1 (by simp only [Env.ofMachine_regs, hc]; simpa using hle)
    refine exec_at (hb2 hp) (exec_after run_b0e run_b2) hwf (hpc1.trans (lbl_2 hp)) hm1
      fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨⟨⟨hsp2, hw2, hr2⟩, hmem2, ho0, ho8, ho16⟩, hx19_2, hx23_2⟩ := after_eq run_b2 ▸ S2_ok
    have hin : ∀ p, InRange (out m0) 24 p → InRange (out m0) (24 * len m0) p := fun p h ↦
      inRange_mono (c := 0) (by rwa [add_ofNat_zero]) h24
    have bd2 : B m0 s2.data := Body.of_entry2 hS h128 hwf hm2 hsp2 hw2 hr2 hmem2 hin
    have size {S : SState} {s : MachineData}
        (h : Match (Env.ofMachine m0 [(fb m0, 128), (out m0, 24)]) S s)
        (h19 : S.reg .X19 = some sizeSym) : s.regs.X19.toNat = 2 ^ np m0 := by
      change (s.regs.getXReg .X19).toBitVec.toNat = _
      rw [h.regs .X19 _ h19, size_eval h64, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) h64)
    simp only [PcOk, b2_length, b2Length] at hpc2
    sym_simp at hpc2
    have hpc2' := pc_cond hpc2
    by_cases hz : np m0 = 0
    · have hpc2 := hpc2'.1 (by
        simp only [Env.ofMachine_regs, beq_iff_eq]; exact BitVec.eq_of_toNat_eq hz)
      refine finish hp hpre (hpc2.trans (lbl_9 hp)) bd2 ?_
      simp only [hle, ↓reduceIte]
      exact ⟨reg_of hm2 hx23_2, size hm2 hx19_2, by rw [hz]; exact out0_of hm2 ho0 ho8 ho16⟩
    · have hpc2 := hpc2'.2 (by
        simp only [Env.ofMachine_regs, beq_iff_eq]; exact fun h ↦ hz (congrArg BitVec.toNat h))
      refine exec_at (hb3 hp) (exec_after run_b2 run_b3) hwf hpc2 hm2 fun s3 hm3 hpc3 ↦ ?_
      obtain ⟨⟨⟨hsp3, hw3, hr3⟩, hmem3, ho0', ho8', ho16'⟩, hx19_3⟩ := after_eq run_b3 ▸ S3_ok
      have bd3 : B m0 s3.data := Body.of_entry2 hS h128 hwf hm3 hsp3 hw3 hr3 hmem3 hin
      have hI0 : OInv m0 0 s3.data := by
        refine ⟨bd3, Nat.pos_of_ne_zero hz, ?_, out0_of hm3 ho0' ho8' ho16'⟩
        refine ⟨size hm3 hx19_3, ?_, ?_, ?_, reg_of (r := .X23) hm3 rfl, ?_, reg_of (r := .X26) hm3 rfl, ?_⟩
        · exact UInt64.toBitVec_inj.mp (hm3.regs .X20 _ rfl)
        · exact (hm3.regs .X21 _ rfl).trans (BitVec.add_zero _)
        · change (s3.data.regs.getXReg .X22).toBitVec = _
          rw [Nat.mul_zero, add_ofNat_zero]
          exact hm3.regs .X22 _ rfl
        · have h := hm3.regs .X25 _ rfl
          sym_simp at h
          simp only [Env.ofMachine_regs] at h
          change (s3.data.regs.getXReg .X25).toBitVec = _
          change _ = (m0.regs.getXReg .X1).toBitVec * (24 : UInt64).toBitVec + (pt m0) at h
          rw [h, scale24, BitVec.add_comm]
          rfl
        · exact congrArg UInt64.toNat (reg_of (r := .X27) hm3 rfl)
      simp only [PcOk] at hpc3
      refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b5Offset) ∧ ∃ i, np m0 - i = n ∧
        OInv m0 i s.data) (fun _ s ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨hpc3.trans (lbl_5 hp), 0, rfl, hI0⟩
      refine Eventually.bind (round hp hle hpc hI) fun s1 ⟨hpc1, hI1⟩ ↦ ?_
      refine Eventually.bind (inner hp hmul hpre hle hpc1 hI1) fun s2 ⟨hpc2, hR⟩ ↦ ?_
      refine Eventually.mono (next hp hpre hle hpc2 hR) fun s' h ↦ ?_
      rcases h with h | ⟨hpc', hI'⟩
      · exact Or.inl h
      · exact Or.inr ⟨np m0 - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩
  · have hwf := wf_one hmF hnF
    have hm : Match (Env.ofMachine m0 [(fb m0, 128)]) prologueS m0 :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS h128 rfl, trivial⟩ hsp trivial trivial trivial trivial
    refine exec_then (hb0 hp) run_b0 hwf hm fun s1 hm1 hpc1 ↦ ?_
    simp only [PcOk, b0_length, b0Length] at hpc1
    sym_simp at hpc1
    have hpc1 := (pc_cond hpc1).2 (by simp only [Env.ofMachine_regs, hc]; simpa using hle)
    refine exec_at (hb1 hp) (exec_after run_b0 run_b1) hwf hpc1 hm1 fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨⟨hsp2, hw2, hr2⟩, hmem2, hx23_2⟩ := after_eq run_b1 ▸ b1_ok
    have bd2 : B m0 s2.data := Body.of_entry hS h128 hm2 hsp2 hw2 hr2 hmem2
    simp only [PcOk] at hpc2
    refine finish hp hpre (hpc2.trans (lbl_9 hp)) bd2 ?_
    simp only [hle, ↓reduceIte]
    exact reg_of hm2 hx23_2

end

end NativeRustcVmArm.Arrays.EqKernel
