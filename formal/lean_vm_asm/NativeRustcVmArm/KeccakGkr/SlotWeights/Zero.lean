module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Pro
public import NativeRustcVmArm.KeccakGkr.SlotWeights.Step
public import NativeRustcVmArm.Spec.Scaled

/-!
# `slot_weights`: the rows zeroed

`.LSlotWeights_2` (`b3`) zeroes row `r` (1024 bytes at X9), X8 counting the bytes left
(`zero_step`, `zero_loop`); `b4` loads segment `first`'s kernel entry and calls `Scaled::fill` on
it, `b5` starts the first segment's loop at bit `0` (`to_segA`).
-/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (rowsBytes weightsBytes)
open NativeRustcVm.Field (scaledBytes ScaledAt)

@[expose] public section

/-- **The rows zeroed**. -/
structure ZeroDone [Labels] (m0 : MachineData) (c : KeccakClaimW) (st : MachineData) : Prop where
  body : Body m0 st
  keep : Keep m0 st
  loc : Loc m0 c st
  rows : ElemsAt st.dmem (rowsA m0) (fun _ ↦ 0) 4096

end

public section

/-- `b3` writes zero words over its 1024 bytes. -/
theorem zero_writes [Labels] {S : SState} {x : Exit} (h : exec b3 zeroS = some (S, x)) :
    ∀ q < 128, ∀ i < 8, findWrite 0 (8 * q + i) S.mem = some (.lit 0, i) := by
  rw [e3] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  decide +kernel

variable [NativeRustcArm.Host] {c : KeccakClaimW} {m0 : MachineData} {k : Nat}

/-- **A turn of the zeroing loop**. -/
theorem zero_step (hp : Placed code k) (hpre : SlotWeightsPre c m0) {r : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b3Offset)) (hI : ZeroInv m0 c r s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b3Offset) ∧
        ZeroInv m0 c (r + 1) s'.data) ∨ (s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b4Offset) ∧ ZeroDone m0 c s'.data))
      s := by
  have hS := hpre.1
  have hr := hI.r_lt
  have hrok := rows_ok hpre
  obtain ⟨hrm, hrn⟩ := sub_ok hrok (o := 1024 * r) (n := 1024)
    (by show 1024 * r + 1024 ≤ 65536; omega)
  have hwf := wf_one (m := s.data) (Mapped.kept' hrm hI.body.kept) hrn
  have hm : Match (Env.ofMachine s.data [(rowsA m0 + BitVec.ofNat 64 (1024 * r), 1024)]) zeroS
      s.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by
        show (s.data.regs.getXReg .X9).toBitVec = _ + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, NativeRustcVm.addr_add_zero]
        exact hI.x9, trivial⟩ trivial trivial trivial
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 hwf hpc hm fun s' hm' hpc' ↦ ?_
  have hwr : ∀ p, Written (Env.ofMachine s.data [(rowsA m0 + BitVec.ofNat 64 (1024 * r), 1024)])
      (after b3 zeroS) p → InRange (rowsA m0 + BitVec.ofNat 64 (1024 * r)) 1024 p := by
    rw [after_eq e3]
    exact fun p hw ↦ Written.inRange (r := 0) rfl hrn (by decide +kernel) hw
  rw [after_eq e3] at hwr
  have hb : Body m0 s'.data :=
    hI.body.write hS (by decide) slots_le' (wsOff hpre) hm hm' hwf rfl all_slots (by decide)
      fun p hw ↦ ⟨⟨rowsA m0, rowsBytes⟩, by simp,
        inRange_mono (hwr p hw) (by show 1024 * r + 1024 ≤ 65536; omega)⟩
  have hso : SameOutside s.data.dmem s'.data.dmem
      (InRange (rowsA m0 + BitVec.ofNat 64 (1024 * r)) 1024) := fun p hp ↦
    hm'.sameOutside hwf p fun hw ↦ hp (hwr p hw)
  have kp := KeccakGkr.Match.regs_keep hm hm' [.X19, .X20, .X21, .X22, .X23, .X24] (by decide)
  have hkeep : Keep m0 s'.data :=
    ⟨(kp .X19 (by simp)).trans hI.keep.x19, (kp .X20 (by simp)).trans hI.keep.x20,
      (kp .X21 (by simp)).trans hI.keep.x21, (kp .X22 (by simp)).trans hI.keep.x22,
      (kp .X23 (by simp)).trans hI.keep.x23, (kp .X24 (by simp)).trans hI.keep.x24⟩
  have hloc : Loc m0 c s'.data :=
    hI.loc.keep hso fun i hi ↦ loc_not_rows hpre (o := 1024 * r) (n := 1024) (by
      show 1024 * r + 1024 ≤ 65536; omega) (by omega)
  have hz := zero_writes e3
  have hrows : ElemsAt s'.data.dmem (rowsA m0) (fun _ ↦ 0) (64 * r + 64) := by
    refine hI.rows.grow (k := 64)
      (show (rowsA m0).toNat + 16 * (64 * r + 64) ≤ 2 ^ 64 from Nat.le_trans
        (Nat.add_le_add_left (show 16 * (64 * r + 64) ≤ 16 * 4096 by omega) _) (rows_ok hpre).2)
      (by rw [show 16 * (64 * r) = 1024 * r by omega]; exact hso)
      fun j hj ↦ ?_
    have h := KeccakGkr.Match.ewAt_write hm' (r := 0) (o := 16 * j) rfl (by omega)
      (fun i hi ↦ by rw [show 16 * j + i = 8 * (2 * j) + i by omega]; exact hz _ (by omega) i hi)
      (fun i hi ↦ by rw [show 16 * j + 8 + i = 8 * (2 * j + 1) + i by omega]; exact hz _ (by omega) i hi)
    rw [NativeRustcVm.addr_add_add, show 1024 * r + 16 * j = 16 * (64 * r + j) by omega] at h
    exact h
  have h8 := hm'.regs .X8 _ rfl
  have h9 := hm'.regs .X9 _ rfl
  have hx8 : (s.data.regs.getXReg .X8).toBitVec.toNat = 65536 - 1024 * r := hI.x8
  simp only [PcOk, NativeRustcVmArm.Vm.SlotWeights.b3_length, NativeRustcVmArm.Vm.SlotWeights.b3Length] at hpc'
  sym_simp at hpc'
  simp only [Env.ofMachine_regs] at hpc'
  by_cases hlast : r = 63
  · subst hlast
    have : (s.data.regs.getXReg .X8).toBitVec = 1024#64 := BitVec.eq_of_toNat_eq (by rw [hx8]; rfl)
    simp only [this, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false] at hpc'
    exact .done _ (Or.inr ⟨hpc', hb, hkeep, hloc, hrows⟩)
  · have hne : ((s.data.regs.getXReg .X8).toBitVec == 1024#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      rw [hx8] at this
      simp at this
      omega
    simp only [hne, Bool.not_false, ite_true] at hpc'
    refine .done _ (Or.inl ⟨hpc'.trans (hp.label (j := NativeRustcVmArm.Vm.SlotWeights.b3Offset) NativeRustcVmArm.Vm.SlotWeights.label_2_at), hb, hkeep, hloc, by omega, ?_, ?_,
      by rw [show 64 * (r + 1) = 64 * r + 64 by omega]; exact hrows⟩)
    · show (s'.data.regs.getXReg .X8).toBitVec.toNat = _
      rw [h8]
      sym_simp
      simp only [Env.ofMachine_regs]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hx8]; simp; omega), hx8]
      simp
      omega
    · show (s'.data.regs.getXReg .X9).toBitVec = _
      rw [h9]
      show rowsA m0 + BitVec.ofNat 64 (1024 * r) + BitVec.ofInt 64 1024 = _
      rw [show BitVec.ofInt 64 1024 = BitVec.ofNat 64 1024 from rfl, NativeRustcVm.addr_add_add]
      congr 2

/-- **The zeroing loop**, to its end. -/
theorem zero_loop (hp : Placed code k) (hpre : SlotWeightsPre c m0) {r : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b3Offset)) (hI : ZeroInv m0 c r s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b4Offset) ∧ ZeroDone m0 c s'.data)
      s :=
  Sym.loop (fun n s ↦ ∃ r, n = 64 - r ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b3Offset) ∧ ZeroInv m0 c r s.data)
    (fun _ s ⟨r, hn, hpc, hI⟩ ↦ (zero_step hp hpre hpc hI).mono fun s' h ↦ by
      rcases h with ⟨hpc', hI'⟩ | h
      · exact Or.inr ⟨64 - (r + 1), by have := hI.r_lt; omega, r + 1, rfl, hpc', hI'⟩
      · exact Or.inl h)
    ⟨r, rfl, hpc, hI⟩

/-- **`b4`, `Scaled::fill`, `b5`**: the first segment's loop at bit `0`. -/
theorem to_segA (hp : Placed code k) (hpre : SlotWeightsPre c m0)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b4Offset)) (hI : ZeroDone m0 c s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b7Offset) ∧ SegA m0 c 0 s'.data)
      s := by
  have hS := hpre.1
  have h176 : 160 ≤ slotWeightsStack := by decide
  obtain ⟨hmap, hnw, -⟩ := frame_ok hS h176
  have hwf := wf_one (m := s.data) (Mapped.kept' hmap hI.body.kept) hnw
  have hm : Match (Env.ofMachine s.data [(fbA m0, 160)]) bodyS s.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS h176 rfl, trivial⟩
      (by rw [hI.body.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  -- `b4`: segment `first`'s kernel entry, `Scaled::fill`
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 : Body m0 s1.data := hI.body.of_block hm hm1 hwf rfl all_slots (by decide)
  have k1 := KeccakGkr.Match.regs_keep hm hm1 [.X19, .X20, .X21, .X22, .X23, .X24] (by decide)
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  have hf := first_le hpre
  obtain ⟨w0, w1⟩ := NativeRustcVm.ewAt_iff.mp hI.loc.s0
  rw [NativeRustcVm.addr_add_add] at w1
  have l0 := load_word (env := Env.ofMachine s.data [(fbA m0, 160)]) (r := 0) (off := 0) w0
  have l1 := load_word (env := Env.ofMachine s.data [(fbA m0, 160)]) (r := 0) (off := 0 + 8) w1
  have x0 : s1.data.regs.X0.toBitVec = scA m0 := by
    show (s1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ rfl]
    exact congrArg UInt64.toBitVec hI.keep.x19
  have x1 : s1.data.regs.X1 = ((segK m0.regs.X0.toNat c).getD 0 0).c0 := by
    apply UInt64.toBitVec_inj.mp
    show (s1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ rfl]; exact l0
  have x2 : s1.data.regs.X2 = ((segK m0.regs.X0.toNat c).getD 0 0).c1 := by
    apply UInt64.toBitVec_inj.mp
    show (s1.data.regs.getXReg .X2).toBitVec = _
    rw [hm1.regs .X2 _ rfl]; exact l1
  have hsc := sc_ok hpre
  have hscS := Areas.apart_stack (pre_areas hpre) (w := ⟨scA m0, scaledBytes⟩) (by simp)
  refine call_then hpc1 hfill ⟨hb1.stackOk hS (by decide) (by decide),
    by rw [x0]; exact ⟨Mapped.kept' hsc.1 hb1.kept, hsc.2⟩,
    by rw [x0]; exact hb1.apart_callee hS (by decide) hscS⟩ fun s2 hpc2 hpost2 ↦ ?_
  obtain ⟨hsc2, hch2, hsv2⟩ := hpost2
  rw [x0, x1, x2] at hsc2
  rw [x0] at hch2
  have hb2 : Body m0 s2.data :=
    hb1.call hS (n := scaledFillStack) (by decide) slots_le' (wsOff hpre) hch2
      (fun _ h ↦ h.elim (fun h ↦ Or.inr ⟨⟨scA m0, scaledBytes⟩, by simp, h⟩) Or.inl) hsv2
  have hloc2 : Loc m0 c s2.data :=
    (hI.loc.keep (R := fun _ ↦ False) (fun p _ ↦ by rw [hd1]) fun _ _ h ↦ h).keep hch2
      fun i hi h ↦ h.elim (loc_not_sc hpre (by omega))
        (loc_not_callee hpre hb1 (by decide) hi)
  have hrows2 := rows_keep_fill hpre hb1 (by rw [hd1]; exact hI.rows) hch2
  have k2 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24],
      s2.data.regs.getXReg r = s.data.regs.getXReg r := by
    intro r hr
    have h1 := k1 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hsv2.1 _ rfl).trans h1
  -- `b5`: the counters
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5 (Env.wf_nil _)
    (hpc2.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmArm.Vm.SlotWeights.b4_next))
    (match_nil _) fun s3 hm3 hpc3 ↦ ?_
  have hb3 : Body m0 s3.data := hb2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl all_slots (by decide)
  have k3 := KeccakGkr.Match.regs_keep (match_nil _) hm3 [.X19, .X20, .X21, .X22, .X23, .X24]
    (by decide)
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
  have kk : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24],
      s3.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr ↦ (k3 r hr).trans (k2 r hr)
  have x22 : s2.data.regs.getXReg .X22 = m0.regs.X3 := (k2 .X22 (by simp)).trans hI.keep.x22
  have x23 : s2.data.regs.getXReg .X23 = m0.regs.X4 := (k2 .X23 (by simp)).trans hI.keep.x23
  simp only [PcOk] at hpc3
  refine .done _ ⟨hpc3.trans (hp.label (j := NativeRustcVmArm.Vm.SlotWeights.b7Offset)
      NativeRustcVmArm.Vm.SlotWeights.label_5_at), ⟨hb3,
    ⟨(kk .X19 (by simp)).trans hI.keep.x19, (kk .X20 (by simp)).trans hI.keep.x20,
      (kk .X21 (by simp)).trans hI.keep.x21, (kk .X22 (by simp)).trans hI.keep.x22,
      (kk .X23 (by simp)).trans hI.keep.x23, (kk .X24 (by simp)).trans hI.keep.x24⟩,
    hloc2.keep (R := fun _ ↦ False) (fun p _ ↦ by rw [hd3]) (fun _ _ h ↦ h), by decide,
    ?_, ?_, ?_, ?_, by rw [hd3]; exact hsc2, ?_⟩⟩
  · show (s3.data.regs.getXReg .X25).toBitVec.toNat = 0
    rw [hm3.regs .X25 _ rfl]; rfl
  · show (s3.data.regs.getXReg .X26).toBitVec.toNat = _
    rw [hm3.regs .X26 _ rfl]
    sym_simp
    simp only [Env.ofMachine_regs]
    rw [x23, BitVec.toNat_mul]
    simp
    omega
  · show (s3.data.regs.getXReg .X27).toBitVec = _
    rw [hm3.regs .X27 _ rfl]
    sym_simp
    simp only [Env.ofMachine_regs]
    rw [x22]
  · show (s3.data.regs.getXReg .X28).toBitVec.toNat = _
    rw [hm3.regs .X28 _ rfl]; rfl
  · intro i hi
    have := hrows2 i hi
    rw [hd3]
    simp only [prog, Nat.add_zero]
    rw [ite_eq_right (by omega)]
    exact this

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
