module

public import Bridge.NativeRustcVmArm.Code.Vm.SelectorPoint.Names
public import Bridge.NativeRustcVmArm.Code.Vm.StackPoint.Names
public import NativeRustcVmArm.Layout.StackPoint.Exec
public import NativeRustcVmArm.Layout.Body

/-!
# `stack_point` on AArch64

The entry calculates the requested point length. If it fits, `b1` computes the tail address, `b2`
copies the point one cubic word at a time, and `b3` calls `selector_point` to fill the tail.
`b4` sets the success tag, and `b5` restores the frame and returns.
-/

namespace NativeRustcVmArm.Layout.StackPoint

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.StackPoint NativeVm.Model
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores savedRegs entry_match
  wf_one elem_of_apart pc_cond frame_ok regs_eq_of toNat_add_ofNat' inRange_mono inRange_add
  not_inRange_of_apart add_ofNat_zero)
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

public section

/-- The stack. -/
abbrev S : Nat := stackPointStack
/-- `out`. -/
abbrev out (m : MachineData) : BitVec 64 := m.regs.X5.toBitVec
/-- `out`'s bytes. -/
abbrev outB : Nat := 24 * stackPointOut
/-- The point. -/
abbrev pt (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
/-- Its length. -/
abbrev len (m : MachineData) : Nat := m.regs.X3.toNat
/-- Its elements. -/
abbrev ptl (m : MachineData) : List EW := ewsOf m.dmem (pt m) (len m)
/-- The selector's length. -/
abbrev tl (m : MachineData) : Nat := m.regs.X4.toNat - m.regs.X0.toNat
/-- The stack point's length. -/
abbrev nn (m : MachineData) : Nat := len m + tl m
/-- The registers the body keeps: the arguments, the selector's length in X2, `n` in X19. -/
structure Regs (m0 st : MachineData) : Prop where
  x0 : st.regs.X0 = m0.regs.X0
  x1 : st.regs.X1 = m0.regs.X1
  x2 : st.regs.X2.toNat = tl m0
  x19 : st.regs.X19.toNat = nn m0

/-- The registers `Regs` reads. -/
def regsList : List XReg := [.X0, .X1, .X2, .X19]

theorem Regs.of {m0 st st' : MachineData} (h : Regs m0 st)
    (he : ∀ r ∈ regsList, st'.regs.getXReg r = st.regs.getXReg r) : Regs m0 st' where
  x0 := (he .X0 (by simp [regsList])).trans h.x0
  x1 := (he .X1 (by simp [regsList])).trans h.x1
  x2 := by rw [show st'.regs.X2 = st.regs.X2 from he .X2 (by simp [regsList])]; exact h.x2
  x19 := by rw [show st'.regs.X19 = st.regs.X19 from he .X19 (by simp [regsList])]; exact h.x19

/-- **`i` elements of the point copied** into `out`. -/
structure Copy (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 16 S slots (out m0) outB st
  regs : Regs m0 st
  x9 : st.regs.X9.toBitVec = out m0 + BitVec.ofNat 64 (24 * len m0)
  le : i ≤ len m0
  copied : EWsAt st.dmem (out m0) ((ptl m0).take i)

/-- The copy loop begins at the next source/destination pair, with `len - i` elements left. -/
structure Inv (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  copy : Copy m0 i st
  lt : i < len m0
  x8 : st.regs.X8.toBitVec = pt m0 + BitVec.ofNat 64 (24 * i)
  x3 : st.regs.X3.toNat = len m0 - i
  x5 : st.regs.X5.toBitVec = out m0 + BitVec.ofNat 64 (24 * i)

variable [Host] {k : Nat}

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackPoint.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b0Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackPoint.entryOffset) NativeRustcVmArm.Vm.StackPoint.entry_at
theorem lbl_loop (hp : Placed code k) : Labels.label label_2 = Host.addrOf (k + b2Offset) :=
  hp.label (j := b2Offset) label_2_at
theorem lbl_selector (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b3Offset) :=
  hp.label (j := b3Offset) label_3_at
theorem lbl_return (hp : Placed code k) : Labels.label label_4 = Host.addrOf (k + b5Offset) :=
  hp.label (j := b5Offset) label_4_at

/-- `stack_point`'s postcondition, reached. -/
abbrev Post (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ StackPointPost m0 s.data

/-- What `stack_point` stores. -/
abbrev res (m : MachineData) : List EW :=
  (stackPoint ⟨m.regs.X0.toNat, m.regs.X1.toNat⟩ (slice m m.regs.X2 m.regs.X3)
    m.regs.X4.toNat).toList

/-- **The epilogue** `b5`: `X9`, `X19` returned. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : StackPointPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b5Offset))
    (hb : Body m0 16 S slots (out m0) outB st.data)
    (hok : nn m0 ≤ 66 → st.data.regs.X9 = 1 ∧ st.data.regs.X19.toNat = nn m0 ∧
      EWsAt st.data.dmem (out m0) (res m0))
    (hno : ¬nn m0 ≤ 66 → st.data.regs.X9 = 0) :
    Eventually (step1 Host.exe) (Post m0) st := by
  obtain ⟨hwf, hm⟩ := hb.exit_match hpre.1 (by native_decide) rfl
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf hpc hm
    fun s' hm' hpc' ↦ .done _ ?_
  obtain ⟨hres, hmem⟩ := after_eq run_b5 ▸ b5_restores
  obtain ⟨hsaved, hx30, hdm⟩ := hb.saved hm' hwf (by simp [slots]) hres hmem
  have h0 : s'.data.regs.X0 = st.data.regs.X9 := UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  have h1 : s'.data.regs.X1 = st.data.regs.X19 := UInt64.toBitVec_inj.mp (hm'.regs .X1 _ rfl)
  refine ⟨?_, ?_, fun p hp' ↦ by rw [hdm]; exact hb.same p hp', hsaved⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [retOf, hx30]
  · split
    · rename_i h
      obtain ⟨a, b, c⟩ := hok h
      exact ⟨h0.trans a, by rw [h1]; exact b, by rw [hdm]; exact c⟩
    · rename_i h
      exact h0.trans (hno h)

omit [Host] in
/-- Element `i` of the point, read in a body. -/
theorem elem {m0 st : MachineData} (hpre : StackPointPre m0)
    (hb : Body m0 16 S slots (out m0) outB st) {i : Nat} (hi : i < len m0) :
    ewOf st.dmem (pt m0 + BitVec.ofNat 64 (24 * i)) = (ptl m0)[i]'(by simp; exact hi) :=
  elem_of_apart hb.same hpre.1 hpre.2.1.1.2 hpre.2.1.2 (Or.symm hpre.2.2.2.2.1) hpre.2.2.1.2 hi

/-- At `b3`: the point copied. -/
abbrev AtSelector (k : Nat) (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b3Offset) ∧ Copy m0 (len m0) s.data

/-- **A turn of the single loop** `b2`: `point[i]` copied. -/
theorem stepCopy (hp : Placed code k) {m0 : MachineData} (hpre : StackPointPre m0)
    (hfit : nn m0 ≤ 66) {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b2Offset))
    (hI : Inv m0 i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ AtSelector k m0 s ∨
      (s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b2Offset) ∧ Inv m0 (i + 1) s.data)) st := by
  have hlt := hI.lt
  have hfit' : len m0 + tl m0 ≤ 66 := hfit
  have hl3 : m0.regs.X3.toNat = len m0 := rfl
  have hro := hpre.2.2.1
  have hnwo : NoWrap (out m0) outB := hro.2
  have hrp := hpre.2.1.1
  have hb := hI.copy.body
  have hro' := readable_sub hro hb.kept (o := 24 * i) (j := 24) (by show _ ≤ 24 * 66; omega)
  have hrp' := readable_sub hrp hb.kept (o := 24 * i) (j := 24) (by omega)
  have hap := apart_sub hpre.2.2.2.2.1 hnwo hrp.2 (o := 24 * i) (j := 24) (o' := 24 * i) (j' := 24)
    (by show _ ≤ 24 * 66; omega) (by omega) (by native_decide) (by native_decide)
  have hwf : (Env.ofMachine st.data [(out m0 + BitVec.ofNat 64 (24 * i), 24),
      (pt m0 + BitVec.ofNat 64 (24 * i), 24)]).WF :=
    Env.wf_of ⟨hro', hrp', trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match (Env.ofMachine st.data [(out m0 + BitVec.ofNat 64 (24 * i), 24),
      (pt m0 + BitVec.ofNat 64 (24 * i), 24)]) copyS st.data :=
    match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
      ⟨by show _ = out m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 0
          rw [ofInt_zero, BitVec.add_zero]; exact hI.x5,
       by show _ = pt m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 0
          rw [ofInt_zero, BitVec.add_zero]; exact hI.x8, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hk, hw, hv⟩ := after_eq run_b2 ▸ b2_facts
  have bd := Body.of_write' hb hpre.1 hm hm' hwf (fun p h ↦ inRange_mono h (by
      show _ ≤ 24 * 66; omega)) hk hw
    (offStack_sub hpre.2.2.2.1 hnwo (by show _ ≤ 24 * 66; omega) (by native_decide))
    (by simp [slots]) (by native_decide)
  have hsame := same_of_region hm' hwf (r := 0) rfl hw
  have e0 := copy_ew hm' (od := 0) (os := 0) (by native_decide) (hv 0 (by simp))
    (hv 8 (by simp)) (hv 16 (by simp))
  rw [add_ofNat_zero, add_ofNat_zero, elem hpre hb (by omega)] at e0
  have hnew : EWsAt st'.data.dmem (out m0 + BitVec.ofNat 64 (24 * i)) (((ptl m0).drop i).take 1) := by
    rw [drop_take_one (by simp; omega), NativeRustcVm.ewsAt_singleton]
    exact e0
  have hcp := copied_step (xs := ptl m0) (c := 1) (by
      have : (out m0).toNat + 1584 ≤ 2 ^ 64 := hnwo
      have hl : (ptl m0).length = len m0 := by simp
      show (out m0).toNat + 24 * (ptl m0).length ≤ 2 ^ 64
      rw [hl]; omega)
    hI.copy.copied hsame hnew (by simp; omega) (by native_decide)
  have he := regs_eq_of hm hm' regsList rfl
  have hc : Copy m0 (i + 1) st'.data :=
    ⟨bd, hI.copy.regs.of he, by
      rw [show st'.data.regs.X9 = st.data.regs.X9 from Match.reg_eq hm hm' (r := .X9) rfl rfl]
      exact hI.copy.x9, by omega, hcp⟩
  simp only [PcOk, NativeRustcVmArm.Vm.StackPoint.b2_length, NativeRustcVmArm.Vm.StackPoint.b2Length] at hpc'
  sym_simp at hpc'
  obtain ⟨hy, hn⟩ := pc_cond hpc'
  have h10 : (st.data.regs.getXReg .X3).toBitVec.toNat = len m0 - i := hI.x3
  by_cases hlast : len m0 - i = 1
  · refine .done _ (Or.inl ⟨hn fun h ↦ ((not_beq_iff (by native_decide)).mp h) (h10.trans hlast), ?_⟩)
    rw [show len m0 = i + 1 by omega]
    exact hc
  · refine .done _ (Or.inr ⟨(hy ((not_beq_iff (by native_decide)).mpr fun h ↦ hlast (h10.symm.trans h))).trans
      (lbl_loop hp), hc, by omega, ?_, ?_, ?_⟩)
    · show (st'.data.regs.getXReg .X8).toBitVec = _
      rw [hm'.regs .X8 _ rfl]
      change pt m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
      rw [NativeRustcVm.addr_add]; congr 2
    · show (st'.data.regs.getXReg .X3).toBitVec.toNat = _
      rw [hm'.regs .X3 _ rfl]
      sym_simp
      simp only [Env.ofMachine_regs]
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat]; simp only [Nat.reducePow, Nat.reduceMod]
        rw [h10]; omega), h10]
      simp only [BitVec.toNat_ofNat]
      omega
    · show (st'.data.regs.getXReg .X5).toBitVec = _
      rw [hm'.regs .X5 _ rfl]
      change out m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
      rw [NativeRustcVm.addr_add]; congr 2

/-- **The single loop** from its head to `b3`. -/
theorem loopCopy (hp : Placed code k) {m0 : MachineData} (hpre : StackPointPre m0)
    (hfit : nn m0 ≤ 66) {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b2Offset))
    (hI : Inv m0 i st.data) : Eventually (step1 Host.exe) (AtSelector k m0) st := by
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.StackPoint.b2Offset) ∧ ∃ i, len m0 - i = n ∧ Inv m0 i s.data)
    (fun n s ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨hpc, i, rfl, hI⟩
  refine Eventually.mono (stepCopy hp hpre hfit hpc hI) fun s' h ↦ ?_
  rcases h with h | ⟨hpc', hI'⟩
  · exact Or.inl h
  · exact Or.inr ⟨len m0 - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

/-- The setup computes the address of the tail and skips the copy when the source is empty. -/
theorem from1 (hp : Placed code k) {m0 : MachineData} (hpre : StackPointPre m0)
    (hfit : nn m0 ≤ 66) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset))
    (hb : Body m0 16 S slots (out m0) outB st.data) (hr : Regs m0 st.data)
    (h3 : st.data.regs.X3 = m0.regs.X3) (h5 : st.data.regs.X5 = m0.regs.X5)
    (h8 : st.data.regs.X8 = m0.regs.X2) : Eventually (step1 Host.exe) (AtSelector k m0) st := by
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 (Env.wf_nil _) hpc
    (match_nil _) fun st' hm hpc' ↦ ?_
  have hb' := hb.of_block (match_nil _) hm (Env.wf_nil _) rfl (after_eq run_b1 ▸ b1_keeps)
  have hr' := hr.of (regs_eq_of (match_nil _) hm regsList rfl)
  have hx9 : st'.data.regs.X9.toBitVec = out m0 + BitVec.ofNat 64 (24 * len m0) := by
    show (st'.data.regs.getXReg .X9).toBitVec = _
    rw [hm.regs .X9 _ rfl]
    sym_simp
    change (st.data.regs.X3.toBitVec * 24#64 + st.data.regs.X5.toBitVec) = _
    rw [h3, h5, BitVec.add_comm]
    change out m0 + m0.regs.X3.toBitVec * 24#64 =
      out m0 + BitVec.ofNat 64 (24 * m0.regs.X3.toBitVec.toNat)
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm m0.regs.X3.toBitVec]
  have hc : Copy m0 0 st'.data := ⟨hb', hr', hx9, Nat.zero_le _, fun j hj ↦ absurd hj (by simp)⟩
  simp only [PcOk, b1_length, b1Length] at hpc'
  sym_simp at hpc'
  have hh3 : ((Env.ofMachine st.data []).regs .X3).toNat = len m0 := congrArg UInt64.toNat h3
  obtain ⟨hy, hn⟩ := pc_cond hpc'
  by_cases hz : len m0 = 0
  · have hc' : Copy m0 (len m0) st'.data := hz ▸ hc
    exact .done _ ⟨(hy (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (hh3.trans hz)))).trans (lbl_selector hp), hc'⟩
  · refine loopCopy hp hpre hfit (hn ?_) ⟨hc, Nat.pos_of_ne_zero hz, ?_, ?_, ?_⟩
    · intro he
      exact hz (hh3.symm.trans (congrArg BitVec.toNat (beq_iff_eq.mp he)))
    · change (st'.data.regs.getXReg .X8).toBitVec = _
      rw [hm.regs .X8 _ rfl, Nat.mul_zero, NativeRustcVm.addr_add_zero]
      exact congrArg UInt64.toBitVec h8
    · rw [Nat.sub_zero, show st'.data.regs.X3 = st.data.regs.X3 from
        Match.reg_eq (match_nil _) hm (r := .X3) rfl rfl, h3]
    · change (st'.data.regs.getXReg .X5).toBitVec = _
      rw [hm.regs .X5 _ rfl, Nat.mul_zero, NativeRustcVm.addr_add_zero]
      exact congrArg UInt64.toBitVec h5

omit [Host] in
theorem shr_toNat (x0 x1 : BitVec 64) :
    (if (!(x0.ult 63#64) && !(x0 == 63#64)) = true then 0#64
      else x1.ushiftRight (x0.toNat % RegWidth.W64.bits)).toNat = x1.toNat >>> x0.toNat := by
  have hb : RegWidth.W64.bits = 64 := rfl
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, BitVec.toNat_ofNat] at hc
    have h : 63 < x0.toNat := by
      have h1 := hc.1
      have h2 : x0.toNat ≠ 63 := fun he ↦ hc.2 (BitVec.eq_of_toNat_eq (by rw [he]; rfl))
      simp only [Nat.reducePow, Nat.reduceMod] at h1
      omega
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    · rfl
    · exact Nat.lt_of_lt_of_le x1.isLt (Nat.pow_le_pow_right (by native_decide) (by omega))
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, BitVec.toNat_ofNat, not_and, Classical.not_not] at hc
    have h : x0.toNat ≤ 63 := by
      by_cases h1 : x0.toNat < 63
      · omega
      · have := hc (by simpa using h1)
        rw [this]; native_decide
    rw [hb, Nat.mod_eq_of_lt (by omega)]
    exact BitVec.toNat_ushiftRight _ _

omit [Host] in
theorem not_inRange_of_apart' {a b p : BitVec 64} {n m : Nat} (h : Apart a n b m)
    (ha : NoWrap a n) (hb : NoWrap b m) (hp : InRange b m p) : ¬InRange a n p := by
  unfold NoWrap at ha hb
  unfold Apart at h
  rw [inRange_iff hb] at hp
  rw [inRange_iff ha]
  omega

/-- **`b3`-`b5`**: the selector after the point, and the return. -/
theorem fromSelector (hp : Placed code k)
    (hsel : Spec (Labels.label NativeRustcVmArm.Vm.SelectorPoint.entryLabel) SelectorPointPre SelectorPointPost)
    {m0 : MachineData} (hpre : StackPointPre m0) (hfit : nn m0 ≤ 66) {st : MachineState}
    (h9 : AtSelector k m0 st) : Eventually (step1 Host.exe) (Post m0) st := by
  obtain ⟨hpc, hc⟩ := h9
  have hfit' : len m0 + tl m0 ≤ 66 := hfit
  have hS := hpre.1
  have hro := hpre.2.2.1
  have hnwo : NoWrap (out m0) outB := hro.2
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 (Env.wf_nil _) hpc (match_nil _)
    fun st9 hm9 hpc9 ↦ ?_
  have bd9 := hc.body.of_block (match_nil _) hm9 (Env.wf_nil _) rfl (after_eq run_b3 ▸ b3_keeps)
  have h1 : st9.data.regs.X1.toBitVec = out m0 + BitVec.ofNat 64 (24 * len m0) := by
    rw [show st9.data.regs.X1 = st.data.regs.X9 from UInt64.toBitVec_inj.mp (hm9.regs .X1 _ rfl)]
    exact hc.x9
  have h2 : st9.data.regs.X2.toNat = tl m0 := by
    rw [show st9.data.regs.X2 = st.data.regs.X2 from UInt64.toBitVec_inj.mp (hm9.regs .X2 _ rfl)]
    exact hc.regs.x2
  have h0 : st9.data.regs.X0.toNat = m0.regs.X1.toNat >>> m0.regs.X0.toNat := by
    show (st9.data.regs.getXReg .X0).toBitVec.toNat = _
    rw [hm9.regs .X0 _ rfl]
    sym_simp
    rw [shr_toNat]
    simp only [Env.ofMachine_regs]
    rw [show st.data.regs.getXReg .X1 = m0.regs.X1 from hc.regs.x1,
      show st.data.regs.getXReg .X0 = m0.regs.X0 from hc.regs.x0]
    rfl
  simp only [NativeRustcVmArm.Vm.StackPoint.b3_length, NativeRustcVmArm.Vm.StackPoint.b3Length] at hpc9
  have hrd : Readable st9.data st9.data.regs.X1.toBitVec (24 * st9.data.regs.X2.toNat) := by
    rw [h1, h2]
    exact readable_sub hro bd9.kept (by show _ ≤ 24 * 66; omega)
  refine call_then hpc9 hsel hrd fun st3 hpc3 hpost ↦ ?_
  have hR : ∀ p, (InRange st9.data.regs.X1.toBitVec (24 * st9.data.regs.X2.toNat) p ∨
      InRange (stackBelow st9.data selectorPointStack) selectorPointStack p) →
      InRange (out m0) outB p ∧
        ¬InRange (m0.regs.SP.toBitVec - BitVec.ofNat 64 16) 16 p := by
    intro p hp'
    rcases hp' with hp' | hp'
    · rw [h1, h2] at hp'
      have hin : InRange (out m0) outB p := inRange_mono hp' (by show _ ≤ 24 * 66; omega)
      exact ⟨hin, not_inRange_of_apart' (apart_frame hS (by native_decide) hpre.2.2.2.1)
        (frame_ok hS (by native_decide)).2.1 hnwo hin⟩
    · exact absurd hp' (by unfold InRange; simp [selectorPointStack])
  have bd3 := Body.of_call bd9 hpost.2.1 hR hpost.2.2 (by simp [slots]) (Nat.le_trans
    (by native_decide) hS.2.1)
  have hd9 : st9.data.dmem = st.data.dmem := hm9.dmem_eq (Env.wf_nil _) rfl
  have hcp : EWsAt st3.data.dmem (out m0) (ptl m0) := by
    have := hc.copied
    rw [List.take_of_length_le (by simp)] at this
    refine Arrays.bytesAt_congr this fun j hj ↦ ?_
    rw [Arrays.length_flatMap_ewBytes, NativeRustcVm.length_ewsOf] at hj
    rw [hpost.2.1 _ fun h ↦ ?_, hd9]
    rcases h with h | h
    · rw [h1, h2] at h
      by_cases ht : tl m0 = 0
      · rw [ht] at h; exact absurd h (by unfold InRange; simp)
      rw [inRange_iff (by
          rw [toNat_add_ofNat' (by have : (out m0).toNat + 1584 ≤ 2 ^ 64 := hnwo; omega)]
          have : (out m0).toNat + 1584 ≤ 2 ^ 64 := hnwo; omega),
        toNat_add_ofNat' (by have : (out m0).toNat + 1584 ≤ 2 ^ 64 := hnwo; omega),
        toNat_add_ofNat' (by have : (out m0).toNat + 1584 ≤ 2 ^ 64 := hnwo; omega)] at h
      omega
    · exact absurd h (by unfold InRange; simp [selectorPointStack])
  have hsel' := hpost.1
  rw [h1, h0, h2] at hsel'
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 (Env.wf_nil _) hpc3
    (match_nil _) fun st10 hm10 hpc10 ↦ ?_
  simp only [PcOk, NativeRustcVmArm.Vm.StackPoint.b4_length, NativeRustcVmArm.Vm.StackPoint.b4Length] at hpc10
  have hd10 : st10.data.dmem = st3.data.dmem := hm10.dmem_eq (Env.wf_nil _) rfl
  have h19 : st10.data.regs.X19 = st.data.regs.X19 :=
    (Match.reg_eq (match_nil _) hm10 (r := .X19) rfl rfl).trans ((hpost.2.2.1 .X19 rfl).trans
      (Match.reg_eq (match_nil _) hm9 (r := .X19) rfl rfl))
  refine finish hp hpre hpc10 (bd3.of_block (match_nil _) hm10 (Env.wf_nil _) rfl
    (after_eq run_b4 ▸ b4_keeps)) (fun _ ↦ ⟨UInt64.toBitVec_inj.mp (hm10.regs .X9 _ rfl),
      by rw [h19]; exact hc.regs.x19, ?_⟩) (fun h ↦ absurd hfit h)
  have hres : res m0 = ptl m0 ++
      (selectorPoint (m0.regs.X1.toNat >>> m0.regs.X0.toNat) (tl m0)).toList := by
    simp [res, stackPoint, slice]
  rw [hres, hd10, NativeRustcVm.ewsAt_append, NativeRustcVm.length_ewsOf]
  exact ⟨hcp, hsel'⟩

omit [Host] in
theorem tail_toNat (x0 x4 : BitVec 64) :
    (if x4.ult x0 = true then 0#64 else x4 - x0).toNat = x4.toNat - x0.toNat := by
  split
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    simp; omega
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]

omit [Host] in
/-- `b0`'s test: `n` past `66`, or its sum overflowing. -/
theorem cond_b0 (T x3 : BitVec 64) (t : Nat) (ht : T.toNat = t) :
    (!(if (BitVec.ult (T + x3) 66#64 || (T + x3 == 66#64)) = true then !BitVec.ult (T + x3) x3
      else false)) = true ↔ ¬(x3.toNat + t ≤ 66) := by
  have hx3 := x3.isLt
  have hT := T.isLt
  have hY : (T + x3).toNat = (t + x3.toNat) % 2 ^ 64 := by rw [BitVec.toNat_add, ht]
  have e1 : BitVec.ult (T + x3) 66#64 = decide ((t + x3.toNat) % 2 ^ 64 < 66) := by
    simp [BitVec.ult, hY]
  have e2 : (T + x3 == 66#64) = decide ((t + x3.toNat) % 2 ^ 64 = 66) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← hY]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have e3 : BitVec.ult (T + x3) x3 = decide ((t + x3.toNat) % 2 ^ 64 < x3.toNat) := by
    simp [BitVec.ult, hY]
  rw [e1, e2, e3]
  by_cases a : (t + x3.toNat) % 2 ^ 64 < 66 <;> by_cases b : (t + x3.toNat) % 2 ^ 64 = 66 <;>
    by_cases c : (t + x3.toNat) % 2 ^ 64 < x3.toNat <;> simp_all <;> omega

/-- **`stack_point` meets its contract.** -/
theorem stackPoint_spec (hp : Placed code k)
    (hsel : Spec (Labels.label NativeRustcVmArm.Vm.SelectorPoint.entryLabel) SelectorPointPre SelectorPointPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.StackPoint.entryLabel) StackPointPre StackPointPost := by
  intro m0 hpre
  rw [lbl_entry hp]
  obtain ⟨hwf, hm⟩ := entry_match (F := 16) hpre.1 (by native_decide) rfl
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hw, hmem, hregs⟩ := after_eq run_b0 ▸ b0_frame
  have hb : Body m0 16 S slots (out m0) outB st1.data :=
    Body.of_entry hpre.1 (by native_decide) hm1 rfl hw hregs hmem
  simp only [PcOk, NativeRustcVmArm.Vm.StackPoint.b0_length, NativeRustcVmArm.Vm.StackPoint.b0Length] at hpc1
  sym_simp at hpc1
  obtain ⟨hy, hn⟩ := pc_cond hpc1
  have hT := tail_toNat ((Arrays.frameEnv m0 m0 16).regs .X0) ((Arrays.frameEnv m0 m0 16).regs .X4)
  have hfit' : m0.regs.X3.toNat + tl m0 ≤ 66 ↔ nn m0 ≤ 66 := Iff.rfl
  by_cases hfit : nn m0 ≤ 66
  · have hpc := hn fun h ↦ ((cond_b0 _ _ _ hT).mp h) (hfit'.mpr hfit)
    have hx2 : st1.data.regs.X2.toNat = tl m0 := by
      show (st1.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hm1.regs .X2 _ rfl]
      sym_simp
      exact hT
    have hx19 : st1.data.regs.X19.toNat = nn m0 := by
      show (st1.data.regs.getXReg .X19).toBitVec.toNat = _
      rw [hm1.regs .X19 _ rfl]
      sym_simp
      rw [BitVec.toNat_add, hT]
      show (tl m0 + m0.regs.X3.toNat) % 2 ^ 64 = _
      have : nn m0 = m0.regs.X3.toNat + tl m0 := rfl
      omega
    have hR : Regs m0 st1.data := ⟨UInt64.toBitVec_inj.mp (hm1.regs .X0 _ rfl),
      UInt64.toBitVec_inj.mp (hm1.regs .X1 _ rfl), hx2, hx19⟩
    exact Eventually.bind (from1 hp hpre hfit hpc hb hR (UInt64.toBitVec_inj.mp (hm1.regs .X3 _ rfl))
      (UInt64.toBitVec_inj.mp (hm1.regs .X5 _ rfl)) (UInt64.toBitVec_inj.mp (hm1.regs .X8 _ rfl)))
      fun s hs ↦ fromSelector hp hsel hpre hfit hs
  · exact finish hp hpre ((hy ((cond_b0 _ _ _ hT).mpr fun h ↦ hfit (hfit'.mp h))).trans (lbl_return hp))
      hb (fun h ↦ absurd h hfit) fun _ ↦ UInt64.toBitVec_inj.mp (hm1.regs .X9 _ rfl)

end

end NativeRustcVmArm.Layout.StackPoint
