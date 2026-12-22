module

public import NativeRustcVmArm.Layout.PlacementsOf.Turn3

/-!
# `placements_of`: the stacked columns' sizes summed (`b28` to `b32`)

After the third loop, `b28` takes the stack's log-size `max(16, total_log)` into X8, `8 n` into
X10, the sum `0` into X9 and `block_sizes` into X11 (`to4`, `I4 m0 0`). At `.L23` (`I4 m0 j`) the
sizes `2^κ` of the first `j` stacked columns are summed in X9 (`psum`); a turn (`turn4`: `b29`,
`b30`, `b31`) adds the `j`th, and `loop4` all `108`, to `.L26` (`b33`).
-/

namespace NativeRustcVmArm.Layout.PlacementsOf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PlacementsOf
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier NativeVm.Math.Layout
open LeanVM (log2Ceil)
open NativeRustcVm (WordAt WordsAt wordOf addr_add_add addr_add_zero toNat_add_ofNat)
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores)

@[expose] public section

/-- The sizes `2^κ` of the first `j` stacked columns. -/
def psum (κ : Nat → Nat) (j : Nat) : Nat := ((blockList.take j).map fun c ↦ 2 ^ κ c).sum

section
variable [Labels]

/-- **The fourth loop** at `.L23`: the sizes of the first `j` stacked columns summed. -/
structure I4 (m0 : MachineData) (j : Nat) (st : MachineData) : Prop where
  body : Bd m0 st
  le : j ≤ 108
  x10 : st.regs.X10.toNat = 8 * (108 - j)
  x11 : st.regs.X11.toBitVec = fb m0 + BitVec.ofNat 64 (864 + 8 * j)
  x12 : st.regs.X12 = 1
  x9 : st.regs.X9.toNat = psum (κ m0) j
  x8 : st.regs.X8.toNat = max 16 (log2Ceil (sumF (κ m0) 0))
  x19 : st.regs.X19 = m0.regs.X0
  sizes : ∀ q (h : q < blockList.length),
    WordAt st.dmem (fb m0 + BitVec.ofNat 64 (864 + 8 * q)) (κ m0 blockList[q]).toUInt64
  pl : ∀ c' < 210, PlacementWAt st.dmem (pp m0 + BitVec.ofNat 64 (24 * c')) (plF (κ m0) c')

end

end

public section

theorem psum_succ (κ : Nat → Nat) {j : Nat} (hj : j < 108) :
    psum κ (j + 1) = psum κ j + 2 ^ κ (blockList[j]'(by rw [blockList_length]; exact hj)) := by
  unfold psum
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [blockList_length]; exact hj)]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem psum_all (κ : Nat → Nat) : psum κ 108 = sumF κ 0 := by
  rw [← placed_eq]
  unfold psum
  rw [show 108 = blockList.length from blockList_length.symm, List.take_length]

theorem psum_le (κ : Nat → Nat) (j : Nat) : psum κ j ≤ sumF κ 0 := by
  rw [← psum_all]
  unfold psum
  have h := congrArg (fun l ↦ (l.map fun c ↦ 2 ^ κ c).sum) (List.take_append_drop j blockList)
  simp only [List.map_append, List.sum_append] at h
  rw [show blockList.take 108 = blockList from by
    rw [show 108 = blockList.length from blockList_length.symm, List.take_length]]
  omega

/-- `~(-1 << s)`, the mask of `s` ones. -/
theorem mask_toNat (s : Nat) (hs : s < 64) :
    (0#64 ||| ~~~(18446744073709551615#64 <<< s)).toNat = 2 ^ s - 1 := by
  rw [BitVec.zero_or, show (18446744073709551615#64) = BitVec.allOnes 64 from rfl]
  rw [BitVec.toNat_not, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes, Nat.shiftLeft_eq]
  have h1 : 2 ^ s ≤ 2 ^ 64 := Nat.pow_le_pow_right (by native_decide) (by omega)
  have h0 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h2 : (2 ^ 64 - 1) * 2 ^ s % 2 ^ 64 = 2 ^ 64 - 2 ^ s := by
    generalize 2 ^ s = x at *
    have e : (2 ^ 64 - 1) * x = (2 ^ 64 - x) + 2 ^ 64 * (x - 1) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub_one]
      have : x ≤ 2 ^ 64 * x := Nat.le_mul_of_pos_left _ (by native_decide)
      have : 2 ^ 64 ≤ 2 ^ 64 * x := Nat.le_mul_of_pos_right _ h0
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The stacked columns' total log-size: at most `44`. -/
theorem log2Ceil_sumF_le {κ : Nat → Nat} (hk : ∀ c < 210, κ c ≤ 36) :
    log2Ceil (sumF κ 0) ≤ 44 := by
  have := sumF_le κ 0 hk
  exact bitLength_le (by omega)

theorem I4.mono [Labels] {m0 st st' : MachineData} {j : Nat} (h : I4 m0 j st) (hb : Bd m0 st')
    (hd : st'.dmem = st.dmem)
    (e : ∀ r ∈ [XReg.X8, .X9, .X10, .X11, .X12, .X19], st'.regs.getXReg r = st.regs.getXReg r) :
    I4 m0 j st' := by
  refine ⟨hb, h.le, ?_, ?_, ?_, ?_, ?_, ?_, hd ▸ h.sizes, hd ▸ h.pl⟩
  · rw [show st'.regs.X10 = st.regs.X10 from e .X10 (by simp)]; exact h.x10
  · rw [show st'.regs.X11 = st.regs.X11 from e .X11 (by simp)]; exact h.x11
  · rw [show st'.regs.X12 = st.regs.X12 from e .X12 (by simp)]; exact h.x12
  · rw [show st'.regs.X9 = st.regs.X9 from e .X9 (by simp)]; exact h.x9
  · rw [show st'.regs.X8 = st.regs.X8 from e .X8 (by simp)]; exact h.x8
  · rw [show st'.regs.X19 = st.regs.X19 from e .X19 (by simp)]; exact h.x19

variable [Host] {k : Nat}

/-- **`b28`**: the stack's log-size, the sum's start; at `.L23`. -/
theorem to4 (hp : Placed code k) {m0 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b28Offset)) (hI : I3 m0 210 st.data) :
    Eventually (step1 Host.exe)
      (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset) ∧ I4 m0 0 s.data) st := by
  refine regs_step (infix_of b28_in_code (by simp [b28]) hp) run_b28 (rk run_b28) hI.body hpc
    fun st1 hm1 hpc1 hb1 hd1 hr1 ↦ ?_
  have g8 := hm1.regs .X8 _ rfl
  have g9 := hm1.regs .X9 _ rfl
  have g10 := hm1.regs .X10 _ rfl
  have g11 := hm1.regs .X11 _ rfl
  have g12 := hm1.regs .X12 _ rfl
  sym_simp at g8 g9 g10 g11 g12
  have hx23 : st.data.regs.X23.toNat = log2Ceil (sumF (κ m0) 0) := hI.x23
  have hL64 : log2Ceil (sumF (κ m0) 0) < 2 ^ 64 := by rw [← hx23]; exact UInt64.toNat_lt _
  set L := log2Ceil (sumF (κ m0) 0) with hL
  have e23 : (Env.ofMachine st.data []).regs .X23 = BitVec.ofNat 64 L := by
    apply BitVec.eq_of_toNat_eq
    show st.data.regs.X23.toNat = _
    rw [hx23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64]
  have e21 : (Env.ofMachine st.data []).regs .X21 = BitVec.ofNat 64 108 := by
    apply BitVec.eq_of_toNat_eq
    show st.data.regs.X21.toNat = _
    rw [hI.x21]; rfl
  rw [e23, ofNat_ult' hL64 (by native_decide), ofNat_beq' hL64 (by native_decide)] at g8
  rw [e21] at g10
  simp only [PcOk] at hpc1
  refine .done _ ⟨pc_of hpc1 (show k + NativeRustcVmArm.Vm.PlacementsOf.b28Offset + b28.length = k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b28_next]),
    hb1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hd1 ▸ hI.sizes, hd1 ▸ hI.pl⟩
  · show (st1.data.regs.getXReg .X10).toBitVec.toNat = _
    rw [g10]; native_decide
  · show (st1.data.regs.getXReg .X11).toBitVec = _
    rw [g11]
    show st.data.regs.SP.toBitVec + _ = _
    rw [hI.body.sp]
  · exact UInt64.toBitVec_inj.mp g12
  · show (st1.data.regs.getXReg .X9).toBitVec.toNat = _
    rw [g9]; rfl
  · show (st1.data.regs.getXReg .X8).toBitVec.toNat = _
    rw [g8]
    by_cases h : L < 16
    · simp [h, show ¬L = 16 by omega]
      omega
    · by_cases h' : L = 16
      · simp [h']
        omega
      · simp [h, h']
        omega
  · rw [show st1.data.regs.X19 = st.data.regs.X19 from hr1 .X19 rfl]; exact hI.x19


/-- **A turn** of the fourth loop from `.L23`: the `j`th size added, or out at `.L26`. -/
theorem turn4 (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {j : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset))
    (hI : I4 m0 j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (j < 108 ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset) ∧
      I4 m0 (j + 1) s.data) ∨ (j = 108 ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b33Offset) ∧
      I4 m0 108 s.data)) st := by
  have hle := hI.le
  -- `b29`: the end?
  refine regs_step (infix_of b29_in_code (by simp [b29]) hp) run_b29 (rk run_b29) hI.body hpc
    fun st1 hm1 hpc1 hb1 hd1 hr1 ↦ ?_
  have hI1 := hI.mono hb1 hd1 (regs_of hr1 _ rfl)
  have e10 : (Env.ofMachine st.data []).regs .X10 = BitVec.ofNat 64 (8 * (108 - j)) := by
    apply BitVec.eq_of_toNat_eq
    show st.data.regs.X10.toNat = _
    rw [hI.x10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [e10, ofNat_beq' (by omega) (by native_decide)] at hpc1
  obtain ⟨f1, t1⟩ := Arrays.pc_cond hpc1
  by_cases hj : j = 108
  · subst hj
    exact .done _ (.inr ⟨rfl, (f1 (by native_decide)).trans (hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.b33Offset) NativeRustcVmArm.Vm.PlacementsOf.label_26_at), hI1⟩)
  have hpc2 := pc_of (t1 (by simp; omega)) (show k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset + b29.length = k + NativeRustcVmArm.Vm.PlacementsOf.b30Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b29_next])
  -- `b30`: the size
  have hjl : j < blockList.length := by rw [blockList_length]; omega
  have hb1' := hI1.body
  have f0 := frame_readable hF hb1' (o := 864 + 8 * j) (n := 8) (by omega)
  have hwf := Arrays.wf_one f0.1 f0.2
  have hm : Match (Env.ofMachine st1.data [(fb m0 + BitVec.ofNat 64 (864 + 8 * j), 8)]) l30S
      st1.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨by
      show _ = (fb m0 + BitVec.ofNat 64 (864 + 8 * j)) + BitVec.ofInt 64 0
      rw [Layout.ofInt_zero, BitVec.add_zero]; exact hI1.x11, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) run_b30 hwf hpc2 hm fun st2 hm2 hpc3 ↦ ?_
  have hb2 : Bd m0 st2.data := hb1'.of_block hm hm2 hwf rfl (Arrays.after_eq run_b30 ▸ b30_keep)
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf rfl
  have e2 := Arrays.regs_eq_of hm hm2 [.X8, .X9, .X10, .X12, .X19] rfl
  have hκ := hF.κ_le (lt_of_mem_blockList (List.getElem_mem hjl))
  have hld : (Env.ofMachine st1.data [(fb m0 + BitVec.ofNat 64 (864 + 8 * j), 8)]).load 0 0 8 =
      BitVec.ofNat 64 (κ m0 blockList[j]) := by
    rw [Layout.load_word (v := (κ m0 blockList[j]).toUInt64) (by
      simp only [Env.ofMachine_mem0, Arrays.base0, addr_add_zero]; exact hI1.sizes j hjl)]
    rfl
  have g13 := hm2.regs .X13 _ rfl
  have g11 := hm2.regs .X11 _ rfl
  sym_simp at g13 g11
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  rw [hld, ofNat_ult' (by omega) (by native_decide)] at hpc3
  have hpc4 := pc_of ((Arrays.pc_cond hpc3).2 (by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega))
    (show k + NativeRustcVmArm.Vm.PlacementsOf.b30Offset + b30.length = k + NativeRustcVmArm.Vm.PlacementsOf.b31Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b30_next])
  -- `b31`: the sum
  refine regs_step (infix_of b31_in_code (by simp [b31]) hp) run_b31 (rk run_b31) hb2 hpc4
    fun st3 hm3 hpc5 hb3 hd3 hr3 ↦ ?_
  have g9 := hm3.regs .X9 _ rfl
  have g10 := hm3.regs .X10 _ rfl
  sym_simp at g9 g10
  have v12 : ((Env.ofMachine st2.data []).regs .X12).toNat = 1 := by
    show (st2.data.regs.getXReg .X12).toBitVec.toNat = _
    rw [e2 .X12 (by simp)]
    show st1.data.regs.X12.toNat = _
    rw [hI1.x12]; rfl
  have v13 : ((Env.ofMachine st2.data []).regs .X13).toNat = κ m0 blockList[j] := by
    show (st2.data.regs.getXReg .X13).toBitVec.toNat = _
    rw [g13, hld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have v9 : ((Env.ofMachine st2.data []).regs .X9).toNat = psum (κ m0) j := by
    show (st2.data.regs.getXReg .X9).toBitVec.toNat = _
    rw [e2 .X9 (by simp)]
    exact hI1.x9
  have hp36 : 2 ^ κ m0 blockList[j] ≤ 2 ^ 36 := Nat.pow_le_pow_right (by native_decide) hκ
  have hsh := shl_toNat (x := (Env.ofMachine st2.data []).regs .X12)
    (y := (Env.ofMachine st2.data []).regs .X13) v12 v13 (by omega) (by omega)
  rw [Nat.one_mul] at hsh
  have hps := psum_succ (κ m0) (j := j) (by omega)
  have hsle := psum_le (κ m0) (j + 1)
  have hsF := hF.sumF_le 0
  have hsum : ((Env.ofMachine st2.data []).regs .X12 <<<
      (((Env.ofMachine st2.data []).regs .X13).toNat % RegWidth.W64.bits)).toNat +
      ((Env.ofMachine st2.data []).regs .X9).toNat < 2 ^ 64 := by rw [hsh, v9]; omega
  simp only [PcOk] at hpc5
  sym_simp at hpc5
  have hpc6 := ((Arrays.pc_cond hpc5).1 (carry_ok hsum)).trans (hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.b29Offset) NativeRustcVmArm.Vm.PlacementsOf.label_23_at)
  refine .done _ (.inl ⟨by omega, hpc6, hb3, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · show (st3.data.regs.getXReg .X10).toBitVec.toNat = _
    rw [g10]
    have v10 : ((Env.ofMachine st2.data []).regs .X10).toNat = 8 * (108 - j) := by
      show (st2.data.regs.getXReg .X10).toBitVec.toNat = _
      rw [e2 .X10 (by simp)]
      exact hI1.x10
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, v10]; simp; omega), v10]
    simp; omega
  · show (st3.data.regs.getXReg .X11).toBitVec = _
    rw [hr3 .X11 rfl, g11]
    show (fb m0 + BitVec.ofNat 64 (864 + 8 * j)) + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add_add,
      show 864 + 8 * j + 8 = 864 + 8 * (j + 1) by omega]
  · rw [show st3.data.regs.X12 = st1.data.regs.X12 from (hr3 .X12 rfl).trans (e2 .X12 (by simp))]
    exact hI1.x12
  · show (st3.data.regs.getXReg .X9).toBitVec.toNat = _
    rw [g9, BitVec.toNat_add, Nat.mod_eq_of_lt hsum, hsh, v9, hps]
    omega
  · rw [show st3.data.regs.X8 = st1.data.regs.X8 from (hr3 .X8 rfl).trans (e2 .X8 (by simp))]
    exact hI1.x8
  · rw [show st3.data.regs.X19 = st1.data.regs.X19 from (hr3 .X19 rfl).trans (e2 .X19 (by simp))]
    exact hI1.x19
  · rw [hd3, hd2]; exact hI1.sizes
  · rw [hd3, hd2]; exact hI1.pl

/-- **The fourth loop**, from `.L23` to `.L26` with every stacked column's size summed. -/
theorem loop4 (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {j : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset))
    (hI : I4 m0 j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b33Offset) ∧
      I4 m0 108 s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ j, 109 - j = n ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b29Offset) ∧
      I4 m0 j s.data) (fun n s ⟨j, hn, hpc, hI⟩ ↦ ?_) ⟨j, rfl, hpc, hI⟩
  refine Eventually.mono (turn4 hp hF hpc hI) fun s h ↦ ?_
  rcases h with ⟨hlt, hpc', hI'⟩ | ⟨_, hpc', hI'⟩
  · exact Or.inr ⟨109 - (j + 1), by omega, j + 1, rfl, hpc', hI'⟩
  · exact Or.inl ⟨hpc', hI'⟩


/-- **`b33` to `b35` and the epilogue**: the lanes `(placed + 2^shift - 1) >> shift`, the result
`Some((stack_log, lanes))` stored, the placements the model's. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b33Offset)) (hI : I4 m0 108 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ PlacementsOfPost m0 s.data) st := by
  have hk36 : ∀ c < 210, κ m0 c ≤ 36 := fun _ hc ↦ hF.κ_le hc
  have hL44 := log2Ceil_sumF_le hk36
  have hsF := sumF_le (κ m0) 0 hk36
  set L := log2Ceil (sumF (κ m0) 0) with hL
  set sl := max 16 L with hsl
  -- `b33`: the shift
  refine regs_step (infix_of b33_in_code (by simp [b33]) hp) run_b33 (rk run_b33) hI.body hpc
    fun st1 hm1 hpc1 hb1 hd1 hr1 ↦ ?_
  have e8 : (Env.ofMachine st.data []).regs .X8 = BitVec.ofNat 64 sl := by
    apply BitVec.eq_of_toNat_eq
    show st.data.regs.X8.toNat = _
    rw [hI.x8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have esub : BitVec.ofNat 64 sl - BitVec.ofNat 64 6 = BitVec.ofNat 64 (sl - 6) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  have g10 := hm1.regs .X10 _ rfl
  sym_simp at g10
  rw [e8] at g10
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [e8] at hpc1
  simp only [esub, ofNat_ult' (show sl - 6 < 2 ^ 64 by omega) (show 64 < 2 ^ 64 by native_decide)] at hpc1
  have hpc2 := pc_of ((Arrays.pc_cond hpc1).2 (by simp; omega))
    (show k + NativeRustcVmArm.Vm.PlacementsOf.b33Offset + b33.length = k + NativeRustcVmArm.Vm.PlacementsOf.b34Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b33_next])
  have x10 : st1.data.regs.X10.toNat = sl - 6 := by
    show (st1.data.regs.getXReg .X10).toBitVec.toNat = _
    rw [g10, esub]
    simp
    omega
  -- `b34`: the sum rounded up
  refine regs_step (infix_of b34_in_code (by simp [b34]) hp) run_b34 (rk run_b34) hb1 hpc2
    fun st2 hm2 hpc3 hb2 hd2 hr2 ↦ ?_
  have v10 : ((Env.ofMachine st1.data []).regs .X10).toNat = sl - 6 := x10
  have v9 : ((Env.ofMachine st1.data []).regs .X9).toNat = sumF (κ m0) 0 := by
    show (st1.data.regs.getXReg .X9).toBitVec.toNat = _
    rw [hr1 .X9 rfl]
    show st.data.regs.X9.toNat = _
    rw [hI.x9, psum_all]
  have hmask : (0#64 ||| ~~~(18446744073709551615#64 <<<
      (((Env.ofMachine st1.data []).regs .X10).toNat % RegWidth.W64.bits))).toNat =
      2 ^ (sl - 6) - 1 := by
    rw [v10, show RegWidth.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact mask_toNat _ (by omega)
  have hp58 : 2 ^ (sl - 6) ≤ 2 ^ 58 := Nat.pow_le_pow_right (by native_decide) (by omega)
  have hsum : ((Env.ofMachine st1.data []).regs .X9).toNat + (0#64 ||| ~~~(18446744073709551615#64 <<<
      (((Env.ofMachine st1.data []).regs .X10).toNat % RegWidth.W64.bits))).toNat < 2 ^ 64 := by
    rw [v9, hmask]; omega
  have g9 := hm2.regs .X9 _ rfl
  sym_simp at g9
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  have hpc4 := pc_of ((Arrays.pc_cond hpc3).2 (by simpa using carry_ok hsum))
    (show k + NativeRustcVmArm.Vm.PlacementsOf.b34Offset + b34.length = k + NativeRustcVmArm.Vm.PlacementsOf.b35Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b34_next])
  have x9 : st2.data.regs.X9.toNat = sumF (κ m0) 0 + (2 ^ (sl - 6) - 1) := by
    show (st2.data.regs.getXReg .X9).toBitVec.toNat = _
    rw [g9, BitVec.toNat_add, Nat.mod_eq_of_lt hsum, v9, hmask]
  -- `b35`: the result
  have hb2' := hb2.loose
  have hwf := Arrays.wf_one (m := st2.data) (fun i hi ↦ hb2.kept _ (hF.orr.1 i hi)) hF.orr.2
  have x19 : st2.data.regs.X19 = m0.regs.X0 := by
    rw [show st2.data.regs.X19 = st.data.regs.X19 from (hr2 .X19 rfl).trans (hr1 .X19 rfl)]
    exact hI.x19
  have hm : Match (Env.ofMachine st2.data [(oo m0, placementsRetBytes)]) retS st2.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨by
      show _ = oo m0 + BitVec.ofInt 64 0
      rw [Layout.ofInt_zero, BitVec.add_zero]; exact congrArg UInt64.toBitVec x19, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b35_in_code (by simp [b35]) hp) run_b35 hwf hpc4 hm
    fun st3 hm3 hpc5 ↦ ?_
  obtain ⟨k35, w35, f0, f8, f16⟩ := Arrays.after_eq run_b35 ▸ b35_facts
  have hb3 := Arrays.Body.of_write hb2' hF.stack hm hm3 hwf (fun p _ ↦ BitVec.isLt _) k35 w35
    hF.oo_off (by native_decide) slots_le
  have hs3 := Layout.same_of_region hm3 hwf (r := 0) (b := oo m0) (sz := placementsRetBytes) rfl w35
  have n0 := Layout.Match.wordAt_write hm3 (r := 0) (o := 0) rfl (by native_decide) f0
  have n8 := Layout.Match.wordAt_write hm3 (r := 0) (o := 8) rfl (by native_decide) f8
  have n16 := Layout.Match.wordAt_write hm3 (r := 0) (o := 16) rfl (by native_decide) f16
  rw [addr_add_zero] at n0
  simp only [PcOk] at hpc5
  refine Eventually.mono (epi hp hF (hpc5.trans (hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.b37Offset) NativeRustcVmArm.Vm.PlacementsOf.label_30_at)) hb3)
    fun s ⟨hs1, hsv, hsd⟩ ↦ ⟨hs1, ?_⟩
  have hsz : (natsOf m0 m0.regs.X1 columnCountW).size = 210 := by simp [natsOf, columnCountW]
  obtain ⟨r2, r1s, r1⟩ := NativeVm.Math.Layout.placementsOf_spec _ hsz
  have r3 := placementsOf_lanes _ hsz
  have r2' : (NativeVm.Model.placementsOf (natsOf m0 m0.regs.X1 columnCountW)).2.1 = sl := by
    rw [r2]; rfl
  rw [r2'] at r3
  have hlanes : (sumF (κ m0) 0 + (2 ^ (sl - 6) - 1)) >>> (sl - 6) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hp3 : (NativeVm.Model.placementsOf (natsOf m0 m0.regs.X1 columnCountW)).2.2 =
      (sumF (κ m0) 0 + (2 ^ (sl - 6) - 1)) >>> (sl - 6) := by
    have r3' : (NativeVm.Model.placementsOf (natsOf m0 m0.regs.X1 columnCountW)).2.2 =
        (sumF (κ m0) 0 + 2 ^ (sl - 6) - 1) >>> (sl - 6) := r3
    rw [r3', Nat.add_sub_assoc Nat.one_le_two_pow]
  refine ⟨?_, by rw [r2']; omega, ?_, by rw [hp3]; exact hlanes, ?_, r1s, fun c hc ↦ ?_, ?_, hsv⟩
  · rw [hsd]; exact n0
  · rw [hsd, r2']
    show WordAt st3.data.dmem (oo m0 + BitVec.ofNat 64 8) _
    convert n8 using 1
    apply UInt64.toNat.inj
    show sl.toUInt64.toNat = (st2.data.regs.getXReg .X8).toBitVec.toNat
    rw [show (st2.data.regs.getXReg .X8) = st.data.regs.X8 from (hr2 .X8 rfl).trans (hr1 .X8 rfl),
      UInt64.toNat_toBitVec, hI.x8]
    simp; omega
  · rw [hsd, hp3]
    show WordAt st3.data.dmem (oo m0 + BitVec.ofNat 64 16) _
    have x10' : st2.data.regs.X10.toNat = sl - 6 := by
      rw [show st2.data.regs.X10 = st1.data.regs.X10 from hr2 .X10 rfl]; exact x10
    have hv : ((Sym.bin .lsrv .W64 (.reg .X9) (.reg .X10)).eval
        (Env.ofMachine st2.data [(oo m0, placementsRetBytes)])).toNat =
        (sumF (κ m0) 0 + (2 ^ (sl - 6) - 1)) >>> (sl - 6) := by
      sym_simp
      show st2.data.regs.X9.toNat >>> (st2.data.regs.X10.toNat % 64) = _
      rw [x9, x10', Nat.mod_eq_of_lt (show sl - 6 < 64 by omega)]
    have e : UInt64.ofBitVec ((Sym.bin .lsrv .W64 (.reg .X9) (.reg .X10)).eval
        (Env.ofMachine st2.data [(oo m0, placementsRetBytes)])) =
        ((sumF (κ m0) 0 + (2 ^ (sl - 6) - 1)) >>> (sl - 6)).toUInt64 := by
      apply UInt64.toNat.inj
      show ((Sym.bin .lsrv .W64 (.reg .X9) (.reg .X10)).eval _).toNat = _
      rw [hv, BuildLayout.toNat_toUInt64' hlanes]
    rw [e] at n16
    exact n16
  · have hc' : c < 210 := by rw [r1s] at hc; exact hc
    have := r1 c hc'
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some] at this
    rw [this, hsd]
    refine plAt_same (hd2 ▸ hd1 ▸ hI.pl c hc') fun j hj ↦ ?_
    rw [addr_add_add]
    refine hs3 _ fun h ↦ ?_
    have hin : InRange (pp m0 + BitVec.ofNat 64 (24 * c)) 24
        (pp m0 + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 j) :=
      Arrays.inRange_add (NativeRustcVm.NoWrap.sub hF.pr.2 (o := 24 * c) (m := 24)
        (by unfold placementsBytes placementBytes columnCountW; omega)) hj
    have hpin := pl_in hF hc' hin
    rw [addr_add_add] at hpin
    exact not_both hF.op hF.orr.2 hF.pr.2 h hpin
  · intro q hq
    rw [hsd, hs3 q fun h ↦ hq (.inr (.inl h)), hd2, hd1]
    exact hI.body.same q fun h ↦ hq (h.elim .inl fun h' ↦ .inr (.inr h'))

end

end NativeRustcVmArm.Layout.PlacementsOf
