module

public import NativeRustcVmX64.Sumcheck.RowsLeaf.Tail
public import Mathlib.Tactic.LinearCombination

/-!
# `Rows::leaf` on x86-64: the copy, two words a turn

The loop's head `b31` (`L24 i`: words `0` to `i - 1` written, `i` even, `i + 2 ≤ E`, `E` the
width rounded down to even): word `i` is a zero (`b36`) or the row's (`b32`, `b33`); word `i + 1`
a zero (`b29`) or the row's (`b37`, `b38`); `b30` stores it and goes on to `i + 2`, or ends at
`b39` (`fin39`): an even width returns, an odd one writes its last word (`b40`, `tail42`). The
addresses rustc computes are the row's words (`a33_eq`, `a38_eq`).
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

public section

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply]

/-- R15 after `b27`. -/
@[expose] def r15v (P : BitVec 64) (s z r : Nat) : BitVec 64 :=
  BitVec.ofNat 64 8 + ((BitVec.ofNat 64 s - BitVec.ofNat 64 z * BitVec.ofNat 64 8 -
    BitVec.ofNat 64 (8 * r)) + P)

theorem a33_eq (P : BitVec 64) (s r z i j : Nat) (h : i = z + j) :
    r15v P (s + 8 * r) z r + BitVec.ofNat 64 i * BitVec.ofNat 64 8 +
      BitVec.ofNat 64 18446744073709551608 = off P (s + 8 * j) := by
  subst h
  simp only [r15v, off, BitVec.ofNat_add, BitVec.ofNat_mul,
    show BitVec.ofNat 64 18446744073709551608 = -8 by native_decide,
    show (8#64 : BitVec 64) = 8 from rfl]
  ring

theorem a38_eq (P : BitVec 64) (s r z i j : Nat) (h : i + 1 = z + j) :
    r15v P (s + 8 * r) z r + BitVec.ofNat 64 i * BitVec.ofNat 64 8 = off P (s + 8 * j) := by
  have h' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 z + BitVec.ofNat 64 j := by
    rw [← BitVec.ofNat_add, ← h, BitVec.ofNat_add]; rfl
  simp only [r15v, off, BitVec.ofNat_add, BitVec.ofNat_mul,
    show (8#64 : BitVec 64) = 8 from rfl]
  linear_combination (8 : BitVec 64) * h'

theorem rbx_eq {i z : Nat} (h : z ≤ i) (hi : 8 * i < 2 ^ 64) :
    BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * z) = BitVec.ofNat 64 (8 * (i - z)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem rbx8_eq {i z : Nat} (h : z ≤ i + 1) (hi : 8 * i + 8 < 2 ^ 64) :
    BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * z) + BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (8 * (i + 1 - z)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem rbx16_eq (i z : Nat) :
    BitVec.ofNat 64 16 + (BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * z)) =
      BitVec.ofNat 64 (8 * (i + 2)) - BitVec.ofNat 64 (8 * z) := by
  simp only [Nat.mul_add, BitVec.ofNat_add]
  ring

theorem even_and {W : Nat} (h : W ≤ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 W) (BitVec.ofNat 64 18446744073709551614) =
      BitVec.ofNat 64 (W - W % 2) := by
  interval_cases W <;> native_decide

theorem bit3 {W : Nat} (h1 : 1 ≤ W) (h : W ≤ 64) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (8 * W - 8)) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 0)) = decide (W % 2 = 0) := by
  interval_cases W <;> native_decide

section
variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)
  (P : BitVec 64) (k : Nat)

@[expose] public section

/-- The width rounded down to even: the words the loop writes. -/
abbrev evenW : Nat := rows.zeros + rows.row - (rows.zeros + rows.row) % 2

/-- What the loop keeps: the copy's registers, R8 = `E`, R15, and the turn's word `i`. -/
structure Lp (i : Nat) (d : MachineData) : Prop where
  bd : Bd rows m0 P k d
  r8 : reg d .r8 = BitVec.ofNat 64 (evenW rows)
  rbx : reg d .rbx = BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * rows.zeros)
  r15 : reg d .r15 = r15v P (stop rows k) rows.zeros rows.row
  hi : i + 2 ≤ evenW rows
  par : i % 2 = 0

/-- **The loop's head** `b31`: R12 word `i`'s address, R13 = `i`, words below `i` written. -/
structure L24 (i : Nat) (d : MachineData) : Prop where
  lp : Lp rows m0 P k i d
  r12 : reg d .r12 = off (reg m0 .rdx) (8 * i)
  r13 : reg d .r13 = BitVec.ofNat 64 i
  out : Out rows m0 k i d

/-- At `b37` and `b30`: R14 word `i`'s address, R13 = `i + 1`, words up to `i` written. -/
structure Mid (i : Nat) (d : MachineData) : Prop where
  lp : Lp rows m0 P k i d
  r14 : reg d .r14 = off (reg m0 .rdx) (8 * i)
  r13 : reg d .r13 = BitVec.ofNat 64 (i + 1)
  out : Out rows m0 k (i + 1) d

end

end

variable {a q rows m0} {P : BitVec 64} {k : Nat}

/-- What `Lp` and `Bd` keep through a block keeping their registers. -/
theorem Lp.keep {i : Nat} {d d' : MachineData} (h : Lp rows m0 P k i d) (hc : Cm m0 d')
    (hr : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx, .r15],
      reg d' r = reg d r) : Lp rows m0 P k i d' :=
  ⟨⟨hc, (hr .rax (by simp)).trans h.bd.rax, (hr .rcx (by simp)).trans h.bd.rcx,
    (hr .rdx (by simp)).trans h.bd.rdx, (hr .rsi (by simp)).trans h.bd.rsi,
    (hr .r9 (by simp)).trans h.bd.r9, (hr .r10 (by simp)).trans h.bd.r10,
    (hr .r11 (by simp)).trans h.bd.r11⟩, (hr .r8 (by simp)).trans h.r8,
    (hr .rbx (by simp)).trans h.rbx, (hr .r15 (by simp)).trans h.r15, h.hi, h.par⟩

theorem Bd.keep {d d' : MachineData} (h : Bd rows m0 P k d) (hc : Cm m0 d')
    (hr : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r9, .r10, .r11], reg d' r = reg d r) :
    Bd rows m0 P k d' :=
  ⟨hc, (hr .rax (by simp)).trans h.rax, (hr .rcx (by simp)).trans h.rcx,
    (hr .rdx (by simp)).trans h.rdx, (hr .rsi (by simp)).trans h.rsi,
    (hr .r9 (by simp)).trans h.r9, (hr .r10 (by simp)).trans h.r10,
    (hr .r11 (by simp)).trans h.r11⟩

theorem keepAll {rs : List Reg64} {d d' : MachineData}
    (hr : ∀ r, rs.contains r = false → reg d' r = reg d r) (rs' : List Reg64)
    (hrs : ∀ r ∈ rs', rs.contains r = false) : ∀ r ∈ rs', reg d' r = reg d r :=
  fun r h ↦ hr r (hrs r h)

theorem Out.keepMem {i : Nat} {d d' : MachineData} (h : Out rows m0 k i d)
    (hd : d'.dmem = d.dmem) : Out rows m0 k i d' := fun j hj ↦ by rw [hd]; exact h j hj

theorem pairS_some : ∀ r ∈ allRegs, (pairS.reg r).isSome := by native_decide
theorem copyS_some : ∀ r ∈ allRegs, (copyS.reg r).isSome := by native_decide
theorem nextS_some : ∀ r ∈ allRegs, (nextS.reg r).isSome := by native_decide

variable [Host] {c : Nat}

/-! ## The end of the loop -/

/-- **`b39`**: words up to `E` written; an even width returns, an odd one writes its last word. -/
theorem fin39 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b39Offset)) (hb : Bd rows m0 P k st.data)
    (hr14 : reg st.data .r14 = off (reg m0 .rdx) (8 * i)) (hE : i + 2 = evenW rows) (hrdi : reg st.data .rdi = BitVec.ofNat 64 i)
    (hO : Out rows m0 k (i + 2) st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  have hEv : evenW rows = rows.zeros + rows.row - (rows.zeros + rows.row) % 2 := rfl
  have g := fd.g
  refine exec_at (infix_of b39_in_code (by simp [b39]) hp) exit_b39 (wf0 g hb.cm.frame) nofun hpc
    (match_reg hb.cm.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hb.cm hm1 ok_b39
  have hcnd := pc_cond hpc1 (b := decide ((rows.zeros + rows.row) % 2 = 0)) (by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .rsi) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 0)) = _
    rw [hb.rsi]; exact bit3 (by omega) hW)
  by_cases hev : (rows.zeros + rows.row) % 2 = 0
  · simp only [hev, decide_true, ↓reduceIte] at hcnd
    refine done47 hp fd (hcnd.trans (hp.label label_41_at)) hc1
      ((hr1 .rax rfl).trans hb.rax) ((hr1 .rcx rfl).trans hb.rcx) ?_
    have : i + 2 = rows.zeros + rows.row := by rw [hE]; omega
    rw [← this]
    exact hO.keepMem hd1
  · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b40_in_code (by simp [b40]) hp) exit_b40 (wf0 g hc1.frame) nofun
      (next_pc' b39_next hcnd) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hrdi2, hr122⟩ := ok_b40
    obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 hok2
    simp only [PcOk] at hpc2
    have hr : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r9, .r10, .r11],
        reg st2.data r = reg st.data r := fun r h ↦
      (hr2 r (by revert r h; native_decide)).trans (hr1 r rfl)
    refine tail42 hp fd (t := i + 2) (hpc2.trans (hp.label label_35_at))
      (hb.keep hc2 hr) (by omega) ?_ ?_ ((hO.keepMem hd1).keepMem hd2)
    · rw [show reg st2.data .rdi = _ from hm2.regs .rdi _ hrdi2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st1.data .rdi) = _
      rw [hr1 .rdi rfl, hrdi, add64, ← BitVec.ofNat_add, Nat.add_comm]
    · rw [show reg st2.data .r12 = _ from hm2.regs .r12 _ hr122]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st1.data .r14) = _
      rw [hr1 .r14 rfl, hr14, add64, off, off, show 8 * (i + 2) = 8 * i + 16 by omega,
        BitVec.ofNat_add]
      ac_rfl

/-- Where a turn ends: the postcondition, or the next turn's head. -/
abbrev Next (i : Nat) (st : MachineState) : Prop :=
  Goal rows m0 st ∨ (st.pc = Host.addrOf (c + b31Offset) ∧ L24 rows m0 P k (i + 2) st.data)

/-- **`b30`**: word `i + 1`, R12, stored; the next turn, or the loop's end. -/
theorem at30 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b30Offset)) (hM : Mid rows m0 P k i st.data)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i)
    (hv : reg st.data .r12 = (rows.leafWord k (i + 1)).toBitVec) :
    Eventually (step1 Host.exe) (Next (c := c) (rows := rows) (m0 := m0) (P := P) (k := k) i) st := by
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  have hEv : evenW rows = rows.zeros + rows.row - (rows.zeros + rows.row) % 2 := rfl
  have hi := hM.lp.hi
  have g := fd.g
  have hc := hM.lp.bd.cm
  obtain ⟨hmo, hnw, hap⟩ := outW g hc (o := 8 * i) (sz := 16) (by omega) (by omega)
  have hwf := wf1 g hc.frame hmo hnw hap
  have hm : Match (frameEnv m0 st.data 40 [(off (reg m0 .rdx) (8 * i), 16)]) pairS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, known_ptr rfl hM.r14, trivial⟩ trivial
      trivial trivial
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) exit_b30 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨⟨hmid, hws, hkr⟩, hw, hrbx, hr12, hr13⟩ := ok_b30
  obtain ⟨hc', hs⟩ := blkW hc hwf hm' hmid (by omega) le_rfl hws
  have hr : ∀ r, [Reg64.rbx, .r12, .r13].contains r = false → reg st'.data r = reg st.data r :=
    fun r h ↦ keep_reg hm hm' (hkr r (mem_allRegs r) h) (pairS_some r (mem_allRegs r))
  have hx : NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdx) (8 * (i + 1)))
      (rows.leafWord k (i + 1)) := by
    have := wordAt_write hm' (r := 1) (o := 8) rfl (by omega) hw
    rw [off_off, show 8 * i + 8 = 8 * (i + 1) by omega] at this
    convert this using 2
    exact hv.symm
  have hO : Out rows m0 k (i + 2) st'.data := fun j hj ↦ by
    rcases Nat.lt_or_ge j (i + 1) with hj1 | hj1
    · exact wordKeep g (o := 8 * i) (sz := 16) (lo := 8) (hi := 16) (by omega) (by omega)
        (by omega) hs (hM.out j hj1)
    · obtain rfl : j = i + 1 := by omega
      exact hx
  have hbd : Bd rows m0 P k st'.data := hM.lp.bd.keep hc' fun r h ↦ hr r (by revert r h; native_decide)
  have hr13' : reg st'.data .r13 = BitVec.ofNat 64 (i + 2) := by
    rw [show reg st'.data .r13 = _ from hm'.regs .r13 _ hr13]
    show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [hM.r13, add_ofNat]
  have hcnd := pc_cond hpc' (b := decide (i + 2 = evenW rows)) (by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1))
      (reg st.data .r8) = _
    rw [hM.r13, add_ofNat, hM.lp.r8]; exact beq_ofNat (by omega) (by omega))
  by_cases hE : i + 2 = evenW rows
  · simp only [hE, decide_true, ↓reduceIte] at hcnd
    exact Eventually.mono (fin39 hp fd (hcnd.trans (hp.label label_32_at)) hbd
      ((hr .r14 rfl).trans hM.r14) hE ((hr .rdi rfl).trans hrdi) hO) fun _ h ↦ Or.inl h
  · simp only [hE, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    have hpar := hM.lp.par
    refine .done _ (Or.inr ⟨next_pc' b30_next hcnd, ⟨⟨hbd, (hr .r8 rfl).trans hM.lp.r8, ?_, (hr .r15 rfl).trans hM.lp.r15, by omega,
      by omega⟩, ?_, hr13', hO⟩⟩)
    · rw [show reg st'.data .rbx = _ from hm'.regs .rbx _ hrbx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rbx) = _
      rw [hM.lp.rbx, add64, rbx16_eq]
    · rw [show reg st'.data .r12 = _ from hm'.regs .r12 _ hr12]
      show (frameEnv m0 st.data 40 [(off (reg m0 .rdx) (8 * i), 16)]).base 1 +
        BitVec.ofInt 64 16 = _
      rw [show (frameEnv m0 st.data 40 [(off (reg m0 .rdx) (8 * i), 16)]).base 1 =
        off (reg m0 .rdx) (8 * i) from rfl, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl,
        off_add, show 8 * i + 16 = 8 * (i + 2) by omega]

/-- **`b37`, `b38`**: word `i + 1`, the row's, into R12; then `b30`. -/
theorem at37 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b37Offset)) (hM : Mid rows m0 P k i st.data)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i) (hz : rows.zeros ≤ i + 1) :
    Eventually (step1 Host.exe) (Next (c := c) (rows := rows) (m0 := m0) (P := P) (k := k) i) st := by
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  have hEv : evenW rows = rows.zeros + rows.row - (rows.zeros + rows.row) % 2 := rfl
  have hi := hM.lp.hi
  have g := fd.g
  have hc := hM.lp.bd.cm
  refine exec_at (infix_of b37_in_code (by simp [b37]) hp) exit_b37 (wf0 g hc.frame) nofun hpc
    (match_reg hc.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hc hm1 ok_b37
  have hrbx8 : BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * (i + 1 - rows.zeros)) := by
    rw [hM.lp.rbx, add64]; exact rbx8_eq hz (by omega)
  have hcnd := pc_cond hpc1 (b := false) (by
    show (CmpOp.apply .ult .W64 (reg st.data .r9)
        (BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 8)) ||
      CmpOp.apply .eq .W64 (reg st.data .r9)
        (BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 8))) = _
    rw [hrbx8, hM.lp.bd.r9, ult_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd
  -- `b38`: the row's word `i + 1 - zeros`.
  obtain ⟨hmw, hnww, hapw, -, hww⟩ := rowW fd hc1 (j := i + 1 - rows.zeros)
    (show i + 1 - rows.zeros < rows.row by omega)
  have hwf := wf1 g hc1.frame hmw hnww hapw
  have hm : Match (frameEnv m0 st1.data 40 [(off P (start rows k + 8 * (i + 1 - rows.zeros)), 8)])
      nextS st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc1.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st1.data .r15)
          (BinOp.apply .mul .W64 (reg st1.data .rdi) (BitVec.ofNat 64 8)) =
          off P (start rows k + 8 * (i + 1 - rows.zeros)) + BitVec.ofInt 64 0
        rw [hr1 .r15 rfl, hr1 .rdi rfl, hM.lp.r15, hrdi, fd.stop_eq, add64, mul64,
          a38_eq P _ _ _ _ (i + 1 - rows.zeros) (by omega)]
        exact (BitVec.add_zero _).symm, trivial⟩
  refine exec_at (infix_of b38_in_code (by simp [b38]) hp) exit_b38 hwf nofun
    (next_pc' b37_next hcnd) hm fun st2 hm2 hpc2 => ?_
  obtain ⟨hmid2, hmem2, hr122, hk2⟩ := ok_b38
  obtain ⟨hc2, hd2, hr2⟩ := blk (rs := [.r12]) hc1 hwf hm hm2 hmid2 hmem2 nextS_some
    fun r hr h ↦ hk2 r hr (contains1 h)
  simp only [PcOk] at hpc2
  have hk : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx, .r15, .r14, .r13, .rdi],
      reg st2.data r = reg st.data r := fun r h ↦
    (hr2 r (by revert r h; native_decide)).trans (hr1 r (by revert r h; native_decide))
  refine at30 hp fd (hpc2.trans (hp.label label_23_at))
    ⟨hM.lp.keep hc2 fun r h ↦ hk r (by simp only [List.mem_cons] at h ⊢; tauto), (hk .r14 (by simp)).trans hM.r14,
      (hk .r13 (by simp)).trans hM.r13, (hM.out.keepMem hd1).keepMem hd2⟩
    ((hk .rdi (by simp)).trans hrdi) ?_
  rw [show reg st2.data .r12 = _ from hm2.regs .r12 _ hr122,
    leafWord_row fd.hk fd.hlen hz (by omega)]
  exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)

/-- **A turn** from the head `b31`: word `i` a zero (`b36`) or the row's (`b32`, `b33`), then word
`i + 1` (`b29` or `at37`) and `at30`. -/
theorem turn31 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b31Offset)) (hL : L24 rows m0 P k i st.data) :
    Eventually (step1 Host.exe) (Next (c := c) (rows := rows) (m0 := m0) (P := P) (k := k) i) st := by
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  have hEv : evenW rows = rows.zeros + rows.row - (rows.zeros + rows.row) % 2 := rfl
  have hi := hL.lp.hi
  have g := fd.g
  have hc := hL.lp.bd.cm
  refine exec_at (infix_of b31_in_code (by simp [b31]) hp) exit_b31 (wf0 g hc.frame) nofun hpc
    (match_reg hc.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hok1, hrdi1, hr141⟩ := ok_b31
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hc hm1 hok1
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 i :=
    (show reg st1.data .rdi = _ from hm1.regs .rdi _ hrdi1).trans hL.r13
  have hr14 : reg st1.data .r14 = off (reg m0 .rdx) (8 * i) :=
    (show reg st1.data .r14 = _ from hm1.regs .r14 _ hr141).trans hL.r12
  have hlp1 : Lp rows m0 P k i st1.data := hL.lp.keep hc1 fun r h ↦ hr1 r (by revert r h; native_decide)
  have hO1 : Out rows m0 k i st1.data := hL.out.keepMem hd1
  have hcnd := pc_cond hpc1 (b := decide (i < rows.zeros)) (by
    show CmpOp.apply .ult .W64 (reg st.data .r13) (reg st.data .r10) = _
    rw [hL.r13, hL.lp.bd.r10]; exact ult_ofNat (by omega) (by omega))
  by_cases hz : i < rows.zeros
  · -- `b36`: word `i` a zero.
    simp only [hz, decide_true, ↓reduceIte] at hcnd
    obtain ⟨hmo, hnw, hap⟩ := outW g hc1 (o := 8 * i) (sz := 16) (by omega) (by omega)
    have hwf := wf1 g hc1.frame hmo hnw hap
    have hm : Match (frameEnv m0 st1.data 40 [(off (reg m0 .rdx) (8 * i), 16)]) pairS st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc1.frame.rsp_eval, known_ptr rfl hr14, trivial⟩
        trivial trivial trivial
    refine exec_at (infix_of b36_in_code (by simp [b36]) hp) exit_b36 hwf nofun
      (hcnd.trans (hp.label label_25_at)) hm fun st2 hm2 hpc2 => ?_
    obtain ⟨⟨hmid, hws, hkr⟩, hw, hr122, hr132⟩ := ok_b36
    obtain ⟨hc2, hs⟩ := blkW hc1 hwf hm2 hmid (by omega) (by omega) hws
    have hr2 : ∀ r, [Reg64.r12, .r13].contains r = false → reg st2.data r = reg st1.data r :=
      fun r h ↦ keep_reg hm hm2 (hkr r (mem_allRegs r) h) (pairS_some r (mem_allRegs r))
    have hx : NativeRustcVm.WordAt st2.data.dmem (off (reg m0 .rdx) (8 * i)) (rows.leafWord k i) := by
      have := wordAt_write hm2 (r := 1) (o := 0) rfl (by omega) fun t ht ↦ by
        rw [Nat.zero_add]; exact hw t ht
      rw [off_zero] at this
      rw [leafWord_zero hz]
      exact this
    have hO2 : Out rows m0 k (i + 1) st2.data := fun j hj ↦ by
      rcases Nat.lt_or_ge j i with hj1 | hj1
      · exact wordKeep g (o := 8 * i) (sz := 16) (lo := 0) (hi := 8) (by omega) (by omega)
          (by omega) hs (hO1 j hj1)
      · obtain rfl : j = i := by omega
        exact hx
    have hr132' : reg st2.data .r13 = BitVec.ofNat 64 (i + 1) := by
      rw [show reg st2.data .r13 = _ from hm2.regs .r13 _ hr132]
      show BinOp.apply .add .W64 (reg st1.data .rdi) (BitVec.ofNat 64 1) = _
      rw [hrdi, add_ofNat]
    have hM2 : Mid rows m0 P k i st2.data :=
      ⟨hlp1.keep hc2 fun r h ↦ hr2 r (by revert r h; native_decide), (hr2 .r14 rfl).trans hr14, hr132',
        hO2⟩
    have hcnd2 := pc_cond hpc2 (b := decide (i + 1 < rows.zeros)) (by
      show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (reg st1.data .rdi) (BitVec.ofNat 64 1))
        (reg st1.data .r10) = _
      rw [hrdi, add_ofNat, hlp1.bd.r10]; exact ult_ofNat (by omega) (by omega))
    by_cases hz1 : i + 1 < rows.zeros
    · -- `b29`: word `i + 1` a zero.
      simp only [hz1, decide_true, ↓reduceIte] at hcnd2
      refine exec_at (infix_of b29_in_code (by simp [b29]) hp) exit_b29 (wf0 g hc2.frame) nofun
        (hcnd2.trans (hp.label label_22_at)) (match_reg hc2.frame) fun st3 hm3 hpc3 => ?_
      obtain ⟨hok3, hr123⟩ := ok_b29
      obtain ⟨hc3, hd3, hr3⟩ := blkR g hc2 hm3 hok3
      refine at30 hp fd (next_pc' b29_next hpc3)
        ⟨hM2.lp.keep hc3 fun r h ↦ hr3 r (by revert r h; native_decide), (hr3 .r14 rfl).trans hM2.r14,
          (hr3 .r13 rfl).trans hM2.r13, hM2.out.keepMem hd3⟩
        ((hr3 .rdi rfl).trans ((hr2 .rdi rfl).trans hrdi)) ?_
      rw [show reg st3.data .r12 = _ from hm3.regs .r12 _ hr123, leafWord_zero hz1]
      rfl
    · simp only [hz1, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd2
      exact at37 hp fd (next_pc' b36_next hcnd2) hM2 ((hr2 .rdi rfl).trans hrdi) (by omega)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    have hz' : rows.zeros ≤ i := by omega
    -- `b32`: word `i` within the row.
    refine exec_at (infix_of b32_in_code (by simp [b32]) hp) exit_b32 (wf0 g hc1.frame) nofun
      (next_pc' b31_next hcnd) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
    obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 ok_b32
    have hrbx : reg st1.data .rbx = BitVec.ofNat 64 (8 * (i - rows.zeros)) := by
      rw [hlp1.rbx]; exact rbx_eq hz' (by omega)
    have hcnd2 := pc_cond hpc2 (b := false) (by
      show (CmpOp.apply .ult .W64 (reg st1.data .r9) (reg st1.data .rbx) ||
        CmpOp.apply .eq .W64 (reg st1.data .r9) (reg st1.data .rbx)) = _
      rw [hrbx, hlp1.bd.r9, ult_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd2
    -- `b33`: word `i`, the row's.
    have hlp2 : Lp rows m0 P k i st2.data := hlp1.keep hc2 fun r _ ↦ hr2 r rfl
    obtain ⟨hmw, hnww, hapw, hapo, hww⟩ := rowW fd hc2 (j := i - rows.zeros)
      (show i - rows.zeros < rows.row by omega)
    obtain ⟨hmo, hnw, hap⟩ := outW g hc2 (o := 8 * i) (sz := 16) (by omega) (by omega)
    have hwf := wf2 g hc2.frame hmo hnw hap hmw hnww hapw
      (apart_row_out g (by omega) (by omega) hapo)
    have hm : Match (frameEnv m0 st2.data 40 [(off (reg m0 .rdx) (8 * i), 16),
        (off P (start rows k + 8 * (i - rows.zeros)), 8)]) copyS st2.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hc2.frame.rsp_eval, known_ptr rfl ((hr2 .r14 rfl).trans hr14), trivial⟩ trivial trivial
        ⟨by
          show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st2.data .r15)
            (BinOp.apply .mul .W64 (reg st2.data .rdi) (BitVec.ofNat 64 8)))
            (BitVec.ofNat 64 18446744073709551608) =
            off P (start rows k + 8 * (i - rows.zeros)) + BitVec.ofInt 64 0
          rw [hlp2.r15, hr2 .rdi rfl, hrdi, fd.stop_eq, add64, add64, mul64,
            a33_eq P _ _ _ _ (i - rows.zeros) (by omega)]
          exact (BitVec.add_zero _).symm, trivial⟩
    refine exec_at (infix_of b33_in_code (by simp [b33]) hp) exit_b33 hwf nofun
      (next_pc' b32_next hcnd2) hm fun st3 hm3 hpc3 => ?_
    obtain ⟨⟨hmid, hws, hkr⟩, hw, -, hr133⟩ := ok_b33
    obtain ⟨hc3, hs⟩ := blkW hc2 hwf hm3 hmid (by omega) (by omega) hws
    have hr3 : ∀ r, [Reg64.r12, .r13].contains r = false → reg st3.data r = reg st2.data r :=
      fun r h ↦ keep_reg hm hm3 (hkr r (mem_allRegs r) h) (copyS_some r (mem_allRegs r))
    have hx : NativeRustcVm.WordAt st3.data.dmem (off (reg m0 .rdx) (8 * i)) (rows.leafWord k i) := by
      have := wordAt_write hm3 (r := 1) (o := 0) rfl (by omega) fun t ht ↦ by
        rw [Nat.zero_add]; exact hw t ht
      rw [off_zero] at this
      convert this using 2
      rw [leafWord_row fd.hk fd.hlen hz' (by omega)]
      exact (load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)).symm
    have hO3 : Out rows m0 k (i + 1) st3.data := fun j hj ↦ by
      rcases Nat.lt_or_ge j i with hj1 | hj1
      · exact wordKeep g (o := 8 * i) (sz := 16) (lo := 0) (hi := 8) (by omega) (by omega)
          (by omega) hs (by rw [hd2]; exact hO1 j hj1)
      · obtain rfl : j = i := by omega
        exact hx
    have hrdi2 : reg st2.data .rdi = BitVec.ofNat 64 i := (hr2 .rdi rfl).trans hrdi
    have hr133' : reg st3.data .r13 = BitVec.ofNat 64 (i + 1) := by
      rw [show reg st3.data .r13 = _ from hm3.regs .r13 _ hr133]
      show BinOp.apply .add .W64 (reg st2.data .rdi) (BitVec.ofNat 64 1) = _
      rw [hrdi2, add_ofNat]
    have hcnd3 := pc_cond hpc3 (b := false) (by
      show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (reg st2.data .rdi) (BitVec.ofNat 64 1))
        (reg st2.data .r10) = _
      rw [hrdi2, add_ofNat, hlp2.bd.r10, ult_ofNat (by omega) (by omega)]
      simp only [decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd3
    -- `b34`: on to `b37`.
    refine exec_at (infix_of b34_in_code (by simp [b34]) hp) exit_b34 (wf0 g hc3.frame) nofun
      (next_pc' b33_next hcnd3) (match_reg hc3.frame) fun st4 hm4 hpc4 => ?_
    obtain ⟨hc4, hd4, hr4⟩ := blkR g hc3 hm4 ok_b34
    simp only [PcOk] at hpc4
    refine at37 hp fd (hpc4.trans (hp.label label_29_at))
      ⟨(hlp2.keep hc3 fun r h ↦ hr3 r (by revert r h; native_decide)).keep hc4 fun r _ ↦ hr4 r rfl,
        (hr4 .r14 rfl).trans ((hr3 .r14 rfl).trans ((hr2 .r14 rfl).trans hr14)),
        (hr4 .r13 rfl).trans hr133', hO3.keepMem hd4⟩
      ((hr4 .rdi rfl).trans ((hr3 .rdi rfl).trans hrdi2)) (by omega)

/-- **The loop** from its head `b31` at `i`. -/
theorem loop31 (hp : Placed code c) (fd : Fd a q rows m0 P k) :
    ∀ (i : Nat) {st : MachineState}, st.pc = Host.addrOf (c + b31Offset) →
      L24 rows m0 P k i st.data → Eventually (step1 Host.exe) (Goal rows m0) st := by
  intro i st hpc hL
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (c + b31Offset) ∧
    ∃ i, evenW rows - i = n ∧ L24 rows m0 P k i st.data) (fun n st ⟨hpc, i, hin, hL⟩ ↦ ?_)
    ⟨hpc, i, rfl, hL⟩
  refine Eventually.mono (turn31 hp fd hpc hL) fun st' h ↦ ?_
  rcases h with h | ⟨hpc', hL'⟩
  · exact Or.inl h
  · have := hL.lp.hi
    exact Or.inr ⟨evenW rows - (i + 2), by omega, hpc', i + 2, rfl, hL'⟩

end

end NativeRustcVmX64.Sumcheck.RowsLeaf
