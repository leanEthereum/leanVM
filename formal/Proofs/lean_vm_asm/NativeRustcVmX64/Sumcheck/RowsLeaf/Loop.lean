module

public import NativeRustcVmX64.Sumcheck.RowsLeaf.Tail

/-!
# `Rows::leaf` on x86-64: the copy, two words a turn

The loop's head `b29` (`L29 i`: words `0` to `i - 1` written, `i` even, `i + 2 ≤ E`, `E` the
width rounded down to even): `b30` copies word `i`, `b27` reads word `i + 1`, `b28` stores it and
goes on to `i + 2`, or leaves the loop at `b38`. There an even width returns, an odd one writes its
last word (`b39`, `tail41`).
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.RowsLeaf
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

public section

theorem even_and {W : Nat} (h : W ≤ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 W) (BitVec.ofNat 64 18446744073709551614) =
      BitVec.ofNat 64 (W - W % 2) := by
  interval_cases W <;> decide

theorem bit3 {W : Nat} (h1 : 1 ≤ W) (h : W ≤ 64) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (8 * W - 8)) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 0)) = decide (W % 2 = 0) := by
  interval_cases W <;> decide

section
variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)
  (P : BitVec 64) (k : Nat)

@[expose] public section

/-- The width rounded down to even: the words the loop writes. -/
abbrev evenW : Nat := rows.width - rows.width % 2

/-- What the loop keeps: its registers. -/
structure Bd (d : MachineData) : Prop where
  cm : Cm m0 d
  rax : reg d .rax = BitVec.ofNat 64 1
  rcx : reg d .rcx = BitVec.ofNat 64 rows.width
  rdx : reg d .rdx = BitVec.ofNat 64 (stop rows k)
  rsi : reg d .rsi = BitVec.ofNat 64 (8 * rows.width)
  rdi : reg d .rdi = reg m0 .rdx
  r8 : reg d .r8 = BitVec.ofNat 64 (8 * rows.width - 8)
  r9 : reg d .r9 = P
  r10 : reg d .r10 = BitVec.ofNat 64 (evenW rows)
  rbx : reg d .rbx = off P (start rows k + 8)

/-- **The loop's head** `b29`: R15 = `8 i`, R11 = `i`, words below `i` written. -/
structure L29 (i : Nat) (d : MachineData) : Prop where
  bd : Bd rows m0 P k d
  r15 : reg d .r15 = BitVec.ofNat 64 (8 * i)
  r11 : reg d .r11 = BitVec.ofNat 64 i
  hi : i + 2 ≤ evenW rows
  par : i % 2 = 0
  out : Out rows m0 k i d

end

end

variable {a q rows m0} {P : BitVec 64} {k : Nat}

theorem Bd.keep {d d' : MachineData} (h : Bd rows m0 P k d) (hc : Cm m0 d')
    (hr : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .rbx], reg d' r = reg d r) :
    Bd rows m0 P k d' :=
  ⟨hc, (hr .rax (by simp)).trans h.rax, (hr .rcx (by simp)).trans h.rcx,
    (hr .rdx (by simp)).trans h.rdx, (hr .rsi (by simp)).trans h.rsi,
    (hr .rdi (by simp)).trans h.rdi, (hr .r8 (by simp)).trans h.r8,
    (hr .r9 (by simp)).trans h.r9, (hr .r10 (by simp)).trans h.r10,
    (hr .rbx (by simp)).trans h.rbx⟩

theorem off_mk (x : BitVec 64) (n : Nat) : x + BitVec.ofNat 64 n = off x n := rfl

variable [Host] {c : Nat}

omit [Host] in
theorem copyS_some : ∀ r ∈ allRegs, (copyS.reg r).isSome := by decide
omit [Host] in
theorem nextS_some : ∀ r ∈ allRegs, (nextS.reg r).isSome := by decide
omit [Host] in
theorem storeS_some : ∀ r ∈ allRegs, (storeS.reg r).isSome := by decide

/-- **After the loop** (`b38`): the words below `E` written; an odd width writes the last. -/
theorem fin38 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b38Offset)) (hb : Bd rows m0 P k st.data)
    (h2 : 2 ≤ rows.width) (hr14 : reg st.data .r14 = BitVec.ofNat 64 (8 * (evenW rows - 2)))
    (hr11 : reg st.data .r11 = BitVec.ofNat 64 (evenW rows))
    (hO : Out rows m0 k (evenW rows) st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : rows.width ≤ 64 := fd.hW
  have g := fd.g
  have hE : evenW rows = rows.width - rows.width % 2 := rfl
  refine exec_at (infix_of b38_in_code (by simp [b38]) hp) exit_b38 (wf0 g hb.cm.frame) nofun hpc
    (match_reg hb.cm.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hb.cm hm1 ok_b38
  have hcnd := pc_cond hpc1 (b := decide (rows.width % 2 = 0)) (by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r8) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 0)) = _
    rw [hb.r8]
    exact bit3 (by omega) hW)
  by_cases hev : rows.width % 2 = 0
  · simp only [hev, decide_true, ↓reduceIte] at hcnd
    refine done45 hp fd (hcnd.trans (hp.label label_40_at)) hc1 ((hr1 .rax rfl).trans hb.rax)
      ((hr1 .rcx rfl).trans hb.rcx) fun j hj ↦ ?_
    rw [hd1]
    exact hO j (by omega)
  · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b39_in_code (by simp [b39]) hp) exit_b39 (wf0 g hc1.frame) nofun
      (next_pc' b38_next hcnd) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hrdi2⟩ := ok_b39
    obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 hok2
    have hrdi2' : reg st2.data .rdi = off (reg m0 .rdx) (8 * evenW rows) := by
      rw [show reg st2.data .rdi = _ from hm2.regs .rdi _ hrdi2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        (BinOp.apply .add .W64 (reg st1.data .r14) (reg st1.data .rdi)) = _
      rw [(hr1 .r14 rfl).trans hr14, (hr1 .rdi rfl).trans hb.rdi, add64, add64, BitVec.add_comm
        (BitVec.ofNat 64 (8 * (evenW rows - 2))), BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 8 * (evenW rows - 2) + 16 = 8 * evenW rows by omega]
    simp only [PcOk] at hpc2
    refine tail41 hp fd (t := evenW rows) (hpc2.trans (hp.label label_36_at)) hc2
      ((hr2 .rax rfl).trans ((hr1 .rax rfl).trans hb.rax))
      ((hr2 .rcx rfl).trans ((hr1 .rcx rfl).trans hb.rcx))
      ((hr2 .rsi rfl).trans ((hr1 .rsi rfl).trans hb.rsi))
      ((hr2 .r9 rfl).trans ((hr1 .r9 rfl).trans hb.r9))
      ((hr2 .rdx rfl).trans ((hr1 .rdx rfl).trans hb.rdx)) (by omega) hrdi2'
      ((hr2 .r11 rfl).trans ((hr1 .r11 rfl).trans hr11)) fun j hj ↦ by rw [hd2, hd1]; exact hO j hj

/-- **The loop**, from `b29` at `i`. -/
theorem loop29 (hp : Placed code c) (fd : Fd a q rows m0 P k) :
    ∀ (i : Nat) {st : MachineState}, st.pc = Host.addrOf (c + b29Offset) →
      L29 rows m0 P k i st.data → Eventually (step1 Host.exe) (Goal rows m0) st := by
  intro i st hpc hl
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (c + b29Offset) ∧
    ∃ i, rows.width - i = n ∧ L29 rows m0 P k i st.data) (fun n st ⟨hpc, i, hin, hl⟩ ↦ ?_)
    ⟨hpc, i, rfl, hl⟩
  have hW : rows.width ≤ 64 := fd.hW
  have g := fd.g
  have hE : evenW rows = rows.width - rows.width % 2 := rfl
  have hi := hl.hi
  have hpar := hl.par
  have hb := hl.bd
  have hiW : i + 2 ≤ rows.width := by omega
  -- `b29`: R14 = `8 i`, within the leaf.
  refine exec_at (infix_of b29_in_code (by simp [b29]) hp) exit_b29 (wf0 g hb.cm.frame) nofun hpc
    (match_reg hb.cm.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hok1, hr141⟩ := ok_b29
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hb.cm hm1 hok1
  have hb1 : Bd rows m0 P k st1.data := hb.keep hc1 fun r h ↦ hr1 r (by revert r h; decide)
  have hr141' : reg st1.data .r14 = BitVec.ofNat 64 (8 * i) :=
    (show reg st1.data .r14 = _ from hm1.regs .r14 _ hr141).trans hl.r15
  have hr111 : reg st1.data .r11 = BitVec.ofNat 64 i := (hr1 .r11 rfl).trans hl.r11
  have hO1 : Out rows m0 k i st1.data := fun j hj ↦ by rw [hd1]; exact hl.out j hj
  have hcnd1 := pc_cond hpc1 (b := false) (by
    show (CmpOp.apply .ult .W64 (reg st.data .rsi) (reg st.data .r15) ||
      CmpOp.apply .eq .W64 (reg st.data .rsi) (reg st.data .r15)) = _
    rw [hb.rsi, hl.r15, ult_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd1
  -- `b30`: word `i`.
  obtain ⟨hmw, hnww, hapw, haow, hww⟩ := rowW fd hc1 (j := i) (by omega)
  obtain ⟨hmo, hnw, hap⟩ := outW g hc1 (o := 8 * i) (sz := 8) (by omega) (by omega)
  have hwf2 := wf2 g hc1.frame hmo hnw hap hmw hnww hapw
    (apart_row_out g (by omega) (by omega) haow)
  have hm2 : Match (frameEnv m0 st1.data 24
      [(off (reg m0 .rdx) (8 * i), 8), (off P (start rows k + 8 * i), 8)]) copyS st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hc1.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st1.data .rdi) (reg st1.data .r14) =
          off (reg m0 .rdx) (8 * i) + BitVec.ofInt 64 0
        rw [hb1.rdi, hr141', add64]
        exact (BitVec.add_zero _).symm, by
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st1.data .rbx) (reg st1.data .r14))
          (BitVec.ofNat 64 18446744073709551608) =
          off P (start rows k + 8 * i) + BitVec.ofInt 64 0
        rw [hb1.rbx, hr141', add64, add64,
          show BitVec.ofNat 64 18446744073709551608 = -(BitVec.ofNat 64 8) by decide,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [off, BitVec.ofNat_add]
        ring, trivial⟩
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) exit_b30 hwf2 nofun
    (next_pc' b29_next hcnd1) hm2 fun st2 hm2' hpc2 => ?_
  obtain ⟨⟨hmid2, hws2, hkr2⟩, hw2, hr152⟩ := ok_b30
  obtain ⟨hc2, hs2⟩ := blkW hc1 hwf2 hm2' hmid2 (by omega) le_rfl hws2
  have hwi : NativeRustcVm.WordAt st2.data.dmem (off (reg m0 .rdx) (8 * i)) (rows.leafWord k i) := by
    have := wordAt_write hm2' (r := 1) (o := 0) rfl (by omega) fun t ht ↦ by
      rw [Nat.zero_add]; exact hw2 t ht
    rw [off_zero] at this
    convert this using 2
    symm
    exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)
  have hk2 : ∀ r, [Reg64.r15].contains r = false → reg st2.data r = reg st1.data r :=
    fun r h ↦ keep_reg hm2 hm2' (hkr2 r (mem_allRegs r) h) (copyS_some r (mem_allRegs r))
  have hb2 : Bd rows m0 P k st2.data := hb1.keep hc2 fun r h ↦ hk2 r (by revert r h; decide)
  have hr142 : reg st2.data .r14 = BitVec.ofNat 64 (8 * i) := (hk2 .r14 rfl).trans hr141'
  have hr112 : reg st2.data .r11 = BitVec.ofNat 64 i := (hk2 .r11 rfl).trans hr111
  have hO2 : Out rows m0 k (i + 1) st2.data := fun j hj ↦ by
    rcases Nat.lt_or_ge j i with h | h
    · exact Out.keep g hO1 le_rfl (by omega) rfl hs2 j h
    · obtain rfl : j = i := by omega
      exact hwi
  have hcnd2 := pc_cond hpc2 (b := true) (by
    show ((!CmpOp.apply .ult .W64 (reg st1.data .rsi)
        (BinOp.apply .add .W64 (reg st1.data .r14) (BitVec.ofNat 64 8))) &&
      !CmpOp.apply .eq .W64 (reg st1.data .rsi)
        (BinOp.apply .add .W64 (reg st1.data .r14) (BitVec.ofNat 64 8))) = _
    rw [hb1.rsi, hr141', add_ofNat, ult_ofNat (by omega) (by omega),
      beq_ofNat (by omega) (by omega)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega)
  simp only [↓reduceIte] at hcnd2
  -- `b27`: word `i + 1` read.
  obtain ⟨hmw', hnww', hapw', haow', hww'⟩ := rowW fd hc2 (j := i + 1) (by omega)
  have hwf3 := wf1 g hc2.frame hmw' hnww' hapw'
  have hm3 : Match (frameEnv m0 st2.data 24 [(off P (start rows k + 8 * (i + 1)), 8)]) nextS
      st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc2.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st2.data .rbx) (reg st2.data .r14) =
          off P (start rows k + 8 * (i + 1)) + BitVec.ofInt 64 0
        rw [hb2.rbx, hr142, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [off, Nat.mul_add, BitVec.ofNat_add]
        ring, trivial⟩
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) exit_b27 hwf3 nofun
    (hcnd2.trans (hp.label label_32_at)) hm3 fun st3 hm3' hpc3 => ?_
  obtain ⟨hmid3, hmem3, hr153, hk3⟩ := ok_b27
  obtain ⟨hc3, hd3, hr3⟩ := blk (rs := [.r15]) hc2 hwf3 hm3 hm3' hmid3 hmem3 nextS_some hk3
  have hb3 : Bd rows m0 P k st3.data := hb2.keep hc3 fun r h ↦ hr3 r (by revert r h; decide)
  have hr153' : reg st3.data .r15 = (rows.leafWord k (i + 1)).toBitVec := by
    rw [show reg st3.data .r15 = _ from hm3'.regs .r15 _ hr153]
    exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww')
  have hr143 : reg st3.data .r14 = BitVec.ofNat 64 (8 * i) := (hr3 .r14 rfl).trans hr142
  have hr113 : reg st3.data .r11 = BitVec.ofNat 64 i := (hr3 .r11 rfl).trans hr112
  -- `b28`: word `i + 1` stored, on to `i + 2`.
  obtain ⟨hmo', hnw', hap'⟩ := outW g hc3 (o := 8 * (i + 1)) (sz := 8) (by omega) (by omega)
  have hwf4 := wf1 g hc3.frame hmo' hnw' hap'
  have hm4 : Match (frameEnv m0 st3.data 24 [(off (reg m0 .rdx) (8 * (i + 1)), 8)]) storeS
      st3.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc3.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st3.data .rdi) (reg st3.data .r14))
          (BitVec.ofNat 64 8) = off (reg m0 .rdx) (8 * (i + 1)) + BitVec.ofInt 64 0
        rw [hb3.rdi, hr143, add64, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [off, Nat.mul_add, BitVec.ofNat_add]
        ac_rfl, trivial⟩
  refine exec_at (infix_of b28_in_code (by simp [b28]) hp) exit_b28 hwf4 nofun
    (next_pc' b27_next hpc3) hm4 fun st4 hm4' hpc4 => ?_
  obtain ⟨⟨hmid4, hws4, hkr4⟩, hw4, hr114, hr154⟩ := ok_b28
  obtain ⟨hc4, hs4⟩ := blkW hc3 hwf4 hm4' hmid4 (by omega) le_rfl hws4
  have hwj : NativeRustcVm.WordAt st4.data.dmem (off (reg m0 .rdx) (8 * (i + 1)))
      (rows.leafWord k (i + 1)) := by
    have := wordAt_write hm4' (r := 1) (o := 0) rfl (by omega) fun t ht ↦ by
      rw [Nat.zero_add]; exact hw4 t ht
    rw [off_zero] at this
    convert this using 2
    exact hr153'.symm
  have hk4 : ∀ r, [Reg64.r11, .r15].contains r = false → reg st4.data r = reg st3.data r :=
    fun r h ↦ keep_reg hm4 hm4' (hkr4 r (mem_allRegs r) h) (storeS_some r (mem_allRegs r))
  have hb4 : Bd rows m0 P k st4.data := hb3.keep hc4 fun r h ↦ hk4 r (by revert r h; decide)
  have hr144 : reg st4.data .r14 = BitVec.ofNat 64 (8 * i) := (hk4 .r14 rfl).trans hr143
  have hr114' : reg st4.data .r11 = BitVec.ofNat 64 (i + 2) := by
    rw [show reg st4.data .r11 = _ from hm4'.regs .r11 _ hr114]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st3.data .r11) = _
    rw [hr113, add_ofNat, Nat.add_comm]
  have hr154' : reg st4.data .r15 = BitVec.ofNat 64 (8 * (i + 2)) := by
    rw [show reg st4.data .r15 = _ from hm4'.regs .r15 _ hr154]
    show BinOp.apply .add .W64 (reg st3.data .r14) (BitVec.ofNat 64 16) = _
    rw [hr143, add_ofNat, Nat.mul_add]
  have hO4 : Out rows m0 k (i + 2) st4.data := fun j hj ↦ by
    rcases Nat.lt_or_ge j (i + 1) with h | h
    · exact Out.keep g (i := i + 1) (d := st3.data)
        (fun j hj ↦ by rw [hd3]; exact hO2 j hj) le_rfl (by omega) rfl hs4 j h
    · obtain rfl : j = i + 1 := by omega
      exact hwj
  have hcnd4 := pc_cond hpc4 (b := decide (evenW rows = i + 2)) (by
    show CmpOp.apply .eq .W64 (reg st3.data .r10)
      (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st3.data .r11)) = _
    rw [hb3.r10, hr113, add_ofNat, beq_ofNat (by omega) (by omega), Nat.add_comm 2])
  by_cases hlast : evenW rows = i + 2
  · simp only [hlast, decide_true, ↓reduceIte] at hcnd4
    refine Eventually.mono (fin38 hp fd (hcnd4.trans (hp.label label_34_at)) hb4 (by omega)
      (hr144.trans (by rw [hlast, Nat.add_sub_cancel])) (hr114'.trans (by rw [hlast]))
      (by rw [hlast]; exact hO4)) fun _ h ↦ Or.inl h
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd4
    refine .done _ (Or.inr ⟨rows.width - (i + 2), by omega, next_pc' b28_next hcnd4, i + 2, rfl,
      hb4, hr154', hr114', by omega, by omega, hO4⟩)

end

end NativeRustcVmX64.Sumcheck.RowsLeaf
