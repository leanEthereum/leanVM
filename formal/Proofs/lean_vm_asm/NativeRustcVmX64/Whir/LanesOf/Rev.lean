module

public import NativeRustcVmX64.Whir.LanesOf.Basic

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LanesOf
open NativeRustcVmX64.Transcript (frameEnv)
open NativeRustcVmX64.Whir.Leaf (add64 mul64 ofInt_ofNat)

public section

variable [Host] {k : Nat}

private theorem return_rev (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hb : Body m0 (revL m0) (lenOf m0) st)
    (hdx : reg st .rdx = reg m0 .rdx) {b : List Directive} {j : Nat}
    (hi : b.IsInfixAt code j) (hn : b ≠ []) {S : SState} (hr : exec b bodyS = some (S, .ret (.load 0 8 8)))
    (he : Transcript.EpiOk 8 slots S = true ∧ S.mem = []) (ha : S.reg .rax = some (.reg .rdx)) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + j)⟩ := by
  obtain ⟨hs, hl⟩ := lanes_rev h0
  exact done hp hpre hb hs hl hi hn hr he fun d hm ↦ congrArg BitVec.toNat ((hm.regs .rax _ ha).trans hdx)

omit [Host] in
/-- Compare two offsets of the same pointer without assuming the base is small. -/
private theorem ptr_eq (x : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    ((x + BitVec.ofNat 64 i) == (x + BitVec.ofNat 64 j)) = decide (i = j) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hb : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
      have := congrArg (fun y ↦ y - x) h
      simpa only [BitVec.add_comm x, BitVec.add_sub_cancel] using this
    simpa only [toNat_ofNat_lt hi, toNat_ofNat_lt hj] using congrArg BitVec.toNat hb
  · rintro rfl; rfl

omit [Host] in
private theorem add_neg (x : BitVec 64) {d : Nat} (hd : d ≤ 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - d) + x = x - BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
private theorem mul_off (x n : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 n = BitVec.ofNat 64 (x * n) := by
  rw [BitVec.ofNat_mul]

omit [Host] in
private theorem times24 (n : Nat) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) 2#64)) 8#64 = BitVec.ofNat 64 (24 * n) := by
  rw [mul64, add64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

private structure Quad (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 (revL m0) i st
  left : i + 4 ≤ lenOf m0
  rem : i % 4 = lenOf m0 % 4
  rax : reg st .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 4))
  rdi : reg st .rdi = outOf m0 + BitVec.ofNat 64 (24 * i)
  rcx : reg st .rcx = outOf m0 + BitVec.ofNat 64 (24 * lenOf m0)
  rsi : reg st .rsi = rowOf m0
  rdx : reg st .rdx = reg m0 .rdx

private theorem quad_step (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) {i : Nat} (hI : Quad m0 i st) :
    Eventually (step1 Host.exe) (fun s ↦ Post m0 s ∨ Quad m0 (i + 4) s.data ∧
      s.pc = Host.addrOf (k + b18Offset)) ⟨st, Host.addrOf (k + b18Offset)⟩ := by
  have hlen := pre_len hpre
  have hi := hI.left
  have hrem := hI.rem
  have hwf : (window m0 st (lenOf m0 - i - 4) i 4 8).WF :=
    wf3 hpre hI.body.fr.kept (by omega) (by omega) (by native_decide) (by native_decide)
  have hm : Match (window m0 st (lenOf m0 - i - 4) i 4 8) quadS st :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hI.body.fr.rsp_eval, by
        show reg st .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 4)) + 0#64
        rw [BitVec.add_zero]; exact hI.rax, by
        show reg st .rdi = outOf m0 + BitVec.ofNat 64 (24 * i) + 0#64
        rw [BitVec.add_zero]; exact hI.rdi, trivial⟩ trivial trivial trivial
  refine exec_then (inf hp b18_in_code (by simp [b18])) run_b18 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := reverse_body hpre hI.body hi hwf hm1 (after_eq run_b18 ▸ win_b18)
  have hax1 : reg st1.data .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 4)) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change (rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 4))) + 0#64 = _
    exact BitVec.add_zero _
  have hdi1 : reg st1.data .rdi = outOf m0 + BitVec.ofNat 64 (24 * (i + 4)) := by
    refine (hm1.regs .rdi _ rfl).trans ?_
    change outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 96 = _
    rw [addr_add, show 24 * i + 96 = 24 * (i + 4) by omega]
  have hcx1 := (hm1.regs .rcx _ rfl).trans hI.rcx
  have hsi1 : reg st1.data .rsi = rowOf m0 := (hm1.regs .rsi _ rfl).trans hI.rsi
  have hdx1 := (hm1.regs .rdx _ rfl).trans hI.rdx
  simp only [PcOk, Arrays.eval_cmp_eq, Arrays.eval_reg, Env.ofMachine_regs] at hpc1
  change st1.pc = (if ((outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 96) == reg st .rcx) = true then _ else _) at hpc1
  rw [addr_add, hI.rcx, show 24 * i + 96 = 24 * (i + 4) by omega, ptr_eq _ (by omega) (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases hlast : i + 4 = lenOf m0
  · rw [hlast] at hb1
    have hpc20 := (hT (decide_eq_true (by omega))).trans (hp.label label_21_at)
    exact (continueAt hpc20 (return_rev hp hpre h0 hb1 hdx1 b20_in_code (by simp [b20])
      run_b20 (after_eq run_b20 ▸ epi_b20) rfl)).mono fun _ h ↦ .inl h
  · have hpc19 : st1.pc = Host.addrOf (k + b19Offset) := hF (by simp [show 24 * (i + 4) ≠ 24 * lenOf m0 by omega])
    have hwf1 := wf1 (st := st1.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb1.fr.kept
    refine exec_at (inf hp b19_in_code (by simp [b19])) run_b19 hwf1 (by intro l h; cases h) hpc19 hb1.match_body
      fun st2 hm2 hpc2 ↦ ?_
    have hb2 := hb1.keep hpre hm2 (after_eq run_b19 ▸ mid_b19)
    have hnext : i + 4 + 4 ≤ lenOf m0 := by omega
    have hax2 : reg st2.data .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - (i + 4) - 4)) := by
      refine (hm2.regs .rax _ rfl).trans ?_
      change BinOp.apply .add .W64 (reg st1.data .rax) 18446744073709551584#64 = _
      rw [add64, BitVec.add_comm, show (18446744073709551584#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl,
        add_neg _ (d := 32) (by native_decide), hax1, add_sub_offset _ (by omega)]
      congr 2
      omega
    simp only [PcOk, Arrays.eval_not, Arrays.eval_cmp_eq, Arrays.eval_reg, Env.ofMachine_regs] at hpc2
    change st2.pc = (if (!(reg st1.data .rax == reg st1.data .rsi)) = true then _ else _) at hpc2
    have hcmp : (rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 4)) == rowOf m0) =
        decide (8 * (lenOf m0 - i - 4) = 0) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        ptr_eq (rowOf m0) (i := 8 * (lenOf m0 - i - 4)) (j := 0) (by omega) (by native_decide)
    rw [hax1, hsi1, hcmp] at hpc2
    obtain ⟨hT2, _⟩ := Arrays.pc_cond hpc2
    exact .done _ (.inr ⟨⟨hb2, hnext, by omega, hax2, (hm2.regs .rdi _ rfl).trans hdi1,
      (hm2.regs .rcx _ rfl).trans hcx1, (hm2.regs .rsi _ rfl).trans hsi1, (hm2.regs .rdx _ rfl).trans hdx1⟩,
      (hT2 (by simp [show 8 * (lenOf m0 - i - 4) ≠ 0 by omega])).trans (hp.label label_18_at)⟩)

private theorem quad_start (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (h4 : 4 ≤ lenOf m0)
    (hb : Body m0 (revL m0) (lenOf m0 % 4) st)
    (hax : reg st .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - lenOf m0 % 4)))
    (hdi : reg st .rdi = outOf m0 + BitVec.ofNat 64 (24 * (lenOf m0 % 4)))
    (hcx : reg st .rcx = outOf m0) (hsi : reg st .rsi = rowOf m0) (hdx : reg st .rdx = reg m0 .rdx) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b17Offset)⟩ := by
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b17_in_code (by simp [b17])) run_b17 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b17 ▸ mid_b17)
  have hax1 : reg st1.data .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - lenOf m0 % 4 - 4)) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change BinOp.apply .add .W64 18446744073709551584#64 (reg st .rax) = _
    rw [add64, show (18446744073709551584#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl,
        add_neg _ (d := 32) (by native_decide), hax, add_sub_offset _ (by omega)]
    congr 2
    omega
  have hcx1 : reg st1.data .rcx = outOf m0 + BitVec.ofNat 64 (24 * lenOf m0) := by
    refine (hm1.regs .rcx _ rfl).trans ?_
    change BinOp.apply .add .W64 (reg st .rcx) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (reg st .rdx) (BinOp.apply .mul .W64 (reg st .rdx) 2#64)) 8#64) = _
    rw [add64, hcx, hdx, reg_nat m0 .rdx, times24]
  have hI : Quad m0 (lenOf m0 % 4) st1.data :=
    ⟨hb1, by omega, Nat.mod_mod _ _, hax1, (hm1.regs .rdi _ rfl).trans hdi, hcx1,
      (hm1.regs .rsi _ rfl).trans hsi, (hm1.regs .rdx _ rfl).trans hdx⟩
  exact continueAt hpc1 (Sym.loop (tr := step1 Host.exe) (Q := Post m0)
    (fun n s ↦ ∃ i, n = lenOf m0 - i ∧ s.pc = Host.addrOf (k + b18Offset) ∧ Quad m0 i s.data)
    (fun n s ⟨i, hn, hpc, hI⟩ ↦ by
      obtain ⟨d, pc⟩ := s
      change pc = _ at hpc
      subst pc
      have hi := hI.left
      refine (quad_step hp hpre h0 hI).mono fun s' h' ↦ ?_
      rcases h' with hd | ⟨hI', hpc'⟩
      · exact .inl hd
      · exact .inr ⟨_, by omega, i + 4, rfl, hpc', hI'⟩)
    (n := lenOf m0 - lenOf m0 % 4) ⟨lenOf m0 % 4, rfl, rfl, hI⟩)

private structure Short (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 (revL m0) i st
  left : i < lenOf m0 % 4
  rax : reg st .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i))
  rdi : reg st .rdi = outOf m0 + BitVec.ofNat 64 (24 * i)
  r9 : reg st .r9 = BitVec.ofNat 64 (24 * (lenOf m0 % 4 - i))
  r8 : reg st .r8 = BitVec.ofNat 64 (8 * (lenOf m0 - 1))
  rcx : reg st .rcx = outOf m0
  rsi : reg st .rsi = rowOf m0
  rdx : reg st .rdx = reg m0 .rdx

private theorem short_finish (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hb : Body m0 (revL m0) (lenOf m0 % 4) st)
    (hax : reg st .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - lenOf m0 % 4)))
    (hdi : reg st .rdi = outOf m0 + BitVec.ofNat 64 (24 * (lenOf m0 % 4)))
    (h8 : reg st .r8 = BitVec.ofNat 64 (8 * (lenOf m0 - 1)))
    (hcx : reg st .rcx = outOf m0) (hsi : reg st .rsi = rowOf m0) (hdx : reg st .rdx = reg m0 .rdx) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b8Offset)⟩ := by
  have hlen := pre_len hpre
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b8_in_code (by simp [b8])) run_b8 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b8 ▸ mid_b8)
  have hdx1 : reg st1.data .rdx = reg m0 .rdx := (hm1.regs .rdx _ rfl).trans hdx
  simp only [PcOk] at hpc1
  change st1.pc = (if (!(reg st .r8).ult 24#64) = true then _ else _) at hpc1
  rw [h8, ult_lit _ (by native_decide), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases h4 : 4 ≤ lenOf m0
  · have hpc17 := (hT (by simp [show ¬8 * (lenOf m0 - 1) < 24 by omega])).trans (hp.label label_17_at)
    exact continueAt hpc17 (quad_start hp hpre h0 h4 hb1 ((hm1.regs .rax _ rfl).trans hax)
      ((hm1.regs .rdi _ rfl).trans hdi) ((hm1.regs .rcx _ rfl).trans hcx)
      ((hm1.regs .rsi _ rfl).trans hsi) hdx1)
  · have heq : lenOf m0 % 4 = lenOf m0 := by omega
    rw [heq] at hb1
    have hpc9 : st1.pc = Host.addrOf (k + b9Offset) :=
      hF (by simp [show 8 * (lenOf m0 - 1) < 24 by omega])
    exact continueAt hpc9 (return_rev hp hpre h0 (st := st1.data) hb1 hdx1
      (b := b9) b9_in_code (by simp [b9]) run_b9 (after_eq run_b9 ▸ epi_b9) rfl)

private theorem short_step (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) {i : Nat} (hI : Short m0 i st) :
    Eventually (step1 Host.exe) (fun s ↦ Post m0 s ∨ Short m0 (i + 1) s.data ∧
      s.pc = Host.addrOf (k + b7Offset)) ⟨st, Host.addrOf (k + b7Offset)⟩ := by
  have hlen := pre_len hpre
  have hi := hI.left
  have hwf : (window m0 st (lenOf m0 - i - 1) i 1 8).WF :=
    wf3 hpre hI.body.fr.kept (by omega) (by omega) (by native_decide) (by native_decide)
  have hm : Match (window m0 st (lenOf m0 - i - 1) i 1 8) revS st := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hI.body.fr.rsp_eval, ?_, by
        show reg st .rdi = outOf m0 + BitVec.ofNat 64 (24 * i) + 0#64
        rw [BitVec.add_zero]; exact hI.rdi, trivial⟩ trivial trivial trivial
    show reg st .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 1)) + BitVec.ofInt 64 8
    rw [hI.rax, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
    congr 2
    omega
  refine exec_then (inf hp b7_in_code (by simp [b7])) run_b7 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := reverse_body hpre hI.body (by omega : i + 1 ≤ lenOf m0) hwf hm1 (after_eq run_b7 ▸ win_b7)
  have hax1 : reg st1.data .rax = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - (i + 1))) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - i - 1)) + 0#64 = _
    rw [BitVec.add_zero, show lenOf m0 - i - 1 = lenOf m0 - (i + 1) by omega]
  have hdi1 : reg st1.data .rdi = outOf m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    refine (hm1.regs .rdi _ rfl).trans ?_
    change outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
    rw [addr_add, show 24 * i + 24 = 24 * (i + 1) by omega]
  have hr9 : BitVec.ofNat 64 (24 * (lenOf m0 % 4 - i)) - 24#64 =
      BitVec.ofNat 64 (24 * (lenOf m0 % 4 - (i + 1))) := by
    rw [← BitVec.zero_add (BitVec.ofNat 64 (24 * (lenOf m0 % 4 - i))), add_sub_offset _ (by omega), BitVec.zero_add]
    congr 1
    omega
  have h91 : reg st1.data .r9 = BitVec.ofNat 64 (24 * (lenOf m0 % 4 - (i + 1))) := by
    refine (hm1.regs .r9 _ rfl).trans ?_
    change BinOp.apply .add .W64 18446744073709551592#64 (reg st .r9) = _
    rw [add64, show (18446744073709551592#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 24) from rfl,
      add_neg _ (d := 24) (by native_decide), hI.r9, hr9]
  have h81 := (hm1.regs .r8 _ rfl).trans hI.r8
  have hcx1 := (hm1.regs .rcx _ rfl).trans hI.rcx
  have hsi1 : reg st1.data .rsi = rowOf m0 := (hm1.regs .rsi _ rfl).trans hI.rsi
  have hdx1 := (hm1.regs .rdx _ rfl).trans hI.rdx
  simp only [PcOk] at hpc1
  change st1.pc = (if (!(BinOp.apply .add .W64 18446744073709551592#64 (reg st .r9) == 0#64)) = true then _ else _) at hpc1
  rw [add64, show (18446744073709551592#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 24) from rfl,
      add_neg _ (d := 24) (by native_decide), hI.r9, hr9, bv_beq_ofNat _ (by native_decide), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases hlast : i + 1 = lenOf m0 % 4
  · rw [hlast] at hb1 hax1 hdi1
    exact (continueAt (hF (by simp [hlast])) (short_finish hp hpre h0 hb1 hax1 hdi1 h81 hcx1 hsi1 hdx1)).mono
      fun _ h ↦ .inl h
  · exact .done _ (.inr ⟨⟨hb1, by omega, hax1, hdi1, h91, h81, hcx1, hsi1, hdx1⟩,
      (hT (by simp [show 24 * (lenOf m0 % 4 - (i + 1)) ≠ 0 by omega])).trans (hp.label label_7_at)⟩)

private def remainder (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .shr .W32
    (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 x 8#64)
      18446744073709551608#64)) 3#64) 1#64) 3#64

omit [Host] in
private theorem remainder_eq : ∀ n < 65, remainder (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 4) := by
  native_decide

omit [Host] in
private theorem short_count : ∀ n < 4,
    BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BitVec.ofNat 64 n) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BitVec.ofNat 64 n) 3#64) 2#64) =
        BitVec.ofNat 64 (24 * n) := by native_decide

/-- At level zero the assembly first handles the remainder, then four reversed words per turn. -/
theorem rev (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hb : Body m0 (revL m0) 0 st)
    (hsi : reg st .rsi = rowOf m0) (hcx : reg st .rcx = outOf m0) (hdx : reg st .rdx = reg m0 .rdx) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b4Offset)⟩ := by
  have hlen := pre_len hpre
  have hlenEq : (reg m0 .rdx).toNat = lenOf m0 := rfl
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b4_in_code (by simp [b4])) run_b4 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b4 ▸ mid_b4)
  have hdx1 : reg st1.data .rdx = reg m0 .rdx := (hm1.regs .rdx _ rfl).trans hdx
  simp only [PcOk, Arrays.eval_test, Arrays.eval_reg, Env.ofMachine_regs] at hpc1
  change st1.pc = (if (reg st .rdx == 0#64) = true then _ else _) at hpc1
  rw [hdx, bv_beq_ofNat _ (by native_decide)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases hz : lenOf m0 = 0
  · obtain ⟨hs, hl⟩ := lanes_rev h0
    exact continueAt ((hT (decide_eq_true hz)).trans (hp.label label_15_at))
      (done hp hpre hb1 (hs.trans hz) hl b15_in_code (by simp [b15]) run_b15 (after_eq run_b15 ▸ epi_b15)
        (fun d hm ↦ by rw [show reg d .rax = 0#64 from hm.regs .rax _ rfl]; rfl))
  have hsi1 : reg st1.data .rsi = rowOf m0 := (hm1.regs .rsi _ rfl).trans hsi
  have hcx1 := (hm1.regs .rcx _ rfl).trans hcx
  have hpc5 : st1.pc = Host.addrOf (k + b5Offset) := hF (fun h ↦ hz (of_decide_eq_true h))
  have hwf1 := wf1 (st := st1.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb1.fr.kept
  refine exec_at (inf hp b5_in_code (by simp [b5])) run_b5 hwf1 (by intro l h; cases h) hpc5 hb1.match_body
    fun st2 hm2 hpc2 ↦ ?_
  have hb2 := hb1.keep hpre hm2 (after_eq run_b5 ▸ mid_b5)
  have hax2 : reg st2.data .rax = rowOf m0 + BitVec.ofNat 64 (8 * lenOf m0) := by
    refine (hm2.regs .rax _ rfl).trans ?_
    change BinOp.apply .add .W64 (reg st1.data .rsi) (BinOp.apply .mul .W64 (reg st1.data .rdx) 8#64) = _
    rw [add64, mul64, hsi1, hdx1, reg_nat m0 .rdx, mul_off, Nat.mul_comm]
  have h82 : reg st2.data .r8 = BitVec.ofNat 64 (8 * (lenOf m0 - 1)) := by
    refine (hm2.regs .r8 _ rfl).trans ?_
    change BinOp.apply .add .W64 (BinOp.apply .mul .W64 (reg st1.data .rdx) 8#64) 18446744073709551608#64 = _
    rw [add64, mul64, hdx1]
    exact r8_eq _ (by omega) (by omega)
  have hdi2 : reg st2.data .rdi = BitVec.ofNat 64 (lenOf m0 % 4) := by
    refine (hm2.regs .rdi _ rfl).trans ?_
    change remainder (reg st1.data .rdx) = _
    rw [hdx1, reg_nat m0 .rdx, remainder_eq _ (by omega)]
  have hdx2 := (hm2.regs .rdx _ rfl).trans hdx1
  have hcx2 := (hm2.regs .rcx _ rfl).trans hcx1
  have hsi2 := (hm2.regs .rsi _ rfl).trans hsi1
  simp only [PcOk] at hpc2
  change st2.pc = (if CmpOp.apply .eq .W32
      (remainder (reg st1.data .rdx)) 0#64 = true then _ else _) at hpc2
  rw [hdx1, reg_nat m0 .rdx, remainder_eq _ (by omega)] at hpc2
  have htst : ∀ n < 4, CmpOp.apply .eq .W32 (BitVec.ofNat 64 n) 0#64 = decide (n = 0) := by native_decide
  rw [htst _ (by omega)] at hpc2
  obtain ⟨hT2, hF2⟩ := Arrays.pc_cond hpc2
  have hwf2 := wf1 (st := st2.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb2.fr.kept
  by_cases hr : lenOf m0 % 4 = 0
  · have hpc16 := (hT2 (decide_eq_true hr)).trans (hp.label label_16_at)
    refine exec_at (inf hp b16_in_code (by simp [b16])) run_b16 hwf2 (by intro l h; cases h) hpc16 hb2.match_body
      fun st3 hm3 hpc3 ↦ ?_
    have h4 : 4 ≤ lenOf m0 := by omega
    have hb3 := hb2.keep hpre hm3 (after_eq run_b16 ▸ mid_b16)
    simp only [PcOk] at hpc3
    change st3.pc = (if (reg st2.data .r8).ult 24#64 = true then _ else _) at hpc3
    rw [h82, ult_lit _ (by native_decide), toNat_ofNat_lt (by omega)] at hpc3
    obtain ⟨_, hF3⟩ := Arrays.pc_cond hpc3
    have hpc17 : st3.pc = Host.addrOf (k + b17Offset) := hF3 (by simp [show ¬8 * (lenOf m0 - 1) < 24 by omega])
    exact continueAt hpc17 (quad_start hp hpre h0 h4 (hr.symm ▸ hb3)
      (by rw [hr, Nat.sub_zero]; exact (hm3.regs .rax _ rfl).trans hax2)
      (by rw [hr]; simpa using (hm3.regs .rdi _ rfl).trans hcx2)
      ((hm3.regs .rcx _ rfl).trans hcx2) ((hm3.regs .rsi _ rfl).trans hsi2)
      ((hm3.regs .rdx _ rfl).trans hdx2))
  · have hpc6 : st2.pc = Host.addrOf (k + b6Offset) := hF2 (fun h ↦ hr (of_decide_eq_true h))
    refine exec_at (inf hp b6_in_code (by simp [b6])) run_b6 hwf2 (by intro l h; cases h) hpc6 hb2.match_body
      fun st3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.keep hpre hm3 (after_eq run_b6 ▸ mid_b6)
    have h93 : reg st3.data .r9 = BitVec.ofNat 64 (24 * (lenOf m0 % 4)) := by
      refine (hm3.regs .r9 _ rfl).trans ?_
      change BinOp.apply .add .W64 (BinOp.apply .shl .W32 (reg st2.data .rdi) 3#64)
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (reg st2.data .rdi) 3#64) 2#64) = _
      rw [hdi2, short_count _ (by omega)]
    have hI : Short m0 0 st3.data :=
      ⟨hb3, by omega, (hm3.regs .rax _ rfl).trans hax2,
        by simpa using (hm3.regs .rdi _ rfl).trans hcx2, h93, (hm3.regs .r8 _ rfl).trans h82,
        (hm3.regs .rcx _ rfl).trans hcx2, (hm3.regs .rsi _ rfl).trans hsi2,
        (hm3.regs .rdx _ rfl).trans hdx2⟩
    have hpc7 : st3.pc = Host.addrOf (k + b7Offset) := hpc3
    exact continueAt hpc7 (run_loop (L := Short m0) (lenOf m0 % 4)
      (fun _ _ hI ↦ hI.left) (fun _ _ hI ↦ short_step hp hpre h0 hI) hI)

end

end NativeRustcVmX64.Whir.LanesOf
