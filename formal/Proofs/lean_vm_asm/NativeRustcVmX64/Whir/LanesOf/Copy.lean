module

public import NativeRustcVmX64.Whir.LanesOf.Basic

/-! Level zero's loops: two words a turn, an odd row's last word, then the zero fill. -/

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LanesOf
open NativeRustcVmX64.Transcript (frameEnv)
open NativeRustcVmX64.Whir.Leaf (add64 mul64 ofInt_ofNat)

public section

variable [Host] {k : Nat}

omit [Host] in
private theorem lane_offset : ∀ n < 65,
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) 3#64) 2#64) =
        BitVec.ofNat 64 (24 * n) := by decide +kernel

omit [Host] in
private theorem odd_test : ∀ n < 65,
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) 1#64) 0#64 =
      decide (n % 2 = 0) := by decide +kernel

omit [Host] in
private theorem masked_count : ∀ n < 65,
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) 126#64 =
      BitVec.ofNat 64 (n / 2 * 2) := by decide +kernel

omit [Host] in
private theorem times24 (n : Nat) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) 2#64)) 8#64 = BitVec.ofNat 64 (24 * n) := by
  rw [mul64, add64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

/-- The zero loop's state: the lanes below `n` written, RAX the next lane's byte offset. -/
private structure Zeroing (m0 : MachineData) (n : Nat) (st : MachineData) : Prop where
  body : Body m0 (l0 m0) n st
  past : lenOf m0 ≤ n
  lt : n < 64
  rax : reg st .rax = BitVec.ofNat 64 (24 * n)
  rcx : reg st .rcx = outOf m0

private theorem zero_step (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) {n : Nat} (hI : Zeroing m0 n st) :
    Eventually (step1 Host.exe) (fun s ↦ Post m0 s ∨ Zeroing m0 (n + 1) s.data ∧
      s.pc = Host.addrOf (k + b18Offset)) ⟨st, Host.addrOf (k + b18Offset)⟩ := by
  have hlt := hI.lt
  have hwf : (frameEnv m0 st 8 [(outOf m0 + BitVec.ofNat 64 (24 * n), 24 * 1)]).WF := by
    have ho := pre_out hpre
    have hS := pre_stack hpre
    have ho' := Readable.keep (Readable.sub ho.1 (o := 24 * n) (n := 24 * 1) (by omega)) hI.body.fr.kept
    have h2 : (outOf m0).toNat + 1536 ≤ 2 ^ 64 := ho.1.2
    have hos : Apart (outOf m0) 1536 (stackBelow m0 8) (8 + 8) := ho.2
    unfold Apart at hos
    have e : (outOf m0 + BitVec.ofNat 64 (24 * n)).toNat = (outOf m0).toNat + 24 * n :=
      toNat_add_ofNat _ _ (by omega)
    refine Transcript.frame_wf (frame_ok8 hpre hI.body.fr.kept) (fun r hr ↦ ?_)
      (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩)
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨ho'.1, ho'.2⟩
    · rw [List.mem_singleton] at hr
      subst hr
      show NativeRustcVm.Apart (stackBelow m0 8) (8 + 8) (outOf m0 + BitVec.ofNat 64 (24 * n)) (24 * 1)
      unfold NativeRustcVm.Apart
      rw [e]
      omega
  have hm : Match (frameEnv m0 st 8 [(outOf m0 + BitVec.ofNat 64 (24 * n), 24 * 1)]) zeroS st := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.body.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st .rcx) (reg st .rax) = outOf m0 + BitVec.ofNat 64 (24 * n) + 0#64
    rw [add64, hI.rcx, hI.rax, BitVec.add_zero]
  refine exec_then (inf hp b18_in_code (by simp [b18])) run_b18 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := zero_body hpre hI.body hI.past hlt hwf hm1 (after_eq run_b18 ▸ win_b18)
  have hax1 : reg st1.data .rax = BitVec.ofNat 64 (24 * (n + 1)) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change BinOp.apply .add .W64 24#64 (reg st .rax) = _
    rw [add64, hI.rax, ← BitVec.ofNat_add]
    congr 1
    omega
  have hcx1 := (hm1.regs .rcx _ rfl).trans hI.rcx
  simp only [PcOk, Arrays.eval_not, Arrays.eval_cmp_eq, Arrays.eval_add, Arrays.eval_reg,
    Arrays.eval_lit, Env.ofMachine_regs] at hpc1
  change st1.pc = (if (!(24#64 + reg st .rax == 1536#64)) = true then _ else _) at hpc1
  rw [hI.rax, ← BitVec.ofNat_add, bv_beq_ofNat _ (by omega), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases he : n + 1 = 64
  · have hpc19 : st1.pc = Host.addrOf (k + b19Offset) := hF (by simp [show 24 + 24 * n = 1536 by omega])
    obtain ⟨hs, hl⟩ := lanes_l0 h0 (pre_len hpre)
    rw [he] at hb1
    refine (continueAt hpc19 (done hp hpre hb1 hs hl b19_in_code (by simp [b19]) run_b19
      (after_eq run_b19 ▸ epi_b19) fun d hm ↦ ?_)).mono fun _ h ↦ .inl h
    exact congrArg BitVec.toNat (hm.regs .rax (.lit 64) (by decide +kernel))
  · exact .done _ (.inr ⟨⟨hb1, by have := hI.past; omega, by omega, hax1, hcx1⟩,
      (hT (by simp [show 24 + 24 * n ≠ 1536 by omega])).trans (hp.label label_13_at)⟩)

/-- The lanes past the row zeroed: from `b17`, `n` lanes written, RDX their count. -/
private theorem zero_fill (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hlt : lenOf m0 < 64) (hb : Body m0 (l0 m0) (lenOf m0) st)
    (hdx : reg st .rdx = BitVec.ofNat 64 (lenOf m0)) (hcx : reg st .rcx = outOf m0) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b17Offset)⟩ := by
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b17_in_code (by simp [b17])) run_b17 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b17 ▸ mid_b17)
  have hax1 : reg st1.data .rax = BitVec.ofNat 64 (24 * lenOf m0) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64) 2#64) = _
    rw [hdx, lane_offset _ (by omega)]
  have hI : Zeroing m0 (lenOf m0) st1.data :=
    ⟨hb1, le_rfl, hlt, hax1, (hm1.regs .rcx _ rfl).trans hcx⟩
  exact continueAt hpc1 (run_loop (L := fun i st ↦ Zeroing m0 (lenOf m0 + i) st) 64
    (fun i _ hi ↦ by have := hi.lt; omega)
    (fun i _ hI ↦ (zero_step hp hpre h0 hI).mono fun _ h ↦ h) (i := 0) hI)

/-- The row's words copied: from `b15`, RDX their count. -/
private theorem finish (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hb : Body m0 (l0 m0) (lenOf m0) st)
    (hdx : reg st .rdx = BitVec.ofNat 64 (lenOf m0)) (hcx : reg st .rcx = outOf m0) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b15Offset)⟩ := by
  have hlen := pre_len hpre
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b15_in_code (by simp [b15])) run_b15 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b15 ▸ mid_b15)
  have hax1 : reg st1.data .rax = 64#64 := hm1.regs .rax (.lit 64) (by decide +kernel)
  simp only [PcOk, Arrays.eval_not, Arrays.eval_cmp_eq, Arrays.eval_reg, Arrays.eval_lit,
    Env.ofMachine_regs] at hpc1
  change st1.pc = (if (!(reg st .rdx == 64#64)) = true then _ else _) at hpc1
  rw [hdx, bv_beq_ofNat _ (by omega), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases he : lenOf m0 = 64
  · have hpc16 : st1.pc = Host.addrOf (k + b16Offset) := hF (by simp [he])
    obtain ⟨hs, hl⟩ := lanes_l0 h0 hlen
    rw [he] at hb1
    refine continueAt hpc16 (done hp hpre hb1 hs hl b16_in_code (by simp [b16]) run_b16
      (after_eq run_b16 ▸ epi_b16) fun d hm ↦ ?_)
    rw [show reg d .rax = reg st1.data .rax from hm.regs .rax _ rfl, hax1]
    rfl
  · have hpc17 := (hT (by simp [he])).trans (hp.label label_12_at)
    exact continueAt hpc17 (zero_fill hp hpre h0 (by omega) hb1 ((hm1.regs .rdx _ rfl).trans hdx)
      ((hm1.regs .rcx _ rfl).trans hcx))

/-- An odd row's last word: from `b14`, RAX its index. -/
private theorem last_word (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) {n : Nat} (hn : n + 1 = lenOf m0) (hb : Body m0 (l0 m0) n st)
    (hax : reg st .rax = BitVec.ofNat 64 n) (hdx : reg st .rdx = BitVec.ofNat 64 (lenOf m0))
    (hsi : reg st .rsi = rowOf m0) (hcx : reg st .rcx = outOf m0) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b14Offset)⟩ := by
  have hlen := pre_len hpre
  have hwf : (window m0 st n n 1 8).WF := wf3 hpre hb.fr.kept (by omega) (by omega) (by decide) (by decide)
  have hm : Match (window m0 st n n 1 8) oneS st := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st .rsi) (BinOp.apply .mul .W64 (reg st .rax) 8#64) =
        rowOf m0 + BitVec.ofNat 64 (8 * n) + 0#64
      rw [add64, mul64, hsi, hax, BitVec.add_zero, ← BitVec.ofNat_mul, Nat.mul_comm]
    · show BinOp.apply .add .W64 (reg st .rcx) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (reg st .rax) (BinOp.apply .mul .W64 (reg st .rax) 2#64)) 8#64) =
          outOf m0 + BitVec.ofNat 64 (24 * n) + 0#64
      rw [add64, hcx, hax, times24, BitVec.add_zero]
  refine exec_then (inf hp b14_in_code (by simp [b14])) run_b14 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := word_body hpre hb hn.le hwf hm1 (after_eq run_b14 ▸ win_b14)
  rw [hn] at hb1
  have hpc15 : st1.pc = Host.addrOf (k + b15Offset) := hpc1
  exact continueAt hpc15 (finish hp hpre h0 hb1 ((hm1.regs .rdx _ rfl).trans hdx)
    ((hm1.regs .rcx _ rfl).trans hcx))

private abbrev evenLen (m0 : MachineData) := lenOf m0 / 2 * 2

private structure Copying (m0 : MachineData) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 (l0 m0) (2 * j) st
  left : 2 * j < evenLen m0
  rax : reg st .rax = BitVec.ofNat 64 (2 * j)
  r8 : reg st .r8 = outOf m0 + BitVec.ofNat 64 (24 * (2 * j) + 40)
  rdi : reg st .rdi = BitVec.ofNat 64 (evenLen m0)
  rdx : reg st .rdx = BitVec.ofNat 64 (lenOf m0)
  rsi : reg st .rsi = rowOf m0
  rcx : reg st .rcx = outOf m0

private theorem copy_finish (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hb : Body m0 (l0 m0) (evenLen m0) st)
    (hax : reg st .rax = BitVec.ofNat 64 (evenLen m0)) (hdx : reg st .rdx = BitVec.ofNat 64 (lenOf m0))
    (hsi : reg st .rsi = rowOf m0) (hcx : reg st .rcx = outOf m0) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b13Offset)⟩ := by
  have hlen := pre_len hpre
  have heven : evenLen m0 = lenOf m0 / 2 * 2 := rfl
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b13_in_code (by simp [b13])) run_b13 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b13 ▸ mid_b13)
  have hdx1 := (hm1.regs .rdx _ rfl).trans hdx
  have hcx1 := (hm1.regs .rcx _ rfl).trans hcx
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs] at hpc1
  change st1.pc = (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st .rdx) 1#64) 0#64 = true then _ else _) at hpc1
  rw [hdx, odd_test _ (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases hz : lenOf m0 % 2 = 0
  · have heq : evenLen m0 = lenOf m0 := by omega
    rw [heq] at hb1
    exact continueAt ((hT (decide_eq_true hz)).trans (hp.label label_11_at)) (finish hp hpre h0 hb1 hdx1 hcx1)
  · have heq : evenLen m0 + 1 = lenOf m0 := by omega
    exact continueAt (hF (fun h ↦ hz (of_decide_eq_true h)))
      (last_word hp hpre h0 heq hb1 ((hm1.regs .rax _ rfl).trans hax) hdx1
        ((hm1.regs .rsi _ rfl).trans hsi) hcx1)

private theorem copy_step (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) {j : Nat} (hI : Copying m0 j st) :
    Eventually (step1 Host.exe) (fun s ↦ Post m0 s ∨ Copying m0 (j + 1) s.data ∧
      s.pc = Host.addrOf (k + b12Offset)) ⟨st, Host.addrOf (k + b12Offset)⟩ := by
  have hlen := pre_len hpre
  have heven : evenLen m0 = lenOf m0 / 2 * 2 := rfl
  have hj := hI.left
  have hn : 2 * j + 2 ≤ lenOf m0 := by omega
  have hwf : (window m0 st (2 * j) (2 * j) 2 8).WF :=
    wf3 hpre hI.body.fr.kept (by omega) (by omega) (by decide) (by decide)
  have hm : Match (window m0 st (2 * j) (2 * j) 2 8) loopS st := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.body.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st .rsi) (BinOp.apply .mul .W64 (reg st .rax) 8#64) =
        rowOf m0 + BitVec.ofNat 64 (8 * (2 * j)) + 0#64
      rw [add64, mul64, hI.rsi, hI.rax, BitVec.add_zero, ← BitVec.ofNat_mul, Nat.mul_comm]
    · show reg st .r8 = outOf m0 + BitVec.ofNat 64 (24 * (2 * j)) + BitVec.ofInt 64 40
      rw [hI.r8, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add]
  refine exec_then (inf hp b12_in_code (by simp [b12])) run_b12 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := word_body hpre hI.body hn hwf hm1 (after_eq run_b12 ▸ win_b12)
  have hax1 : reg st1.data .rax = BitVec.ofNat 64 (2 * j + 2) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change BinOp.apply .add .W64 2#64 (reg st .rax) = _
    rw [add64, hI.rax, BitVec.add_comm, ← BitVec.ofNat_add]
  have h81 : reg st1.data .r8 = outOf m0 + BitVec.ofNat 64 (24 * (2 * j + 2) + 40) := by
    refine (hm1.regs .r8 _ rfl).trans ?_
    change BinOp.apply .add .W64 48#64 (reg st .r8) = _
    rw [add64, BitVec.add_comm, hI.r8, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add]
    congr 2
  have hdi1 := (hm1.regs .rdi _ rfl).trans hI.rdi
  have hdx1 := (hm1.regs .rdx _ rfl).trans hI.rdx
  have hsi1 := (hm1.regs .rsi _ rfl).trans hI.rsi
  have hcx1 := (hm1.regs .rcx _ rfl).trans hI.rcx
  simp only [PcOk, Arrays.eval_not, Arrays.eval_cmp_eq, Arrays.eval_add, Arrays.eval_reg,
    Arrays.eval_lit, Env.ofMachine_regs] at hpc1
  change st1.pc = (if (!(reg st .rdi == 2#64 + reg st .rax)) = true then _ else _) at hpc1
  rw [hI.rdi, hI.rax, ← BitVec.ofNat_add, bv_beq_ofNat _ (by omega), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases he : evenLen m0 = 2 + 2 * j
  · have he' : evenLen m0 = 2 * j + 2 := by omega
    rw [← he'] at hb1 hax1
    exact (continueAt (hF (by simp [he])) (copy_finish hp hpre h0 hb1 hax1 hdx1 hsi1 hcx1)).mono
      fun _ h ↦ .inl h
  · have hk' : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [← hk'] at hb1 hax1 h81
    exact .done _ (.inr ⟨⟨hb1, by omega, hax1, h81, hdi1, hdx1, hsi1, hcx1⟩,
      (hT (by simp [he])).trans (hp.label label_8_at)⟩)

/-- Level `0` copies the row's words as lanes, then zeros the others. -/
theorem copy (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat = 0) (hb : Body m0 (l0 m0) 0 st)
    (hsi : reg st .rsi = rowOf m0) (hcx : reg st .rcx = outOf m0) (hdx : reg st .rdx = reg m0 .rdx) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b4Offset)⟩ := by
  have hlen := pre_len hpre
  have hdxv : reg st .rdx = BitVec.ofNat 64 (lenOf m0) := hdx.trans (reg_nat m0 .rdx)
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b4_in_code (by simp [b4])) run_b4 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b4 ▸ mid_b4)
  have hsi1 := (hm1.regs .rsi _ rfl).trans hsi
  have hcx1 := (hm1.regs .rcx _ rfl).trans hcx
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (lenOf m0) := (hm1.regs .rdx _ rfl).trans hdxv
  simp only [PcOk, Arrays.eval_test, Arrays.eval_reg, Env.ofMachine_regs] at hpc1
  change st1.pc = (if (reg st .rdx == 0#64) = true then _ else _) at hpc1
  rw [hdxv, bv_beq_ofNat _ (by omega), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases hz : lenOf m0 = 0
  · have hb1' : Body m0 (l0 m0) (lenOf m0) st1.data := hz.symm ▸ hb1
    exact continueAt ((hT (decide_eq_true hz)).trans (hp.label label_12_at))
      (zero_fill hp hpre h0 (by omega) hb1' hdx1 hcx1)
  have hpc5 : st1.pc = Host.addrOf (k + b5Offset) := hF (fun h ↦ hz (of_decide_eq_true h))
  have hwf2 := wf1 (st := st1.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb1.fr.kept
  refine exec_at (inf hp b5_in_code (by simp [b5])) run_b5 hwf2 (by intro l h; cases h) hpc5 hb1.match_body
    fun st2 hm2 hpc2 ↦ ?_
  have hb2 := hb1.keep hpre hm2 (after_eq run_b5 ▸ mid_b5)
  have hsi2 := (hm2.regs .rsi _ rfl).trans hsi1
  have hcx2 := (hm2.regs .rcx _ rfl).trans hcx1
  have hdx2 : reg st2.data .rdx = BitVec.ofNat 64 (lenOf m0) := (hm2.regs .rdx _ rfl).trans hdx1
  simp only [PcOk, Arrays.eval_not, Arrays.eval_cmp_eq, Arrays.eval_reg, Arrays.eval_lit,
    Env.ofMachine_regs] at hpc2
  change st2.pc = (if (!(reg st1.data .rdx == 1#64)) = true then _ else _) at hpc2
  rw [hdx1, bv_beq_ofNat _ (by omega), toNat_ofNat_lt (by omega)] at hpc2
  obtain ⟨hT2, hF2⟩ := Arrays.pc_cond hpc2
  have hwf3 := wf1 (st := st2.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb2.fr.kept
  by_cases h1 : lenOf m0 = 1
  · have hpc6 : st2.pc = Host.addrOf (k + b6Offset) := hF2 (by simp [h1])
    refine exec_at (inf hp b6_in_code (by simp [b6])) run_b6 hwf3 (by intro l h; cases h) hpc6 hb2.match_body
      fun st3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.keep hpre hm3 (after_eq run_b6 ▸ mid_b6)
    simp only [PcOk] at hpc3
    exact continueAt (hpc3.trans (hp.label label_10_at))
      (last_word hp hpre h0 (n := 0) (by omega) hb3 (hm3.regs .rax (.lit 0) (by decide +kernel))
        ((hm3.regs .rdx _ rfl).trans hdx2) ((hm3.regs .rsi _ rfl).trans hsi2) ((hm3.regs .rcx _ rfl).trans hcx2))
  · have hpc11 := (hT2 (by simp [h1])).trans (hp.label label_7_at)
    refine exec_at (inf hp b11_in_code (by simp [b11])) run_b11 hwf3 (by intro l h; cases h) hpc11 hb2.match_body
      fun st3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.keep hpre hm3 (after_eq run_b11 ▸ mid_b11)
    have heven : evenLen m0 = lenOf m0 / 2 * 2 := rfl
    have hdi3 : reg st3.data .rdi = BitVec.ofNat 64 (evenLen m0) := by
      refine (hm3.regs .rdi _ rfl).trans ?_
      change BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st2.data .rdx)) 126#64 = _
      rw [hdx2, masked_count _ (by omega)]
    have h8 : reg st3.data .r8 = outOf m0 + BitVec.ofNat 64 (24 * (2 * 0) + 40) := by
      refine (hm3.regs .r8 _ rfl).trans ?_
      change BinOp.apply .add .W64 (reg st2.data .rcx) 40#64 = _
      rw [add64, show reg st2.data .rcx = outOf m0 from hcx2]
    have hI : Copying m0 0 st3.data :=
      ⟨hb3, by omega, hm3.regs .rax (.lit 0) (by decide +kernel), h8, hdi3,
        (hm3.regs .rdx _ rfl).trans hdx2, (hm3.regs .rsi _ rfl).trans hsi2, (hm3.regs .rcx _ rfl).trans hcx2⟩
    have hpc12 : st3.pc = Host.addrOf (k + b12Offset) := hpc3
    exact continueAt hpc12 (run_loop (L := Copying m0) (evenLen m0)
      (fun i _ hi ↦ by have := hi.left; omega) (fun _ _ hI ↦ copy_step hp hpre h0 hI) hI)

end

end NativeRustcVmX64.Whir.LanesOf
