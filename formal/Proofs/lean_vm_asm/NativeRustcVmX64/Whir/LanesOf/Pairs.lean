module

public import NativeRustcVmX64.Whir.LanesOf.Basic

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LanesOf
open NativeRustcVmX64.Transcript (frameEnv)
open NativeRustcVmX64.Whir.Leaf (add64 mul64 ofInt_ofNat)

public section

variable [Host] {k : Nat}

/-- Return after all complete triples, ignoring the final zero, one or two words. -/
private theorem return_triple (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat ≠ 0) (hb : Body m0 (tripleL m0) (nOf m0) st)
    (hax : reg st .rax = BitVec.ofNat 64 (nOf m0)) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b16Offset)⟩ := by
  obtain ⟨hs, hl⟩ := lanes_triple h0
  refine done hp hpre hb hs hl b16_in_code (by simp [b16]) run_b16 (after_eq run_b16 ▸ epi_b16) ?_
  intro d hm
  rw [show reg d .rax = reg st .rax from hm.regs .rax _ rfl, hax]
  have hlen := pre_len hpre
  have hnDef : nOf m0 = lenOf m0 / 3 := rfl
  exact toNat_ofNat_lt (by omega)

omit [Host] in
private theorem tail_offset : ∀ n < 22,
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) 3#64) 2#64) =
        BitVec.ofNat 64 (24 * n) := by decide +kernel

private theorem tail (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat ≠ 0) {n : Nat} (hn : n + 1 = nOf m0)
    (hb : Body m0 (tripleL m0) n st) (hax : reg st .rax = BitVec.ofNat 64 (nOf m0))
    (hdx : reg st .rdx = BitVec.ofNat 64 n) (hsi : reg st .rsi = rowOf m0)
    (hcx : reg st .rcx = outOf m0) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b10Offset)⟩ := by
  have hlen := pre_len hpre
  have hnDef : nOf m0 = lenOf m0 / 3 := rfl
  have ho : BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64) 2#64) =
        BitVec.ofNat 64 (24 * n) := by rw [hdx, tail_offset _ (by omega)]
  have hwf : (window m0 st (3 * n) n 1 24).WF := wf3 hpre hb.fr.kept (by omega) (by omega) (by decide) (by decide)
  have hm : Match (window m0 st (3 * n) n 1 24) tailS st := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st .rsi)
        (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64)
          (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64) 2#64)) = rowOf m0 + BitVec.ofNat 64 (8 * (3 * n)) + 0#64
      rw [add64, hsi, ho, BitVec.add_zero]
      congr 2
      omega
    · show BinOp.apply .add .W64 (reg st .rcx)
        (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64)
          (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st .rdx) 3#64) 2#64)) = outOf m0 + BitVec.ofNat 64 (24 * n) + 0#64
      rw [add64, hcx, ho, BitVec.add_zero]
  refine exec_then (inf hp b10_in_code (by simp [b10])) run_b10 hwf (by intro l h; cases h) hm
    fun st' hm' hpc ↦ .done _ ?_
  have he := after_eq run_b10 ▸ tail_b10
  obtain ⟨hs', hrsp⟩ := Transcript.Frame.epilogue hb.fr hwf hm' he.1
  obtain ⟨hsame, hchg⟩ := same_lanes hpre hb.same hwf hm' he.2.1 le_rfl (by omega)
  have hl : Lanes m0 (tripleL m0) (n + 1) st'.data := by
    refine hb.lanes.extend (pre_out hpre).1.2 (by omega) hchg fun j hj ↦ ?_
    have hj0 : j = 0 := by omega
    subst hj0
    have h := ewAt_write hm' (r := 2) rfl he.2 (j := 0) (by omega)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    have eval (t : Nat) (ht : t < 3) :
        UInt64.ofBitVec ((copyVal 0 t).eval (window m0 st (3 * n) n 1 24)) = rowW m0 (3 * n + t) := by
      change UInt64.ofBitVec ((window m0 st (3 * n) n 1 24).load 1 (24 * 0 + 8 * t) 8) = _
      rw [show 24 * 0 + 8 * t = 8 * t by omega,
        load_row hpre hb.same rfl (r := 1) (o := 3 * n) (t := t) rfl (by omega)]
    rw [eval 0 (by decide), eval 1 (by decide), eval 2 (by decide)] at h
    exact h
  rw [hn] at hl
  have hr := Transcript.Frame.load_ret (rest := [(rowOf m0 + BitVec.ofNat 64 (8 * (3 * n)), 24 * 1),
    (outOf m0 + BitVec.ofNat 64 (24 * n), 24 * 1)]) (vars := fun _ ↦ 0) (ret := 0) hb.fr
    (pre_stack hpre) le_rfl
  simp only [PcOk, Sym.eval] at hpc
  obtain ⟨hs, hf⟩ := lanes_triple h0
  refine ⟨Eq.trans hpc hr, hrsp, post_some hsame hs' hl hs hf ?_⟩
  rw [show reg st'.data .rax = reg st .rax from hm'.regs .rax _ rfl, hax]
  exact toNat_ofNat_lt (by omega)

private abbrev evenCount (m0 : MachineData) := nOf m0 / 2 * 2

private structure Packed (m0 : MachineData) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 (tripleL m0) (2 * j) st
  left : 2 * j < evenCount m0
  rax : reg st .rax = BitVec.ofNat 64 (nOf m0)
  rcx : reg st .rcx = outOf m0
  rsi : reg st .rsi = rowOf m0
  rdx : reg st .rdx = BitVec.ofNat 64 (2 * j)
  rdi : reg st .rdi = BitVec.ofNat 64 (nOf m0)
  r8 : reg st .r8 = BitVec.ofNat 64 (evenCount m0)
  r9 : reg st .r9 = BitVec.ofNat 64 (24 * (2 * j) + 40)

omit [Host] in
private theorem odd_test : ∀ n < 65,
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) 1#64) 0#64 =
      decide (n % 2 = 0) := by decide +kernel

omit [Host] in
private theorem masked_count : ∀ n < 22,
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) 62#64 =
      BitVec.ofNat 64 (n / 2 * 2) := by decide +kernel

private theorem packed_finish (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat ≠ 0) (hb : Body m0 (tripleL m0) (evenCount m0) st)
    (hax : reg st .rax = BitVec.ofNat 64 (nOf m0)) (hdi : reg st .rdi = BitVec.ofNat 64 (nOf m0))
    (hdx : reg st .rdx = BitVec.ofNat 64 (evenCount m0)) (hsi : reg st .rsi = rowOf m0)
    (hcx : reg st .rcx = outOf m0) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b9Offset)⟩ := by
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b9_in_code (by simp [b9])) run_b9 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm hpc ↦ ?_
  have hlen := pre_len hpre
  have hnDef : nOf m0 = lenOf m0 / 3 := rfl
  have heven : evenCount m0 = nOf m0 / 2 * 2 := rfl
  have hb1 := hb.keep hpre hm (after_eq run_b9 ▸ mid_b9)
  have hax1 := (hm.regs .rax _ rfl).trans hax
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs] at hpc
  change st1.pc = (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st .rdi) 1#64) 0#64 = true then _ else _) at hpc
  rw [hdi, odd_test _ (by omega)] at hpc
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc
  by_cases hz : nOf m0 % 2 = 0
  · have heq : evenCount m0 = nOf m0 := by omega
    rw [heq] at hb1
    exact continueAt ((hT (decide_eq_true hz)).trans (hp.label label_19_at)) (return_triple hp hpre h0 hb1 hax1)
  · have heq : evenCount m0 + 1 = nOf m0 := by omega
    exact continueAt (hF (fun h ↦ hz (of_decide_eq_true h)))
      (tail hp hpre h0 heq hb1 hax1 ((hm.regs .rdx _ rfl).trans hdx)
        ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rcx _ rfl).trans hcx))

private theorem packed_step (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat ≠ 0) {j : Nat} (hI : Packed m0 j st) :
    Eventually (step1 Host.exe) (fun s ↦ Post m0 s ∨ Packed m0 (j + 1) s.data ∧
      s.pc = Host.addrOf (k + b8Offset)) ⟨st, Host.addrOf (k + b8Offset)⟩ := by
  have hlen := pre_len hpre
  have hnDef : nOf m0 = lenOf m0 / 3 := rfl
  have heven : evenCount m0 = nOf m0 / 2 * 2 := rfl
  have hj := hI.left
  have hn : 2 * j + 2 ≤ evenCount m0 := by omega
  have hwf : (window m0 st (3 * (2 * j)) (2 * j) 2 24).WF :=
    wf3 hpre hI.body.fr.kept (by omega) (by omega) (by decide) (by decide)
  have hm : Match (window m0 st (3 * (2 * j)) (2 * j) 2 24) pairS st := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.body.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st .rsi) (reg st .r9) =
        rowOf m0 + BitVec.ofNat 64 (8 * (3 * (2 * j))) + BitVec.ofInt 64 40
      rw [add64, hI.rsi, hI.r9, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add]
      congr 2
      omega
    · show BinOp.apply .add .W64 (reg st .rcx) (reg st .r9) =
        outOf m0 + BitVec.ofNat 64 (24 * (2 * j)) + BitVec.ofInt 64 40
      rw [add64, hI.rcx, hI.r9, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add]
  refine exec_then (inf hp b8_in_code (by simp [b8])) run_b8 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := copy_body hpre hI.body (by omega : 2 * j + 2 ≤ nOf m0) hwf hm1
    (after_eq run_b8 ▸ win_b8).2 (after_eq run_b8 ▸ win_b8).1
  have hax1 := (hm1.regs .rax _ rfl).trans hI.rax
  have hsi1 := (hm1.regs .rsi _ rfl).trans hI.rsi
  have hcx1 := (hm1.regs .rcx _ rfl).trans hI.rcx
  have hdi1 := (hm1.regs .rdi _ rfl).trans hI.rdi
  have h81 := (hm1.regs .r8 _ rfl).trans hI.r8
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (2 * j + 2) := by
    refine (hm1.regs .rdx _ rfl).trans ?_
    change BinOp.apply .add .W64 2#64 (reg st .rdx) = _
    rw [add64, hI.rdx, BitVec.add_comm, ← BitVec.ofNat_add]
  have h91 : reg st1.data .r9 = BitVec.ofNat 64 (24 * (2 * j + 2) + 40) := by
    refine (hm1.regs .r9 _ rfl).trans ?_
    change BinOp.apply .add .W64 48#64 (reg st .r9) = _
    rw [add64, hI.r9, ← BitVec.ofNat_add]
    congr 1
    omega
  simp only [PcOk, Arrays.eval_not, Arrays.eval_cmp_eq, Arrays.eval_add, Arrays.eval_reg,
    Arrays.eval_lit, Env.ofMachine_regs] at hpc1
  change st1.pc = (if (!(reg st .r8 == 2#64 + reg st .rdx)) = true then _ else _) at hpc1
  rw [hI.r8, hI.rdx, ← BitVec.ofNat_add, bv_beq_ofNat _ (by omega), toNat_ofNat_lt (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases he : evenCount m0 = 2 + 2 * j
  · have he' : evenCount m0 = 2 * j + 2 := by omega
    rw [← he'] at hb1 hdx1
    exact (continueAt (hF (by simp [he])) (packed_finish hp hpre h0 hb1 hax1 hdi1 hdx1 hsi1 hcx1)).mono
      fun _ h ↦ .inl h
  · have hk' : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [← hk'] at hb1 hdx1 h91
    exact .done _ (.inr ⟨⟨hb1, by omega, hax1, hcx1, hsi1, hdx1, hdi1, h81, h91⟩,
      (hT (by simp [he])).trans (hp.label label_16_at)⟩)

private def thirds (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W32 (UnOp.apply (.zext .W16) .W32 (BinOp.apply .mul .W32 x 171#64)) 9#64

omit [Host] in
private theorem thirds_eq : ∀ n < 65, thirds (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n / 3) := by
  decide +kernel

private def triple_zero (x : BitVec 64) : Bool :=
  let t := UnOp.apply .trunc .W32 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x 2#64))
  CmpOp.apply .eq .W8 (BinOp.apply .and .W8 t t) 0#64

omit [Host] in
private theorem triple_zero_eq : ∀ n < 65, triple_zero (BitVec.ofNat 64 n) = decide (n = 0) := by
  decide +kernel

/-- A later level packs the row as consecutive triples. -/
theorem pairs (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : (reg m0 .rdi).toNat ≠ 0) (hb : Body m0 (tripleL m0) 0 st)
    (hsi : reg st .rsi = rowOf m0) (hcx : reg st .rcx = outOf m0) (hdx : reg st .rdx = reg m0 .rdx) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + b1Offset)⟩ := by
  have hlen := pre_len hpre
  have hnDef : nOf m0 = lenOf m0 / 3 := rfl
  have hdxv : reg st .rdx = BitVec.ofNat 64 (lenOf m0) := hdx.trans (reg_nat m0 .rdx)
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  refine exec_then (inf hp b1_in_code (by simp [b1])) run_b1 hwf (by intro l h; cases h) hb.match_body
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.keep hpre hm1 (after_eq run_b1 ▸ mid_b1)
  have hax1 : reg st1.data .rax = BitVec.ofNat 64 (nOf m0) := by
    refine (hm1.regs .rax _ rfl).trans ?_
    change thirds (reg st .rdx) = _
    rw [hdxv, thirds_eq _ (by omega)]
  have hsi1 := (hm1.regs .rsi _ rfl).trans hsi
  have hcx1 := (hm1.regs .rcx _ rfl).trans hcx
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (lenOf m0) := (hm1.regs .rdx _ rfl).trans hdxv
  simp only [PcOk] at hpc1
  change st1.pc = (if triple_zero (thirds (reg st .rdx)) = true then _ else _) at hpc1
  rw [hdxv, thirds_eq _ (by omega), triple_zero_eq _ (by omega)] at hpc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc1
  by_cases hz : nOf m0 = 0
  · have hb1' : Body m0 (tripleL m0) (nOf m0) st1.data := hz.symm ▸ hb1
    exact continueAt ((hT (decide_eq_true hz)).trans (hp.label label_19_at)) (return_triple hp hpre h0 hb1' hax1)
  have hpc2 : st1.pc = Host.addrOf (k + b2Offset) := hF (fun h ↦ hz (of_decide_eq_true h))
  have hwf2 := wf1 (st := st1.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb1.fr.kept
  refine exec_at (inf hp b2_in_code (by simp [b2])) run_b2 hwf2 (by intro l h; cases h) hpc2 hb1.match_body
    fun st2 hm2 hpc2 ↦ ?_
  have hb2 := hb1.keep hpre hm2 (after_eq run_b2 ▸ mid_b2)
  have hax2 := (hm2.regs .rax _ rfl).trans hax1
  have hsi2 := (hm2.regs .rsi _ rfl).trans hsi1
  have hcx2 := (hm2.regs .rcx _ rfl).trans hcx1
  simp only [PcOk] at hpc2
  change st2.pc = (if (!(reg st1.data .rdx).ult 6#64) = true then _ else _) at hpc2
  rw [hdx1, ult_lit _ (by decide), toNat_ofNat_lt (by omega)] at hpc2
  obtain ⟨hT2, hF2⟩ := Arrays.pc_cond hpc2
  have hwf3 := wf1 (st := st2.data) (vars := fun _ ↦ 0) (ret := 0) hpre hb2.fr.kept
  by_cases h6 : 6 ≤ lenOf m0
  · have hpc10 := (hT2 (by simp [show ¬lenOf m0 < 6 by omega])).trans (hp.label label_15_at)
    have hdi2 : reg st2.data .rdi = BitVec.ofNat 64 (nOf m0) := by
      refine (hm2.regs .rdi _ rfl).trans ?_
      change BinOp.apply .add .W64 (reg st1.data .rax)
        (if (reg st1.data .rax).ult 1#64 then 1#64 else 0#64) = _
      rw [hax1, ult_lit _ (by decide), toNat_ofNat_lt (by omega), add64]
      simp [show ¬nOf m0 < 1 by omega]
    refine exec_at (inf hp b7_in_code (by simp [b7])) run_b7 hwf3 (by intro l h; cases h) hpc10 hb2.match_body
      fun st3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.keep hpre hm3 (after_eq run_b7 ▸ mid_b7)
    have h8 : reg st3.data .r8 = BitVec.ofNat 64 (evenCount m0) := by
      refine (hm3.regs .r8 _ rfl).trans ?_
      change BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st2.data .rdi)) 62#64 = _
      rw [hdi2, masked_count _ (by omega)]
    have heven : evenCount m0 = nOf m0 / 2 * 2 := rfl
    have hI : Packed m0 0 st3.data :=
      ⟨hb3, by omega, (hm3.regs .rax _ rfl).trans hax2, (hm3.regs .rcx _ rfl).trans hcx2,
        (hm3.regs .rsi _ rfl).trans hsi2, hm3.regs .rdx _ rfl,
        (hm3.regs .rdi _ rfl).trans hdi2, h8, hm3.regs .r9 _ rfl⟩
    have hpc11 : st3.pc = Host.addrOf (k + b8Offset) := hpc3
    exact continueAt hpc11 (run_loop (L := Packed m0) (evenCount m0)
      (fun i _ hi ↦ by have := hi.left; omega) (fun _ _ hI ↦ packed_step hp hpre h0 hI) hI)
  · have hpc3 : st2.pc = Host.addrOf (k + b3Offset) := hF2 (by simp [show lenOf m0 < 6 by omega])
    refine exec_at (inf hp b3_in_code (by simp [b3])) run_b3 hwf3 (by intro l h; cases h) hpc3 hb2.match_body
      fun st3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.keep hpre hm3 (after_eq run_b3 ▸ mid_b3)
    simp only [PcOk] at hpc3
    have heq : 0 + 1 = nOf m0 := by omega
    exact continueAt (hpc3.trans (hp.label label_18_at))
      (tail hp hpre h0 heq hb3 ((hm3.regs .rax _ rfl).trans hax2) (hm3.regs .rdx _ rfl)
        ((hm3.regs .rsi _ rfl).trans hsi2) ((hm3.regs .rcx _ rfl).trans hcx2))

end

end NativeRustcVmX64.Whir.LanesOf
