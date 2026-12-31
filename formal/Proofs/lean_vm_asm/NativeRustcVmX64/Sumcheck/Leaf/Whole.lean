module

public import NativeRustcVmX64.Sumcheck.Leaf.Paths

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: the whole blocks

Block `b` from `b18`: lanes `0` to `16` read and XORed (`lanesA`), `keccak_f` and `b17`'s count
(`stepWhole`); every word of a whole block is in the leaf. `b96` and `b97` reload the leaf's bounds
(`reload`), at `b98`.
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVmX64.Sumcheck.RowsLeaf (add_ofNat beq_ofNat toBitVec_toUInt64)
open NativeRustcVmX64.Sumcheck.InsD (add64)

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

/-! ## Addresses -/

theorem nextA_eval [Labels] {env : Env} {b : Nat} (h : env.regs .r12 = BitVec.ofNat 64 (16 + 17 * b))
    {j : Nat} (hj : j < 16) :
    (nextA j).eval env = BitVec.ofNat 64 (17 * b + j + 1) := by
  unfold nextA
  split
  · show env.regs .r12 + BitVec.ofNat 64 (18446744073709551601 + j) = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show env.regs .r12 = _
    rw [h]
    congr 1
    omega

theorem srcA_eval [Labels] {env : Env} {b : Nat} {s : Nat} (j : Nat)
    (h13 : env.regs .r13 = P + BitVec.ofNat 64 (s + 128))
    (h14 : env.regs .r14 = BitVec.ofNat 64 (136 * b)) :
    (srcA j).eval env = off P (s + 8 * (17 * b + j)) := by
  show env.regs .r13 + env.regs .r14 + BitVec.ofNat 64 (18446744073709551488 + 8 * j) = _
  rw [h13, h14, off, show 18446744073709551488 + 8 * j = 2 ^ 64 - 128 + 8 * j from rfl,
    show s + 8 * (17 * b + j) = s + 136 * b + 8 * j by omega]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- `b18`'s index, `-16(%r12)`, its literal `l` abstract: the kernel does not unfold an addition
with it. -/
theorem idx0_eval [Labels] {env : Env} {b l : Nat} (h : env.regs .r12 = BitVec.ofNat 64 (16 + 17 * b))
    (hl : l = 18446744073709551600) (_hb : b < 4) :
    (Sym.bin .add .W64 (.reg .r12) (.lit l)).eval env = BitVec.ofNat 64 (17 * b) := by
  show env.regs .r12 + BitVec.ofNat 64 l = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable [Host] {c0 : Nat}

/-! ## A block's lanes -/

/-- **Lane `j`'s read** in block `b`: lane `j` absorbed, the loop's registers kept. -/
theorem readA (g : Geo a rows m0 P) {b : Nat} (j : Fin 16) {st : MachineState} {p : Nat}
    (hin : (rdA j).code.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (h : LA rows m0 P b j st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = (if j.val = 0 then Labels.label (aLblA 0)
          else Host.addrOf (p + (rdA j).code.length)) →
      LA rows m0 P b (j + 1) st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hW : wid rows ≤ 64 := g.hW
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hj := j.isLt
  have hb := h.hb
  have hi : 17 * b + j.val < wid rows := by omega
  have hi1 : 17 * b + j.val + 1 < wid rows := by omega
  obtain ⟨hx, hok⟩ := rdA_cert j
  refine readLane g hin hpc hx hok (by unfold rdAExit; split <;> exact nofun) h.cm hi
    (srcA_eval (env := frameEnv m0 st.data 336 _) j.val h.r13 h.r14)
    fun st' hpc' hr _ hm' hwf hmem hfr hload ↦ ?_
  obtain ⟨hc, hln, hkeep⟩ := lane_read g (j := j) (by omega) hwf hm' hmem
    (x := pre (wordBlocks (wv rows (kk m0)) b) (wv rows (kk m0)) (17 * b) j j ^^^
      wv rows (kk m0) (17 * b + j))
    (by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
      erw [load_ofMachine (m := st.data) rfl (h.ln j (by omega))]
      rfl) hfr h.cm h.ln
  rw [pre_succ] at hln
  have hr' : ∀ r ∈ [Reg64.r12, .r14, .r13, .rbp, .r15, .rbx], reg st'.data r = reg st.data r :=
    fun r h' ↦ hr r (by revert r h'; decide)
  refine cont st' ?_ ⟨hc, h.sl.keep fun o _ ho ↦ hkeep o ho, hln, (hr' _ (by simp)).trans h.r12,
    (hr' _ (by simp)).trans h.r14, (hr' _ (by simp)).trans h.r13,
    (hr' _ (by simp)).trans h.rbp, (hr' _ (by simp)).trans h.r15,
    (hr' _ (by simp)).trans h.rbx, h.hb⟩
  have hcond : (ltC (nextA j) (.reg .r15)).eval (frameEnv m0 st.data 336
      [(off P (start rows (kk m0) + 8 * (17 * b + j)), 8)]) = true := by
    rw [show (ltC (nextA j) (.reg .r15)).eval (frameEnv m0 st.data 336
        [(off P (start rows (kk m0) + 8 * (17 * b + j)), 8)]) =
        decide (17 * b + j.val + 1 < wid rows) from
      ultC_eval (by omega) (by omega)
        (nextA_eval (show (frameEnv m0 st.data 336 _).regs .r12 = _ from h.r12) hj)
        h.r15, decide_eq_true hi1]
  unfold rdAExit at hpc'
  by_cases h0 : j.val = 0
  · rw [ite_eq_left h0] at hpc'
    rw [ite_eq_left h0]
    have := pcc hpc' (b := true) (by
      have e : j = 0 := Fin.ext h0
      subst e
      exact hcond)
    simpa using this
  · rw [ite_eq_right h0] at hpc'
    rw [ite_eq_right h0]
    have := pcc hpc' (b := false) (by
      show (!(ltC (nextA j) (.reg .r15)).eval _) = false
      rw [hcond]; rfl)
    simpa using this

/-- **Lanes `1` to `15`**, from lane `i + 1`'s offset test. -/
theorem lanesA (hp : Placed code c0) (g : Geo a rows m0 P) {b : Nat} (i : Fin 16)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + (chkA i).pos))
    (h : LA rows m0 P b (i.val + 1) st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + (chkA 15).pos) ∧
      LA rows m0 P b 16 s.data) st := by
  have hi := i.isLt
  by_cases h15 : i.val < 15
  swap
  · have : i = 15 := Fin.ext (show i.val = 15 by omega)
    subst this
    exact .done _ ⟨hpc, h⟩
  have hW : wid rows ≤ 64 := g.hW
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hb := h.hb
  obtain ⟨hx, hok⟩ := chkA_cert i
  obtain ⟨hin, hne, hnx⟩ := chkA_placed i
  refine exec_at (infix_of hin hne hp) hx (h.cm.wf0 g) nofun hpc h.cm.match0
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok
  have hcnd := pcc hpc1 (b := false) (by
    rw [leC_eval (env := frameEnv m0 st.data 336 []) (x := .reg .rbx)
      (y := .bin .add .W64 (.reg .r14) (.lit (8 * (i.val + 1)))) (n := 8 * wid rows)
      (n' := 136 * b + 8 * (i.val + 1)) (by omega) (by omega) h.rbx (by
        show reg st.data .r14 + BitVec.ofNat 64 (8 * (i.val + 1)) = _
        rw [h.r14, ← BitVec.ofNat_add])]
    simp only [decide_eq_false_iff_not]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd
  have hpcR := next_pc hnx hcnd
  have hrd : chkANext i = (rdA ⟨i.val + 1, by omega⟩).pos := by
    obtain ⟨i, hi⟩ := i
    interval_cases i <;> rfl
  rw [hrd] at hpcR
  obtain ⟨hinr, hner, hnxr⟩ := rdA_placed ⟨i.val + 1, by omega⟩
  have hLA : LA rows m0 P b (i.val + 1) st1.data :=
    ⟨hc1, by rw [hd1]; exact h.sl, by rw [hd1]; exact h.ln, (hr1 .r12 rfl).trans h.r12,
      (hr1 .r14 rfl).trans h.r14, (hr1 .r13 rfl).trans h.r13, (hr1 .rbp rfl).trans h.rbp,
      (hr1 .r15 rfl).trans h.r15, (hr1 .rbx rfl).trans h.rbx, h.hb⟩
  refine readA g ⟨i.val + 1, by omega⟩ (infix_of hinr hner hp) hpcR hLA fun st2 hpc2 h2 ↦ ?_
  rw [ite_eq_right (show ¬ i.val + 1 = 0 by omega)] at hpc2
  have hpcJ := next_pc hnxr hpc2
  have hjp : rdANext ⟨i.val + 1, by omega⟩ = (jmpA ⟨i.val, h15⟩).pos := by
    obtain ⟨i, hi⟩ := i
    interval_cases i <;> rfl
  rw [hjp] at hpcJ
  obtain ⟨hxj, hokj⟩ := jmpA_cert ⟨i.val, h15⟩
  obtain ⟨hinj, hnej⟩ := jmpA_placed ⟨i.val, h15⟩
  refine exec_at (infix_of hinj hnej hp) hxj (h2.cm.wf0 g) nofun hpcJ h2.cm.match0
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hc3, hd3, hr3⟩ := blkB g h2.cm hm3 hokj
  simp only [PcOk] at hpc3
  refine lanesA hp g ⟨i.val + 1, by omega⟩ (hpc3.trans (hp.label (aLblA_at ⟨i.val + 1, by omega⟩)))
    ⟨hc3, by rw [hd3]; exact h2.sl, by rw [hd3]; exact h2.ln, (hr3 .r12 rfl).trans h2.r12,
      (hr3 .r14 rfl).trans h2.r14, (hr3 .r13 rfl).trans h2.r13, (hr3 .rbp rfl).trans h2.rbp,
      (hr3 .r15 rfl).trans h2.r15, (hr3 .rbx rfl).trans h2.rbx, h2.hb⟩
termination_by 16 - i.val

omit [Host] in
private theorem absorb_eq (A : KeccakState) (w : Nat → UInt64) (b : Nat) :
    (Vector.ofFn fun i : Fin 25 ↦ pre A w (17 * b) 17 i) =
      Native.Keccak.Proof.xorRate A (fun i ↦ w (17 * b + i)) := rfl

/-- Absorb one whole block and permute, leaving the loop after the last. -/
private theorem stepWhole (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} {b : Nat} (hpc : st.pc = Host.addrOf (c0 + b18Offset))
    (h : Whole rows m0 P b st.data) (hb : b < nbk rows) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf
      (c0 + if b + 1 = nbk rows then b96Offset else b18Offset) ∧ Whole rows m0 P (b + 1) s.data)
      st := by
  have hW : wid rows ≤ 64 := g.hW
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have h16 : 17 * b + 16 < wid rows := by omega
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) exit_b18 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun s0 hm0 hpc0 ↦ ?_
  obtain ⟨hc0, hd0, hr0⟩ := blkB g h.cm hm0 ok_b18
  have hcnd0 := pcc hpc0 (b := false) (by
    show (!(ltC _ (.reg .r15)).eval (frameEnv m0 st.data 336 [])) = false
    rw [show (ltC _ (.reg .r15)).eval (frameEnv m0 st.data 336 []) =
        decide (17 * b < wid rows) from ultC_eval (by omega) (by omega)
          (idx0_eval (env := frameEnv m0 st.data 336 []) h.r12 rfl (by omega)) h.r15,
      decide_eq_true (by omega : 17 * b < wid rows)]
    rfl)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd0
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) exit_b19 (hc0.wf0 g) nofun
    (next_pc b18_next hcnd0) hc0.match0 fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkB g hc0 hm1 ok_b19
  have hcnd1 := pcc hpc1 (b := false) (by
    rw [leC_eval (env := frameEnv m0 s0.data 336 []) (x := .reg .rbx) (y := .reg .r14)
      (n := 8 * wid rows) (n' := 136 * b) (by omega) (by omega) ((hr0 .rbx rfl).trans h.rbx)
      ((hr0 .r14 rfl).trans h.r14), decide_eq_false_iff_not]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd1
  have hr01 : ∀ r, [Reg64.rax].contains r = false → reg s1.data r = reg st.data r :=
    fun r h' ↦ (hr1 r rfl).trans (hr0 r h')
  have hLA : LA rows m0 P b 0 s1.data :=
    ⟨hc1, by rw [hd1, hd0]; exact h.sl, by rw [pre_zero, hd1, hd0]; exact h.ln,
      (hr01 .r12 rfl).trans h.r12, (hr01 .r14 rfl).trans h.r14, (hr01 .r13 rfl).trans h.r13,
      (hr01 .rbp rfl).trans h.rbp, (hr01 .r15 rfl).trans h.r15, (hr01 .rbx rfl).trans h.rbx, hb⟩
  refine readA g 0 (infix_of (rdA_placed 0).1 (rdA_placed 0).2.1 hp) (next_pc b19_next hcnd1)
    hLA fun s2 hpc2 h2 ↦ ?_
  rw [ite_eq_left (show ((0 : Fin 16).val = 0) from rfl)] at hpc2
  refine (lanesA hp g 0 (hpc2.trans (hp.label (aLblA_at 0))) h2).bind fun s3 ⟨hpc3, h3⟩ ↦ ?_
  -- Lane `16`: its offset test, its read into RAX.
  obtain ⟨hx, hok⟩ := chkA_cert 15
  obtain ⟨hin, hne, hnx⟩ := chkA_placed 15
  refine exec_at (infix_of hin hne hp) hx (h3.cm.wf0 g) nofun hpc3 h3.cm.match0
    fun s4 hm4 hpc4 ↦ ?_
  obtain ⟨hc4, hd4, hr4⟩ := blkB g h3.cm hm4 hok
  have hcnd4 := pcc hpc4 (b := false) (by
    rw [leC_eval (env := frameEnv m0 s3.data 336 []) (x := .reg .rbx)
      (y := .bin .add .W64 (.reg .r14) (.lit (8 * ((15 : Fin 16).val + 1)))) (n := 8 * wid rows)
      (n' := 136 * b + 8 * 16) (by omega) (by omega) h3.rbx (by
        show reg s3.data .r14 + BitVec.ofNat 64 (8 * 16) = _
        rw [h3.r14, ← BitVec.ofNat_add])]
    simp only [decide_eq_false_iff_not]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd4
  have hpcR := next_pc hnx hcnd4
  rw [show chkANext 15 = b95Offset from rfl] at hpcR
  have h413 : reg s4.data .r13 = P + BitVec.ofNat 64 (start rows (kk m0) + 128) :=
    (hr4 .r13 rfl).trans h3.r13
  have h414 : reg s4.data .r14 = BitVec.ofNat 64 (136 * b) := (hr4 .r14 rfl).trans h3.r14
  refine readLane g (infix_of b95_in_code (by simp [b95]) hp) hpcR exit_b95 ok_b95.1 nofun hc4
    h16 (by
      show reg s4.data .r13 + reg s4.data .r14 = _
      rw [h413, h414, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega)
    fun s5 hpc5 hr5 _ hm5 hwf5 _ hfr5 hload ↦ ?_
  have hd5 : s5.data.dmem = s4.data.dmem := hm5.dmem_eq hwf5 ok_b95.1.2.1
  have hax5 : reg s5.data .rax = (wv rows (kk m0) (17 * b + 16)).toBitVec :=
    (hm5.regs .rax _ ok_b95.2).trans hload
  have hc5 : Cm m0 8 s5.data := ⟨hfr5, by rw [hd5]; exact hc4.so⟩
  have hr45 : ∀ r, [Reg64.rax].contains r = false → reg s5.data r = reg s3.data r :=
    fun r h' ↦ (hr5 r h').trans (hr4 r h')
  simp only [PcOk] at hpc5
  let ret := (Host.addrOf (c0 + b16Offset + b16.length)).toBitVec
  have hwf := hc5.wf0 g (ret := ret)
  have hm := hc5.match0 (ret := ret)
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exit_b16 hwf (fun _ _ ↦ rfl)
    (hpc5.trans (hp.label label_12_at)) hm fun s6 hm6 hpc6 ↦ ?_
  obtain ⟨hmid, hmem, hk, hdi⟩ := ok_b16
  have hfr6 : Frame m0 336 slots 0 s6.data := Frame.of_block hc5.fr hwf hm6 hmid slots_le
  have hso := sameOutside_low hwf hm6 (r := 0) rfl (hi := 224) (by omega) (by rw [hmem]; decide)
  have hc6 : Cm m0 0 s6.data := ⟨hfr6, fun q hq ↦
    (hso q fun h' ↦ hq (g.stk_in (inRange_mono h' (by omega)))).trans (hc5.so q hq)⟩
  have hin6 : writesIn (after b16 bodyS) = true := by
    simp only [MidOk, Bool.and_eq_true] at hmid; exact hmid.1.1.2
  have hkeep : ∀ j, 8 ≤ j → j < 216 → s6.data.dmem.get? (off (fb m0) j) =
      s5.data.dmem.get? (off (fb m0) j) := fun j hj hj' ↦
    bytes_keep hwf hm6 hin6 (lo := 8) (hi := 216) (by omega)
      (fun w hw hr ↦ by
        rw [hmem] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · left; show 0 + 8 ≤ 8; omega
        · right; show 216 ≤ 216; omega) j hj hj'
  have hl16 : NativeRustcVm.WordAt s6.data.dmem (off (fb m0) 216)
      (pre (wordBlocks (wv rows (kk m0)) b) (wv rows (kk m0)) (17 * b) 16 16 ^^^
        wv rows (kk m0) (17 * b + 16)) := by
    have hw := wordAt_write hm6 (r := 0) (o := 216) rfl (by omega)
      (v := .bin .xor .W64 (.load 0 216 8) (.reg .rax)) (by rw [hmem]; decide)
    have hv : (Sym.bin .xor .W64 (.load 0 216 8) (.reg .rax)).eval
        (frameEnv m0 s5.data 336 [] (fun _ ↦ 0) ret) =
        (pre (wordBlocks (wv rows (kk m0)) b) (wv rows (kk m0)) (17 * b) 16 16 ^^^
          wv rows (kk m0) (17 * b + 16)).toBitVec := by
      show BinOp.apply .xor .W64 ((frameEnv m0 s5.data 336 [] (fun _ ↦ 0) ret).load 0
        (88 + 8 * 16) 8) (reg s5.data .rax) = _
      erw [load_ofMachine (m := s5.data) rfl (show NativeRustcVm.WordAt s5.data.dmem
        (off (fb m0) (88 + 8 * 16)) _ by rw [hd5, hd4]; exact h3.ln 16 (by omega)), hax5]
      rfl
    rwa [hv, UInt64.ofBitVec_toBitVec] at hw
  have hl6 : LanesAt s6.data.dmem (fb m0)
      (pre (wordBlocks (wv rows (kk m0)) b) (wv rows (kk m0)) (17 * b) 17) := by
    rw [← pre_succ]
    intro i hi
    by_cases h' : i = 16
    · subst h'
      simpa using hl16
    · simp only [h', ↓reduceIte]
      refine word_keep (fun j hj hj' ↦ ?_) (show NativeRustcVm.WordAt s5.data.dmem _ _ by
        rw [hd5, hd4]; exact h3.ln i hi)
      by_cases hlt : j < 216
      · exact hkeep j (by omega) hlt
      · exact bytes_keep hwf hm6 hin6 (lo := 224) (hi := 288) (by omega)
          (fun w hw hr ↦ by
            rw [hmem] at hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · left; show 0 + 8 ≤ 224; omega
            · left; show 216 + 8 ≤ 224; omega) j (by omega) (by omega)
  have hr6 := keepR hm hm6 hk bodyS_some
  refine callKf g hkf hpc6 hc6 ((hm6.regs .rdi _ hdi).trans (eval_ptr0 88)) hl6
    fun s7 hpc7 hc7 hl7 hcs hkeep7 ↦ ?_
  have hsl7 : Sl rows m0 P s7.data.dmem :=
    (show Sl rows m0 P s5.data.dmem by rw [hd5, hd4]; exact h3.sl).keep fun j hj hj' ↦
      (hkeep7 j (by omega) hj').trans (hkeep j (by omega) (by omega))
  rw [absorb_eq] at hl7
  have hr37 : ∀ r, calleeSaved r = true → [Reg64.rdi, .rsp].contains r = false →
      [Reg64.rax].contains r = false → reg s7.data r = reg s3.data r := fun r h1 h2 h3' ↦
    (hcs r h1).trans ((hr6 r h2).trans (hr45 r h3'))
  have hpc7' := next_pc b16_next hpc7
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 (hc7.wf0 g) nofun hpc7'
    hc7.match0 fun s8 hm8 hpc8 ↦ ?_
  obtain ⟨hok8, h128, h148⟩ := ok_b17
  obtain ⟨hc8, hd8, hr8⟩ := blkB g hc7 hm8 hok8
  have h714 : reg s7.data .r14 = BitVec.ofNat 64 (136 * b) := (hr37 .r14 rfl rfl rfl).trans h3.r14
  have h712 : reg s7.data .r12 = BitVec.ofNat 64 (16 + 17 * b) :=
    (hr37 .r12 rfl rfl rfl).trans h3.r12
  have h7bp : reg s7.data .rbp = BitVec.ofNat 64 (136 * nbk rows) :=
    (hr37 .rbp rfl rfl rfl).trans h3.rbp
  have ht := pcc hpc8 (b := decide (b + 1 = nbk rows)) (by
    show CmpOp.apply .eq .W64 (reg s7.data .rbp) (136#64 + reg s7.data .r14) = _
    rw [h7bp, h714, ← BitVec.ofNat_add, beq_ofNat (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega))
  refine .done _ ⟨?_, ⟨hc8, by rw [hd8]; exact hsl7, by rw [hd8]; exact hl7, ?_, ?_,
    (hr8 .r13 rfl).trans ((hr37 .r13 rfl rfl rfl).trans h3.r13),
    (hr8 .rbp rfl).trans h7bp,
    (hr8 .r15 rfl).trans ((hr37 .r15 rfl rfl rfl).trans h3.r15),
    (hr8 .rbx rfl).trans ((hr37 .rbx rfl rfl rfl).trans h3.rbx)⟩⟩
  · by_cases he : b + 1 = nbk rows
    · simp [he] at ht ⊢
      exact ht.trans (hp.label label_81_at)
    · simp [he] at ht ⊢
      exact next_pc b17_next ht
  · rw [show reg s8.data .r12 = _ from hm8.regs .r12 _ h128]
    show 17#64 + reg s7.data .r12 = _
    rw [h712, ← BitVec.ofNat_add]
    congr 1
    omega
  · rw [show reg s8.data .r14 = _ from hm8.regs .r14 _ h148]
    show 136#64 + reg s7.data .r14 = _
    rw [h714, ← BitVec.ofNat_add]
    congr 1
    omega

/-- Execute all whole blocks, to the reloads. -/
private theorem wholeLoop (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b18Offset))
    (h : Whole rows m0 P 0 st.data) (hn : nbk rows ≠ 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b96Offset) ∧
      Whole rows m0 P (nbk rows) s.data) st := by
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (c0 + b18Offset) ∧
    ∃ b, nbk rows - b = n ∧ b < nbk rows ∧ Whole rows m0 P b s.data)
    (fun n s ⟨hpc, b, _, hb, h⟩ ↦ ?_) ⟨hpc, 0, Nat.sub_zero _, by omega, h⟩
  refine Eventually.mono (stepWhole hp g hkf hpc h hb) fun s' ⟨hpc', h'⟩ ↦ ?_
  by_cases he : b + 1 = nbk rows
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inl ⟨hpc', he ▸ h'⟩
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inr ⟨nbk rows - (b + 1), by omega, hpc', b + 1, rfl, by omega, h'⟩

/-- `b96` and `b97`: the output, the width's bytes and the leaf's bounds reloaded. -/
private theorem reload (hp : Placed code c0) (g : Geo a rows m0 P)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b96Offset))
    (h : Whole rows m0 P (nbk rows) st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b98Offset) ∧
      At98 rows m0 P s.data) st := by
  refine exec_at (infix_of b96_in_code (by simp [b96]) hp) exit_b96 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hok1, hbp1, h121, h141⟩ := ok_b96
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok1
  refine exec_at (infix_of b97_in_code (by simp [b97]) hp) exit_b97 (hc1.wf0 g) nofun
    (next_pc b96_next hpc1) hc1.match0 fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hok2, hax2, hdx2, hsi2, hdi2⟩ := ok_b97
  obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 hok2
  have hsl1 : Sl rows m0 P s1.data.dmem := by rw [hd1]; exact h.sl
  refine .done _ ⟨next_pc b97_next hpc2, ⟨hc2, by rw [hd2, hd1]; exact h.sl.nb,
    by rw [hd2, hd1]; exact h.sl.stp, by rw [hd2, hd1]; exact h.ln,
    (hm2.regs .rsi _ hsi2).trans (load_ofMachine rfl hsl1.bl),
    (hm2.regs .rax _ hax2).trans (load_ofMachine rfl hsl1.kr),
    (hm2.regs .rdi _ hdi2).trans (load_ofMachine rfl hsl1.sta), ⟨0#64, ?_⟩,
    (hr2 .rbp rfl).trans ((hm1.regs .rbp _ hbp1).trans (load_ofMachine rfl h.sl.p)),
    (hr2 .r12 rfl).trans ((hm1.regs .r12 _ h121).trans (load_ofMachine rfl h.sl.out)),
    (hr2 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans (load_ofMachine rfl h.sl.len)),
    (hr2 .r15 rfl).trans ((hr1 .r15 rfl).trans h.r15),
    (hr2 .rbx rfl).trans ((hr1 .rbx rfl).trans h.rbx)⟩⟩
  have hbyte : (frameEnv m0 s1.data 336 []).load 0 23 1 = 0#64 := by
    have hb : BytesAt (frameEnv m0 s1.data 336 []).mem0
        ((frameEnv m0 s1.data 336 []).base 0 + BitVec.ofNat 64 23) [0] := by
      intro i hi
      have : i = 0 := by simpa using hi
      subst i
      change s1.data.dmem.get? (off (off (fb m0) 23) 0) = some 0
      rw [off_zero]
      exact hsl1.ovf
    rw [Env.load_of_bytesAt (n := 1) rfl hb]
    decide
  rw [show reg s2.data .rdx = _ from hm2.regs .rdx _ hdx2]
  show UnOp.apply (.zext .W8) .W32 ((frameEnv m0 s1.data 336 []).load 0 23 1) = _
  rw [hbyte]
  rfl

/-- The whole blocks' path, ending at the same place as the short one. -/
theorem fullPath (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b3Offset))
    (h : Dimensions rows m0 st.data) (hn : nbk rows ≠ 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b98Offset) ∧
      At98 rows m0 P s.data) st :=
  (fullSetup hp g hpc h).bind fun _ ⟨hp', h'⟩ ↦
    (wholeLoop hp g hkf hp' h' hn).bind fun _ ⟨hp'', h''⟩ ↦ reload hp g hp'' h''

end
end NativeRustcVmX64.Sumcheck.Leaf
