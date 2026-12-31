module

public import NativeRustcVmX64.Sumcheck.Leaf.Pad

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: the last block

From `b98` (`At98`: the whole blocks permuted, the leaf's bounds in registers): `b98` and `b99` find
the leaf whole, `b100` to `b103` read lane `0`, and each lane after it reads its word while the word
is in the leaf (`chkB`, `rdB`, `jmpB`) or writes its lane back past it (`zeroB`), to `b168`
(`lastBlock`).
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks padLane finalState)
open NativeRustcVmX64.Sumcheck.RowsLeaf (ult_ofNat beq_ofNat add_ofNat mul_ofNat)
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

@[expose] public section

variable [Labels]

/-- **At `b98`**: the whole blocks permuted, the registers reloaded. -/
structure At98 (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (d : MachineData) : Prop where
  cm : Cm m0 8 d
  nb : NativeRustcVm.WordAt d.dmem (off (fb m0) 32) (nbk rows).toUInt64
  stp : NativeRustcVm.WordAt d.dmem (off (fb m0) 72) (stop rows (kk m0)).toUInt64
  ln : LanesAt d.dmem (fb m0) (Keccak.lane (wordBlocks (wv rows (kk m0)) (nbk rows)))
  rsi : reg d .rsi = BitVec.ofNat 64 rows.bytes.length
  rax : reg d .rax = BitVec.ofNat 64 (kk m0 * (8 * rows.width))
  rdi : reg d .rdi = BitVec.ofNat 64 (start rows (kk m0))
  rdx : ∃ h, reg d .rdx = BinOp.apply .merge .W8 h 0#64
  rbp : reg d .rbp = P
  r12 : reg d .r12 = reg m0 .rdi
  r14 : reg d .r14 = BitVec.ofNat 64 (8 * wid rows)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 (8 * wid rows)

/-- **The last block before lane `j`**, its index tested: at lane `j`'s read while its word is in
the leaf, else at its write past it. -/
structure Entry (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (j : Nat) (d : MachineData) :
    Prop extends LB rows m0 P j d where
  rax : reg d .rax = BitVec.ofNat 64 (17 * nbk rows + if j = 16 then 16 else 0)
  rcx : j < 16 → 17 * nbk rows + j < wid rows → reg d .rcx = BitVec.ofNat 64 (17 * nbk rows + j)

/-- The postcondition, reached. -/
abbrev Goal (rows : RowsW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Keccak256WordsLeafPost rows m0 st.data

/-- Where lane `j + 1` starts: its offset test while its word is in the leaf, else its write past
it. -/
def lanePos (rows : RowsW) (j : Fin 16) : Nat :=
  if 17 * nbk rows + (j.val + 1) < wid rows then (chkB j).pos
  else if h : j.val < 15 then (zeroB ⟨j.val + 1, by omega⟩).pos else b167Offset

end

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

theorem Geo.stk_in [Labels] (g : Geo a rows m0 P) {q : BitVec 64}
    (h : NativeRustcVm.InRange (fb m0) 336 q) : Stk m0 q := by
  have h1 := g.fb_toNat
  have h2 := g.sb_toNat
  have := g.rsp
  have hnw := g.fnw
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap at hnw ⊢; omega)] at h
  show NativeRustcVm.InRange _ _ _
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)]
  omega

/-! ## Arithmetic -/

theorem shl32_3 : ∀ n < 100, BinOp.apply .shl .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) =
    BitVec.ofNat 64 (8 * n) := by decide +kernel

theorem nextB_eval [Labels] {env : Env} {n : Nat} (h : env.regs .rax = BitVec.ofNat 64 n) (j : Nat) :
    (nextB j).eval env = BitVec.ofNat 64 (n + if j < 15 then j + 1 else 16) := by
  unfold nextB
  split
  · show env.regs .rax + BitVec.ofNat 64 (j + 1) = _
    rw [h, ← BitVec.ofNat_add]
  · show BitVec.ofNat 64 16 + env.regs .rax = _
    rw [h, ← BitVec.ofNat_add, Nat.add_comm]

theorem src_eval (P : BitVec 64) (s i : Nat) :
    P + BitVec.ofNat 64 s + BitVec.ofNat 64 (8 * i) = off P (s + 8 * i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [Host] {c0 : Nat}

/-! ## The last block's lanes -/

/-- A jump or a fall through to lane `j + 1`. -/
theorem lanePos_in (hp : Placed code c0) (rows : RowsW) (j : Fin 16) {st : MachineState}
    (h : 17 * nbk rows + (j.val + 1) < wid rows) (hpc : st.pc = Labels.label (aLblB j)) :
    st.pc = Host.addrOf (c0 + lanePos rows j) := by
  rw [lanePos, ite_eq_left h, hpc]
  exact hp.label (aLblB_at j)

/-- Past the leaf, the next lane's write. -/
theorem lanePos_out (hp : Placed code c0) (rows : RowsW) (j : Fin 16) {st : MachineState}
    (h : ¬ 17 * nbk rows + (j.val + 1) < wid rows)
    (hpc : st.pc = Labels.label (zLblB j.succ)) : st.pc = Host.addrOf (c0 + lanePos rows j) := by
  rw [lanePos, ite_eq_right h, hpc]
  split
  · rename_i h15
    exact hp.label (zLblB_at ⟨j.val + 1, by omega⟩)
  · rename_i h15
    have : j = 15 := Fin.ext (show j.val = 15 by omega)
    subst this
    exact hp.label label_153_at

/-- **Lane `j + 1`** of the last block. -/
theorem stepB (hp : Placed code c0) (g : Geo a rows m0 P) (j : Fin 15) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + lanePos rows j.castSucc))
    (h : Entry rows m0 P (j.val + 1) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + lanePos rows j.succ) ∧
      Entry rows m0 P (j.val + 2) st'.data) st := by
  have hW : wid rows ≤ 64 := g.hW
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hj := j.isLt
  have hrax : reg st.data .rax = BitVec.ofNat 64 (17 * nbk rows) := by
    rw [h.rax, ite_eq_right (by omega), Nat.add_zero]
  have hnext : (17 * nbk rows) + (if j.val + 1 < 15 then j.val + 1 + 1 else 16) =
      17 * nbk rows + (j.val + 2) := by split <;> omega
  unfold lanePos at hpc
  simp only [Fin.val_castSucc] at hpc
  by_cases hi : 17 * nbk rows + (j.val + 1) < wid rows
  · rw [ite_eq_left hi] at hpc
    obtain ⟨hx, hok, hrcx⟩ := chkB_cert j.castSucc
    obtain ⟨hin, hne, hnx⟩ := chkB_placed j.castSucc
    have hcr : chkReg j.castSucc.val = .rcx := ite_eq_left (by simp only [Fin.val_castSucc]; omega)
    rw [hcr] at hx hok hrcx
    refine exec_at (infix_of hin hne hp) hx (h.cm.wf0 g) nofun hpc h.cm.match0
      fun st1 hm1 hpc1 ↦ ?_
    obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok
    have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 (8 * (17 * nbk rows + (j.val + 1))) := by
      rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ hrcx]
      show BinOp.apply .shl .W32 (reg st.data .rcx) (BitVec.ofNat 64 3) = _
      rw [h.rcx (by omega) hi, shl32_3 _ (by omega)]
    have hcnd := pcc hpc1 (b := false) (by
      rw [leC_eval (env := frameEnv m0 st.data 336 []) (x := .reg .rbx)
        (y := .bin .shl .W32 (.reg .rcx) (.lit 3)) (n := 8 * wid rows)
        (n' := 8 * (17 * nbk rows + (j.val + 1))) (by omega) (by omega) h.rbx (by
          show BinOp.apply .shl .W32 (reg st.data .rcx) (BitVec.ofNat 64 3) = _
          rw [h.rcx (by omega) hi, shl32_3 _ (by omega)])]
      simp only [decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd
    have hpcR := next_pc hnx hcnd
    obtain ⟨hxr, hokr, hrax', hrcx'⟩ := rdB_cert ⟨j.val + 1, by omega⟩
    obtain ⟨hinr, hner, hnxr⟩ := rdB_placed ⟨j.val + 1, by omega⟩
    have hrd : chkBNext j.castSucc = (rdB ⟨j.val + 1, by omega⟩).pos := by
      obtain ⟨j, hj⟩ := j
      interval_cases j <;> rfl
    rw [hrd] at hpcR
    have hrbp1 : reg st1.data .rbp = P + BitVec.ofNat 64 (start rows (kk m0)) :=
      (hr1 .rbp rfl).trans h.rbp
    refine readLane g (infix_of hinr hner hp) hpcR hxr hokr
      (by unfold rdBExit; split <;> exact nofun) hc1 hi (by
        show reg st1.data .rbp + reg st1.data .rcx = _
        rw [hrbp1, hrcx1, src_eval])
      fun st2 hpc2 hr2 _ hm2 hwf2 hmem2 hfr2 hload ↦ ?_
    obtain ⟨hc2, hln2, -⟩ := lane_read g (j := j.val + 1) (by omega) hwf2 hm2 hmem2
      (x := pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows)
        (j.val + 1) (j.val + 1) ^^^ wv rows (kk m0) (17 * nbk rows + (j.val + 1)))
      (by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
        have hl1 : LanesAt st1.data.dmem (fb m0) (pre (wordBlocks (wv rows (kk m0)) (nbk rows))
          (wv rows (kk m0)) (17 * nbk rows) (j.val + 1)) := by rw [hd1]; exact h.ln
        erw [load_ofMachine (m := st1.data) rfl (hl1 (j.val + 1) (by omega))]
        rfl) hfr2 hc1 (by rw [hd1]; exact h.ln)
    rw [pre_succ] at hln2
    have hrax2 : reg st2.data .rax = BitVec.ofNat 64
        (17 * nbk rows + if j.val + 2 = 16 then 16 else 0) := by
      by_cases h15 : j.val + 1 = 15
      · rw [show reg st2.data .rax = _ from hm2.regs .rax _ (hrax' h15),
          nextB_eval (n := 17 * nbk rows) (show reg st1.data .rax = _ from
            (hr1 .rax rfl).trans hrax), hnext, ite_eq_left (by omega)]
        exact congrArg (fun n ↦ BitVec.ofNat 64 (17 * nbk rows + n)) (by omega)
      · rw [hr2 .rax (by simp only [regsB, ite_eq_left (show j.val + 1 < 15 by omega)]; rfl),
          hr1 .rax rfl, hrax, ite_eq_right (by omega), Nat.add_zero]
    have hrcx2 : j.val + 2 < 16 → reg st2.data .rcx =
        BitVec.ofNat 64 (17 * nbk rows + (j.val + 2)) := fun h16 ↦ by
      rw [show reg st2.data .rcx = _ from hm2.regs .rcx _ (hrcx' (show j.val + 1 < 15 by omega)),
        nextB_eval (n := 17 * nbk rows) (show reg st1.data .rax = _ from
          (hr1 .rax rfl).trans hrax), hnext]
    have hkeep : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15, .rbx],
        reg st2.data r = reg st.data r := fun r hr ↦
      (hr2 r (by
        unfold regsB; split <;> (revert r hr; decide))).trans (hr1 r (by revert r hr; decide))
    have hE : Entry rows m0 P (j.val + 2) st2.data :=
      ⟨⟨hc2, hln2, (hkeep _ (by simp)).trans h.rbp, (hkeep _ (by simp)).trans h.r12,
        (hkeep _ (by simp)).trans h.r14, (hkeep _ (by simp)).trans h.r15,
        (hkeep _ (by simp)).trans h.rbx⟩, hrax2, fun h16 _ ↦ hrcx2 h16⟩
    have hcond : (ltC (nextB (j.val + 1)) (.reg .r15)).eval (frameEnv m0 st1.data 336
        [(off P (start rows (kk m0) + 8 * (17 * nbk rows + (j.val + 1))), 8)]) =
        decide (17 * nbk rows + (j.val + 2) < wid rows) :=
      ultC_eval (by omega) (by omega)
        (by rw [nextB_eval (n := 17 * nbk rows) (show reg st1.data .rax = _ from
          (hr1 .rax rfl).trans hrax), hnext])
        (show reg st1.data .r15 = _ from (hr1 .r15 rfl).trans h.r15)
    unfold rdBExit at hpc2
    rw [ite_eq_right (by simp)] at hpc2
    have hc2' := pcc hpc2 (b := !decide (17 * nbk rows + (j.val + 2) < wid rows))
      (congrArg Bool.not hcond)
    by_cases hi' : 17 * nbk rows + (j.val + 2) < wid rows
    · simp only [hi', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2'
      have hpcJ := next_pc hnxr hc2'
      obtain ⟨hxj, hokj⟩ := jmpB_cert j
      obtain ⟨hinj, hnej⟩ := jmpB_placed j
      have hjp : rdBNext ⟨j.val + 1, by omega⟩ = (jmpB j).pos := by
        obtain ⟨j, hj⟩ := j
        interval_cases j <;> rfl
      rw [hjp] at hpcJ
      refine exec_at (infix_of hinj hnej hp) hxj (hc2.wf0 g) nofun hpcJ hc2.match0
        fun st3 hm3 hpc3 ↦ ?_
      obtain ⟨hc3, hd3, hr3⟩ := blkB g hc2 hm3 hokj
      simp only [PcOk] at hpc3
      refine .done _ ⟨lanePos_in hp rows j.succ hi' hpc3, ⟨hc3, by rw [hd3]; exact hln2,
        (hr3 .rbp rfl).trans hE.rbp, (hr3 .r12 rfl).trans hE.r12, (hr3 .r14 rfl).trans hE.r14,
        (hr3 .r15 rfl).trans hE.r15, (hr3 .rbx rfl).trans hE.rbx⟩,
        (hr3 .rax rfl).trans hE.rax, fun h16 h' ↦ (hr3 .rcx rfl).trans (hE.rcx h16 h')⟩
    · simp only [hi', decide_false, Bool.not_false, ↓reduceIte] at hc2'
      exact .done _ ⟨lanePos_out hp rows j.succ hi' hc2', hE⟩
  · rw [ite_eq_right hi, dite_eq_left (show j.val < 15 by omega)] at hpc
    obtain ⟨hx, hok, hrax', hrcx'⟩ := zeroB_cert ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero _)
    obtain ⟨hin, hne⟩ := zeroB_placed ⟨j.val + 1, by omega⟩
    refine exec_at (infix_of hin hne hp) hx (h.cm.wf0 g) nofun hpc h.cm.match0
      fun st1 hm1 hpc1 ↦ ?_
    have hwf := h.cm.wf0 g
    have hr1 := keepR h.cm.match0 hm1 hok.2.2 bodyS_some
    have hfr := Frame.of_block h.cm.fr hwf hm1 hok.1 slots_le
    obtain ⟨hc1, hln1, -⟩ := lane_read g (j := j.val + 1) (by omega) hwf hm1 hok.2.1
      (x := pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows)
        (j.val + 1) (j.val + 1) ^^^ wv rows (kk m0) (17 * nbk rows + (j.val + 1)))
      (by
        rw [wv_zero hi, UInt64.xor_zero]
        exact load_ofMachine rfl (h.ln _ (by omega))) hfr h.cm h.ln
    rw [pre_succ] at hln1
    have hrax1 : reg st1.data .rax = BitVec.ofNat 64
        (17 * nbk rows + if j.val + 2 = 16 then 16 else 0) := by
      by_cases h15 : j.val + 1 = 15
      · rw [show reg st1.data .rax = _ from hm1.regs .rax _ (hrax' h15),
          nextB_eval (n := 17 * nbk rows) (show reg st.data .rax = _ from hrax), hnext,
          ite_eq_left (by omega)]
        exact congrArg (fun n ↦ BitVec.ofNat 64 (17 * nbk rows + n)) (by omega)
      · rw [hr1 .rax (by simp only [regsB, ite_eq_left (show j.val + 1 < 15 by omega)]; rfl), hrax,
          ite_eq_right (by omega), Nat.add_zero]
    have hkeep : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15, .rbx],
        reg st1.data r = reg st.data r := fun r hr ↦
      hr1 r (by unfold regsB; split <;> (revert r hr; decide))
    have hi' : ¬ 17 * nbk rows + (j.val + 2) < wid rows := by omega
    have hcnd := pcc hpc1 (b := true) (by
      show (!(ltC (nextB (j.val + 1)) (.reg .r15)).eval (frameEnv m0 st.data 336 [])) = true
      rw [show (ltC (nextB (j.val + 1)) (.reg .r15)).eval (frameEnv m0 st.data 336 []) =
          decide (17 * nbk rows + (j.val + 2) < wid rows) from
        ultC_eval (by omega) (by omega)
          (by rw [nextB_eval (n := 17 * nbk rows) (show reg st.data .rax = _ from hrax), hnext])
          h.r15, decide_eq_false hi']
      rfl)
    simp only [↓reduceIte] at hcnd
    exact .done _ ⟨lanePos_out hp rows j.succ hi' hcnd, ⟨hc1, hln1, (hkeep _ (by simp)).trans h.rbp,
      (hkeep _ (by simp)).trans h.r12, (hkeep _ (by simp)).trans h.r14,
      (hkeep _ (by simp)).trans h.r15, (hkeep _ (by simp)).trans h.rbx⟩, hrax1,
      fun _ h' ↦ absurd h' hi'⟩

/-- Lanes `1` to `15`, from lane `j + 1` on. -/
theorem lanesB (hp : Placed code c0) (g : Geo a rows m0 P) (j : Fin 16) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + lanePos rows j))
    (h : Entry rows m0 P (j.val + 1) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + lanePos rows 15) ∧
      Entry rows m0 P 16 st'.data) st := by
  have hj := j.isLt
  by_cases h15 : j.val < 15
  · refine (stepB hp g ⟨j.val, h15⟩ hpc h).bind fun st' ⟨hpc', h'⟩ ↦ ?_
    exact lanesB hp g ⟨j.val + 1, by omega⟩ hpc' h'
  · have : j = 15 := Fin.ext (show j.val = 15 by omega)
    subst this
    exact .done _ ⟨hpc, h⟩
termination_by 16 - j.val

/-- **Lane `0`**, from `b100`. -/
theorem lane0B (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b100Offset)) (hcm : Cm m0 8 st.data)
    (hln : LanesAt st.data.dmem (fb m0) (Keccak.lane (wordBlocks (wv rows (kk m0)) (nbk rows))))
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (nbk rows))
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (start rows (kk m0)))
    (hrbp : reg st.data .rbp = P) (h12 : reg st.data .r12 = reg m0 .rdi)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 (8 * wid rows))
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (wid rows))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (8 * wid rows)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + lanePos rows 0) ∧
      Entry rows m0 P 1 st'.data) st := by
  have hW : wid rows ≤ 64 := g.hW
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hnb : nbk rows ≤ 3 := by omega
  refine exec_at (infix_of b100_in_code (by simp [b100]) hp) exit_b100 (hcm.wf0 g) nofun hpc
    hcm.match0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hok1, hrax1, hrbp1⟩ := ok_b100
  obtain ⟨hc1, hd1, hr1⟩ := blkB g hcm hm1 hok1
  have hn17 : (Sym.bin .add .W64 (.reg .rdx) (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx))
      (.lit 4))).eval (frameEnv m0 st.data 336 []) = BitVec.ofNat 64 (17 * nbk rows) := by
    show n17F (reg st.data .rdx) = _
    rw [hrdx, n17_val _ (by omega)]
  have hrax1' : reg st1.data .rax = BitVec.ofNat 64 (17 * nbk rows) :=
    (hm1.regs .rax _ hrax1).trans hn17
  have hrbp1' : reg st1.data .rbp = P + BitVec.ofNat 64 (start rows (kk m0)) := by
    rw [show reg st1.data .rbp = _ from hm1.regs .rbp _ hrbp1]
    show reg st.data .rdi + reg st.data .rbp = _
    rw [hrdi, hrbp, BitVec.add_comm]
  have hcnd := pcc hpc1 (b := !decide (17 * nbk rows < wid rows)) (by
    show (!(ltC _ (.reg .r15)).eval (frameEnv m0 st.data 336 [])) = _
    rw [show (ltC _ (.reg .r15)).eval (frameEnv m0 st.data 336 []) =
      decide (17 * nbk rows < wid rows) from ultC_eval (by omega) (by omega) hn17 h15])
  have hrdx1 := (hr1 .rdx rfl).trans hrdx
  have h121 := (hr1 .r12 rfl).trans h12
  have h141 := (hr1 .r14 rfl).trans h14
  have h151 := (hr1 .r15 rfl).trans h15
  have hbx1 := (hr1 .rbx rfl).trans hbx
  have hcond1 : ∀ d : MachineData, reg d .rax = BitVec.ofNat 64 (17 * nbk rows) →
      reg d .r15 = BitVec.ofNat 64 (wid rows) → ∀ rest,
      (ltC (nextB 0) (.reg .r15)).eval (frameEnv m0 d 336 rest) =
        decide (17 * nbk rows + 1 < wid rows) := fun d ha hw rest ↦
    ultC_eval (by omega) (by omega)
      (by rw [nextB_eval (n := 17 * nbk rows) (show (frameEnv m0 d 336 rest).regs .rax = _ from ha)]; rfl)
      hw
  by_cases h0 : 17 * nbk rows < wid rows
  swap
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte] at hcnd
    have hi' : ¬ 17 * nbk rows + 1 < wid rows := by omega
    refine exec_at (infix_of b104_in_code (by simp [b104]) hp) exit_b104 (hc1.wf0 g) nofun
      (hcnd.trans (hp.label label_88_at)) hc1.match0 fun st2 hm2 hpc2 ↦ ?_
    obtain ⟨hok2, hrcx2⟩ := ok_b104
    have hwf := hc1.wf0 g
    have hr2 := keepR hc1.match0 hm2 hok2.2.2 bodyS_some
    have hfr := Frame.of_block hc1.fr hwf hm2 hok2.1 slots_le
    obtain ⟨hc2, hln2, -⟩ := lane_read g (j := 0) (by omega) hwf hm2 hok2.2.1
      (x := pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows)
        0 0 ^^^ wv rows (kk m0) (17 * nbk rows + 0))
      (by
        rw [wv_zero (show ¬ 17 * nbk rows + 0 < wid rows by omega), UInt64.xor_zero, pre_zero]
        exact load_ofMachine rfl (by rw [hd1]; exact hln _ (by omega)))
      (f := pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) 0)
      hfr hc1 (by rw [pre_zero, hd1]; exact hln)
    rw [pre_succ] at hln2
    have hc := pcc hpc2 (b := true) (by
      show (!(ltC (nextB 0) (.reg .r15)).eval (frameEnv m0 st1.data 336 [])) = true
      rw [hcond1 _ hrax1' h151, decide_eq_false hi']
      rfl)
    simp only [↓reduceIte] at hc
    refine .done _ ⟨lanePos_out hp rows 0 hi' hc, ⟨hc2, hln2, (hr2 .rbp rfl).trans hrbp1',
      (hr2 .r12 rfl).trans h121, (hr2 .r14 rfl).trans h141, (hr2 .r15 rfl).trans h151,
      (hr2 .rbx rfl).trans hbx1⟩, (hr2 .rax rfl).trans hrax1', fun _ h' ↦ absurd h' hi'⟩
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b101_in_code (by simp [b101]) hp) exit_b101 (hc1.wf0 g) nofun
      (next_pc b100_next hcnd) hc1.match0 fun st2 hm2 hpc2 ↦ ?_
    obtain ⟨hok2, hrcx2⟩ := ok_b101
    obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 hok2
    have hn136 : (Sym.bin .add .W64 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 7))
        (.bin .mul .W64 (.reg .rdx) (.lit 8))).eval (frameEnv m0 st1.data 336 []) =
        BitVec.ofNat 64 (8 * (17 * nbk rows)) := by
      show n136F (reg st1.data .rdx) = _
      rw [hrdx1, n136_val _ (by omega)]
      congr 1
      omega
    have hrcx2' := (hm2.regs .rcx _ hrcx2).trans hn136
    have hcnd2 := pcc hpc2 (b := false) (by
      rw [leC_eval (env := frameEnv m0 st1.data 336 []) (x := .reg .rbx)
        (y := .bin .add .W64 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 7))
          (.bin .mul .W64 (.reg .rdx) (.lit 8))) (n := 8 * wid rows)
        (n' := 8 * (17 * nbk rows)) (by omega) (by omega) hbx1 hn136]
      simp only [decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd2
    have hpcR := next_pc b101_next hcnd2
    obtain ⟨hxr, hokr, -, hrcx'⟩ := rdB_cert 0
    obtain ⟨hinr, hner, hnxr⟩ := rdB_placed 0
    have hrbp2 := (hr2 .rbp rfl).trans hrbp1'
    have hrax2 := (hr2 .rax rfl).trans hrax1'
    have h152 := (hr2 .r15 rfl).trans h151
    refine readLane g (infix_of hinr hner hp) hpcR hxr hokr (by unfold rdBExit; exact nofun) hc2
      (i := 17 * nbk rows) h0 (by
        show reg st2.data .rbp + reg st2.data .rcx = _
        rw [hrbp2, show reg st2.data .rcx = _ from hrcx2', src_eval])
      fun st3 hpc3 hr3 _ hm3 hwf3 hmem3 hfr3 hload ↦ ?_
    have hln0 : LanesAt st2.data.dmem (fb m0)
        (pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) 0) := by
      rw [pre_zero, hd2, hd1]; exact hln
    obtain ⟨hc3, hln3, -⟩ := lane_read g (j := 0) (by omega) hwf3 hm3 hmem3
      (x := pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows)
        0 0 ^^^ wv rows (kk m0) (17 * nbk rows + 0))
      (by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
        erw [load_ofMachine (m := st2.data) rfl (hln0 0 (by omega))]
        rfl) hfr3 hc2 hln0
    rw [pre_succ] at hln3
    have hreg : ∀ r, ([Reg64.rcx].contains r) = false → reg st3.data r = reg st2.data r :=
      fun r hr ↦ hr3 r hr
    have hE : Entry rows m0 P 1 st3.data :=
      ⟨⟨hc3, hln3, (hreg .rbp rfl).trans hrbp2, (hreg .r12 rfl).trans ((hr2 .r12 rfl).trans h121),
        (hreg .r14 rfl).trans ((hr2 .r14 rfl).trans h141), (hreg .r15 rfl).trans h152,
        (hreg .rbx rfl).trans ((hr2 .rbx rfl).trans hbx1)⟩, (hreg .rax rfl).trans hrax2,
        fun _ _ ↦ by
          rw [show reg st3.data .rcx = _ from hm3.regs .rcx _ (hrcx' (by decide)),
            nextB_eval (n := 17 * nbk rows) (show reg st2.data .rax = _ from hrax2)]
          rfl⟩
    have hcond := hcond1 _ hrax2 h152
      [(off P (start rows (kk m0) + 8 * (17 * nbk rows)), 8)]
    simp only [rdBExit, Fin.val_zero, ↓reduceIte] at hpc3
    have hc := pcc hpc3 hcond
    by_cases hi' : 17 * nbk rows + 1 < wid rows
    · simp only [hi', decide_true, ↓reduceIte] at hc
      exact .done _ ⟨lanePos_in hp rows 0 hi' hc, hE⟩
    · simp only [hi', decide_false, Bool.false_eq_true, ↓reduceIte] at hc
      have hpcJ := next_pc hnxr hc
      rw [show rdBNext 0 = b103Offset from rfl] at hpcJ
      refine exec_at (infix_of b103_in_code (by simp [b103]) hp) exit_b103 (hc3.wf0 g) nofun hpcJ
        hc3.match0 fun st4 hm4 hpc4 ↦ ?_
      obtain ⟨hc4, hd4, hr4⟩ := blkB g hc3 hm4 ok_b103
      simp only [PcOk] at hpc4
      exact .done _ ⟨lanePos_out hp rows 0 hi' hpc4, ⟨hc4, by rw [hd4]; exact hln3,
        (hr4 .rbp rfl).trans hE.rbp, (hr4 .r12 rfl).trans hE.r12, (hr4 .r14 rfl).trans hE.r14,
        (hr4 .r15 rfl).trans hE.r15, (hr4 .rbx rfl).trans hE.rbx⟩,
        (hr4 .rax rfl).trans hE.rax, fun h16 h' ↦ absurd h' hi'⟩

/-- **Lane `16`** of the last block, to `b168`'s XOR. -/
theorem lane16B (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + lanePos rows 15)) (h : Entry rows m0 P 16 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + b169Offset) ∧
      LB rows m0 P 17 st'.data) st := by
  have hW : wid rows ≤ 64 := g.hW
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hrax : reg st.data .rax = BitVec.ofNat 64 (17 * nbk rows + 16) := by
    rw [h.rax, ite_eq_left rfl]
  -- `b168`: the word in RAX into lane `16`.
  have fin : ∀ {st : MachineState}, st.pc = Host.addrOf (c0 + b168Offset) →
      LB rows m0 P 16 st.data →
      reg st.data .rax = (wv rows (kk m0) (17 * nbk rows + 16)).toBitVec →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + b169Offset) ∧
        LB rows m0 P 17 st'.data) st := by
    intro st hpc h hax
    have hwf := h.cm.wf0 g
    refine exec_at (infix_of b168_in_code (by simp [b168]) hp) exit_b168 hwf nofun hpc h.cm.match0
      fun st1 hm1 hpc1 ↦ ?_
    have hok := ok_b168
    have hr1 := keepR h.cm.match0 hm1 hok.2.2 bodyS_some
    have hfr := Frame.of_block h.cm.fr hwf hm1 hok.1 slots_le
    obtain ⟨hc1, hln1, -⟩ := lane_read g (j := 16) (by omega) hwf hm1 hok.2.1
      (x := pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows)
        16 16 ^^^ wv rows (kk m0) (17 * nbk rows + 16))
      (by
        show BinOp.apply .xor .W64 ((frameEnv m0 st.data 336 []).load 0 (88 + 8 * 16) 8)
          (reg st.data .rax) = _
        erw [load_ofMachine (m := st.data) rfl (h.ln 16 (by omega)), hax]
        rfl) hfr h.cm h.ln
    rw [pre_succ] at hln1
    exact .done _ ⟨next_pc b168_next hpc1, hc1, hln1, (hr1 .rbp rfl).trans h.rbp,
      (hr1 .r12 rfl).trans h.r12, (hr1 .r14 rfl).trans h.r14, (hr1 .r15 rfl).trans h.r15,
      (hr1 .rbx rfl).trans h.rbx⟩
  unfold lanePos at hpc
  by_cases hi : 17 * nbk rows + 16 < wid rows
  · rw [ite_eq_left (show 17 * nbk rows + ((15 : Fin 16).val + 1) < wid rows from hi)] at hpc
    obtain ⟨hx, hok, hrax'⟩ := chkB_cert 15
    obtain ⟨hin, hne, hnx⟩ := chkB_placed 15
    have hcr : chkReg (15 : Fin 16).val = .rax := rfl
    rw [hcr] at hx hok hrax'
    refine exec_at (infix_of hin hne hp) hx (h.cm.wf0 g) nofun hpc h.cm.match0
      fun st1 hm1 hpc1 ↦ ?_
    obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok
    have hsh : (Sym.bin .shl .W32 (.reg .rax) (.lit 3)).eval (frameEnv m0 st.data 336 []) =
        BitVec.ofNat 64 (8 * (17 * nbk rows + 16)) := by
      show BinOp.apply .shl .W32 (reg st.data .rax) (BitVec.ofNat 64 3) = _
      rw [hrax, shl32_3 _ (by omega)]
    have hrax1 := (hm1.regs .rax _ hrax').trans hsh
    have hcnd := pcc hpc1 (b := false) (by
      rw [leC_eval (env := frameEnv m0 st.data 336 []) (x := .reg .rbx)
        (y := .bin .shl .W32 (.reg .rax) (.lit 3)) (n := 8 * wid rows)
        (n' := 8 * (17 * nbk rows + 16)) (by omega) (by omega) h.rbx hsh]
      simp only [decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd
    have hpcR := next_pc hnx hcnd
    rw [show chkBNext 15 = b166Offset from rfl] at hpcR
    have hrbp1 := (hr1 .rbp rfl).trans h.rbp
    refine readLane g (infix_of b166_in_code (by simp [b166]) hp) hpcR exit_b166 ok_b166.1
      nofun hc1 hi (by
        show reg st1.data .rbp + reg st1.data .rax = _
        rw [hrbp1, show reg st1.data .rax = _ from hrax1, src_eval])
      fun st2 hpc2 hr2 _ hm2 hwf2 _ hfr2 hload ↦ ?_
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf2 ok_b166.1.2.1
    have hax2 : reg st2.data .rax = (wv rows (kk m0) (17 * nbk rows + 16)).toBitVec :=
      (hm2.regs .rax _ ok_b166.2).trans hload
    have hc2 : Cm m0 8 st2.data := ⟨hfr2, by rw [hd2]; exact hc1.so⟩
    simp only [PcOk] at hpc2
    refine fin (hpc2.trans (hp.label label_154_at)) ⟨hc2, by rw [hd2, hd1]; exact h.ln,
      (hr2 .rbp rfl).trans hrbp1, (hr2 .r12 rfl).trans ((hr1 .r12 rfl).trans h.r12),
      (hr2 .r14 rfl).trans ((hr1 .r14 rfl).trans h.r14),
      (hr2 .r15 rfl).trans ((hr1 .r15 rfl).trans h.r15),
      (hr2 .rbx rfl).trans ((hr1 .rbx rfl).trans h.rbx)⟩ hax2
  · rw [ite_eq_right (show ¬ 17 * nbk rows + ((15 : Fin 16).val + 1) < wid rows from hi),
      dite_eq_right (show ¬ (15 : Fin 16).val < 15 by decide)] at hpc
    refine exec_at (infix_of b167_in_code (by simp [b167]) hp) exit_b167 (h.cm.wf0 g) nofun hpc
      h.cm.match0 fun st1 hm1 hpc1 ↦ ?_
    obtain ⟨hok1, hax1⟩ := ok_b167
    obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok1
    refine fin (next_pc b167_next hpc1) ⟨hc1, by rw [hd1]; exact h.ln, (hr1 .rbp rfl).trans h.rbp,
      (hr1 .r12 rfl).trans h.r12, (hr1 .r14 rfl).trans h.r14, (hr1 .r15 rfl).trans h.r15,
      (hr1 .rbx rfl).trans h.rbx⟩ ?_
    rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax1, wv_zero hi]
    rfl

/-- **The last block**, from `b98` to the padding at `b169`. -/
theorem lastBlock (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b98Offset)) (h : At98 rows m0 P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c0 + b169Offset) ∧
      LB rows m0 P 17 st'.data) st := by
  have hW : wid rows ≤ 64 := g.hW
  have hll := g.len_le
  have hkk := g.rowEnd
  rw [Nat.add_mul] at hkk
  have hw : rows.width = wid rows := rfl
  refine exec_at (infix_of b98_in_code (by simp [b98]) hp) exit_b98 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hok1, hrdx1⟩ := ok_b98
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok1
  obtain ⟨hh, hrdx⟩ := h.rdx
  have hflag : flag98.eval (frameEnv m0 st.data 336 []) = false := by
    have hu : CmpOp.apply .ult .W64 (reg st.data .rsi) (reg st.data .rax) = false := by
      rw [h.rsi, h.rax]
      rw [ult_ofNat (by omega) (by omega), decide_eq_false_iff_not]
      omega
    show (!(CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (reg st.data .rax)
      (if CmpOp.apply .ult .W64 (reg st.data .rsi) (reg st.data .rax) then 1#64 else 0#64))
      (reg st.data .rdx)) 0#64)) = false
    rw [hu, hrdx]
    simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.apply, BinOp.apply,
      NativeRustcVmX64.Sumcheck.low8_merge, low_ext]
    decide
  have hcnd := pcc hpc1 hflag
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd
  refine exec_at (infix_of b99_in_code (by simp [b99]) hp) exit_b99 (hc1.wf0 g) nofun
    (next_pc b98_next hcnd) hc1.match0 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 ok_b99
  have hstp : (Sym.load 0 72 8).eval (frameEnv m0 st1.data 336 []) =
      BitVec.ofNat 64 (stop rows (kk m0)) := load_ofMachine rfl (by rw [hd1]; exact h.stp)
  have hcnd2 := pcc hpc2 (b := false) (by
    rw [show (ltC (.load 0 72 8) (.reg .rbx)).eval (frameEnv m0 st1.data 336 []) =
        decide (stop rows (kk m0) < 8 * wid rows) from
      ultC_eval ((Nat.sub_le _ _).trans_lt (by omega)) (by omega) hstp
        ((hr1 .rbx rfl).trans h.rbx), decide_eq_false_iff_not]
    simp only [stop]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd2
  have hr : ∀ r, [Reg64.rax, .rdx].contains r = false → reg st2.data r = reg st.data r :=
    fun r h' ↦ (hr2 r rfl).trans (hr1 r h')
  refine (lane0B hp g (next_pc b99_next hcnd2) hc2 (by rw [hd2, hd1]; exact h.ln) ?_
    ((hr .rdi rfl).trans h.rdi) ((hr .rbp rfl).trans h.rbp) ((hr .r12 rfl).trans h.r12)
    ((hr .r14 rfl).trans h.r14) ((hr .r15 rfl).trans h.r15) ((hr .rbx rfl).trans h.rbx)).bind
    fun st3 ⟨hpc3, h3⟩ ↦ (lanesB hp g 0 hpc3 h3).bind fun _ ⟨hpc4, h4⟩ ↦ lane16B hp g hpc4 h4
  rw [hr2 .rdx rfl, show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1]
  exact load_ofMachine rfl h.nb

end

end NativeRustcVmX64.Sumcheck.Leaf
