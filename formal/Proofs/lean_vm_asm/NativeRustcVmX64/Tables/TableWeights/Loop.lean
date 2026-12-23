module

public import NativeRustcVmX64.Tables.TableWeights.Mul

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Arrays
open NativeRustcVmX64.Vm.TableWeights NativeRustcVmX64.Field

public section

variable [Host] {k : Nat} {m : MachineData}

structure Ready (m : MachineData) (c : Nat) (s : MachineData) : Prop where
  it : It m c s
  hi : reg s .r13 = (ch m c).c1.toBitVec
  top : reg s .r9 = (ch m c).c2.toBitVec
  tall : ∀ x : BitVec 64, x = (ch m c).c0.toBitVec →
    ewArg (reg s .rbp ^^^ x) (reg s .r14) (reg s .rsi) = fac m c

omit [Host] in
private theorem elem_id (x : EW) : ewArg x.c0.toBitVec x.c1.toBitVec x.c2.toBitVec = x := rfl

private theorem after_load {E : Env} {A B : SState} {s t : MachineData} {c : Nat}
    (hI : It m c s) (h0 : Match E A s) (h1 : Match E B t) (hwf : E.WF)
    (hs : s.dmem = E.mem0) (hk : keepsAll A B (freeRegs slots) = true)
    (hr : ∀ r ∈ [.r8, .rcx, .r10], B.reg r = some (.reg r))
    (hregs : E.regs = (fun r ↦ reg s r)) : It m c t := by
  have hk' := hk
  simp only [keepsAll, Bool.and_eq_true, List.isEmpty_iff] at hk'
  have hmem : t.dmem = s.dmem := (h1.dmem_eq hwf hk'.2).trans hs.symm
  have gr : ∀ r ∈ [.r8, .rcx, .r10], reg t r = reg s r := by
    intro r hp
    exact (h1.regs _ _ (hr r hp)).trans (congrFun hregs r)
  exact ⟨hI.body.of_block h0 h1 hwf hs hk, hI.lt, (gr _ (by simp)).trans hI.coord,
    (gr _ (by simp)).trans hI.offset, (gr _ (by simp)).trans hI.point,
    fun p hp ↦ by simpa only [fw, hmem] using hI.fixed p hp,
    fun j hj ↦ by simpa only [wE, fw, hmem] using hI.weights j hj⟩

/-- Read the challenge and, on the in-bounds branch only, its equality-point coordinate. -/
theorem head_step (hp : Placed code k) (hpre : TableWeightsPre m) {c : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b10Offset)) (hI : It m c s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b3Offset) ∧ Ready m c s'.data) s := by
  obtain ⟨hS, _, _, _, hE, hPt, _⟩ := hpre
  let e := elemEnv m s.data F (reg m .r8) c
  obtain ⟨hwf, hm, hv⟩ := hI.body.elem hS hF (SliceIn.of_ok hPt) hI.lt
    (x := addS (.reg .r8) (.reg .rcx)) (o := 0) (ret := 0) (by
      change reg s.data .r8 + reg s.data .rcx = _
      rw [hI.point, hI.offset, add_ofNat_zero])
  have hv' := hv.trans (ch_eq hI.lt).symm
  have hc : c < 2 ^ 64 := Nat.lt_trans hI.lt (reg m .r9).isLt
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) b10_run hwf (by intro l h; cases h)
    hpc hm fun s₁ hm₁ hpc₁ ↦ ?_
  have i₁ := after_load hI hm hm₁ hwf rfl b10_keeps.1 b10_keeps.2 rfl
  have q1 : e.load 1 8 8 = (ch m c).c1.toBitVec := congrArg (fun x : EW ↦ x.c1.toBitVec) hv'
  have q2 : e.load 1 16 8 = (ch m c).c2.toBitVec := congrArg (fun x : EW ↦ x.c2.toBitVec) hv'
  have qb : reg s₁.data .rbp = 1#64 := hm₁.regs .rbp (.lit 1) rfl
  have qr13 : reg s₁.data .r13 = (ch m c).c1.toBitVec := (hm₁.regs .r13 (.load 1 8 8) rfl).trans q1
  have qr14 : reg s₁.data .r14 = (ch m c).c1.toBitVec := (hm₁.regs .r14 (.load 1 8 8) rfl).trans q1
  have qr9 : reg s₁.data .r9 = (ch m c).c2.toBitVec := (hm₁.regs .r9 (.load 1 16 8) rfl).trans q2
  have qrsi : reg s₁.data .rsi = (ch m c).c2.toBitVec := (hm₁.regs .rsi (.load 1 16 8) rfl).trans q2
  have hLen : e.load 0 168 8 = reg m .rcx := (load_fw rfl rfl _).trans (hI.fixed.get (by simp [kf]))
  have hcmp : (SBool.cmp .ult .W64 (.reg .r10) (L 168)).eval e = decide (c < (reg m .rcx).toNat) := by
    rw [eval_ult, eval_reg]
    change decide ((reg s.data .r10).toNat < (e.load 0 168 8).toNat) = _
    rw [hI.coord, hLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  change s₁.pc = (if (!(SBool.cmp .ult .W64 (.reg .r10) (L 168)).eval e) then Labels.label label_4
    else Host.addrOf (k + b11Offset)) at hpc₁
  rw [hcmp] at hpc₁
  by_cases he : c < (reg m .rcx).toNat
  · have hl : s₁.pc = Host.addrOf (k + b11Offset) := by simpa [he] using hpc₁
    let e₁ := elemEnv m s₁.data F (reg m .rdx) c
    obtain ⟨hwe, hme, hve⟩ := i₁.body.elem hS hF (SliceIn.of_ok hE) he
      (x := addS (L 96) (.reg .rcx)) (o := 0) (ret := 0) (by
        change e₁.load 0 96 8 + reg s₁.data .rcx = _
        have hptr := i₁.fixed.get (o := 96) (v := reg m .rdx) (by simp [kf])
        rw [load_fw (m0 := m) (st := s₁.data) rfl rfl 96, hptr, i₁.offset, add_ofNat_zero])
    have hve' := hve.trans (E_getD he).symm
    refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) b11_run hwe (by intro l h; cases h)
      hl hme fun s₂ hm₂ hpc₂ ↦ .done _ ?_
    have i₂ := after_load i₁ hme hm₂ hwe rfl b11_keeps.1 b11_keeps.2 rfl
    refine ⟨by
      simpa only [PcOk, hp.label label_4_at, show label_4Offset = b3Offset from rfl] using hpc₂, i₂,
      (hm₂.regs .r13 (.reg .r13) rfl).trans qr13, (hm₂.regs .r9 (.reg .r9) rfl).trans qr9, ?_⟩
    intro x hx
    change ewArg (s₂.data.regs.get64 .rbp ^^^ x) (s₂.data.regs.get64 .r14) (s₂.data.regs.get64 .rsi) = _
    rw [hm₂.regs .rbp (xorS (.load 1 0 8) (.lit 1)) rfl,
      hm₂.regs .r14 (xorS (.load 1 8 8) (.reg .r13)) rfl,
      hm₂.regs .rsi (xorS (.load 1 16 8) (.reg .r9)) rfl]
    change ewArg ((e₁.load 1 0 8 ^^^ 1#64) ^^^ x) (e₁.load 1 8 8 ^^^ reg s₁.data .r13)
      (e₁.load 1 16 8 ^^^ reg s₁.data .r9) = _
    rw [qr13, qr9, hx, ewArg_xor, elem_id, ewArg_xor_lo, hve']
    rfl
  · refine .done _ ⟨by simpa [he, hp.label label_4_at, show label_4Offset = b3Offset from rfl] using hpc₁,
      i₁, qr13, qr9, ?_⟩
    intro x hx
    rw [qb, qr14, qrsi, hx, BitVec.xor_comm, ewArg_xor_lo, elem_id, fac, E_getD_ge (by omega)]
    rfl

/-- Commit the sixth product, and compare the incremented input pointer to the one-past end. -/
theorem finish_turn (hp : Placed code k) (hpre : TableWeightsPre m) {c : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b9Offset)) (hI : Round m c 6 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b10Offset) ∧ It m (c + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b12Offset) ∧ Fin m s'.data)) s := by
  obtain ⟨hS, _, _, _, _, hPt, _⟩ := hpre
  have hwf := hI.body.wf (vars := fun _ ↦ 0) (ret := 0) hS hF
  have hm : Match (localEnv m s.data) (postMulS 5) s.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨hI.body.rsp, ?_, trivial⟩ trivial trivial trivial
    change reg s.data .rbx = fb m + BitVec.ofInt 64 (woff 5)
    rw [hI.ptr (by native_decide), BitVec.ofInt_natCast]
  refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) b9_run hwf (by intro l h; cases h)
    hpc hm fun s' hm' hc ↦ ?_
  obtain ⟨hr, hframe, wlast, hk⟩ := b9_ok
  have hb := hI.body.of_frame hS hF hwf hm hm' b9_keeps hframe (by native_decide) slots_ok
  have hf := hI.fixed.congr fun o ho ↦ fw_keep hm' rfl rfl (kfo_bound _ ho).2 (hk _ (List.mem_append_left _ ho))
  have hW : Weights m s'.data (c + 1) := by
    intro i hi
    by_cases h5 : i = 5
    · subst i
      have hwr : wE m s'.data (woff 5) = wE m s.data 16 :=
        (wE_write hm' rfl (by native_decide) wlast).trans (eval_scratch (m0 := m) (st := s.data) rfl rfl)
      exact hwr.trans (hI.prod (by native_decide))
    · obtain ⟨a, b, d⟩ := weights_mem hi h5
      rw [wE_keep hm' rfl rfl (Nat.le_trans (woff_bound hi) (by native_decide))
        (fun o ho ↦ hk _ (List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl <;> assumption))), hI.weights i hi, ite_eq_left (by omega)]
  obtain ⟨h64, h80, h200⟩ := hI.spill (by native_decide)
  have hr8 : reg s'.data .r8 = reg m .r8 := (hm'.regs _ _ (hr (.r8, L 160) (by simp))).trans
    ((load_fw rfl rfl _).trans (hI.fixed.get (by simp [kf])))
  have hr10 : reg s'.data .r10 = BitVec.ofNat 64 (c + 1) := by
    change s'.data.regs.get64 .r10 = _
    rw [hm'.regs _ _ (hr (.r10, addS (L 64) (.lit 1)) (by simp))]
    change (localEnv m s.data).load 0 64 8 + 1#64 = _
    rw [load_fw (m0 := m) (st := s.data) rfl rfl, h64, ← BitVec.ofNat_add]
  have hrcx : reg s'.data .rcx = BitVec.ofNat 64 (24 * (c + 1)) := by
    change s'.data.regs.get64 .rcx = _
    rw [hm'.regs _ _ (hr (.rcx, addS (.lit 24) (L 80)) (by simp))]
    change 24#64 + (localEnv m s.data).load 0 80 8 = _
    rw [load_fw (m0 := m) (st := s.data) rfl rfl, h80, ← BitVec.ofNat_add]
    congr 1
    omega
  have hcmp : (24#64 + (localEnv m s.data).load 0 200 8 ==
      (localEnv m s.data).load 0 152 8) = decide (c + 1 = n m) := by
    have he := hI.fixed.get (o := 152) (v := endp m) (by simp [kf])
    rw [load_fw rfl rfl, load_fw rfl rfl, h200, he, endp]
    rw [← BitVec.add_assoc, BitVec.add_comm (24#64) (reg m .r8), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hn := lt_of_offStack hPt.1.2 hPt.2
    have hbnd : 24 * n m < 2 ^ 64 := hn
    have hle : c + 1 ≤ n m := by have := hI.lt; omega
    change (reg m .r8 + BitVec.ofNat 64 (24 + 24 * c) ==
        reg m .r8 + BitVec.ofNat 64 (24 * n m)) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, bv_add_left_cancel, ← beq_iff_eq, ofNat_beq (by omega) hbnd,
      decide_eq_true_eq, decide_eq_true_eq]
    omega
  change s'.pc = (if (24#64 + (localEnv m s.data).load 0 200 8 == (localEnv m s.data).load 0 152 8)
    then Labels.label label_5 else Host.addrOf (k + b10Offset)) at hc
  rw [hcmp] at hc
  by_cases hn : c + 1 = n m
  · exact .done _ (Or.inr ⟨by simpa [hn, hp.label label_5_at, show label_5Offset = b12Offset from rfl] using hc, hb,
      hf.get (by simp [kf]), hn ▸ hW⟩)
  · exact .done _ (Or.inl ⟨by simpa [hn] using hc, hb, by have := hI.lt; omega,
      hr10, hrcx, hr8, hf, hW⟩)

end
end NativeRustcVmX64.Tables.TableWeights
