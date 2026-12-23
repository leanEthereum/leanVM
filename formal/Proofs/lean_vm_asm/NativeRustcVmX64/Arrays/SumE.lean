module

public import NativeRustcVmX64.Arrays.SumE.Exec
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmX64.Code.Vm.SumE.Names
public meta import NativeRustcVmX64.Arrays.SumE.Exec

namespace NativeRustcVmX64.Arrays.SumE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SumE NativeVm.Model NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWAt)

private abbrev out (m : MachineData) := reg m .rdi
private abbrev src (m : MachineData) := reg m .rsi
private abbrev len (m : MachineData) := (reg m .rdx).toNat
private abbrev xs (m : MachineData) := ewsOf m.dmem (src m) (len m)
private abbrev atIndex (m : MachineData) (i : Nat) := src m + BitVec.ofNat 64 (24 * i)
private abbrev sumRegs (s : MachineData) := ewArg (reg s .r8) (reg s .rcx) (reg s .rax)

private def acc (m : MachineData) (i : Nat) : EW := ((xs m).take i).foldl (· + ·) 0

private theorem sumE_eq_acc (m : MachineData) : sumE (slice m (src m) (reg m .rdx)) = acc m (len m) := by
  unfold slice acc
  rw [NativeRustcVm.sumE_eq, List.take_of_length_le (by simp)]

private theorem acc_succ (m : MachineData) {i : Nat} (h : i < len m) :
    acc m (i + 1) = acc m i + (xs m)[i]'(by simpa using h) :=
  NativeRustcVm.foldl_take_succ _ _ _ _

private structure Base (m s : MachineData) : Prop where
  rsp : rspOf s = rspOf m
  regs : ∀ r ∈ calleeRegs ++ [.rdi, .rsi], reg s r = reg m r
  mem : s.dmem = m.dmem

private theorem Base.step [Labels] {m s s' : MachineData} {env : Env} {S T : SState} {rs : List Reg64}
    (hb : Base m s) (hm : Match env S s) (hm' : Match env T s') (hwf : env.WF) (hd : env.mem0 = s.dmem)
    (hk : keepsAll S T rs = true) (hr : ∀ r ∈ calleeRegs ++ [.rdi, .rsi], r ∈ rs) :
    Base m s' ∧ ∀ r ∈ rs, reg s' r = reg s r := by
  unfold keepsAll at hk
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
  obtain ⟨hregs, hmem⟩ := hk
  have e := regs_eq_of hm hm' hregs
  exact ⟨⟨(e .rsp (by simp)).trans hb.rsp, fun r h ↦ (e r (by simp [hr r h])).trans (hb.regs r h),
    (hm'.dmem_eq hwf hmem).trans (hd.trans hb.mem)⟩, fun r h ↦ e r (by simp [h])⟩

private theorem keepsInputs (r : Reg64) (h : r ∈ calleeRegs ++ [.rdi, .rsi]) :
    r ∈ calleeRegs ++ [.rdi, .rsi, .rdx] := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · apply List.mem_append_right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    exact h.elim Or.inl (fun h ↦ Or.inr (Or.inl h))

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ SumEPost m s.data

variable [Host] {k : Nat}

private theorem finish {m : MachineData} {s : MachineState} {b : List Directive} {kb : Nat} {S : SState}
    (hpre : SumEPre m) (hb : Base m s.data) (ha : sumRegs s.data = acc m (len m))
    (hplace : b.IsInfixAt Host.prog kb) (hexec : exec b outS = some (S, .ret (.load 0 0 8)))
    (hpc : s.pc = Host.addrOf kb)
    (hregs : keepsRegs outS S calleeRegs = true) (hsp : S.reg .rsp = some (.ptr 0 8))
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24)
    (hw0 : ∀ j < 8, findWrite 1 (0 + j) S.mem = some (.reg .r8, j))
    (hw1 : ∀ j < 8, findWrite 1 (0 + 8 + j) S.mem = some (.reg .rcx, j))
    (hw2 : ∀ j < 8, findWrite 1 (0 + 16 + j) S.mem = some (.reg .rax, j)) :
    Eventually (step1 Host.exe) (Post m) s := by
  have hS := hpre.1
  have hO := hpre.2.2.2.1
  let e := Env.ofMachine s.data [(stackBelow m 0, 8), (out m, 24)]
  have hwf : e.WF := wf_two hS (by rw [hb.mem]; exact fun _ h ↦ h)
    ⟨fun i hi ↦ by rw [hb.mem]; exact hO.1.1 i hi, hO.1.2⟩ (offStack_apart_frame hS le_rfl hO.2)
  have hm : Match e outS s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · change rspOf s.data = stackBelow m 0 + BitVec.ofInt 64 0
      rw [hb.rsp]; simp [stackBelow]
    · change reg s.data .rdi = out m + BitVec.ofInt 64 0
      simpa using hb.regs .rdi (by simp)
  refine exec_at hplace hexec hwf (by intro l h; cases h) hpc hm fun s' hm' hpc' ↦ .done _ ?_
  have hret := load_ret2 (m0 := m) (F := 0) hS (fun j _ ↦ by rw [hb.mem]) (rs := [(out m, 24)])
    (vars := fun _ ↦ 0) (ret := 0)
  refine ⟨hpc'.trans hret, ?_, ?_, ?_, ?_, ?_⟩
  · change s'.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ hsp]
    exact frame_rsp 0 8
  · have hh := ewAt_of_writes hm' (r := 1) (o := 0) rfl (by native_decide) hw0 hw1 hw2
    rw [sumE_eq_acc, ← ha]
    simpa only [add_ofNat_zero, eval_reg, e, Env.ofMachine_regs] using hh
  · intro p h
    rw [hm'.get?_mem0 hwf (fun h' ↦ h (Or.inl (written_region (r := 1) rfl hwf le_rfl hw h')))]
    exact hb.mem ▸ rfl
  · intro r hr
    exact (regs_eq_of hm hm' hregs r (mem_calleeRegs hr)).trans
      (hb.regs r (List.mem_append_left _ (mem_calleeRegs hr)))
  · intro p h
    apply hm'.kept hwf p
    change (s.data.dmem.get? p).isSome
    rwa [hb.mem]

omit [Host] in
private theorem atRead {m s : MachineData} {i n : Nat} (hpre : SumEPre m) (hb : Base m s)
    (hn : 0 < n) (hi : 24 * i + n ≤ 24 * len m) : (Env.ofMachine s [(atIndex m i, n)]).WF := by
  have hR := hpre.2.2.1.1
  have hN : (src m).toNat + 24 * len m ≤ 2 ^ 64 := hR.2
  refine Env.wf_of ⟨⟨fun j hj ↦ ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
  · change (s.dmem.get? (atIndex m i + BitVec.ofNat 64 j)).isSome
    rw [NativeRustcVm.addr_add, hb.mem]
    exact hR.1 _ (by change 24 * i + j < 24 * len m; omega)
  · change (atIndex m i).toNat + n ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
private theorem readVal {m s : MachineData} {n i o j : Nat} (hb : Base m s) (hj : j < len m)
    (ho : 24 * i + o = 24 * j) :
    let e := Env.ofMachine s [(atIndex m i, n)]
    ewArg (e.load 0 o 8) (e.load 0 (o + 8) 8) (e.load 0 (o + 16) 8) = (xs m)[j]'(by simpa using hj) := by
  dsimp only
  rw [← ewOf_loads, NativeRustcVm.getElem_ewsOf]
  change ewOf s.dmem (atIndex m i + BitVec.ofNat 64 o) = _
  rw [hb.mem, NativeRustcVm.addr_add, ho]

private theorem finishPair (hp : Placed code k) {m : MachineData} {s : MachineState}
    (hpre : SumEPre m) (hb : Base m s.data) (ha : sumRegs s.data = acc m (len m))
    (hpc : s.pc = Host.addrOf (k + b4Offset)) : Eventually (step1 Host.exe) (Post m) s :=
  finish hpre hb ha (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hpc
    (by native_decide) rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private theorem tail (hp : Placed code k) {m : MachineData} {s : MachineState} {i : Nat}
    (hpre : SumEPre m) (hb : Base m s.data) (ha : sumRegs s.data = acc m i)
    (hi : i + 1 = len m) (h9 : reg s.data .r9 = BitVec.ofNat 64 i)
    (hpc : s.pc = Host.addrOf (k + b8Offset)) : Eventually (step1 Host.exe) (Post m) s := by
  let e := Env.ofMachine s.data [(atIndex m i, 24)]
  have hwf := atRead hpre hb (n := 24) (i := i) (by native_decide) (by omega)
  have hm : Match e tailS s.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    simp only [eval_add, eval_mul, eval_lit, eval_reg, Env.ofMachine_regs]
    change reg s.data .rsi + ((reg s.data .r9 + reg s.data .r9 * 2#64) * 8#64) = _
    have hi64 : i < 2 ^ 64 := by have h : len m ≤ 16 := hpre.2.1; omega
    rw [hb.regs .rsi (by simp), h9, ewBytesIndex, toNat_ofNat_lt hi64]
    simp
  have hPlace : (tailLoad ++ tailReturn).IsInfixAt Host.prog (k + b8Offset) := by
    rw [tailLoad, tailReturn, List.take_append_drop]
    exact b8_in_code.trans hp.1 (by simp [b8])
  obtain ⟨hl, hr⟩ := hPlace.append
  refine exec_at hl run_tail hwf (by intro l h; cases h) hpc hm fun s' hm' hpc' ↦ ?_
  obtain ⟨hb', _⟩ := hb.step hm hm' hwf rfl (after_eq run_tail ▸ tail_keeps) (fun _ h ↦ h)
  have ha' : sumRegs s'.data = acc m (len m) := by
    have hv := readVal (n := 24) (i := i) (o := 0) hb (show i < len m by omega) (by omega)
    change ewArg (s'.data.regs.get64 .r8) (s'.data.regs.get64 .rcx) (s'.data.regs.get64 .rax) = _
    rw [hm'.regs .r8 _ rfl, hm'.regs .rcx _ rfl, hm'.regs .rax _ rfl]
    simp only [eval_xor, eval_reg, eval_load]
    change ewArg (reg s.data .r8 ^^^ e.load 0 0 8) (reg s.data .rcx ^^^ e.load 0 8 8)
      (reg s.data .rax ^^^ e.load 0 16 8) = _
    rw [ewArg_xor]
    change sumRegs s.data + _ = _
    rw [ha, hv, ← acc_succ m (show i < len m by omega), hi]
  exact finish hpre hb' ha' hr run_return hpc' (by native_decide) rfl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  base : Base m s
  lt : 2 * (i + 1) ≤ len m
  rdx : reg s .rdx = reg m .rdx
  r9 : reg s .r9 = BitVec.ofNat 64 (2 * i)
  r10 : reg s .r10 = BitVec.ofNat 64 (2 * (len m / 2))
  r11 : reg s .r11 = atIndex m (2 * i) + 40#64
  sum : sumRegs s = acc m (2 * i)

private theorem pair (hp : Placed code k) {m : MachineData} {s : MachineState} {i : Nat}
    (hpre : SumEPre m) (hpc : s.pc = Host.addrOf (k + b6Offset)) (hI : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨ (s'.pc = Host.addrOf (k + b6Offset) ∧ Inv m (i + 1) s'.data)) s := by
  have hlen : len m ≤ 16 := hpre.2.1
  have hlt := hI.lt
  let e := Env.ofMachine s.data [(atIndex m (2 * i), 48)]
  have hwf := atRead hpre hI.base (n := 48) (i := 2 * i) (by native_decide) (by omega)
  have hm : Match e pairS s.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hI.r11, trivial⟩ trivial trivial trivial
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hwf (by intro l h; cases h) hpc hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hb1, hregs⟩ := hI.base.step hm hm1 hwf rfl (after_eq run_b6 ▸ b6_keeps) keepsInputs
  have hrDx : reg s1.data .rdx = reg m .rdx := (hregs .rdx (by simp)).trans hI.rdx
  have hr := readVal (n := 48) (i := 2 * i) (o := 0) hI.base (show 2 * i < len m by omega) (by omega)
  have hr' := readVal (n := 48) (i := 2 * i) (o := 24) hI.base (show 2 * i + 1 < len m by omega) (by omega)
  have ha : sumRegs s1.data = acc m (2 * (i + 1)) := by
    change ewArg (s1.data.regs.get64 .r8) (s1.data.regs.get64 .rcx) (s1.data.regs.get64 .rax) = _
    rw [hm1.regs .r8 _ rfl, hm1.regs .rcx _ rfl, hm1.regs .rax _ rfl]
    simp only [eval_reg, eval_xor, eval_load]
    change ewArg ((reg s.data .r8 ^^^ e.load 0 0 8) ^^^ e.load 0 24 8)
      ((reg s.data .rcx ^^^ e.load 0 8 8) ^^^ e.load 0 32 8)
      ((reg s.data .rax ^^^ e.load 0 16 8) ^^^ e.load 0 40 8) = _
    rw [ewArg_xor, ewArg_xor]
    change sumRegs s.data + _ + _ = _
    rw [hI.sum, hr, hr', show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
      acc_succ m (by omega), acc_succ m (by omega)]
  have hnext : 2#64 + BitVec.ofNat 64 (2 * i) = BitVec.ofNat 64 (2 * (i + 1)) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hr9 : reg s1.data .r9 = BitVec.ofNat 64 (2 * (i + 1)) := by
    change s1.data.regs.get64 .r9 = _
    rw [hm1.regs .r9 _ rfl, eval_add, eval_reg, eval_lit]
    change 2#64 + reg s.data .r9 = _
    rw [hI.r9, hnext]
  simp only [PcOk, Nat.add_assoc, show b6Offset + b6.length = b7Offset by native_decide] at hpc1
  rw [eval_not, eval_cmp_eq, eval_reg, eval_add, eval_lit, eval_reg] at hpc1
  change s1.pc = (if (!(reg s.data .r10 == 2#64 + reg s.data .r9)) = true then
    Labels.label label_5 else Host.addrOf (k + b7Offset)) at hpc1
  rw [hI.r10, hI.r9, hnext, ofNat_beq (by omega) (by omega)] at hpc1
  obtain ⟨hT, hNo⟩ := pc_cond hpc1
  by_cases hmore : i + 1 < len m / 2
  · refine .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_5_at), hb1, by omega, hrDx, hr9,
      hm1.regs .r10 (.reg .r10) rfl |>.trans hI.r10, ?_, ha⟩)
    change s1.data.regs.get64 .r11 = _
    rw [hm1.regs .r11 (.ptr 0 88) rfl]
    change atIndex m (2 * i) + BitVec.ofNat 64 88 = atIndex m (2 * (i + 1)) + BitVec.ofNat 64 40
    rw [NativeRustcVm.addr_add, NativeRustcVm.addr_add]
    exact addr_eq (by omega)
  · have hdone : i + 1 = len m / 2 := by omega
    refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) run_b7 (Env.wf_nil _) (by intro l h; cases h)
      (hNo (by simp [hdone])) (match_nil _) fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨hb2, _⟩ := hb1.step (match_nil _) hm2 (Env.wf_nil _) rfl (after_eq run_b7 ▸ b7_keeps) keepsInputs
    have ha2 : sumRegs s2.data = acc m (2 * (i + 1)) := by
      change ewArg (s2.data.regs.get64 .r8) (s2.data.regs.get64 .rcx) (s2.data.regs.get64 .rax) = _
      rw [hm2.regs .r8 _ rfl, hm2.regs .rcx _ rfl, hm2.regs .rax _ rfl]; exact ha
    simp only [PcOk, Nat.add_assoc, show b7Offset + b7.length = b8Offset by native_decide] at hpc2
    change s2.pc = (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg s1.data .rdx) 1#64) 0#64 = true then
      Labels.label label_8 else Host.addrOf (k + b8Offset)) at hpc2
    rw [hrDx, show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg m .rdx) 1#64) 0#64 =
        decide (len m % 2 = 0) by
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          simp only [CmpOp.apply, beq_iff_eq, BitVec.toNat_eq, BinOp.apply, toNat_low, toNat_ext,
            BitVec.toNat_and, BitVec.toNat_ofNat]
          rw [show Width.W8.bits = 8 from rfl, show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
          change len m % 2 ^ 8 % 2 % 2 ^ 8 = 0 % 2 ^ 64 % 2 ^ 8 ↔ _
          omega] at hpc2
    obtain ⟨hEven, hOdd⟩ := pc_cond hpc2
    by_cases hpar : len m % 2 = 0
    · exact (finishPair hp hpre hb2 (by rwa [show len m = 2 * (i + 1) by omega])
        ((hEven (decide_eq_true hpar)).trans (hp.label label_8_at))).mono fun _ h ↦ Or.inl h
    · exact (tail hp hpre hb2 ha2 (by omega) ((hm2.regs .r9 (.reg .r9) rfl).trans hr9)
        (hOdd (fun h ↦ hpar (of_decide_eq_true h)))).mono fun _ h ↦ Or.inl h

omit [Host] in
private theorem and30 : ∀ n, n ≤ 16 → n &&& 30 = 2 * (n / 2) := by native_decide

/-- `sum_e` sums a slice by pairs, then adds a trailing element for odd length. -/
public theorem sumE_spec (hp : Placed code k) : Spec (Labels.label NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost := by
  intro m hpre
  rw [hp.label entry_at]
  have hlen : len m ≤ 16 := hpre.2.1
  have hb : Base m m := ⟨rfl, fun _ _ ↦ rfl, rfl⟩
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 (Env.wf_nil _) (by intro l h; cases h)
    (match_nil _) fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hb1, e1⟩ := hb.step (match_nil _) hm1 (Env.wf_nil _) rfl (after_eq run_b0 ▸ b0_keeps) keepsInputs
  simp only [PcOk] at hpc1
  rw [eval_test, eval_reg, beq_ofNat _ (by native_decide)] at hpc1
  obtain ⟨hT, hNo⟩ := pc_cond hpc1
  by_cases h0 : len m = 0
  · refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 (Env.wf_nil _) (by intro l h; cases h)
      ((hT (decide_eq_true h0)).trans (hp.label label_1_at)) (match_nil _) fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨hb2, _⟩ := hb1.step (match_nil _) hm2 (Env.wf_nil _) rfl (after_eq run_b3 ▸ b3_keeps) keepsInputs
    refine finishPair hp hpre hb2 ?_ (by
      simpa only [PcOk, Nat.add_assoc, show b3Offset + b3.length = b4Offset by native_decide] using hpc2)
    change ewArg (s2.data.regs.get64 .r8) (s2.data.regs.get64 .rcx) (s2.data.regs.get64 .rax) = _
    rw [hm2.regs .r8 _ rfl, hm2.regs .rcx _ rfl, hm2.regs .rax _ rfl, h0]; rfl
  · refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 (Env.wf_nil _) (by intro l h; cases h)
      (hNo (fun h ↦ h0 (of_decide_eq_true h))) (match_nil _) fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨hb2, e2⟩ := hb1.step (match_nil _) hm2 (Env.wf_nil _) rfl (after_eq run_b1 ▸ b1_keeps) keepsInputs
    have hr : reg s2.data .rdx = reg m .rdx := (e2 .rdx (by simp)).trans (e1 .rdx (by simp))
    simp only [PcOk, Nat.add_assoc, show b1Offset + b1.length = b2Offset by native_decide] at hpc2
    rw [eval_not, eval_cmp_eq, eval_reg, eval_lit]
      at hpc2
    change s2.pc = (if (!(reg s1.data .rdx == BitVec.ofNat 64 1)) = true then
      Labels.label label_4 else Host.addrOf (k + b2Offset)) at hpc2
    rw [e1 .rdx (by simp), beq_ofNat _ (by native_decide)] at hpc2
    obtain ⟨hT2, hNo2⟩ := pc_cond hpc2
    by_cases h1 : len m = 1
    · refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 (Env.wf_nil _) (by intro l h; cases h)
        (hNo2 (by simp [h1])) (match_nil _) fun s3 hm3 hpc3 ↦ ?_
      obtain ⟨hb3, _⟩ := hb2.step (match_nil _) hm3 (Env.wf_nil _) rfl (after_eq run_b2 ▸ b2_keeps) keepsInputs
      refine tail hp hpre hb3 (i := 0) ?_ h1.symm (hm3.regs .r9 (.lit 0) rfl) (hpc3.trans (hp.label label_7_at))
      change ewArg (s3.data.regs.get64 .r8) (s3.data.regs.get64 .rcx) (s3.data.regs.get64 .rax) = _
      rw [hm3.regs .r8 _ rfl, hm3.regs .rcx _ rfl, hm3.regs .rax _ rfl]; rfl
    · refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) run_b5 (Env.wf_nil _) (by intro l h; cases h)
        ((hT2 (by simp [h1])).trans (hp.label label_4_at)) (match_nil _) fun s3 hm3 hpc3 ↦ ?_
      obtain ⟨hb3, e3⟩ := hb2.step (match_nil _) hm3 (Env.wf_nil _) rfl (after_eq run_b5 ▸ b5_keeps) keepsInputs
      have hI : Inv m 0 s3.data := by
        refine ⟨hb3, by omega, (e3 .rdx (by simp)).trans hr, hm3.regs .r9 (.lit 0) rfl, ?_, ?_, ?_⟩
        · change s3.data.regs.get64 .r10 = _
          rw [hm3.regs .r10 _ rfl]
          change BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg s2.data .rdx)) 30#64 = _
          rw [hr]
          apply BitVec.eq_of_toNat_eq
          simp only [BinOp.apply, UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_and, BitVec.toNat_ofNat]
          simp only [show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (show len m < 2 ^ 32 by omega)]
          have h30 := and30 _ hlen
          simp only [show (30 : Nat) % 2 ^ 64 % 2 ^ 32 = 30 from rfl] at *
          change (len m &&& 30) = (2 * (len m / 2)) % 2 ^ 64
          rw [h30, Nat.mod_eq_of_lt (by omega)]
        · change s3.data.regs.get64 .r11 = _
          rw [hm3.regs .r11 _ rfl, eval_add, eval_lit, eval_reg]
          change reg s2.data .rsi + 40#64 = _
          rw [hb2.regs .rsi (by simp)]
          simp
        · change ewArg (s3.data.regs.get64 .r8) (s3.data.regs.get64 .rcx) (s3.data.regs.get64 .rax) = _
          rw [hm3.regs .r8 _ rfl, hm3.regs .rcx _ rfl, hm3.regs .rax _ rfl]; rfl
      refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b6Offset) ∧ ∃ i, len m / 2 - i = n ∧ Inv m i st.data)
        (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨by
          simpa only [PcOk, Nat.add_assoc, show b5Offset + b5.length = b6Offset by native_decide] using hpc3, 0, rfl, hI⟩
      refine (pair hp hpre hpc hI).mono fun s' h ↦ ?_
      rcases h with h | ⟨hpc', hI'⟩
      · exact Or.inl h
      · exact Or.inr ⟨len m / 2 - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

end NativeRustcVmX64.Arrays.SumE
