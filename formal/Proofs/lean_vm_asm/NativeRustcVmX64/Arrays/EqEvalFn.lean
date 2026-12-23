module

public import NativeRustcVmX64.Arrays.EqEvalFn.Exec
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names

namespace NativeRustcVmX64.Arrays.EqEvalFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate NativeVm.Model
  NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWAt WordAt)

private abbrev lft (m : MachineData) := (selectorPoint (reg m .rdx).toNat (reg m .rsi).toNat).toList
private abbrev rgt (m : MachineData) := ewsOf m.dmem (reg m .rcx) (reg m .r8).toNat
private abbrev cnt (m : MachineData) := min (reg m .rsi).toNat (reg m .r8).toNat
private abbrev out (m : MachineData) := reg m .rdi
private abbrev fb (m : MachineData) := stackBelow m 160
private abbrev ptr (m : MachineData) (i : Nat) := reg m .rcx + BitVec.ofNat 64 (24 * i)

private theorem length_lft (m : MachineData) : (lft m).length = (reg m .rsi).toNat := by
  simp [lft, selectorPoint]

private theorem lt_l {m : MachineData} {i : Nat} (h : i < cnt m) : i < (lft m).length := by
  rw [length_lft]; exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

private theorem lt_r {m : MachineData} {i : Nat} (h : i < cnt m) : i < (rgt m).length := by
  simp only [rgt, NativeRustcVm.length_ewsOf]; exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)

private theorem getElem_lft (m : MachineData) {i : Nat} (h : i < (lft m).length) :
    (lft m)[i] = EW.ofNat (((reg m .rdx).toNat >>> i) % 2) := by
  simp [lft, selectorPoint]

private def acc (m : MachineData) (i : Nat) : EW :=
  (List.zipWith (fun x z ↦ 1 + x + z) ((lft m).take i) ((rgt m).take i)).foldl (· * ·) 1

private theorem eqEval_eq_acc (m : MachineData) :
    eqEval (selectorPoint (reg m .rdx).toNat (reg m .rsi).toNat) (slice m (reg m .rcx) (reg m .r8)) =
      acc m (cnt m) := by
  unfold slice acc
  rw [← @Array.toArray_toList _ (selectorPoint _ _), NativeRustcVm.eqEval_eq,
    NativeRustcVm.zipWith_take_min, length_lft]
  simp

private theorem acc_succ (m : MachineData) {i : Nat} (h : i < cnt m) :
    acc m (i + 1) = acc m i * (1 + (lft m)[i]'(lt_l h) + (rgt m)[i]'(lt_r h)) :=
  NativeRustcVm.zipFold_take_succ _ _ _ _ _ _ _

private def bitSym : Sym := .bin .merge .W8 (.lit 0)
  (.ite (.cmp .bit .W64 (.reg .r15) (.reg .rax)) (.lit 1) (.lit 0))

private def factorLow : Sym := .bin .xor .W64 (.bin .xor .W64 bitSym (.load 1 0 8)) (.lit 1)

private theorem factor (b l0 l1 l2 : BitVec 64) :
    ewArg ((b ^^^ l0) ^^^ 1#64) l1 l2 = 1 + ewArg b 0#64 0#64 + ewArg l0 l1 l2 := by
  rw [← one_add_ewArg, ← ewArg_xor]
  simp only [BitVec.zero_xor]
  congr 1
  ac_rfl

private structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : Body m 160 eqEvalFnStack slots (out m) 24 s
  lt : i < cnt m
  r12 : reg s .r12 = BitVec.ofNat 64 (cnt m)
  rax : reg s .rax = BitVec.ofNat 64 i
  r15 : reg s .r15 = reg m .rdx
  r14 : reg s .r14 = ptr m i
  rbp : reg s .rbp = fb m + 72#64
  rbx : reg s .rbx = fb m + 48#64
  outPtr : WordAt s.dmem (fb m + 40#64) (UInt64.ofBitVec (out m))
  acc : EWAt s.dmem (fb m + 16#64) (acc m i)

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ EqEvalFnOfProgramEvaluatePost m s.data

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} {s : MachineState}
    (hS : StackOk m eqEvalFnStack) (hO : EWResultOk m eqEvalFnStack)
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (hb : Body m 160 eqEvalFnStack slots (out m) 24 s.data)
    (ho : WordAt s.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)))
    (ha : EWAt s.data.dmem (fb m + 16#64) (acc m (cnt m))) : Eventually (step1 Host.exe) (Post m) s := by
  have hF : 160 ≤ eqEvalFnStack := by native_decide
  let e := Env.ofMachine s.data [(fb m, 168), (out m, 24)]
  have hwf : e.WF := wf_two (stackOk_mono hS hF) hb.kept
    ⟨fun i hi ↦ hb.kept _ (hO.1.1 i hi), hO.1.2⟩ (offStack_apart_frame hS hF hO.2)
  have hm : Match e outS s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change e.load 0 40 8 = out m + BitVec.ofInt 64 0
    rw [load_word (env := e) (r := 0) (o := 40) ho, UInt64.toBitVec_ofBitVec]
    simp
  have hPlaced : (storeResult ++ returnResult).IsInfixAt Host.prog (k + b4Offset) := by
    rw [storeResult, returnResult, List.take_append_drop]
    exact b4_in_code.trans hp.1 (by simp [b4])
  obtain ⟨hst, hrt⟩ := hPlaced.append
  refine exec_at hst run_store hwf (by intro l h; cases h) hpc hm fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hw⟩ := after_eq run_store ▸ store_keeps
  have hb1 := hb.of_store hwf hm hm1 hk hw (fun _ h ↦ h) (fun p h ↦ (slots_ok p h).2)
  have hv := NativeRustcVm.ewOf_of_ewAt ha
  change ewOf e.mem0 (e.base 0 + BitVec.ofNat 64 16) = _ at hv
  rw [ewOf_loads (env := e) (r := 0) (off := 16)] at hv
  have hw' := ewAt_of_writes hm1 (r := 1) (o := 0) rfl (by native_decide)
    (show ∀ i < 8, findWrite 1 (0 + i) _ = some (.load 0 16 8, i) by native_decide)
    (show ∀ i < 8, findWrite 1 (0 + 8 + i) _ = some (.load 0 24 8, i) by native_decide)
    (show ∀ i < 8, findWrite 1 (0 + 16 + i) _ = some (.load 0 32 8, i) by native_decide)
  rw [add_ofNat_zero, eval_load, eval_load, eval_load, hv] at hw'
  refine exec_at hrt run_return (hb1.wf (vars := fun _ ↦ 0) (ret := 0) hS hF)
    (by intro l h; cases h) hpc1 hb1.mid_match fun s2 hm2 hpc2 ↦ .done _ ?_
  obtain ⟨hr, hmem⟩ := after_eq run_return ▸ return_restores
  obtain ⟨hpc', hrsp, hd, hsv⟩ := hb1.done hS hF hm2 hpc2 hr hmem
    (fun j hj ↦ ret_not_in hS hO.1.2 hO.2 j hj)
  exact ⟨hpc', hrsp, by rw [hd, eqEval_eq_acc]; exact hw', fun p h ↦ by rw [hd]; exact hb1.same p h, hsv⟩

private theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} {i : Nat} {s : MachineState} (hpre : EqEvalFnOfProgramEvaluatePre m)
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (hI : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) s := by
  obtain ⟨hS, hc, hR, hO, hRA⟩ := hpre
  have hF : 160 + ewMulStack ≤ eqEvalFnStack := Nat.le_refl _
  have h160 : 160 ≤ eqEvalFnStack := by omega
  have hi : i < (reg m .r8).toNat := Nat.lt_of_lt_of_le hI.lt (Nat.min_le_right _ _)
  let e := elemEnv m s.data 160 (reg m .rcx) i (Host.addrOf (k + b3Offset)).toBitVec
  obtain ⟨hwf, hm, hRval⟩ := hI.body.elem hS h160 (SliceIn.of_result hR hO hRA) hi
    (ret := (Host.addrOf (k + b3Offset)).toBitVec) (x := .reg .r14) (o := 0) (by
      rw [eval_reg, add_ofNat_zero]; exact hI.r14)
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf (fun _ _ ↦ rfl) hpc hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hsp, hw⟩ := after_eq run_b2 ▸ b2_call
  have hdi : reg s1.data .rdi = fb m + 16#64 := hm1.regs .rdi (.ptr 0 16) rfl
  have hsi : reg s1.data .rsi = fb m + 72#64 := (hm1.regs .rsi (.reg .rbp) rfl).trans hI.rbp
  have hdx : reg s1.data .rdx = fb m + 48#64 := (hm1.regs .rdx (.reg .rbx) rfl).trans hI.rbx
  have hbEval : bitSym.eval e = BitVec.ofNat 64 (decide (((reg m .rdx).toNat >>> i) % 2 = 1)).toNat := by
    have hi64 : i < 64 := lt_of_lt_of_le hI.lt hc
    change BinOp.apply .merge .W8 0#64 (if CmpOp.apply .bit .W64 (reg s.data .r15) (reg s.data .rax)
      then 1#64 else 0#64) = _
    rw [hI.r15, hI.rax, bt_cf _ _ (by rw [toNat_ofNat_lt (by omega)]; exact hi64), toNat_ofNat_lt (by omega)]
    exact setb_eval _
  have hfactor := ewAt_of_writes hm1 (r := 0) (o := 48) rfl (by native_decide)
    (show ∀ j < 8, findWrite 0 (48 + j) _ = some (factorLow, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (48 + 8 + j) _ = some (.load 1 8 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (48 + 16 + j) _ = some (.load 1 16 8, j) by native_decide)
  rw [factorLow, eval_xor, eval_xor, eval_lit, eval_load, eval_load, eval_load, hbEval, factor,
    ewArg_bit, hRval, ← getElem_lft m (lt_l hI.lt)] at hfactor
  have hac := ewAt_of_writes hm1 (r := 0) (o := 72) rfl (by native_decide)
    (show ∀ j < 8, findWrite 0 (72 + j) _ = some (.load 0 16 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (72 + 8 + j) _ = some (.load 0 24 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (72 + 16 + j) _ = some (.load 0 32 8, j) by native_decide)
  have hv := NativeRustcVm.ewOf_of_ewAt hI.acc
  change ewOf e.mem0 (e.base 0 + BitVec.ofNat 64 16) = _ at hv
  rw [ewOf_loads (env := e) (r := 0) (off := 16)] at hv
  rw [eval_load, eval_load, eval_load, hv] at hac
  have hacc : (ewOf s1.data.dmem (reg s1.data .rsi)).mul
      (ewOf s1.data.dmem (reg s1.data .rdx)) = acc m (i + 1) := by
    rw [hsi, hdx, NativeRustcVm.ewOf_of_ewAt hac, NativeRustcVm.ewOf_of_ewAt hfactor, acc_succ m hI.lt]
    rfl
  have hn : (fb m).toNat + 168 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS h160)
  have ho1 : WordAt s1.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)) :=
    wordAt_keep hm1 (r := 0) (o := 40) rfl (by native_decide) (by native_decide) hI.outPtr
  refine hI.body.callEW hmul hS hF (by native_decide) (L := 112) (by native_decide) slots_ok hwf hm hm1 hpc1 hk hsp hw ?_ ?_
    (offStack_frame hS h160 hO.1.2 hO.2) fun s2 hpc2 hb2 hacc2 hsv hsame ↦ ?_
  · intro hsp hk hs
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hdi]; exact ewArgOk_local hS hF (o := 16) (by native_decide) (by native_decide) hsp hk
    · rw [hsi]; exact ewArgOk_local hS hF (o := 72) (by native_decide) (by native_decide) hsp hk
    · rw [hdx]; exact ewArgOk_local hS hF (o := 48) (by native_decide) (by native_decide) hsp hk
  · intro p h
    rw [hdi] at h
    exact Or.inl (inRange_sub (c := 16) (show NoWrap (fb m) 112 by
      change (fb m).toNat + 112 ≤ 2 ^ 64; omega) (by native_decide) h)
  · rw [hdi, hacc] at hacc2
    have hrs : rspOf s1.data = fb m := by
      change s1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hsp]; simp [Sym.eval]
    have hp2 : WordAt s2.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)) := by
      refine wordAt_congr ho1 fun j hj ↦ hsame _ ?_
      simp only [NativeRustcVm.addr_add]
      have hn' : (fb m).toNat + (40 + j) < 2 ^ 64 := by omega
      intro h
      rcases h with h | h
      · rw [hdi] at h
        have ha : (fb m + 16#64).toNat = (fb m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
        rw [Sym.inRange_iff (show NoWrap (fb m + 16#64) 24 by unfold NoWrap; rw [ha]; omega),
          ha, toNat_add_ofNat _ _ hn'] at h
        omega
      · unfold stackBelow at h
        rw [hrs] at h
        exact not_inRange_below (by rw [stackBelow_toNat (stackOk_mono hS h160).1]; have := hS.1; omega) hn' h
    have e2 (r : Reg64) (hs : calleeSaved r = true) (hr : (after b2 loopS).reg r = some (.reg r)) :
        reg s2.data r = reg s.data r := (hsv.1 r hs).trans (hm1.regs r (.reg r) (after_eq run_b2 ▸ hr))
    have hi2 : reg s2.data .r13 = BitVec.ofNat 64 (i + 1) := by
      change s2.data.regs.get64 .r13 = _
      rw [hsv.1 .r13 rfl, hm1.regs .r13 _ rfl, eval_add, eval_lit, eval_reg]
      change reg s.data .rax + 1#64 = _
      rw [hI.rax, ← BitVec.ofNat_add]
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 (Env.wf_nil _) (by intro l h; cases h)
      hpc2 (match_nil _) fun s3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl (after_eq run_b3 ▸ b3_keeps)
    have hd : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
    have hr12 : reg s2.data .r12 = BitVec.ofNat 64 (cnt m) := (e2 .r12 rfl rfl).trans hI.r12
    simp only [PcOk, Nat.add_assoc, show b3Offset + b3.length = b4Offset by native_decide] at hpc3
    rw [eval_not, eval_cmp_eq, eval_reg, eval_reg] at hpc3
    change s3.pc = (if (!(reg s2.data .r12 == reg s2.data .r13)) = true then
      Labels.label label_2 else Host.addrOf (k + b4Offset)) at hpc3
    have hcnt : cnt m ≤ 64 := hc
    have hlt := hI.lt
    rw [hr12, hi2, ofNat_beq (by omega) (by omega)] at hpc3
    obtain ⟨hT, hNo⟩ := pc_cond hpc3
    by_cases hmore : i + 1 < cnt m
    · refine .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_2_at), hb3, hmore,
        (hm3.regs .r12 (.reg .r12) rfl).trans hr12, (hm3.regs .rax (.reg .r13) rfl).trans hi2,
        (hm3.regs .r15 (.reg .r15) rfl).trans ((e2 .r15 rfl rfl).trans hI.r15), ?_,
        (hm3.regs .rbp (.reg .rbp) rfl).trans ((e2 .rbp rfl rfl).trans hI.rbp),
        (hm3.regs .rbx (.reg .rbx) rfl).trans ((e2 .rbx rfl rfl).trans hI.rbx), ?_, ?_⟩)
      · change s3.data.regs.get64 .r14 = _
        rw [hm3.regs .r14 _ rfl, eval_add, eval_lit, eval_reg]
        change 24#64 + reg s2.data .r14 = _
        rw [e2 .r14 rfl rfl, hI.r14, BitVec.add_comm (24#64),
          show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add]
        exact addr_eq (by omega)
      · rwa [hd]
      · rwa [hd]
    · exact (finish hp hS hO (hNo (by simp; have := hI.lt; omega)) hb3 (by rw [hd]; exact hp2)
        (by rw [hd, show cnt m = i + 1 by have := hI.lt; omega]; exact hacc2)).mono fun _ h ↦ Or.inl h

/-- The equality evaluation with selector bits as the left operand. -/
public theorem eqEvalFn_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost := by
  intro m hpre
  rw [hp.label entry_at]
  obtain ⟨hS, hc, hR, hO, hRA⟩ := hpre
  have hF : 160 ≤ eqEvalFnStack := by native_decide
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS hF) (fun _ h ↦ h)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (by intro l h; cases h) match_frame
    fun s1 hm1 hpc1 ↦ ?_
  simp only [PcOk, Nat.add_assoc] at hpc1
  rw [eval_test, eval_min] at hpc1
  change s1.pc = (if (BitVec.ofNat 64 (cnt m) == BitVec.ofNat 64 0) = true then
    Labels.label label_3 else Host.addrOf (k + b1Offset)) at hpc1
  have hcnt : cnt m ≤ 64 := hc
  rw [ofNat_beq (by omega) (by native_decide)] at hpc1
  obtain ⟨hT, hNo⟩ := pc_cond hpc1
  by_cases hz : cnt m = 0
  · obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b0 ▸ b0_entry
    have hb := Body.of_entry (oa := out m) (on := 24) hS hF hm1 hsp hw hregs hmem
    have ho := wordAt_of_write hm1 (r := 0) (o := 40) rfl (by native_decide)
      (show ∀ j < 8, findWrite 0 (40 + j) _ = some (.reg .rdi, j) by native_decide)
    have ha := ewAt_of_writes hm1 (r := 0) (o := 16) rfl (by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + j) _ = some (.lit 1, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 8 + j) _ = some (.lit 0, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 16 + j) _ = some (.lit 0, j) by native_decide)
    exact finish hp hS hO ((hT (decide_eq_true hz)).trans (hp.label label_3_at)) hb ho (by rw [hz]; exact ha)
  · refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) (exec_after run_b0 run_b1) hwf
      (by intro l h; cases h) (hNo (fun h ↦ hz (of_decide_eq_true h))) hm1 fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b1 ▸ b1_entry
    have ho := wordAt_of_write hm2 (r := 0) (o := 40) rfl (by native_decide)
      (show ∀ j < 8, findWrite 0 (40 + j) _ = some (.reg .rdi, j) by native_decide)
    have ha := ewAt_of_writes hm2 (r := 0) (o := 16) rfl (by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + j) _ = some (.lit 1, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 8 + j) _ = some (.lit 0, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 16 + j) _ = some (.lit 0, j) by native_decide)
    have hI : Inv m 0 s2.data := by
      refine ⟨Body.of_entry hS hF hm2 hsp hw hregs hmem, Nat.pos_of_ne_zero hz, ?_, hm2.regs .rax (.lit 0) rfl,
        hm2.regs .r15 (.reg .rdx) rfl, ?_, hm2.regs .rbp (.ptr 0 72) rfl, hm2.regs .rbx (.ptr 0 48) rfl, ho, ha⟩
      · change s2.data.regs.get64 .r12 = _
        rw [hm2.regs .r12 _ rfl, eval_min]
        rfl
      · change s2.data.regs.get64 .r14 = _
        rw [hm2.regs .r14 (.reg .rcx) rfl]
        change reg m .rcx = reg m .rcx + BitVec.ofNat 64 0
        rw [add_ofNat_zero]
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, cnt m - i = n ∧ Inv m i st.data)
      (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨by
        simpa only [PcOk, Nat.add_assoc, show b1Offset + b1.length = b2Offset by native_decide] using hpc2, 0, rfl, hI⟩
    refine (turn hp hmul ⟨hS, hc, hR, hO, hRA⟩ hpc hI).mono fun s' h ↦ ?_
    rcases h with h | ⟨hpc', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨cnt m - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

end NativeRustcVmX64.Arrays.EqEvalFn
