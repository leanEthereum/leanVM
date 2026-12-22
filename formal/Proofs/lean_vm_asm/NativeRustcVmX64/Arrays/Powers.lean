module

public import NativeRustcVmX64.Arrays.Powers.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Powers.Names

namespace NativeRustcVmX64.Arrays.Powers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Powers NativeVm.Model NativeRustcVmX64.Field
open NativeRustcVm (EWsAt EWAt ewOf)

private abbrev out (m : MachineData) := reg m .rsi
private abbrev len (m : MachineData) := (reg m .rdx).toNat
private abbrev fb (m : MachineData) := stackBelow m 112
private abbrev base (m : MachineData) := ewOf m.dmem (reg m .rdi)
private abbrev ptr (m : MachineData) (i : Nat) := out m + BitVec.ofNat 64 (24 * i)

private def P (b : EW) (n : Nat) : Array EW × EW :=
  (List.range n).foldl (fun (acc : Array EW × EW) _ ↦ (acc.1.push acc.2, acc.2 * b)) (#[], 1)

private theorem P_succ (b : EW) (n : Nat) : P b (n + 1) = ((P b n).1.push (P b n).2, (P b n).2 * b) := by
  unfold P
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem length_P (b : EW) (n : Nat) : (P b n).1.toList.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [P_succ]; simp [ih]

private theorem powers_eq (b : EW) (n : Nat) : powers b n = (P b n).1 := rfl

private structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : Body m 112 powersStack slots (out m) (24 * len m) s
  lt : i < len m
  rbx : reg s .rbx = out m
  rbp : reg s .rbp = BitVec.ofNat 64 (24 * i)
  r13 : reg s .r13 = BitVec.ofNat 64 (24 * len m)
  r14 : reg s .r14 = reg m .rdi
  r15 : reg s .r15 = fb m + 40#64
  r12 : reg s .r12 = fb m + 16#64
  pw : EWAt s.dmem (fb m + 16#64) (P (base m) i).2
  written : EWsAt s.dmem (out m) (P (base m) i).1.toList

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ PowersPost m s.data

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} {s : MachineState}
    (hS : StackOk m powersStack) (hO : SliceOk m (reg m .rsi) (reg m .rdx) powersStack)
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (hb : Body m 112 powersStack slots (out m) (24 * len m) s.data)
    (ha : EWsAt s.data.dmem (out m) (P (base m) (len m)).1.toList) : Eventually (step1 Host.exe) (Post m) s := by
  have hF : 112 ≤ powersStack := by native_decide
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4
    (hb.wf (vars := fun _ ↦ 0) (ret := 0) hS hF) (by intro l h; cases h) hpc hb.mid_match
      fun st hm hpc' ↦ .done _ ?_
  obtain ⟨hr, hmem⟩ := after_eq run_b4 ▸ b4_restores
  obtain ⟨hpc'', hrsp, hd, hsv⟩ := hb.done hS hF hm hpc' hr hmem
    (fun j hj ↦ ret_not_in hS hO.1.2 hO.2 j hj)
  exact ⟨hpc'', hrsp, by rw [hd, powers_eq]; exact ha, fun p h ↦ by rw [hd]; exact hb.same p h, hsv⟩

private theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} {i : Nat} {s : MachineState} (hpre : PowersPre m)
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (hI : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) s := by
  obtain ⟨hS, hO, hB, hBA⟩ := hpre
  have hF : 112 + ewMulStack ≤ powersStack := Nat.le_refl _
  have h112 : 112 ≤ powersStack := by omega
  have hi := hI.lt
  let e := elemEnv m s.data 112 (out m) i
  obtain ⟨hwf, hm⟩ := hI.body.at_elem hS h112 hO.1 hO.2 hi
    (x := .bin .add .W64 (.reg .rbx) (.reg .rbp)) (o := 0) (by
      rw [eval_add, eval_reg, eval_reg, add_ofNat_zero]
      change reg s.data .rbx + reg s.data .rbp = _
      rw [hI.rbx, hI.rbp])
  have hPlaced : (storePower ++ callMul).IsInfixAt Host.prog (k + b2Offset) := by
    rw [storePower, callMul, List.take_append_drop]
    exact b2_in_code.trans hp.1 (by simp [b2])
  obtain ⟨hs, hc⟩ := hPlaced.append
  refine exec_at hs run_store hwf (by intro l h; cases h) hpc hm fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hw⟩ := after_eq run_store ▸ store_keeps
  have hb1 := hI.body.of_store hwf hm hm1 hk hw
    (fun _ h ↦ inRange_sub (c := 24 * i) hO.1.2 (by omega) h) (fun p h ↦ (slots_ok p h).2)
  have hnF : (fb m).toNat + 120 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS h112)
  have he (r : Reg64) (hr0 : cellS.reg r = some (.reg r))
      (hr : (after storePower cellS).reg r = some (.reg r)) : reg s1.data r = reg s.data r :=
    Match.reg_eq hm hm1 hr0 (after_eq run_store ▸ hr)
  have hW (p : BitVec 64) (h : Written e _ p) : InRange (ptr m i) 24 p :=
    written_region rfl hwf le_rfl hw h
  have hpow : ewOf e.mem0 (e.base 0 + BitVec.ofNat 64 16) = (P (base m) i).2 :=
    NativeRustcVm.ewOf_of_ewAt hI.pw
  rw [ewOf_loads (env := e) (r := 0) (off := 16)] at hpow
  have hnew := ewAt_of_writes hm1 (r := 1) (o := 0) rfl (by native_decide)
    (show ∀ j < 8, findWrite 1 (0 + j) _ = some (.load 0 16 8, j) by native_decide)
    (show ∀ j < 8, findWrite 1 (0 + 8 + j) _ = some (.load 0 24 8, j) by native_decide)
    (show ∀ j < 8, findWrite 1 (0 + 16 + j) _ = some (.load 0 32 8, j) by native_decide)
  rw [add_ofNat_zero, eval_load, eval_load, eval_load, hpow] at hnew
  have hlen : 24 * len m < 2 ^ 64 := lt_of_offStack hO.1.2 hO.2
  have hOutNw : (out m).toNat + 24 * len m ≤ 2 ^ 64 := hO.1.2
  have hprefix : EWsAt s1.data.dmem (out m) (P (base m) (i + 1)).1.toList := by
    rw [P_succ, Array.toList_push, NativeRustcVm.ewsAt_append, length_P, NativeRustcVm.ewsAt_singleton]
    refine ⟨ewsAt_congr hI.written fun j hj ↦ hm1.get?_mem0 hwf fun h ↦ ?_, hnew⟩
    rw [length_P] at hj
    have hhere : (ptr m i).toNat = (out m).toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
    have hp := hW _ h
    rw [Sym.inRange_iff (show NoWrap (ptr m i) 24 by unfold NoWrap; rw [hhere]; omega), hhere,
      toNat_add_ofNat _ _ (by omega)] at hp
    omega
  have hkeepAcc : EWAt s1.data.dmem (fb m + 16#64) (P (base m) i).2 := by
    intro j hj
    rw [hm1.get?_mem0 hwf ?_]
    · exact hI.pw j hj
    intro h
    rw [NativeRustcVm.length_ewBytes] at hj
    simp only [NativeRustcVm.addr_add] at h
    exact offStack_frame hS h112 hO.1.2 hO.2 _ (by omega)
      (inRange_sub (c := 24 * i) hO.1.2 (by change 24 * i + 24 ≤ 24 * len m; omega) (hW _ h))
  have hwf1 := hb1.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset)).toBitVec) hS h112
  have hm1' := hb1.mid_match (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset)).toBitVec)
  refine exec_at hc run_call hwf1 (fun _ _ ↦ rfl) hpc1 hm1' fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hcK, hsp, hw2⟩ := after_eq run_call ▸ call_facts
  have hdi : reg s2.data .rdi = fb m + 40#64 := (hm2.regs .rdi (.reg .r15) rfl).trans ((he .r15 rfl rfl).trans hI.r15)
  have hsi : reg s2.data .rsi = fb m + 16#64 := (hm2.regs .rsi (.reg .r12) rfl).trans ((he .r12 rfl rfl).trans hI.r12)
  have hdx : reg s2.data .rdx = reg m .rdi := (hm2.regs .rdx (.reg .r14) rfl).trans ((he .r14 rfl rfl).trans hI.r14)
  have hwd2 (p : BitVec 64) (h : Written _ _ p) : InRange (fb m) 8 p := written_region0 rfl hwf1 (by native_decide) hw2 h
  have hframe8 : ∀ p, InRange (fb m) 8 p → InRange (stackBelow m powersStack) powersStack p :=
    fun _ h ↦ inRange_stack (F := 112) (n := 0) (k := 8) hS.1 (by omega) (by native_decide) (by simpa using h)
  have hpre2 : Changes m s2.data powersStack (out m) (24 * len m) := fun p hp ↦ by
    rw [hm2.get?_mem0 hwf1 (fun h ↦ hp (Or.inr (hframe8 _ (hwd2 _ h))))]
    exact hb1.same p hp
  have hpow2 : EWAt s2.data.dmem (fb m + 16#64) (P (base m) i).2 := by
    intro j hj
    rw [hm2.get?_mem0 hwf1 ?_]
    · exact hkeepAcc j hj
    intro h
    rw [NativeRustcVm.length_ewBytes] at hj
    simp only [NativeRustcVm.addr_add] at h
    exact not_inRange_above (k := 8) (by omega) (by omega) (hwd2 _ h)
  have hpval : (ewOf s2.data.dmem (reg s2.data .rsi)).mul (ewOf s2.data.dmem (reg s2.data .rdx)) =
      (P (base m) (i + 1)).2 := by
    rw [P_succ, hsi, hdx, NativeRustcVm.ewOf_of_ewAt hpow2,
      NativeRustcVm.ewOf_congr (same_of_apart hpre2 hS hB.1.2 hB.2 hBA hO.1.2)]
    rfl
  refine hb1.callEW hmul hS hF (by native_decide) (L := 64) (by native_decide) slots_ok hwf1 hm1' hm2 hpc2 hcK hsp
    (fun w h ↦ ⟨(hw2 w h).1, by have := (hw2 w h).2; omega⟩) ?_ ?_
    (offStack_frame hS h112 hO.1.2 hO.2) fun s3 hpc3 hb3 hval hsv hsame ↦ ?_
  · intro hrs hh hs
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hdi]; exact ewArgOk_local hS hF (o := 40) (by native_decide) (by native_decide) hrs hh
    · rw [hsi]; exact ewArgOk_local hS hF (o := 16) (by native_decide) (by native_decide) hrs hh
    · rw [hdx]; exact ewArgOk_offStack hS hF (by native_decide) hrs hh hB.1 hB.2
  · intro p h
    rw [hdi] at h
    exact Or.inl (inRange_sub (c := 40) (show NoWrap (fb m) 64 by
      change (fb m).toNat + 64 ≤ 2 ^ 64; omega) (by native_decide) h)
  · rw [hdi, hpval] at hval
    have hR : rspOf s2.data = fb m := by
      change s2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ hsp]; simp [Sym.eval]
    have hno : ∀ j < 24 * len m, ¬InRange (stackBelow m powersStack) powersStack (out m + BitVec.ofNat 64 j) := by
      intro j hj
      exact not_inRange_of_apart (apart_mono hO.2 (Nat.le_add_right _ _)) hO.1.2 (by
        unfold NoWrap; rw [stackBelow_toNat hS.1]; have := (rspOf m).isLt; have := hS.1; omega) hj
    have hwritten : EWsAt s3.data.dmem (out m) (P (base m) (i + 1)).1.toList := by
      refine ewsAt_congr hprefix fun j hj ↦ ?_
      have hj' : j < 24 * len m := by rw [length_P] at hj; omega
      rw [hsame _ ?_, hm2.get?_mem0 hwf1 (fun h ↦ hno j hj' (inRange_stack (F := 112) (n := 0) (k := 8)
        hS.1 (by omega) (by native_decide) (by simpa using hwd2 _ h)))]
      · rfl
      intro h
      apply hno j hj'
      rcases h with h | h
      · rw [hdi] at h
        have hs : InRange (fb m) 64 (out m + BitVec.ofNat 64 j) :=
          inRange_sub (c := 40) (show NoWrap (fb m) 64 by change (fb m).toNat + 64 ≤ 2 ^ 64; omega) (by native_decide) h
        exact inRange_stack (F := 112) (n := 0) (k := 64) hS.1 (by omega) (by native_decide) (by simpa using hs)
      · unfold stackBelow at h
        rw [hR] at h
        exact inRange_stack (F := 112) (n := ewMulStack) (k := 0) hS.1 hF (Nat.zero_le _) (by simpa using h)
    have e3 (r : Reg64) (hs : calleeSaved r = true) (hr : (after callMul (midS 112)).reg r = some (.reg r))
        (hj0 : cellS.reg r = some (.reg r)) (hj : (after storePower cellS).reg r = some (.reg r)) :
        reg s3.data r = reg s.data r :=
      (hsv.1 r hs).trans ((hm2.regs r (.reg r) (after_eq run_call ▸ hr)).trans (he r hj0 hj))
    let e3f := frameEnv m s3.data 112
    have hp3 := NativeRustcVm.ewOf_of_ewAt hval
    change ewOf e3f.mem0 (e3f.base 0 + BitVec.ofNat 64 40) = _ at hp3
    rw [ewOf_loads (env := e3f) (r := 0) (off := 40)] at hp3
    have hwf3 := hb3.wf (vars := fun _ ↦ 0) (ret := 0) hS h112
    have hm3 := hb3.mid_match (vars := fun _ ↦ 0) (ret := 0)
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf3 (by intro l h; cases h) hpc3 hm3
      fun s4 hm4 hpc4 ↦ ?_
    obtain ⟨hkeep, hw4⟩ := after_eq run_b3 ▸ b3_keeps
    have hb4 := hb3.of_frame hS h112 hwf3 hm3 hm4 hkeep hw4 (by native_decide)
      (fun p hp ↦ ⟨by have := (slots_ok p hp).1; omega, (slots_ok p hp).2⟩)
    have hpow4 := ewAt_of_writes hm4 (r := 0) (o := 16) rfl (by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + j) _ = some (.load 0 40 8, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 8 + j) _ = some (.load 0 48 8, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 16 + j) _ = some (.load 0 56 8, j) by native_decide)
    rw [eval_load, eval_load, eval_load, hp3] at hpow4
    have hwritten4 : EWsAt s4.data.dmem (out m) (P (base m) (i + 1)).1.toList := by
      refine ewsAt_congr hwritten fun j hj ↦ hm4.get?_mem0 hwf3 fun h ↦ ?_
      have hj' : j < 24 * len m := by rw [length_P] at hj; omega
      exact hno j hj' (inRange_stack (F := 112) (n := 0) (k := 40) hS.1 (by omega) (by native_decide)
        (by simpa using written_region0 rfl hwf3 (by native_decide) hw4 h))
    have hnext : 24#64 + BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    have hrbp : reg s4.data .rbp = BitVec.ofNat 64 (24 * (i + 1)) := by
      change s4.data.regs.get64 .rbp = _
      rw [hm4.regs .rbp _ rfl, eval_add, eval_lit, eval_reg]
      change 24#64 + reg s3.data .rbp = _
      rw [e3 .rbp rfl rfl rfl rfl, hI.rbp, hnext]
    simp only [PcOk, Nat.add_assoc, show b3Offset + b3.length = b4Offset by native_decide] at hpc4
    rw [eval_not, eval_cmp_eq, eval_reg, eval_add, eval_lit, eval_reg] at hpc4
    change s4.pc = (if (!(reg s3.data .r13 == 24#64 + reg s3.data .rbp)) = true then
      Labels.label label_2 else Host.addrOf (k + b4Offset)) at hpc4
    rw [e3 .r13 rfl rfl rfl rfl, e3 .rbp rfl rfl rfl rfl, hI.r13, hI.rbp, hnext,
      ofNat_beq (by omega) (by omega)] at hpc4
    obtain ⟨hT, hNo⟩ := pc_cond hpc4
    by_cases hmore : i + 1 < len m
    · exact .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_2_at), hb4, hmore,
        (hm4.regs .rbx (.reg .rbx) rfl).trans ((e3 .rbx rfl rfl rfl rfl).trans hI.rbx), hrbp,
        (hm4.regs .r13 (.reg .r13) rfl).trans ((e3 .r13 rfl rfl rfl rfl).trans hI.r13),
        (hm4.regs .r14 (.reg .r14) rfl).trans ((e3 .r14 rfl rfl rfl rfl).trans hI.r14),
        (hm4.regs .r15 (.reg .r15) rfl).trans ((e3 .r15 rfl rfl rfl rfl).trans hI.r15),
        (hm4.regs .r12 (.reg .r12) rfl).trans ((e3 .r12 rfl rfl rfl rfl).trans hI.r12), hpow4, hwritten4⟩)
    · exact (finish hp hS hO (hNo (by simp; omega)) hb4
        (by rwa [show len m = i + 1 by omega])).mono fun _ h ↦ Or.inl h

/-- `powers` fills the output slice with successive cubic powers of the base. -/
public theorem powers_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost := by
  intro m hpre
  rw [hp.label entry_at]
  have hS := hpre.1
  have hO := hpre.2.1
  have hF : 112 ≤ powersStack := by native_decide
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS hF) (fun _ h ↦ h)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (by intro l h; cases h) match_frame
    fun s1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [eval_test, eval_reg, beq_ofNat _ (by native_decide)] at hpc1
  obtain ⟨hT, hNo⟩ := pc_cond hpc1
  by_cases hz : len m = 0
  · obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b0 ▸ b0_entry
    refine finish hp hS hO ((hT (decide_eq_true hz)).trans (hp.label label_3_at))
      (Body.of_entry hS hF hm1 hsp hw hregs hmem) ?_
    rw [hz]; exact NativeRustcVm.ewsAt_nil _ _
  · refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) (exec_after run_b0 run_b1) hwf
      (by intro l h; cases h) (hNo (fun h ↦ hz (of_decide_eq_true h))) hm1 fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b1 ▸ b1_entry
    have ha := ewAt_of_writes hm2 (r := 0) (o := 16) rfl (by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + j) _ = some (.lit 1, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 8 + j) _ = some (.lit 0, j) by native_decide)
      (show ∀ j < 8, findWrite 0 (16 + 16 + j) _ = some (.lit 0, j) by native_decide)
    have hI : Inv m 0 s2.data := by
      refine ⟨Body.of_entry hS hF hm2 hsp hw hregs hmem, Nat.pos_of_ne_zero hz,
        hm2.regs .rbx (.reg .rsi) rfl, hm2.regs .rbp (.lit 0) rfl, ?_, hm2.regs .r14 (.reg .rdi) rfl,
        hm2.regs .r15 (.ptr 0 40) rfl, hm2.regs .r12 (.ptr 0 16) rfl, ha, NativeRustcVm.ewsAt_nil _ _⟩
      change s2.data.regs.get64 .r13 = _
      rw [hm2.regs .r13 _ rfl, eval_add, eval_mul]
      simp only [eval_shl_lit _ (show 3 < 64 by native_decide), eval_lit, eval_reg]
      exact ewBytesOffset (reg m .rdx)
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, len m - i = n ∧ Inv m i st.data)
      (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨by
        simpa only [PcOk, Nat.add_assoc, show b1Offset + b1.length = b2Offset by native_decide] using hpc2, 0, rfl, hI⟩
    refine (turn hp hmul hpre hpc hI).mono fun s' h ↦ ?_
    rcases h with h | ⟨hpc', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨len m - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

end NativeRustcVmX64.Arrays.Powers
