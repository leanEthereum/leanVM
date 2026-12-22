module

public import NativeRustcVmX64.Arrays.ProdE.Exec
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ProdE.Names

namespace NativeRustcVmX64.Arrays.ProdE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ProdE NativeVm.Model NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWAt)

private abbrev xs (m : MachineData) := ewsOf m.dmem (reg m .rsi) (reg m .rdx).toNat
private abbrev len (m : MachineData) := (reg m .rdx).toNat
private abbrev out (m : MachineData) := reg m .rdi
private abbrev fb (m : MachineData) := stackBelow m 112
private abbrev atIndex (m : MachineData) (i : Nat) := reg m .rsi + BitVec.ofNat 64 (24 * i)

private def acc (m : MachineData) (i : Nat) : EW := ((xs m).take i).foldl (· * ·) 1

private theorem prodE_eq_acc (m : MachineData) :
    prodE (slice m (reg m .rsi) (reg m .rdx)) = acc m (len m) := by
  unfold slice acc
  rw [NativeRustcVm.prodE_eq, List.take_of_length_le (by simp)]

private theorem acc_succ (m : MachineData) {i : Nat} (h : i < len m) :
    acc m (i + 1) = acc m i * (xs m)[i]'(by simpa using h) :=
  NativeRustcVm.foldl_take_succ _ _ _ _

private structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : Body m 112 prodEStack slots (out m) 24 s
  lt : i < len m
  r14 : reg s .r14 = BitVec.ofNat 64 (len m - i)
  r15 : reg s .r15 = atIndex m i
  rbx : reg s .rbx = out m
  r12 : reg s .r12 = fb m + 16#64
  r13 : reg s .r13 = fb m + 40#64
  acc : EWAt s.dmem (fb m + 16#64) (acc m i)

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ ProdEPost m s.data

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} {s : MachineState}
    (hS : StackOk m prodEStack) (hO : EWResultOk m prodEStack)
    (hpc : s.pc = Host.addrOf (k + b3Offset)) (hb : Body m 112 prodEStack slots (out m) 24 s.data)
    (hbx : reg s.data .rbx = out m) (ha : EWAt s.data.dmem (fb m + 16#64) (acc m (len m))) :
    Eventually (step1 Host.exe) (Post m) s := by
  have hF : 112 ≤ prodEStack := by native_decide
  let e := Env.ofMachine s.data [(fb m, 120), (out m, 24)]
  have hwf : e.WF := wf_two (stackOk_mono hS hF) hb.kept
    ⟨fun i hi ↦ hb.kept _ (hO.1.1 i hi), hO.1.2⟩ (offStack_apart_frame hS hF hO.2)
  have hm : Match e outS s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, ?_, trivial⟩ trivial trivial trivial
    change reg s.data .rbx = out m + BitVec.ofInt 64 0
    simpa using hbx
  have hPlaced : (storeResult ++ returnResult).IsInfixAt Host.prog (k + b3Offset) := by
    rw [storeResult, returnResult, List.take_append_drop]
    exact b3_in_code.trans hp.1 (by simp [b3])
  obtain ⟨hst, hrt⟩ := hPlaced.append
  refine exec_at hst run_store hwf (by intro l h; cases h) hpc hm fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hw⟩ := after_eq run_store ▸ store_keeps
  have hb1 := hb.of_store hwf hm hm1 hk hw (fun _ h ↦ h) (fun p h ↦ (slots_ok p h).2)
  have hv := NativeRustcVm.ewOf_of_ewAt ha
  change ewOf e.mem0 (e.base 0 + BitVec.ofNat 64 16) = _ at hv
  rw [ewOf_loads (env := e) (r := 0) (off := 16)] at hv
  have hw' := ewAt_of_writes hm1 (r := 1) (o := 0) rfl (by native_decide)
    (show ∀ j < 8, findWrite 1 (0 + j) _ = some (.load 0 16 8, j) by native_decide)
    (show ∀ j < 8, findWrite 1 (0 + 8 + j) _ = some (.load 0 24 8, j) by native_decide)
    (show ∀ j < 8, findWrite 1 (0 + 16 + j) _ = some (.load 0 32 8, j) by native_decide)
  rw [add_ofNat_zero, eval_load, eval_load, eval_load, hv] at hw'
  refine exec_at hrt run_return (hb1.wf (vars := fun _ ↦ 0) (ret := 0) hS hF)
    (by intro l h; cases h) hpc1 hb1.mid_match fun s2 hm2 hpc2 ↦ .done _ ?_
  obtain ⟨hr, hmem⟩ := after_eq run_return ▸ return_restores
  obtain ⟨hpc', hrsp, hd, hsv⟩ := hb1.done hS hF hm2 hpc2 hr hmem
    (fun j hj ↦ ret_not_in hS hO.1.2 hO.2 j hj)
  exact ⟨hpc', hrsp, by rw [hd, prodE_eq_acc]; exact hw', fun p h ↦ by rw [hd]; exact hb1.same p h, hsv⟩

private theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} {i : Nat} {s : MachineState} (hpre : ProdEPre m)
    (hpc : s.pc = Host.addrOf (k + b1Offset)) (hI : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b1Offset) ∧ Inv m (i + 1) s'.data)) s := by
  obtain ⟨hS, _, hn, hR, hO, hRA⟩ := hpre
  have hF : 112 + ewMulStack ≤ prodEStack := Nat.le_refl _
  have h112 : 112 ≤ prodEStack := by omega
  let e := frameEnv m s.data 112 (fun _ ↦ 0) (Host.addrOf (k + b2Offset)).toBitVec
  have hwf := hI.body.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b2Offset)).toBitVec) hS h112
  have hm := hI.body.mid_match (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b2Offset)).toBitVec)
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf (fun _ _ ↦ rfl) hpc hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hsp, hw⟩ := after_eq run_b1 ▸ b1_call
  have hdi : reg s1.data .rdi = fb m + 16#64 := (hm1.regs .rdi (.reg .r12) rfl).trans hI.r12
  have hsi : reg s1.data .rsi = fb m + 40#64 := (hm1.regs .rsi (.reg .r13) rfl).trans hI.r13
  have hdx : reg s1.data .rdx = atIndex m i := (hm1.regs .rdx (.reg .r15) rfl).trans hI.r15
  have hac := ewAt_of_writes hm1 (r := 0) (o := 40) rfl (by native_decide)
    (show ∀ j < 8, findWrite 0 (40 + j) _ = some (.load 0 16 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (40 + 8 + j) _ = some (.load 0 24 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (40 + 16 + j) _ = some (.load 0 32 8, j) by native_decide)
  have hv := NativeRustcVm.ewOf_of_ewAt hI.acc
  change ewOf e.mem0 (e.base 0 + BitVec.ofNat 64 16) = _ at hv
  rw [ewOf_loads (env := e) (r := 0) (off := 16)] at hv
  rw [eval_load, eval_load, eval_load, hv] at hac
  have hbefore : Changes m s1.data prodEStack (out m) 24 := fun p hh ↦ by
    rw [hm1.get?_mem0 hwf (fun h ↦ hh (Or.inr (inRange_stack (F := 112) (n := 0) (k := 72) hS.1
      (by omega) (by native_decide) (by simpa using written_region0 rfl hwf (by native_decide) hw h))))]
    exact hI.body.same p hh
  have hacc : (ewOf s1.data.dmem (reg s1.data .rsi)).mul
      (ewOf s1.data.dmem (reg s1.data .rdx)) = acc m (i + 1) := by
    rw [hsi, hdx, NativeRustcVm.ewOf_of_ewAt hac,
      elem_of_apart hbefore hS hR.1.2 hR.2 (apart_symm hRA) hO.1.2 hI.lt, acc_succ m hI.lt]
    rfl
  have hnF : (fb m).toNat + 120 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS h112)
  refine hI.body.callEW hmul hS hF (by native_decide) (L := 72) (by native_decide) slots_ok hwf hm hm1 hpc1 hk hsp hw ?_ ?_
    (offStack_frame hS h112 hO.1.2 hO.2) fun s2 hpc2 hb2 hacc2 hsv _ ↦ ?_
  · intro hrs hh hs
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hdi]; exact ewArgOk_local hS hF (o := 16) (by native_decide) (by native_decide) hrs hh
    · rw [hsi]; exact ewArgOk_local hS hF (o := 40) (by native_decide) (by native_decide) hrs hh
    · rw [hdx]
      exact ewArgOk_offStack hS hF (by native_decide) hrs hh (elem_mapped hR.1 (fun _ h ↦ h) hI.lt)
        (elem_offStack hR.1 hR.2 hI.lt)
  · intro p h
    rw [hdi] at h
    exact Or.inl (inRange_sub (c := 16) (show NoWrap (fb m) 72 by
      change (fb m).toNat + 72 ≤ 2 ^ 64; omega) (by native_decide) h)
  · rw [hdi, hacc] at hacc2
    have e2 (r : Reg64) (hs : calleeSaved r = true) (hr : (after b1 (midS 112)).reg r = some (.reg r)) :
        reg s2.data r = reg s.data r := (hsv.1 r hs).trans (hm1.regs r (.reg r) (after_eq run_b1 ▸ hr))
    refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 (Env.wf_nil _) (by intro l h; cases h)
      hpc2 (match_nil _) fun s3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl (after_eq run_b2 ▸ b2_keeps)
    have hd : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
    have hj := hI.lt
    have hr14 : reg s2.data .r14 - 1#64 = BitVec.ofNat 64 (len m - (i + 1)) := by
      rw [e2 .r14 rfl rfl, hI.r14, show len m - i = len m - (i + 1) + 1 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hr14' : reg s3.data .r14 = BitVec.ofNat 64 (len m - (i + 1)) :=
      (hm3.regs .r14 (.bin .sub .W64 (.reg .r14) (.lit 1)) rfl).trans hr14
    have hbx : reg s3.data .rbx = out m :=
      (hm3.regs .rbx (.reg .rbx) rfl).trans ((e2 .rbx rfl rfl).trans hI.rbx)
    simp only [PcOk, Nat.add_assoc, show b2Offset + b2.length = b3Offset by native_decide] at hpc3
    rw [eval_not, eval_cmp_eq, eval_lit] at hpc3
    change s3.pc = (if (!(reg s2.data .r14 - 1#64 == BitVec.ofNat 64 0)) = true then
      Labels.label label_1 else Host.addrOf (k + b3Offset)) at hpc3
    have hlen : len m ≤ 4 := hn
    rw [hr14, ofNat_beq (by omega) (by native_decide)] at hpc3
    obtain ⟨hT, hNo⟩ := pc_cond hpc3
    by_cases hmore : i + 1 < len m
    · refine .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_1_at), hb3, hmore, hr14', ?_, hbx,
        (hm3.regs .r12 (.reg .r12) rfl).trans ((e2 .r12 rfl rfl).trans hI.r12),
        (hm3.regs .r13 (.reg .r13) rfl).trans ((e2 .r13 rfl rfl).trans hI.r13), ?_⟩)
      · change s3.data.regs.get64 .r15 = _
        rw [hm3.regs .r15 _ rfl, eval_add, eval_lit, eval_reg]
        change 24#64 + reg s2.data .r15 = _
        rw [e2 .r15 rfl rfl, hI.r15, BitVec.add_comm (24#64),
          show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add]
        exact addr_eq (by omega)
      · rwa [hd]
    · exact (finish hp hS hO (hNo (by simp; omega)) hb3 hbx
        (by rwa [hd, show len m = i + 1 by omega])).mono fun _ h ↦ Or.inl h

/-- `prod_e` computes the product of its cubic input slice. -/
public theorem prodE_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.ProdE.entryLabel) ProdEPre ProdEPost := by
  intro m hpre
  rw [hp.label entry_at]
  have hS := hpre.1
  have hmin : 2 ≤ len m := hpre.2.1
  have hF : 112 ≤ prodEStack := by native_decide
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS hF) (fun _ h ↦ h)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (by intro l h; cases h) match_frame
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b0 ▸ b0_entry
  have ha := ewAt_of_writes hm1 (r := 0) (o := 16) rfl (by native_decide)
    (show ∀ j < 8, findWrite 0 (16 + j) _ = some (.lit 1, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (16 + 8 + j) _ = some (.lit 0, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (16 + 16 + j) _ = some (.lit 0, j) by native_decide)
  have hI : Inv m 0 s1.data := by
    refine ⟨Body.of_entry hS hF hm1 hsp hw hregs hmem, by omega, ?_, ?_, hm1.regs .rbx (.reg .rdi) rfl,
      hm1.regs .r12 (.ptr 0 16) rfl, hm1.regs .r13 (.ptr 0 40) rfl, ha⟩
    · change s1.data.regs.get64 .r14 = _
      rw [hm1.regs .r14 (.reg .rdx) rfl, Nat.sub_zero]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    · change s1.data.regs.get64 .r15 = _
      rw [hm1.regs .r15 (.reg .rsi) rfl]
      change reg m .rsi = reg m .rsi + BitVec.ofNat 64 0
      rw [add_ofNat_zero]
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b1Offset) ∧ ∃ i, len m - i = n ∧ Inv m i st.data)
    (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨by
      change s1.pc = Host.addrOf (k + b0Offset + b0.length) at hpc1
      rwa [Nat.add_assoc, show b0Offset + b0.length = b1Offset by native_decide] at hpc1
      , 0, rfl, hI⟩
  refine (turn hp hmul hpre hpc hI).mono fun s' h ↦ ?_
  rcases h with h | ⟨hpc', hI'⟩
  · exact Or.inl h
  · exact Or.inr ⟨len m - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

end NativeRustcVmX64.Arrays.ProdE
