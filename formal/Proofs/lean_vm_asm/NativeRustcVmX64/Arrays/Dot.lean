module

public import NativeRustcVmX64.Arrays.Dot.Exec
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

namespace NativeRustcVmX64.Arrays.Dot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Dot NativeVm.Model NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWAt WordAt addr_add)

private abbrev left (m : MachineData) := reg m .rsi
private abbrev right (m : MachineData) := reg m .rcx
private abbrev out (m : MachineData) := reg m .rdi
private abbrev lft (m : MachineData) := ewsOf m.dmem (left m) (reg m .rdx).toNat
private abbrev rgt (m : MachineData) := ewsOf m.dmem (right m) (reg m .r8).toNat
private abbrev cnt (m : MachineData) := min (reg m .rdx).toNat (reg m .r8).toNat
private abbrev fb (m : MachineData) := stackBelow m 96
private abbrev ptr (a : BitVec 64) (i : Nat) := a + BitVec.ofNat 64 (24 * i)
private abbrev sumRegs (st : MachineData) := ewArg (reg st .rbp) (reg st .rbx) (reg st .r13)

private def acc (m : MachineData) (i : Nat) : EW :=
  (List.zipWith (· * ·) ((lft m).take i) ((rgt m).take i)).foldl (· + ·) 0

private theorem dot_eq_acc (m : MachineData) :
    dot (slice m (left m) (reg m .rdx)) (slice m (right m) (reg m .r8)) = acc m (cnt m) := by
  unfold slice acc
  rw [NativeRustcVm.dot_eq, NativeRustcVm.zipWith_take_min]
  simp

private theorem acc_succ (m : MachineData) {i : Nat} (h : i < cnt m) :
    acc m (i + 1) = acc m i + (lft m)[i]'(by simp; exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)) *
      (rgt m)[i]'(by simp; exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)) :=
  NativeRustcVm.zipFold_take_succ _ _ _ _ _ _ _

private structure Inv (m : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m 96 dotStack slots (out m) 24 st
  outPtr : WordAt st.dmem (fb m + 16#64) (UInt64.ofBitVec (out m))
  lt : i < cnt m
  remaining : reg st .r15 = BitVec.ofNat 64 (cnt m - i)
  r12 : reg st .r12 = ptr (left m) i
  r14 : reg st .r14 = ptr (right m) i
  sum : sumRegs st = acc m i

private abbrev Post (m : MachineData) (st : MachineState) :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotPost m st.data

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} {st : MachineState}
    (hpre : DotPre m) (hpc : st.pc = Host.addrOf (k + b6Offset))
    (hb : Body m 96 dotStack slots (out m) 24 st.data)
    (ho : WordAt st.data.dmem (fb m + 16#64) (UInt64.ofBitVec (out m)))
    (hacc : sumRegs st.data = acc m (cnt m)) : Eventually (step1 Host.exe) (Post m) st := by
  have hS := hpre.1
  have hO := hpre.2.2.2.1
  have hF : 96 ≤ dotStack := by decide
  let e := Env.ofMachine st.data [(fb m, 104), (out m, 24)]
  have hap := offStack_apart_frame hS hF hO.2
  have hwf : e.WF := wf_two (stackOk_mono hS hF) hb.kept
    ⟨fun i hi ↦ hb.kept _ (hO.1.1 i hi), hO.1.2⟩ hap
  have hm : Match e outS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change e.load 0 16 8 = out m + BitVec.ofInt 64 0
    rw [load_word (env := e) (r := 0) (o := 16) ho, UInt64.toBitVec_ofBitVec]
    simp
  have hPlaced : (storeResult ++ returnResult).IsInfixAt Host.prog (k + b6Offset) := by
    rw [storeResult, returnResult, List.take_append_drop]
    exact b6_in_code.trans hp.1 (by simp [b6])
  obtain ⟨hst, hrt⟩ := hPlaced.append
  refine exec_at hst run_store hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hregs, hw⟩ := after_eq run_store ▸ store_keeps
  have hb1 := hb.of_store hwf hm hm1 hregs hw (fun _ h ↦ h)
    (fun p hp ↦ (slots_ok p hp).2)
  have hout : EWAt st1.data.dmem (out m) (sumRegs st.data) := by
    have hh := ewAt_of_writes hm1 (r := 1) (o := 0) rfl (by decide)
      (show ∀ i < 8, findWrite 1 (0 + i) _ = some (.reg .rbp, i) by decide +kernel)
      (show ∀ i < 8, findWrite 1 (0 + 8 + i) _ = some (.reg .rbx, i) by decide +kernel)
      (show ∀ i < 8, findWrite 1 (0 + 16 + i) _ = some (.reg .r13, i) by decide +kernel)
    simpa only [add_ofNat_zero, eval_reg, e, Env.ofMachine_regs] using hh
  refine exec_at hrt run_return (hb1.wf (vars := fun _ ↦ 0) (ret := 0) hS hF)
    (by intro l h; cases h) hpc1 hb1.mid_match
    fun st2 hm2 hpc2 ↦ .done _ ?_
  obtain ⟨hr, hmem⟩ := after_eq run_return ▸ return_restores
  obtain ⟨hpc', hrsp, hdm, hsv⟩ := hb1.done hS hF hm2 hpc2 hr hmem
    (fun j hj ↦ ret_not_in hS hO.1.2 hO.2 j hj)
  refine ⟨hpc', hrsp, ?_, fun p hn ↦ by rw [hdm]; exact hb1.same p hn, hsv⟩
  rw [hdm, dot_eq_acc, ← hacc]
  exact hout

private theorem step (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} {i : Nat} {st : MachineState} (hpre : DotPre m)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hI : Inv m i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ Post m s ∨
      (s.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s.data)) st := by
  obtain ⟨hS, hL, hR, hO, hLA, hRA⟩ := hpre
  have hF : 96 + ewMulStack ≤ dotStack := Nat.le_refl _
  have h96 : 96 ≤ dotStack := by omega
  have hiL : i < (reg m .rdx).toNat := Nat.lt_of_lt_of_le hI.lt (Nat.min_le_left _ _)
  have hiR : i < (reg m .r8).toNat := Nat.lt_of_lt_of_le hI.lt (Nat.min_le_right _ _)
  have hwf := hI.body.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset)).toBitVec) hS h96
  have hm := hI.body.mid_match (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset)).toBitVec)
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hsp, hw⟩ := after_eq run_b2 ▸ b2_call
  have hdst : reg st1.data .rdi = fb m + 24#64 := hm1.regs .rdi (.ptr 0 24) rfl
  have hleft : reg st1.data .rsi = ptr (left m) i := (hm1.regs .rsi (.reg .r12) rfl).trans hI.r12
  have hright : reg st1.data .rdx = ptr (right m) i := (hm1.regs .rdx (.reg .r14) rfl).trans hI.r14
  have hfb := frame_noWrap (stackOk_mono hS h96)
  have hbelow : ∀ p, InRange (fb m) 8 p → InRange (stackBelow m dotStack) dotStack p := fun _ h ↦
    inRange_stack (F := 96) (n := 0) (k := 8) hS.1 (by omega) (by decide) (by simpa using h)
  have hbefore : Changes m st1.data dotStack (out m) 24 := fun p hn ↦ by
    rw [hm1.get?_mem0 hwf (fun h ↦ hn (Or.inr (hbelow _ (written_region0 rfl hwf (by decide) hw h))))]
    exact hI.body.same p hn
  have hprodArg : (ewOf st1.data.dmem (reg st1.data .rsi)).mul
      (ewOf st1.data.dmem (reg st1.data .rdx)) = (lft m)[i]'(by simp; exact hiL) *
        (rgt m)[i]'(by simp; exact hiR) := by
    rw [hleft, hright, elem_of_apart hbefore hS hL.1.2 hL.2 (apart_symm hLA) hO.1.2 hiL,
      elem_of_apart hbefore hS hR.1.2 hR.2 (apart_symm hRA) hO.1.2 hiR]
    rfl
  refine hI.body.callEW hmul hS hF (by decide) (L := 48) (by decide) slots_ok hwf hm hm1
    hpc1 hk hsp (fun w h ↦ ⟨(hw w h).1, by have := (hw w h).2; omega⟩) ?_ ?_
      (offStack_frame hS h96 hO.1.2 hO.2) fun st2 hpc2 hb2 hprod2 hsv2 hsame2 ↦ ?_
  · intro hrs hk hs
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hdst]; exact ewArgOk_local hS hF (o := 24) (by decide) (by decide) hrs hk
    · rw [hleft]
      exact ewArgOk_offStack hS hF (by decide) hrs hk (elem_mapped hL.1 (fun _ h ↦ h) hiL)
        (elem_offStack hL.1 hL.2 hiL)
    · rw [hright]
      exact ewArgOk_offStack hS hF (by decide) hrs hk (elem_mapped hR.1 (fun _ h ↦ h) hiR)
        (elem_offStack hR.1 hR.2 hiR)
  · intro p h
    rw [hdst] at h
    exact Or.inl (inRange_sub (c := 24) (show NoWrap (fb m) 48 by
      change (fb m).toNat + 48 ≤ 2 ^ 64
      have hn : (fb m).toNat + 104 ≤ 2 ^ 64 := hfb
      omega) (by decide) h)
  · have hret : rspOf st1.data = fb m := by
      change st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hsp]; simp [Sym.eval]
    have e2 (r : Reg64) (hs : calleeSaved r = true) (hr : (after b2 (midS 96)).reg r = some (.reg r)) :
        reg st2.data r = reg st.data r := (hsv2.1 r hs).trans (hm1.regs r (.reg r) (after_eq run_b2 ▸ hr))
    rw [hdst, hprodArg] at hprod2
    have ho2 : WordAt st2.data.dmem (fb m + 16#64) (UInt64.ofBitVec (out m)) := by
      refine wordAt_congr hI.outPtr fun j hj ↦ ?_
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add]
      have hbound : (fb m).toNat + 104 ≤ 2 ^ 64 := hfb
      have hn : (fb m).toNat + (16 + j) < 2 ^ 64 := by omega
      rw [hsame2 _ ?_, hm1.get?_mem0 hwf
        (fun h ↦ not_inRange_above (k := 8) (by omega) hn (written_region0 rfl hwf (by decide) hw h))]
      · rfl
      intro h
      rcases h with h | h
      · rw [hdst] at h
        have hn' : NoWrap (fb m + 24#64) 24 := by
          unfold NoWrap at *
          rw [toNat_add_ofNat _ _ (by omega)]; omega
        rw [Sym.inRange_iff hn', toNat_add_ofNat _ _ hn] at h
        have ht : (fb m + 24#64).toNat = (fb m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
        omega
      · unfold stackBelow at h
        rw [hret] at h
        exact not_inRange_below (by rw [stackBelow_toNat (stackOk_mono hS h96).1]; have := hS.1; omega) hn h
    let e2f := frameEnv m st2.data 96
    have hprod := NativeRustcVm.ewOf_of_ewAt hprod2
    change ewOf e2f.mem0 (e2f.base 0 + BitVec.ofNat 64 24) = _ at hprod
    rw [ewOf_loads (env := e2f) (r := 0) (off := 24)] at hprod
    have hm2 := hb2.mid_match (ret := 0) (vars := fun _ ↦ 0)
    have hwf2 := hb2.wf (ret := 0) (vars := fun _ ↦ 0) hS h96
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf2 (by intro l h; cases h) hpc2 hm2
      fun st3 hm3 hpc3 ↦ ?_
    have hb3 := hb2.of_block hm2 hm3 hwf2 rfl (after_eq run_b3 ▸ b3_keeps).1
    have hdm3 := hm3.dmem_eq hwf2 (after_eq run_b3 ▸ b3_keeps).2
    have hacc : sumRegs st3.data = acc m (i + 1) := by
      change ewArg (st3.data.regs.get64 .rbp) (st3.data.regs.get64 .rbx) (st3.data.regs.get64 .r13) = _
      rw [hm3.regs .rbp _ rfl, hm3.regs .rbx _ rfl, hm3.regs .r13 _ rfl]
      simp only [eval_xor, eval_reg, eval_load, Env.ofMachine_regs]
      change ewArg (reg st2.data .rbp ^^^ e2f.load 0 24 8) (reg st2.data .rbx ^^^ e2f.load 0 32 8)
        (reg st2.data .r13 ^^^ e2f.load 0 40 8) = _
      rw [e2 .rbp rfl rfl, e2 .rbx rfl rfl, e2 .r13 rfl rfl, ewArg_xor]
      change sumRegs st.data + _ = _
      rw [hI.sum, hprod, acc_succ m hI.lt]
    have hnext (a : BitVec 64) : 24#64 + ptr a i = ptr a (i + 1) := by
      rw [BitVec.add_comm (24#64), show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        NativeRustcVm.addr_add]
      exact addr_eq (by omega)
    have hrem : BitVec.ofNat 64 (cnt m - i) - 1#64 = BitVec.ofNat 64 (cnt m - (i + 1)) := by
      rw [show cnt m - i = cnt m - (i + 1) + 1 by have := hI.lt; omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hcnt : cnt m < 2 ^ 64 := lt_of_le_of_lt (Nat.min_le_left _ _) (reg m .rdx).isLt
    simp only [PcOk, b3_length] at hpc3
    rw [eval_not, eval_cmp_eq, show (Sym.bin .sub .W64 (.reg .r15) (.lit 1)).eval e2f =
        reg st2.data .r15 - 1#64 by simp [Sym.eval, BinOp.apply, e2f, frameEnv], eval_lit,
      e2 .r15 rfl rfl, hI.remaining, hrem, ofNat_beq (by omega) (by decide)] at hpc3
    obtain ⟨hT, hNo⟩ := pc_cond hpc3
    by_cases hmore : i + 1 < cnt m
    · refine .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_3_at),
        hb3, hdm3 ▸ ho2, hmore, ?_, ?_, ?_, hacc⟩)
      · change st3.data.regs.get64 .r15 = _
        rw [hm3.regs .r15 _ rfl]
        change reg st2.data .r15 - 1#64 = _
        rw [e2 .r15 rfl rfl, hI.remaining, hrem]
      · simpa only [eval_reg, eval_lit, eval_add, Env.ofMachine_regs, e2 .r12 rfl rfl, hI.r12, hnext]
          using hm3.regs .r12 _ rfl
      · simpa only [eval_reg, eval_lit, eval_add, Env.ofMachine_regs, e2 .r14 rfl rfl, hI.r14, hnext]
          using hm3.regs .r14 _ rfl
    · refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 (Env.wf_nil _)
        (by intro l h; cases h) (hNo (by simp; omega)) (match_nil _) fun st4 hm4 hpc4 ↦ ?_
      have hkeep : keepsAll (init []) (after b4 (init [])) (freeRegs slots) = true := by decide +kernel
      have hb4 := hb3.of_block (match_nil _) hm4 (Env.wf_nil _) rfl (after_eq run_b4 ▸ hkeep)
      have hdm4 := hm4.dmem_eq (Env.wf_nil _) rfl
      have hd : st4.data.dmem = st2.data.dmem := hdm4.trans hdm3
      have ha4 : sumRegs st4.data = acc m (cnt m) := by
        change ewArg (st4.data.regs.get64 .rbp) (st4.data.regs.get64 .rbx) (st4.data.regs.get64 .r13) = _
        rw [hm4.regs .rbp _ rfl, hm4.regs .rbx _ rfl, hm4.regs .r13 _ rfl]
        exact hacc.trans (congrArg (acc m) (by have := hI.lt; omega))
      exact (finish hp ⟨hS, hL, hR, hO, hLA, hRA⟩ (hpc4.trans (hp.label label_4_at))
        hb4 (by rw [hd]; exact ho2) ha4).mono fun _ h ↦ Or.inl h

/-- `dot` computes the dot product of the common prefix of the two cubic slices. -/
public theorem dot_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost := by
  intro m hpre
  rw [hp.label entry_at]
  have hS := hpre.1
  have hF : 96 ≤ dotStack := by decide
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS hF) (fun _ h ↦ h)
  have hm : Match (frameEnv m m 96) entryS m := match_frame
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (by intro l h; cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk, b0_length] at hpc1
  rw [eval_test, eval_min] at hpc1
  have hc : cnt m < 2 ^ 64 := lt_of_le_of_lt (Nat.min_le_left _ _) (reg m .rdx).isLt
  change st1.pc = (if (BitVec.ofNat 64 (cnt m) == BitVec.ofNat 64 0) = true then
    Labels.label label_1 else Host.addrOf (k + b1Offset)) at hpc1
  rw [ofNat_beq hc (by decide)] at hpc1
  obtain ⟨hT, hNo⟩ := pc_cond hpc1
  by_cases hz : cnt m = 0
  · refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) (exec_after run_b0 run_b5) hwf
      (by intro l h; cases h) ((hT (decide_eq_true hz)).trans (hp.label label_1_at)) hm1
      fun st2 hm2 hpc2 ↦ ?_
    obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b5 ▸ b5_entry
    have hptr := wordAt_of_write hm2 (r := 0) (o := 16) rfl (by decide)
      (show ∀ i < 8, findWrite 0 (16 + i) _ = some (.reg .rdi, i) by decide +kernel)
    refine finish hp hpre hpc2 (Body.of_entry hS hF hm2 hsp hw hregs hmem) hptr ?_
    change ewArg (st2.data.regs.get64 .rbp) (st2.data.regs.get64 .rbx) (st2.data.regs.get64 .r13) = _
    rw [hm2.regs .rbp _ rfl, hm2.regs .rbx _ rfl, hm2.regs .r13 _ rfl, hz]
    rfl
  · refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) (exec_after run_b0 run_b1) hwf
      (by intro l h; cases h) (hNo (fun h ↦ hz (of_decide_eq_true h))) hm1 fun st2 hm2 hpc2 ↦ ?_
    obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b1 ▸ b1_entry
    have hptr := wordAt_of_write hm2 (r := 0) (o := 16) rfl (by decide)
      (show ∀ i < 8, findWrite 0 (16 + i) _ = some (.reg .rdi, i) by decide +kernel)
    have hI : Inv m 0 st2.data := by
      refine ⟨Body.of_entry hS hF hm2 hsp hw hregs hmem, hptr, Nat.pos_of_ne_zero hz, ?_, ?_, ?_, ?_⟩
      · rw [Nat.sub_zero]
        change st2.data.regs.get64 .r15 = _
        rw [hm2.regs .r15 _ rfl, eval_min]
        rfl
      · change st2.data.regs.get64 .r12 = _
        rw [hm2.regs .r12 _ rfl]
        change left m = left m + BitVec.ofNat 64 0
        rw [add_ofNat_zero]
      · change st2.data.regs.get64 .r14 = _
        rw [hm2.regs .r14 _ rfl]
        change right m = right m + BitVec.ofNat 64 0
        rw [add_ofNat_zero]
      · change ewArg (st2.data.regs.get64 .rbp) (st2.data.regs.get64 .rbx) (st2.data.regs.get64 .r13) = _
        rw [hm2.regs .rbp _ rfl, hm2.regs .rbx _ rfl, hm2.regs .r13 _ rfl]; rfl
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, cnt m - i = n ∧ Inv m i st.data)
      (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨by
        simpa only [PcOk, Nat.add_assoc, show b1Offset + b1.length = b2Offset by decide] using hpc2,
        0, rfl, hI⟩
    refine (step hp hmul hpre hpc hI).mono fun s h ↦ ?_
    rcases h with h | ⟨hpc', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨cnt m - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

end NativeRustcVmX64.Arrays.Dot
