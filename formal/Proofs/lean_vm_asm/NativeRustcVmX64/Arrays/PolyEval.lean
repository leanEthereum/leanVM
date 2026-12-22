module

public import NativeRustcVmX64.Arrays.PolyEval.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public meta import NativeRustcVmX64.Arrays.PolyEval.Exec

namespace NativeRustcVmX64.Arrays.PolyEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PolyEval NativeVm.Model NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWAt WordAt)

private abbrev coefs (m : MachineData) := ewsOf m.dmem (reg m .rsi) (reg m .rdx).toNat
private abbrev len (m : MachineData) := (reg m .rdx).toNat
private abbrev point (m : MachineData) := reg m .rcx
private abbrev out (m : MachineData) := reg m .rdi
private abbrev fb (m : MachineData) := stackBelow m 96
private abbrev pt (m : MachineData) := ewOf m.dmem (point m)

private def acc (m : MachineData) (t : Nat) : EW :=
  ((coefs m).drop (len m - t)).foldr (fun c acc ↦ acc * pt m + c) 0

private theorem polyEval_eq_acc (m : MachineData) :
    polyEval (slice m (reg m .rsi) (reg m .rdx)) (pt m) = acc m (len m) := by
  unfold slice acc polyEval
  rw [← Array.foldr_toList, Nat.sub_self, List.drop_zero]

private theorem lt_len {m : MachineData} {t : Nat} (h : t < len m) :
    len m - 1 - t < (coefs m).length := by
  simp only [coefs, len, NativeRustcVm.length_ewsOf] at h ⊢; omega

private theorem acc_succ (m : MachineData) {t : Nat} (h : t < len m) :
    acc m (t + 1) = acc m t * pt m + (coefs m)[len m - 1 - t]'(lt_len h) := by
  unfold acc
  rw [show len m - (t + 1) = len m - 1 - t by omega,
    List.drop_eq_getElem_cons (lt_len h), List.foldr_cons,
    show len m - 1 - t + 1 = len m - t by omega]

private structure Inv (m : MachineData) (t : Nat) (s : MachineData) : Prop where
  body : Body m 96 polyEvalStack slots (out m) 24 s
  lt : t < len m
  r13 : reg s .r13 = BitVec.ofNat 64 (24 * (len m - t))
  r14 : reg s .r14 = reg m .rsi
  r15 : reg s .r15 = out m
  pointPtr : WordAt s.dmem (fb m + 16#64) (UInt64.ofBitVec (point m))
  acc : EWAt s.dmem (out m) (acc m t)

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ PolyEvalPost m s.data

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} {s : MachineState}
    (hS : StackOk m polyEvalStack) (hO : EWResultOk m polyEvalStack)
    (hpc : s.pc = Host.addrOf (k + b3Offset)) (hb : Body m 96 polyEvalStack slots (out m) 24 s.data)
    (ha : EWAt s.data.dmem (out m) (acc m (len m))) : Eventually (step1 Host.exe) (Post m) s := by
  have hF : 96 ≤ polyEvalStack := by native_decide
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3
    (hb.wf (vars := fun _ ↦ 0) (ret := 0) hS hF) (by intro l h; cases h) hpc hb.mid_match
      fun st hm hpc' ↦ .done _ ?_
  obtain ⟨hr, hmem⟩ := after_eq run_b3 ▸ b3_restores
  obtain ⟨hpc'', hrsp, hd, hsv⟩ := hb.done hS hF hm hpc' hr hmem
    (fun j hj ↦ ret_not_in hS hO.1.2 hO.2 j hj)
  exact ⟨hpc'', hrsp, by rw [hd, polyEval_eq_acc]; exact ha, fun p h ↦ by rw [hd]; exact hb.same p h, hsv⟩

omit [Host] in
private theorem sub24 {n : Nat} (h1 : 1 ≤ n) :
    BitVec.ofNat 64 18446744073709551592 + BitVec.ofNat 64 (24 * n) =
      BitVec.ofNat 64 (24 * (n - 1)) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show 18446744073709551592 + 24 * n = 2 ^ 64 + 24 * (n - 1) by omega]
  simp

private theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} {s : MachineState} {t : Nat} (hpre : PolyEvalPre m)
    (hpc : s.pc = Host.addrOf (k + b1Offset)) (hI : Inv m t s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b1Offset) ∧ Inv m (t + 1) s'.data)) s := by
  obtain ⟨hS, _, hC, hP, hPoff, hO, hCA, hPA⟩ := hpre
  have hF : 96 + ewMulStack ≤ polyEvalStack := Nat.le_refl _
  have h96 : 96 ≤ polyEvalStack := by omega
  have hlt := hI.lt
  have hlen := lt_of_offStack hC.1.2 hC.2
  let j := len m - 1 - t
  have hj : j < len m := by dsimp [j]; omega
  have hrw : 24 * j + 24 = 24 * (len m - t) := by dsimp [j]; omega
  let e1 := elemEnv m s.data 96 (reg m .rsi) j (Host.addrOf (k + b2Offset)).toBitVec
  obtain ⟨hwf, hm, hcoef⟩ := hI.body.elem hS h96 (SliceIn.of_result hC hO hCA) hj
    (ret := (Host.addrOf (k + b2Offset)).toBitVec)
    (x := .bin .add .W64 (.reg .r14) (.reg .r13)) (o := 24) (by
      rw [eval_add, eval_reg, eval_reg]
      change reg s.data .r14 + reg s.data .r13 = _
      rw [hI.r14, hI.r13, NativeRustcVm.addr_add, hrw])
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf (fun _ _ ↦ rfl) hpc hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hsp, hw⟩ := after_eq run_b1 ▸ b1_call
  have hdst : reg s1.data .rdi = fb m + 24#64 := hm1.regs .rdi (.ptr 0 24) rfl
  have hsrc : reg s1.data .rsi = out m := (hm1.regs .rsi (.reg .r15) rfl).trans hI.r15
  have hpt : reg s1.data .rdx = point m := by
    change s1.data.regs.get64 .rdx = _
    rw [hm1.regs .rdx (.load 0 16 8) rfl, eval_load,
      load_word (env := e1) (r := 0) (o := 16) hI.pointPtr, UInt64.toBitVec_ofBitVec]
  have hcv : ewArg (reg s1.data .rbp) (reg s1.data .r12) (reg s1.data .rbx) =
      (coefs m)[j]'(by simpa using hj) := by
    change ewArg (s1.data.regs.get64 .rbp) (s1.data.regs.get64 .r12) (s1.data.regs.get64 .rbx) = _
    rw [hm1.regs .rbp (.load 1 0 8) rfl, hm1.regs .r12 (.load 1 8 8) rfl,
      hm1.regs .rbx (.load 1 16 8) rfl, eval_load, eval_load, eval_load]
    exact hcoef
  have hbound : (fb m).toNat + 104 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS h96)
  have hblock : ∀ p, Written e1 _ p → InRange (fb m) 8 p := fun p h ↦
    written_region0 rfl hwf (by native_decide) hw (p := p) h
  have hOut : ∀ i < 24, ¬InRange (fb m) 8 (out m + BitVec.ofNat 64 i) := fun i hi ↦
    not_inRange_of_apart (apart_mono (apart_symm (offStack_apart_frame hS h96 hO.2)) (by native_decide))
      hO.1.2 (show NoWrap (fb m) 8 by
      change (fb m).toNat + 8 ≤ 2 ^ 64; omega) hi
  have hbefore : Changes m s1.data polyEvalStack (out m) 24 := fun p hn ↦ by
    rw [hm1.get?_mem0 hwf (fun h ↦ hn (Or.inr (inRange_stack (F := 96) (n := 0) (k := 8) hS.1
      (by omega) (by native_decide) (by simpa using hblock _ h))))]
    exact hI.body.same p hn
  have ha1 : EWAt s1.data.dmem (out m) (acc m t) := fun i hi ↦ by
    rw [hm1.get?_mem0 hwf (fun h ↦ hOut _ (by simpa only [NativeRustcVm.length_ewBytes] using hi) (hblock _ h))]
    exact hI.acc i hi
  have hprodArg : (ewOf s1.data.dmem (reg s1.data .rsi)).mul
      (ewOf s1.data.dmem (reg s1.data .rdx)) = acc m t * pt m := by
    rw [hsrc, hpt, NativeRustcVm.ewOf_of_ewAt ha1,
      NativeRustcVm.ewOf_congr (same_of_apart hbefore hS hP.2 hPoff (apart_symm hPA) hO.1.2)]
    rfl
  refine hI.body.callEW hmul hS hF (by native_decide) (L := 48) (by native_decide) slots_ok hwf hm hm1
    hpc1 hk hsp (fun w h ↦ ⟨(hw w h).1, by have := (hw w h).2; omega⟩) ?_ ?_
      (offStack_frame hS h96 hO.1.2 hO.2) fun s2 hpc2 hb2 hpr hsv hsame ↦ ?_
  · intro hrs hke hstk
    refine ⟨hstk, ?_, ?_, ?_⟩
    · rw [hdst]; exact ewArgOk_local hS hF (o := 24) (by native_decide) (by native_decide) hrs hke
    · rw [hsrc]; exact ewArgOk_offStack hS hF (by native_decide) hrs hke hO.1 hO.2
    · rw [hpt]; exact ewArgOk_offStack hS hF (by native_decide) hrs hke hP hPoff
  · intro p h
    rw [hdst] at h
    exact Or.inl (inRange_sub (c := 24) (show NoWrap (fb m) 48 by
      change (fb m).toNat + 48 ≤ 2 ^ 64; omega) (by native_decide) h)
  · rw [hdst, hprodArg] at hpr
    have e2 (r : Reg64) (hc : calleeSaved r = true) (hr : (after b1 coefficientS).reg r = some (.reg r)) :
        reg s2.data r = reg s.data r := (hsv.1 r hc).trans (hm1.regs r (.reg r) (after_eq run_b1 ▸ hr))
    have hret : rspOf s1.data = fb m := by
      change s1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hsp]; simp [Sym.eval]
    have hp2 : WordAt s2.data.dmem (fb m + 16#64) (UInt64.ofBitVec (point m)) := by
      refine wordAt_congr hI.pointPtr fun z hz ↦ ?_
      simp only [NativeRustcVm.addr_add]
      have hn : (fb m).toNat + (16 + z) < 2 ^ 64 := by omega
      rw [hsame _ ?_, hm1.get?_mem0 hwf (fun h ↦ not_inRange_above (k := 8) (by omega) hn (hblock _ h))]
      · rfl
      intro h
      rcases h with h | h
      · rw [hdst] at h
        have ha : (fb m + 24#64).toNat = (fb m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
        rw [Sym.inRange_iff (show NoWrap (fb m + 24#64) 24 by unfold NoWrap; rw [ha]; omega),
          ha, toNat_add_ofNat _ _ hn] at h
        omega
      · unfold stackBelow at h
        rw [hret] at h
        exact not_inRange_below (by rw [stackBelow_toNat (stackOk_mono hS h96).1]; have := hS.1; omega) hn h
    let e2o := Env.ofMachine s2.data [(fb m, 104), (out m, 24)]
    have hwf2 : e2o.WF := wf_two (stackOk_mono hS h96) hb2.kept
      ⟨fun i hi ↦ hb2.kept _ (hO.1.1 i hi), hO.1.2⟩ (offStack_apart_frame hS h96 hO.2)
    have hr15 : reg s2.data .r15 = out m := (e2 .r15 rfl rfl).trans hI.r15
    have hm2 : Match e2o outS s2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb2.rsp, by
        change reg s2.data .r15 = out m + BitVec.ofInt 64 0
        simpa using hr15, trivial⟩ trivial trivial trivial
    refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf2 (by intro l h; cases h) hpc2 hm2
      fun s3 hm3 hpc3 ↦ ?_
    obtain ⟨hkeep, hw'⟩ := after_eq run_b2 ▸ b2_facts
    have hb3 := hb2.of_store hwf2 hm2 hm3 hkeep hw' (fun _ h ↦ h) (fun p h ↦ (slots_ok p h).2)
    have hacc : EWAt s3.data.dmem (out m) (acc m (t + 1)) := by
      have hp := NativeRustcVm.ewOf_of_ewAt hpr
      change ewOf e2o.mem0 (e2o.base 0 + BitVec.ofNat 64 24) = _ at hp
      rw [ewOf_loads (env := e2o) (r := 0) (off := 24)] at hp
      have hc : ewArg (reg s2.data .rbp) (reg s2.data .r12) (reg s2.data .rbx) = (coefs m)[j]'(by simpa using hj) := by
        change ewArg (s2.data.regs.get64 .rbp) (s2.data.regs.get64 .r12) (s2.data.regs.get64 .rbx) = _
        rw [hsv.1 .rbp rfl, hsv.1 .r12 rfl, hsv.1 .rbx rfl]
        exact hcv
      have ha := ewAt_of_writes hm3 (r := 1) (o := 0) rfl (by native_decide)
        (show ∀ i < 8, findWrite 1 (0 + i) _ = some (.bin .xor .W64 (.reg .rbp) (.load 0 24 8), i) by native_decide)
        (show ∀ i < 8, findWrite 1 (0 + 8 + i) _ = some (.bin .xor .W64 (.reg .r12) (.load 0 32 8), i) by native_decide)
        (show ∀ i < 8, findWrite 1 (0 + 16 + i) _ = some (.bin .xor .W64 (.reg .rbx) (.load 0 40 8), i) by native_decide)
      simp only [add_ofNat_zero, eval_xor, eval_reg, eval_load, e2o, Env.ofMachine_regs, ewArg_xor] at ha
      rw [acc_succ m hlt, ew_add_comm]
      change EWAt s3.data.dmem (out m) (ewArg (reg s2.data .rbp) (reg s2.data .r12) (reg s2.data .rbx) +
        ewArg (e2o.load 0 24 8) (e2o.load 0 32 8) (e2o.load 0 40 8)) at ha
      rwa [hc, hp] at ha
    have hrem : 1 ≤ len m - t := by omega
    have hsub : BitVec.ofNat 64 18446744073709551592 + BitVec.ofNat 64 (24 * (len m - t)) =
        BitVec.ofNat 64 (24 * (len m - (t + 1))) := by
      rw [sub24 hrem, show len m - t - 1 = len m - (t + 1) by omega]
    have h13 : reg s3.data .r13 = BitVec.ofNat 64 (24 * (len m - (t + 1))) := by
      change s3.data.regs.get64 .r13 = _
      rw [hm3.regs .r13 _ rfl, eval_add, eval_lit, eval_reg]
      change _ + reg s2.data .r13 = _
      rw [e2 .r13 rfl rfl, hI.r13, hsub]
    simp only [PcOk, Nat.add_assoc, show b2Offset + b2.length = b3Offset by native_decide] at hpc3
    have hlen' : 24 * len m < 2 ^ 64 := hlen
    rw [eval_not, eval_cmp_eq, eval_add, eval_lit, eval_reg, eval_lit,
      show e2o.regs .r13 = reg s2.data .r13 from rfl, e2 .r13 rfl rfl, hI.r13, hsub,
      ofNat_beq (by omega) (by native_decide)] at hpc3
    obtain ⟨hT, hNo⟩ := pc_cond hpc3
    by_cases hmore : t + 1 < len m
    · have hp3 : WordAt s3.data.dmem (fb m + 16#64) (UInt64.ofBitVec (point m)) := by
        refine wordAt_congr hp2 fun i hi ↦ hm3.get?_mem0 hwf2 fun h ↦ ?_
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add] at h
        exact offStack_frame hS h96 hO.1.2 hO.2 _ (by omega) (written_region rfl hwf2 le_rfl hw' h)
      exact .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_1_at), hb3, hmore, h13,
        (hm3.regs .r14 (.reg .r14) rfl).trans ((e2 .r14 rfl rfl).trans hI.r14),
        (hm3.regs .r15 (.ptr 1 0) rfl).trans (by simp [Sym.eval, e2o]), hp3, hacc⟩)
    · refine (finish hp hS hO (hNo (by simp; omega)) hb3 ?_).mono fun _ h ↦ Or.inl h
      rwa [show t + 1 = len m by omega] at hacc

/-- `poly_eval` evaluates the coefficients in descending order by Horner's rule. -/
public theorem polyEval_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost := by
  intro m hpre
  rw [hp.label entry_at]
  obtain ⟨hS, hmin, hC, hP, hPoff, hO, hCA, hPA⟩ := hpre
  have h96 : 96 ≤ polyEvalStack := by native_decide
  have hF := stackOk_mono hS h96
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) hF (fun _ h ↦ h)
  have hPlaced : (enterFrame ++ initResult).IsInfixAt Host.prog (k + b0Offset) := by
    rw [enterFrame, initResult, List.take_append_drop]
    exact b0_in_code.trans hp.1 (by simp [b0])
  obtain ⟨he, hi⟩ := hPlaced.append
  refine exec_then he run_enter hwf (by intro l h; cases h) match_frame fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_enter ▸ entry_facts
  have hb : Body m 96 polyEvalStack slots (out m) 24 s1.data := Body.of_entry hS h96 hm1 hsp hw hregs hmem
  have hp1 := wordAt_of_write hm1 (r := 0) (o := 16) rfl (by native_decide)
    (show ∀ i < 8, findWrite 0 (16 + i) _ = some (.reg .rcx, i) by native_decide)
  let e1 := Env.ofMachine s1.data [(fb m, 104), (out m, 24)]
  have hwf1 : e1.WF := wf_two hF hb.kept ⟨fun i hi ↦ hb.kept _ (hO.1.1 i hi), hO.1.2⟩
    (offStack_apart_frame hS h96 hO.2)
  have hm1' : Match e1 initOutS s1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hb.rsp, by
      change s1.data.regs.get64 .rdi = out m + BitVec.ofInt 64 0
      rw [hm1.regs .rdi (.reg .rdi) rfl]
      simp [Sym.eval, frameEnv],
      trivial⟩ trivial trivial trivial
  refine exec_at hi run_init hwf1 (by intro l h; cases h) hpc1 hm1' fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hk, hw'⟩ := after_eq run_init ▸ init_facts
  have hb2 := hb.of_store hwf1 hm1' hm2 hk hw' (fun _ h ↦ h) (fun p h ↦ (slots_ok p h).2)
  have hp2 : WordAt s2.data.dmem (fb m + 16#64) (UInt64.ofBitVec (point m)) := by
    refine wordAt_congr hp1 fun i hi ↦ hm2.get?_mem0 hwf1 fun h ↦ ?_
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add] at h
    exact offStack_frame hS h96 hO.1.2 hO.2 _ (by omega) (written_region rfl hwf1 le_rfl hw' h)
  have ha2 : EWAt s2.data.dmem (out m) (acc m 0) := by
    have ha := ewAt_of_writes hm2 (r := 1) (o := 0) rfl (by native_decide)
      (show ∀ i < 8, findWrite 1 (0 + i) _ = some (.lit 0, i) by native_decide)
      (show ∀ i < 8, findWrite 1 (0 + 8 + i) _ = some (.lit 0, i) by native_decide)
      (show ∀ i < 8, findWrite 1 (0 + 16 + i) _ = some (.lit 0, i) by native_decide)
    simp only [add_ofNat_zero, eval_lit] at ha
    have hz : acc m 0 = 0 := by
      simp only [acc, Nat.sub_zero]
      rw [List.drop_of_length_le (by simp)]
      rfl
    rw [hz]; exact ha
  have hI : Inv m 0 s2.data := by
    refine ⟨hb2, hmin, ?_, (hm2.regs .r14 (.reg .r14) rfl).trans (hm1.regs .r14 (.reg .rsi) rfl),
      (hm2.regs .r15 (.reg .r15) rfl).trans (hm1.regs .r15 (.reg .rdi) rfl), hp2, ha2⟩
    have hdx : reg s1.data .rdx = reg m .rdx := hm1.regs .rdx (.reg .rdx) rfl
    change s2.data.regs.get64 .r13 = _
    rw [hm2.regs .r13 _ rfl, eval_add, eval_mul]
    simp only [eval_shl_lit _ (show 3 < 64 by native_decide), eval_lit, eval_reg]
    change (reg s1.data .rdx <<< 3) + (reg s1.data .rdx <<< 3) * 2#64 = _
    rw [hdx, ewBytesOffset, Nat.sub_zero]
  have hpc2' : s2.pc = Host.addrOf (k + b1Offset) := by
    have hoff : b0Offset + (enterFrame.length + initResult.length) = b1Offset := by native_decide
    have hpc : s2.pc = Host.addrOf (k + (b0Offset + (enterFrame.length + initResult.length))) := by
      simpa only [PcOk, Nat.add_assoc] using hpc2
    exact hpc.trans (congrArg (fun n => Host.addrOf (k + n)) hoff)
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b1Offset) ∧ ∃ t, len m - t = n ∧ Inv m t s.data)
    (fun n s ⟨hpc, t, hn, hI⟩ ↦ ?_) ⟨hpc2', 0, rfl, hI⟩
  refine (turn hp hmul ⟨hS, hmin, hC, hP, hPoff, hO, hCA, hPA⟩ hpc hI).mono fun s' h ↦ ?_
  rcases h with h | ⟨hpc', hI'⟩
  · exact Or.inl h
  · exact Or.inr ⟨len m - (t + 1), by have := hI'.lt; omega, hpc', t + 1, rfl, hI'⟩

end NativeRustcVmX64.Arrays.PolyEval
