module

public import NativeRustcVmX64.Arrays.EqEval.Exec
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval.Names
public meta import NativeRustcVmX64.Arrays.EqEval.Exec

set_option linter.concreteInstances false

namespace NativeRustcVmX64.Arrays.EqEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqEval NativeVm.Model
  NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWAt WordAt)

private abbrev lft (m : MachineData) := ewsOf m.dmem (reg m .rsi) (reg m .rdx).toNat
private abbrev rgt (m : MachineData) := ewsOf m.dmem (reg m .rcx) (reg m .r8).toNat
private abbrev cnt (m : MachineData) := min (reg m .rdx).toNat (reg m .r8).toNat
private abbrev out (m : MachineData) := reg m .rdi
private abbrev fb (m : MachineData) := stackBelow m 160
private abbrev leftPtr (m : MachineData) (i : Nat) := reg m .rsi + BitVec.ofNat 64 (24 * i)
private abbrev rightPtr (m : MachineData) (i : Nat) := reg m .rcx + BitVec.ofNat 64 (24 * i)

private theorem lt_l {m : MachineData} {i : Nat} (h : i < cnt m) : i < (lft m).length := by
  simp only [lft, NativeRustcVm.length_ewsOf]; exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

private theorem lt_r {m : MachineData} {i : Nat} (h : i < cnt m) : i < (rgt m).length := by
  simp only [rgt, NativeRustcVm.length_ewsOf]; exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)

private def acc (m : MachineData) (i : Nat) : EW :=
  (List.zipWith (fun x z ↦ 1 + x + z) ((lft m).take i) ((rgt m).take i)).foldl (· * ·) 1

private theorem eqEval_eq_acc (m : MachineData) :
    eqEval (slice m (reg m .rsi) (reg m .rdx)) (slice m (reg m .rcx) (reg m .r8)) =
      acc m (cnt m) := by
  unfold slice acc
  rw [NativeRustcVm.eqEval_eq, NativeRustcVm.zipWith_take_min]
  simp

private theorem acc_succ (m : MachineData) {i : Nat} (h : i < cnt m) :
    acc m (i + 1) = acc m i * (1 + (lft m)[i]'(lt_l h) + (rgt m)[i]'(lt_r h)) :=
  NativeRustcVm.zipFold_take_succ _ _ _ _ _ _ _

/-- The result may overlap either input: the loop reads both slices before storing the result. -/
@[expose] public def AliasPre (m : MachineData) : Prop :=
  StackOk m eqEvalStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) eqEvalStack ∧
    SliceOk m (reg m .rcx) (reg m .r8) eqEvalStack ∧ EWResultOk m eqEvalStack

/-- Before the result stores, the machine changes only its private stack. -/
private abbrev Reading (m : MachineData) := Body m 160 eqEvalStack slots 0 0

private structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : Reading m s
  lt : i < cnt m
  r15 : reg s .r15 = BitVec.ofNat 64 (cnt m - i)
  r12 : reg s .r12 = leftPtr m i
  r14 : reg s .r14 = rightPtr m i
  r13 : reg s .r13 = fb m + 16#64
  rbp : reg s .rbp = fb m + 72#64
  rbx : reg s .rbx = fb m + 48#64
  outPtr : WordAt s.dmem (fb m + 40#64) (UInt64.ofBitVec (out m))
  acc : EWAt s.dmem (fb m + 16#64) (acc m i)

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ EqEvalPost m s.data

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} {s : MachineState}
    (hS : StackOk m eqEvalStack) (hO : EWResultOk m eqEvalStack)
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (hb : Reading m s.data)
    (ho : WordAt s.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)))
    (ha : EWAt s.data.dmem (fb m + 16#64) (acc m (cnt m))) : Eventually (step1 Host.exe) (Post m) s := by
  have hF : 160 ≤ eqEvalStack := by native_decide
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
  have hOut : Body m 160 eqEvalStack slots (out m) 24 s.data :=
    ⟨hb.rsp, hb.frame, hb.regs, fun p hp ↦ hb.same p (fun h ↦
      h.elim (fun hz ↦ by simp [InRange] at hz) (fun hs ↦ hp (.inr hs))), hb.kept⟩
  have hb1 := hOut.of_store hwf hm hm1 hk hw (fun _ h ↦ h) (fun p h ↦ (slots_ok p h).2)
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
    {m : MachineData} {i : Nat} {s : MachineState} (hpre : AliasPre m)
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (hI : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) s := by
  obtain ⟨hS, hL, hR, hO⟩ := hpre
  have hF : 160 + ewMulStack ≤ eqEvalStack := Nat.le_refl _
  have h160 : 160 ≤ eqEvalStack := by omega
  have hiL : i < (reg m .rdx).toNat := Nat.lt_of_lt_of_le hI.lt (Nat.min_le_left _ _)
  have hiR : i < (reg m .r8).toNat := Nat.lt_of_lt_of_le hI.lt (Nat.min_le_right _ _)
  have hslots : ∀ p ∈ slots, 112 ≤ p.1 ∧ p.1 + 8 ≤ 160 := slots_ok
  have hparts : (stageLeft ++ stageRight ++ callMul).IsInfixAt Host.prog (k + b2Offset) := by
    have hb := b2_in_code.trans hp.1 (by simp [b2])
    have hp : stageLeft ++ stageRight ++ callMul = b2 := by native_decide
    rwa [hp]
  obtain ⟨hLR, hC⟩ := hparts.append
  obtain ⟨hLb, hRb⟩ := hLR.append
  let e1 := elemEnv m s.data 160 (reg m .rsi) i
  obtain ⟨hwf, hm, hLval⟩ := hI.body.elem hS h160 (SliceIn.of_ok hL) hiL
    (ret := 0) (x := .reg .r12) (o := 0) (by rw [eval_reg, add_ofNat_zero]; exact hI.r12)
  refine exec_at hLb run_left hwf (by intro l h; cases h) hpc hm fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk1, hw1⟩ := after_eq run_left ▸ left_facts
  have hb1 := hI.body.of_frame hS h160 hwf hm hm1 hk1 hw1 (by native_decide) hslots
  have ho1 : WordAt s1.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)) :=
    wordAt_keep hm1 (r := 0) (o := 40) rfl (by native_decide) (by native_decide) hI.outPtr
  have hsave := ewAt_of_writes hm1 (r := 0) (o := 72) rfl (by native_decide)
    (show ∀ j < 8, findWrite 0 (72 + j) _ = some (.load 0 16 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (72 + 8 + j) _ = some (.load 0 24 8, j) by native_decide)
    (show ∀ j < 8, findWrite 0 (72 + 16 + j) _ = some (.load 0 32 8, j) by native_decide)
  have hv := NativeRustcVm.ewOf_of_ewAt hI.acc
  change ewOf e1.mem0 (e1.base 0 + BitVec.ofNat 64 16) = _ at hv
  rw [ewOf_loads (env := e1) (r := 0) (off := 16)] at hv
  rw [eval_load, eval_load, eval_load, hv] at hsave
  let e2 := elemEnv m s1.data 160 (reg m .rcx) i
  obtain ⟨hwf2, hm1', hRval⟩ := hb1.elem hS h160 (SliceIn.of_ok hR) hiR
    (ret := 0) (x := .reg .r14) (o := 0) (by
      rw [eval_reg, add_ofNat_zero]
      exact (hm1.regs .r14 (.reg .r14) rfl).trans hI.r14)
  refine exec_at hRb run_right hwf2 (by intro l h; cases h) hpc1 hm1' fun s2 hm2 hpc2 ↦ ?_
  have hb2 := hb1.of_block hm1' hm2 hwf2 rfl (after_eq run_right ▸ right_facts).1
  have hd2 : s2.data.dmem = s1.data.dmem := hm2.dmem_eq hwf2 (after_eq run_right ▸ right_facts).2
  have hRAX : reg s2.data .rax = e1.load 1 0 8 ^^^ e2.load 1 0 8 := by
    change s2.data.regs.get64 .rax = _
    rw [hm2.regs .rax _ rfl, eval_xor, eval_reg, eval_load]
    change reg s1.data .rax ^^^ _ = _
    change s1.data.regs.get64 .rax ^^^ _ = _
    rw [hm1.regs .rax (.load 1 0 8) rfl, eval_load]
  have hRCX : reg s2.data .rcx = e2.load 1 8 8 := hm2.regs .rcx (.load 1 8 8) rfl
  have hRDX : reg s2.data .rdx = e2.load 1 16 8 := hm2.regs .rdx (.load 1 16 8) rfl
  let e3 := elemEnv m s2.data 160 (reg m .rsi) i (Host.addrOf (k + b3Offset)).toBitVec
  obtain ⟨hwf3, hm2', hLval'⟩ := hb2.elem hS h160 (SliceIn.of_ok hL) hiL
    (ret := (Host.addrOf (k + b3Offset)).toBitVec) (x := .reg .r12) (o := 0) (by
      rw [eval_reg, add_ofNat_zero]
      exact (hm2.regs .r12 (.reg .r12) rfl).trans ((hm1.regs .r12 (.reg .r12) rfl).trans hI.r12))
  refine exec_at hC run_call hwf3 (fun _ _ ↦ rfl) hpc2 hm2' fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hk3, hsp, hw3⟩ := after_eq run_call ▸ call_facts
  have kept (r : Reg64) (h1 : (after stageLeft leftS).reg r = some (.reg r))
      (h2 : (after stageRight rightS).reg r = some (.reg r)) : reg s2.data r = reg s.data r :=
    (hm2.regs r (.reg r) (after_eq run_right ▸ h2)).trans (hm1.regs r (.reg r) (after_eq run_left ▸ h1))
  have hdi : reg s3.data .rdi = fb m + 16#64 := (hm3.regs .rdi (.reg .r13) rfl).trans ((kept .r13 rfl rfl).trans hI.r13)
  have hsi : reg s3.data .rsi = fb m + 72#64 := (hm3.regs .rsi (.reg .rbp) rfl).trans ((kept .rbp rfl rfl).trans hI.rbp)
  have hdx : reg s3.data .rdx = fb m + 48#64 := (hm3.regs .rdx (.reg .rbx) rfl).trans ((kept .rbx rfl rfl).trans hI.rbx)
  have hsave3 : EWAt s3.data.dmem (fb m + 72#64) (acc m i) := by
    have hs2 : EWAt s2.data.dmem (fb m + 72#64) (acc m i) := by rwa [hd2]
    exact bytesAt_keep hm3 (r := 0) (o := 72) rfl
      (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hs2
  have hfactor := ewAt_of_writes hm3 (r := 0) (o := 48) rfl (by native_decide)
    (show ∀ j < 8, findWrite 0 (48 + j) _ = some (.bin .xor .W64 (.reg .rax) (.lit 1), j) by native_decide)
    (show ∀ j < 8, findWrite 0 (48 + 8 + j) _ = some (.bin .xor .W64 (.reg .rcx) (.load 1 8 8), j) by native_decide)
    (show ∀ j < 8, findWrite 0 (48 + 16 + j) _ = some (.bin .xor .W64 (.reg .rdx) (.load 1 16 8), j) by native_decide)
  simp only [eval_load, eval_reg, eval_xor, eval_lit] at hfactor
  change EWAt s3.data.dmem (fb m + 48#64) (ewArg (reg s2.data .rax ^^^ 1#64)
    (reg s2.data .rcx ^^^ e3.load 1 8 8) (reg s2.data .rdx ^^^ e3.load 1 16 8)) at hfactor
  have hlo : e1.load 1 0 8 = e3.load 1 0 8 := by
    simpa only [ewArg, UInt64.toBitVec_ofBitVec] using congrArg (fun x : EW ↦ x.c0.toBitVec) (hLval.trans hLval'.symm)
  rw [hRAX, hRCX, hRDX, hlo, one_add_ewArg, BitVec.xor_comm (e2.load 1 8 8),
    BitVec.xor_comm (e2.load 1 16 8), ewArg_xor, hLval', hRval] at hfactor
  have hfac : EWAt s3.data.dmem (fb m + 48#64) (1 + (lft m)[i]'(lt_l hI.lt) + (rgt m)[i]'(lt_r hI.lt)) := by
    have hassoc (a b c : EW) : a + (b + c) = a + b + c := by
      show (⟨a.c0 ^^^ (b.c0 ^^^ c.c0), a.c1 ^^^ (b.c1 ^^^ c.c1), a.c2 ^^^ (b.c2 ^^^ c.c2)⟩ : EW) =
        ⟨(a.c0 ^^^ b.c0) ^^^ c.c0, (a.c1 ^^^ b.c1) ^^^ c.c1, (a.c2 ^^^ b.c2) ^^^ c.c2⟩
      rw [UInt64.xor_assoc, UInt64.xor_assoc, UInt64.xor_assoc]
    rwa [hassoc] at hfactor
  have hpval : (ewOf s3.data.dmem (reg s3.data .rsi)).mul (ewOf s3.data.dmem (reg s3.data .rdx)) = acc m (i + 1) := by
    rw [hsi, hdx, NativeRustcVm.ewOf_of_ewAt hsave3, NativeRustcVm.ewOf_of_ewAt hfac, acc_succ m hI.lt]
    rfl
  have ho2 : WordAt s2.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)) := by rwa [hd2]
  have ho3 : WordAt s3.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)) :=
    wordAt_keep hm3 (r := 0) (o := 40) rfl (by native_decide) (by native_decide) ho2
  have hnF : (fb m).toNat + 168 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS h160)
  refine hb2.callEW hmul hS hF (by native_decide) (L := 112) (by native_decide) hslots hwf3 hm2' hm3 hpc3 hk3 hsp hw3 ?_ ?_
    (fun _ _ h ↦ by simp [InRange] at h) fun s4 hpc4 hb4 hacc4 hsv hsame ↦ ?_
  · intro hrs hh hs
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hdi]; exact ewArgOk_local hS hF (o := 16) (by native_decide) (by native_decide) hrs hh
    · rw [hsi]; exact ewArgOk_local hS hF (o := 72) (by native_decide) (by native_decide) hrs hh
    · rw [hdx]; exact ewArgOk_local hS hF (o := 48) (by native_decide) (by native_decide) hrs hh
  · intro p h
    rw [hdi] at h
    exact Or.inl (inRange_sub (c := 16) (show NoWrap (fb m) 112 by
      change (fb m).toNat + 112 ≤ 2 ^ 64; omega) (by native_decide) h)
  · rw [hdi, hpval] at hacc4
    have hrs : rspOf s3.data = fb m := by
      change s3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ hsp]; simp [Sym.eval]
    have ho4 : WordAt s4.data.dmem (fb m + 40#64) (UInt64.ofBitVec (out m)) := by
      refine wordAt_congr ho3 fun j hj ↦ hsame _ ?_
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
    have e4 (r : Reg64) (hs : calleeSaved r = true) (h1 : (after stageLeft leftS).reg r = some (.reg r))
        (h2 : (after stageRight rightS).reg r = some (.reg r)) (h3 : (after callMul leftS).reg r = some (.reg r)) :
        reg s4.data r = reg s.data r := (hsv.1 r hs).trans ((hm3.regs r (.reg r) (after_eq run_call ▸ h3)).trans (kept r h1 h2))
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 (Env.wf_nil _) (by intro l h; cases h)
      hpc4 (match_nil _) fun s5 hm5 hpc5 ↦ ?_
    have hb5 := hb4.of_block (match_nil _) hm5 (Env.wf_nil _) rfl (after_eq run_b3 ▸ b3_keeps)
    have hd5 : s5.data.dmem = s4.data.dmem := hm5.dmem_eq (Env.wf_nil _) rfl
    have hi0 := hI.lt
    have hrem : reg s4.data .r15 - 1#64 = BitVec.ofNat 64 (cnt m - (i + 1)) := by
      rw [e4 .r15 rfl rfl rfl rfl, hI.r15, show cnt m - i = cnt m - (i + 1) + 1 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hnext (p : BitVec 64) : 24#64 + (p + BitVec.ofNat 64 (24 * i)) = p + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [BitVec.add_comm (24#64), show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add]
      exact addr_eq (by omega)
    simp only [PcOk, Nat.add_assoc, show b3Offset + b3.length = b4Offset by native_decide] at hpc5
    rw [eval_not, eval_cmp_eq, eval_lit] at hpc5
    change s5.pc = (if (!(reg s4.data .r15 - 1#64 == BitVec.ofNat 64 0)) = true then
      Labels.label label_2 else Host.addrOf (k + b4Offset)) at hpc5
    have hcnt : cnt m < 2 ^ 64 := lt_of_le_of_lt (Nat.min_le_left _ _) (reg m .rdx).isLt
    rw [hrem, ofNat_beq (by omega) (by native_decide)] at hpc5
    obtain ⟨hT, hNo⟩ := pc_cond hpc5
    by_cases hmore : i + 1 < cnt m
    · refine .done _ (Or.inr ⟨(hT (by simp; omega)).trans (hp.label label_2_at), hb5, hmore,
        (hm5.regs .r15 (.bin .sub .W64 (.reg .r15) (.lit 1)) rfl).trans hrem, ?_, ?_,
        (hm5.regs .r13 (.reg .r13) rfl).trans ((e4 .r13 rfl rfl rfl rfl).trans hI.r13),
        (hm5.regs .rbp (.reg .rbp) rfl).trans ((e4 .rbp rfl rfl rfl rfl).trans hI.rbp),
        (hm5.regs .rbx (.reg .rbx) rfl).trans ((e4 .rbx rfl rfl rfl rfl).trans hI.rbx), ?_, ?_⟩)
      · change s5.data.regs.get64 .r12 = _
        rw [hm5.regs .r12 _ rfl, eval_add, eval_lit, eval_reg]
        change 24#64 + reg s4.data .r12 = _
        rw [e4 .r12 rfl rfl rfl rfl, hI.r12]; exact hnext _
      · change s5.data.regs.get64 .r14 = _
        rw [hm5.regs .r14 _ rfl, eval_add, eval_lit, eval_reg]
        change 24#64 + reg s4.data .r14 = _
        rw [e4 .r14 rfl rfl rfl rfl, hI.r14]; exact hnext _
      · rwa [hd5]
      · rwa [hd5]
    · exact (finish hp hS hO (hNo (by simp; omega)) hb5 (by rw [hd5]; exact ho4)
        (by rwa [hd5, show cnt m = i + 1 by omega])).mono fun _ h ↦ Or.inl h

/-- `eq_eval` multiplies the equality factors before writing the result, even if it aliases. -/
public theorem eqEval_alias_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) AliasPre EqEvalPost := by
  intro m hpre
  rw [hp.label entry_at]
  obtain ⟨hS, hL, hR, hO⟩ := hpre
  have hF : 160 ≤ eqEvalStack := by native_decide
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS hF) (fun _ h ↦ h)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (by intro l h; cases h) match_frame
    fun s1 hm1 hpc1 ↦ ?_
  simp only [PcOk, Nat.add_assoc] at hpc1
  rw [eval_test, eval_min] at hpc1
  change s1.pc = (if (BitVec.ofNat 64 (cnt m) == BitVec.ofNat 64 0) = true then
    Labels.label label_3 else Host.addrOf (k + b1Offset)) at hpc1
  have hcnt : cnt m < 2 ^ 64 := lt_of_le_of_lt (Nat.min_le_left _ _) (reg m .rdx).isLt
  rw [ofNat_beq (by omega) (by native_decide)] at hpc1
  obtain ⟨hT, hNo⟩ := pc_cond hpc1
  by_cases hz : cnt m = 0
  · obtain ⟨hw, hregs, hmem, hsp⟩ := after_eq run_b0 ▸ b0_entry
    have hb : Reading m s1.data := Body.of_entry hS hF hm1 hsp hw hregs hmem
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
      refine ⟨Body.of_entry hS hF hm2 hsp hw hregs hmem, Nat.pos_of_ne_zero hz, ?_, ?_, ?_,
        hm2.regs .r13 (.ptr 0 16) rfl, hm2.regs .rbp (.ptr 0 72) rfl, hm2.regs .rbx (.ptr 0 48) rfl, ho, ha⟩
      · change s2.data.regs.get64 .r15 = _
        rw [hm2.regs .r15 _ rfl, eval_min, Nat.sub_zero]
        rfl
      · change s2.data.regs.get64 .r12 = _
        rw [hm2.regs .r12 (.reg .rsi) rfl]
        change reg m .rsi = reg m .rsi + BitVec.ofNat 64 0
        rw [add_ofNat_zero]
      · change s2.data.regs.get64 .r14 = _
        rw [hm2.regs .r14 (.reg .rcx) rfl]
        change reg m .rcx = reg m .rcx + BitVec.ofNat 64 0
        rw [add_ofNat_zero]
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, cnt m - i = n ∧ Inv m i st.data)
      (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨by
        simpa only [PcOk, Nat.add_assoc, show b1Offset + b1.length = b2Offset by native_decide] using hpc2, 0, rfl, hI⟩
    refine (turn hp hmul ⟨hS, hL, hR, hO⟩ hpc hI).mono fun s' h ↦ ?_
    rcases h with h | ⟨hpc', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨cnt m - (i + 1), by have := hI'.lt; omega, hpc', i + 1, rfl, hI'⟩

/-- `eq_eval` under the original disjoint-result contract. -/
public theorem eqEval_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost := by
  intro m ⟨hS, hL, hR, hO, _, _⟩
  exact eqEval_alias_spec hp hmul m ⟨hS, hL, hR, hO⟩

end NativeRustcVmX64.Arrays.EqEval
