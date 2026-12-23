module

public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Push
public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Pair

/-! Dispatch through the unrolled flag tests, from the freshly copied entry to a push or result. -/

namespace NativeRustcVmArm.Arrays.MleOfMultilinearEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval
open NativeRustcVmArm.Arrays.MleFrame NativeVm.Model
open NativeRustcVm (EWAt ewOf addr_add_add)
open NativeRustcVm.Mle (cont stream setP)

set_option linter.concreteInstances false

variable [Host] {k : Nat} {m : MachineData}

omit [Host] in
private theorem load_byte {env : Env} {r o : Nat} {b : UInt8}
    (h : env.mem0.get? (loc (env.base r) o) = some b) :
    env.load r o 1 = BitVec.ofNat 64 b.toNat := by
  have hl := Env.load_of_bytesAt (env := env) (r := r) (off := o) (bs := [b]) (n := 1) rfl
    (fun i hi ↦ by
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst i
      simpa using h)
  rw [hl, ofBytes_natCast, BitVec.ofInt_natCast]
  simp [natOfBytes_eq_leNat, NativeRustcVm.leNat]

private def copied (S : SState) : Prop :=
  S.sp = copyS.sp ∧ (∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
  (loopRegs.all fun r ↦ (copyS.reg r).isSome && S.reg r == copyS.reg r) = true ∧
  (∀ i < 8, findWrite 1 i S.mem = some (.load 2 0 8, i)) ∧
  (∀ i < 8, findWrite 1 (8 + i) S.mem = some (.load 2 8 8, i)) ∧
  (∀ i < 8, findWrite 1 (16 + i) S.mem = some (.load 2 16 8, i))

omit [Host] in
private theorem copied6 : copied (after b6 copyS) := by unfold copied; native_decide
omit [Host] in
private theorem copied30 : copied (after b30 copyS) := by unfold copied; native_decide

/-- Copy the three limbs of one input entry to the evaluator's indirect result. -/
private theorem copyOut (h : MleOfMultilinearEvalPre m) {st : MachineState} {i : Nat}
    (hi : i < count m) (hb : MleFrame.Body m st.data) (ho : st.data.regs.X19.toBitVec = out m)
    (ha : st.data.regs.X21.toBitVec = elt m.regs.X2 i)
    {ds : List Directive} {o : Nat} {S : SState} {x : Exit} {R : MachineState → Prop}
    (hp : ds.IsInfixAt Host.prog o) (hpc : st.pc = Host.addrOf o)
    (hx : exec ds copyS = some (S, x)) (hcopy : copied S)
    (next : ∀ t, PcOk (Env.ofMachine st.data [(fb m, F), (out m, 24), (elt m.regs.X2 i, 24)]) x
        (Host.addrOf (o + ds.length)) t → MleFrame.Body m t.data →
      EWAt t.data.dmem (out m) ((entries m)[i]'(entriesLength ▸ hi)) →
      (∀ r ∈ loopRegs, t.data.regs.getXReg r = st.data.regs.getXReg r) →
      (∀ q < F, t.data.dmem.get? (loc (fb m) q) = st.data.dmem.get? (loc (fb m) q)) →
      Eventually (step1 Host.exe) R t) : Eventually (step1 Host.exe) R st := by
  have hS := h.1
  have hm := h.2.2.2.1
  have hor := h.2.2.2.2.2.1
  have hof := h.2.2.2.2.2.2.1
  have hoa := h.2.2.2.2.2.2.2.1
  let a := elt m.regs.X2 i
  have hle : 24 * i + 24 ≤ 24 * count m := by omega
  have hf := Whir.OffStack.sub hm.2 hm.1.2 hle
  have haR := hb.readable (Whir.Readable.sub hm.1 hle)
  have hap : Apart (out m) 24 a 24 := by
    have hn := hm.1.2
    change NoWrap m.regs.X2.toBitVec (24 * count m) at hn
    change Apart (out m) 24 m.regs.X2.toBitVec (24 * count m) at hoa
    unfold NoWrap at hn
    unfold Apart at hoa ⊢
    rw [Arrays.toNat_add_ofNat' (by dsimp [a, elt]; omega)]
    omega
  let env := Env.ofMachine st.data [(fb m, F), (out m, 24), (a, 24)]
  have hwf : env.WF := wf3 (hb.readable (frameRead hS)) (hb.readable hor) haR
    (frameApart hS hof) (frameApart hS hf) hap
  have hmatch : Match env copyS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frameAlign hS, rfl, nofun, rfl, nofun, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval])
      ⟨by change st.data.regs.X19.toBitVec = out m + 0#64; simpa using ho,
       by change st.data.regs.X21.toBitVec = a + 0#64; simpa using ha, trivial⟩ trivial trivial trivial
  let v := (entries m)[i]'(entriesLength ▸ hi)
  have hv : EWAt st.data.dmem (loc (env.base 2) 0) v := by
    change EWAt st.data.dmem (loc a 0) v
    rw [show loc a 0 = a by simp [loc]]
    have he := elem_of_apart (sameOut hb) hS hm.1.2 hm.2 hoa.symm hor.2 hi
    change ewOf st.data.dmem a = v at he
    rw [← he]
    exact NativeRustcVm.ewAt_of_mapped haR.1
  obtain ⟨l0, l1, l2⟩ := loadEW (env := env) (r := 2) (o := 0) hv
  obtain ⟨hsp, hw, hr, f0, f1, f2⟩ := hcopy
  refine exec_at hp hx hwf hpc hmatch fun t ht hpc' ↦ ?_
  have hv' := writeEW ht (r := 1) (o := 0) rfl (by native_decide)
    (x := v) (s₀ := .load 2 0 8) (s₁ := .load 2 8 8) (s₂ := .load 2 16 8)
    (by simpa using f0) (by simpa using f1) (by simpa using f2) l0 l1 l2
  rw [show loc (out m) 0 = out m by simp [loc]] at hv'
  exact next t hpc' (blockOut hS hb hof hor hmatch ht hwf hsp hw) hv'
    (regs_eq_of hmatch ht _ hr) (fun _ hq ↦ outKeepsFrame hS hof ht hwf hq hw)

public theorem finishFirst (hp : Placed code k) (h : MleOfMultilinearEvalPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b30Offset)) (hb : MleFrame.Body m st.data)
    (ho : st.data.regs.X19.toBitVec = out m) (ha : st.data.regs.X21 = m.regs.X2)
    (hi : 0 < count m) (hz : dim m = 0) : Eventually (step1 Host.exe) (Goal m) st := by
  refine copyOut h hi hb ho (by rw [ha]; simp [elt, loc]) (b30_in_code.trans hp.1 (by simp [b30]))
    hpc run_b30 (after_eq run_b30 ▸ copied30) fun t hpc' hb' hv _ _ ↦ ?_
  exact finish hp h.1 (hpc'.trans (hp.label (j := b32Offset) label_23_at)) hb' (target_first hi hz ▸ hv)

omit [Host] in
private theorem testFacts (j : Fin 4) :
    (after (testCode j) frameS).sp = frameS.sp ∧ (after (testCode j) frameS).mem = [] ∧
    (loopRegs.all fun r ↦ (frameS.reg r).isSome && (after (testCode j) frameS).reg r == frameS.reg r) = true := by
  rcases finCases4 j with h | h | h | h <;> subst j <;> native_decide

private def waitLabel (j : Fin 4) : Label := ![label_17, label_18, label_19, label_24] j
private abbrev testCond (j : Fin 4) : SBool :=
  .cmp .eq .W32 (.load 0 (flagAt (j.val + 1)) 1) (.lit 0)

omit [Host] in
private theorem testExit (j : Fin 4) : exitOf (testCode j) frameS =
    .cond (if j.val = 3 then (testCond j).not else testCond j) (waitLabel j) := by
  rcases finCases4 j with h | h | h | h <;> subst j <;> native_decide

private theorem testPC (hp : Placed code k) (j : Fin 4) {st : MachineData} {t : MachineState}
    {b : Bool} (hb : (testCond j).eval (frameEnv m st F) = b)
    (hpc : PcOk (frameEnv m st F) (exitOf (testCode j) frameS)
      (Host.addrOf (k + testOff j + (testCode j).length)) t) :
    t.pc = Host.addrOf (k + if b then pushPrepOff ⟨j.val + 1, by omega⟩ else prepOff ⟨j.val + 1, by omega⟩) := by
  rw [testExit] at hpc
  rcases finCases4 j with h | h | h | h <;> subst j <;> cases b
  · change t.pc = Host.addrOf (k + b13Offset)
    have hh := (pc_cond (show t.pc = if (testCond 0).eval (frameEnv m st F) then
        Labels.label label_17 else Host.addrOf (k + b13Offset) from hpc)).2
    exact hh (by rw [hb]; native_decide)
  · change t.pc = Host.addrOf (k + b26Offset)
    have hh := (pc_cond (show t.pc = if (testCond 0).eval (frameEnv m st F) then
        Labels.label label_17 else Host.addrOf (k + b13Offset) from hpc)).1 hb
    exact hh.trans (hp.label (j := b26Offset) label_17_at)
  · change t.pc = Host.addrOf (k + b17Offset)
    have hh := (pc_cond (show t.pc = if (testCond 1).eval (frameEnv m st F) then
        Labels.label label_18 else Host.addrOf (k + b17Offset) from hpc)).2
    exact hh (by rw [hb]; native_decide)
  · change t.pc = Host.addrOf (k + b27Offset)
    have hh := (pc_cond (show t.pc = if (testCond 1).eval (frameEnv m st F) then
        Labels.label label_18 else Host.addrOf (k + b17Offset) from hpc)).1 hb
    exact hh.trans (hp.label (j := b27Offset) label_18_at)
  · change t.pc = Host.addrOf (k + b21Offset)
    have hh := (pc_cond (show t.pc = if (testCond 2).eval (frameEnv m st F) then
        Labels.label label_19 else Host.addrOf (k + b21Offset) from hpc)).2
    exact hh (by rw [hb]; native_decide)
  · change t.pc = Host.addrOf (k + b28Offset)
    have hh := (pc_cond (show t.pc = if (testCond 2).eval (frameEnv m st F) then
        Labels.label label_19 else Host.addrOf (k + b21Offset) from hpc)).1 hb
    exact hh.trans (hp.label (j := b28Offset) label_19_at)
  · change t.pc = Host.addrOf (k + b33Offset)
    have hh := (pc_cond (show t.pc = if !((testCond 3).eval (frameEnv m st F)) then
        Labels.label label_24 else Host.addrOf (k + b25Offset) from hpc)).1 (by rw [hb]; native_decide)
    exact hh.trans (hp.label (j := b33Offset) label_24_at)
  · change t.pc = Host.addrOf (k + b25Offset)
    have hh := (pc_cond (show t.pc = if !((testCond 3).eval (frameEnv m st F)) then
        Labels.label label_24 else Host.addrOf (k + b25Offset) from hpc)).2
    exact hh (by rw [hb]; native_decide)

private theorem testVal (j : Fin 4) {st : MachineData} {b : UInt8}
    (hb : st.dmem.get? (loc (fb m) (flagAt (j.val + 1))) = some b) (hbin : b = 0 ∨ b = 1) :
    (testCond j).eval (frameEnv m st F) = (b == 0) := by
  have he := load_byte (env := frameEnv m st F) (r := 0) hb
  simp only [SBool.eval, Sym.eval]
  rw [he]
  rcases hbin with rfl | rfl <;> rfl

/-- Higher-level flag tests: advance to the next unrolled carry or make the entry wait. -/
private theorem upper (hp : Placed code k) (h : MleOfMultilinearEvalPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    {st : MachineState} {i : Nat} (hi : i < count m) (j : Fin 4) (hj : j.val + 1 < dim m)
    (hpc : st.pc = Host.addrOf (k + testOff j)) (hl : Loop m i st.data)
    {v : EW} (hv : EWAt st.data.dmem (out m) v)
    (hc : cont (point m) ((entries m).drop (i + 1)) (pending m st.data) (j.val + 1) v = target m) :
    Eventually (step1 Host.exe) (Next m k i) st := by
  let l : Fin 5 := ⟨j.val + 1, by omega⟩
  have hS := h.1
  have hwf := Arrays.wf_one (hl.frame.readable (frameRead hS)).1 (frameRead hS).2
  have hm := frame_match hS hl.frame
  refine exec_at ((testIn j).trans hp.1 (by rcases finCases4 j with r | r | r | r <;> subst j <;> native_decide))
    (runTest j) hwf hpc hm fun t ht hpc' ↦ ?_
  obtain ⟨hsp, hdm, hr⟩ := testFacts j
  have hd : t.data.dmem = st.data.dmem := ht.dmem_eq hwf hdm
  have hl' := hl.move (keepFrame hl.frame hm ht hwf rfl hsp hdm) (regs_eq_of hm ht _ hr)
    (fun _ _ _ ↦ by rw [hd]) (flagCongr hl.flags fun _ _ ↦ by rw [hd])
  have hv' : EWAt t.data.dmem (out m) v := by simpa only [hd] using hv
  have hc' : cont (point m) ((entries m).drop (i + 1)) (pending m t.data) l v = target m := by
    have hpend : pending m t.data = pending m st.data := by unfold pending; rw [hd]
    rw [hpend]; exact hc
  rcases hl.flags l l.isLt with he | he
  · have hb : (testCond j).eval (frameEnv m st.data F) = true := testVal j he (.inl rfl)
    have htest := testPC (m := m) hp j hb hpc'
    exact push hp h hi l hj htest hl' hv' (by rw [hd]; exact he) hc'
  · have hb : (testCond j).eval (frameEnv m st.data F) = false := testVal j he (.inr rfl)
    have htest := testPC (m := m) hp j hb hpc'
    refine Eventually.bind (pair hp h hmul l hj htest hl' hv' (by rw [hd]; exact he) hc') fun t' ht' ↦ ?_
    rcases ht' with hdone | ⟨hl4, hj', hpc'', hl'', v', hv'', hc''⟩
    · exact .done _ (Or.inl hdone)
    · exact upper hp h hmul hi ⟨l.val, hl4⟩ hj' hpc'' hl'' hv'' hc''
termination_by 4 - j.val
decreasing_by omega

public theorem outer (hp : Placed code k) (h : MleOfMultilinearEvalPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    {st : MachineState} {i : Nat} (hi : i < count m) (hpos : 0 < dim m)
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hl : Loop m i st.data)
    (hstream : stream (point m) ((entries m).drop i) (pending m st.data) = target m) :
    Eventually (step1 Host.exe) (Next m k i) st := by
  have hm : Match (Env.ofMachine st.data []) regsS st.data := match_nil _
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) run_b5 (Env.wf_nil _) hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 := keepFrame hl.frame hm hm1 (Env.wf_nil _) rfl (by native_decide) (by native_decide)
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) (by native_decide)
  have hr1 := regs_eq_of hm hm1 loopRegs (by native_decide)
  have hl1 := hl.move hb1 hr1 (fun _ _ _ ↦ by rw [hd1]) (flagCongr hl.flags fun _ _ ↦ by rw [hd1])
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  -- The closure's out-of-bounds arm is unreachable: `i < n = |mle|`.
  have hlt : (st.data.regs.X25.toBitVec.ult st.data.regs.X23.toBitVec) = true := by
    apply BitVec.ult_iff_lt.mpr
    exact BitVec.lt_def.mpr (by rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, hl.index, hl.inputLen]; exact hi)
  have hpc6 := (pc_cond hpc1).2 (by
    change ¬ !st.data.regs.X25.toBitVec.ult st.data.regs.X23.toBitVec = true
    rw [hlt]; native_decide)
  refine copyOut h hi hb1 hl1.outPtr hl1.eltPtr (b6_in_code.trans hp.1 (by simp [b6]))
    hpc6 run_b6 (after_eq run_b6 ▸ copied6) fun s2 hpc2 hb2 hv2 hr2 hd2 ↦ ?_
  have hl2 := hl1.move hb2 hr2 (fun q _ hq ↦ hd2 q (Nat.lt_trans hq (by native_decide)))
    (flagCongr hl1.flags fun q hq ↦ hd2 _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide)))
  have hpend : pending m s2.data = pending m st.data := by
    refine pendCongr fun q hq ↦ ⟨?_, fun z hz ↦ ?_⟩
    · rw [hd2 _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide)), hd1]
    · rw [hd2 _ (by dsimp [F, pendingAt]; omega), hd1]
  have hc : cont (point m) ((entries m).drop (i + 1)) (pending m s2.data) 0
      ((entries m)[i]'(entriesLength ▸ hi)) = target m := by
    have hd := List.drop_eq_getElem_cons (l := entries m) (i := i) (entriesLength ▸ hi)
    rw [← hstream, hpend, hd, NativeRustcVm.Mle.stream_cons]
  simp only [PcOk] at hpc2
  have ht0 {b : UInt8} (hB : s1.data.dmem.get? (loc (fb m) (flagAt 0)) = some b) :=
    load_byte (env := Env.ofMachine s1.data [(fb m, F), (out m, 24), (elt m.regs.X2 i, 24)])
      (r := 0) (o := flagAt 0) hB
  rcases hl1.flags 0 (by native_decide) with he | he
  · have hpc' := (pc_cond hpc2).1 (by
      show (!(low .W32 ((Env.ofMachine s1.data [(fb m, F), (out m, 24), (elt m.regs.X2 i, 24)]).load
        0 (flagAt 0) 1)).getLsbD 0) = true
      rw [ht0 he]; rfl)
    exact push hp h hi 0 hpos (hpc'.trans (hp.label (j := b3Offset) label_3_at)) hl2 hv2
      (by rw [hd2 _ (by native_decide)]; exact he) hc
  · have hpc' := (pc_cond hpc2).2 (by
      show ¬(!(low .W32 ((Env.ofMachine s1.data [(fb m, F), (out m, 24), (elt m.regs.X2 i, 24)]).load
        0 (flagAt 0) 1)).getLsbD 0) = true
      rw [ht0 he]; native_decide)
    have hm7 : Match (Env.ofMachine s2.data []) regsS s2.data := match_nil _
    refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) run_b7 (Env.wf_nil _) hpc' hm7 fun s3 hm3 hpc3 ↦ ?_
    have hb3 := keepFrame hb2 hm7 hm3 (Env.wf_nil _) rfl (by native_decide) (by native_decide)
    have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) (by native_decide)
    have hr3 := regs_eq_of hm7 hm3 loopRegs (by native_decide)
    have hl3 := hl2.move hb3 hr3 (fun _ _ _ ↦ by rw [hd3]) (flagCongr hl2.flags fun _ _ ↦ by rw [hd3])
    have hc3 : cont (point m) ((entries m).drop (i + 1)) (pending m s3.data) 0
        ((entries m)[i]'(entriesLength ▸ hi)) = target m := by
      have hpe : pending m s3.data = pending m s2.data := by unfold pending; rw [hd3]
      rwa [hpe]
    refine Eventually.bind (pair hp h hmul 0 hpos
      (hpc3.trans (hp.label (j := b9Offset) label_8_at)) hl3 (by rw [hd3]; exact hv2)
      (by rw [hd3, hd2 _ (by native_decide)]; exact he) hc3) fun t ht ↦ ?_
    rcases ht with hdone | ⟨hl4, hj', hpc', hl', v', hv', hc'⟩
    · exact .done _ (Or.inl hdone)
    · exact upper hp h hmul hi ⟨0, hl4⟩ hj' hpc' hl' hv' hc'

end NativeRustcVmArm.Arrays.MleOfMultilinearEval
