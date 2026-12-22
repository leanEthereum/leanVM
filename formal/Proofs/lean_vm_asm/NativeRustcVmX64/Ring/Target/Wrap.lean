module

public import NativeRustcVmX64.Ring.Target.Steps

/-! The four checked call kinds of a target turn, with the same frame throughout. -/
namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVmX64.Vm.RingTarget
open NativeRustcVm.Transcript (off off_zero)
open NativeRustcVm (EWAt ewOf_of_ewAt)
open NativeVm.Model NativeRustcVm.Ring

public section

variable [Host] {m0 m : MachineData} {k : Nat}

omit [Host] in
private lemma rotateValue (j : Fin 32) (hj : op j = .rotate) : EW.sqIter 8 (inputValue m0 j) = result m0 j := by
  have indices : ∀ i : Fin 32, op i = .rotate → i.val ≠ 0 →
      op (i.val - 4) = .rotate ∧ turn (i.val - 4) + 1 = turn i := by native_decide
  by_cases h0 : j.val = 0
  · have ht : turn j = 0 := by exact congrArg (· / 4) h0
    rw [inputValue, ite_eq_left h0, result, hj]
    change EW.sqIter 8 gen = zz (turn j + 1)
    rw [ht]
    rfl
  · obtain ⟨ho, ht⟩ := indices j hj h0
    rw [inputValue, ite_eq_right h0, ite_eq_left hj, result, result, ho, hj]
    change EW.sqIter 8 (zz (turn (j.val - 4) + 1)) = zz (turn j + 1)
    rw [ht]
    rfl

omit [Host] in
private lemma powerValue (j : Fin 32) (hj : op j = .power) :
    EW.sqIter (8 * p j) (inputValue m0 j) = result m0 j := by
  have indices : ∀ i : Fin 32, op i = .power →
      i.val ≠ 0 ∧ op (i.val - 1) = .evaluate ∧ turn (i.val - 1) = turn i := by native_decide
  obtain ⟨h0, ho, ht⟩ := indices j hj
  rw [inputValue, ite_eq_right h0, ite_eq_right (by rw [hj]; native_decide), result, result, ho, hj]
  change EW.sqIter (8 * p j) (polyEval (images m0) (zz (turn (j.val - 1) + 1))) = powered m0 j
  rw [ht]

omit [Host] in
private lemma evalValue (j : Fin 32) (hj : op j = .evaluate) :
    polyEval (images m0) (inputValue m0 j) = result m0 j := by
  have indices : ∀ i : Fin 32, op i = .evaluate →
      i.val ≠ 0 ∧ op (i.val - 1) = .rotate ∧ turn (i.val - 1) = turn i := by native_decide
  obtain ⟨h0, ho, ht⟩ := indices j hj
  rw [inputValue, ite_eq_right h0, ite_eq_right (by rw [hj]; native_decide), result, result, ho, hj]
  change polyEval (images m0) (zz (turn (j.val - 1) + 1)) = evaluated m0 j
  rw [ht]

omit [Host] in
private lemma mulValue (j : Fin 32) (hj : op j = .multiply) :
    (fs m0).getD (p j) 0 * inputValue m0 j = result m0 j := by
  have indices : ∀ i : Fin 32, op i = .multiply →
      i.val ≠ 0 ∧ op (i.val - 1) = .power ∧ turn (i.val - 1) = turn i := by native_decide
  obtain ⟨h0, ho, ht⟩ := indices j hj
  rw [inputValue, ite_eq_right h0, ite_eq_right (by rw [hj]; native_decide), result, result, ho, hj]
  change _ * EW.sqIter (8 * (7 - turn (j.val - 1)))
    (polyEval (images m0) (zz (turn (j.val - 1) + 1))) = _
  rw [ht]

/-- The state between the constant number of calls in `ring_target`. -/
structure AtCall (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  frame : Ctx m0 8 m
  images : ImagesAt m0 m
  sym : ∀ ret, Match (E m0 m ret) (input j) m

private theorem sqCase (h : RingTargetPre m0)
    (hsq : Spec (Labels.label NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    (j : Nat) {st : MachineState} {env : Env} {next : Int64} {R : MachineState → Prop}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.EWSqIter.entryLabel) next st) (hf : Ctx m0 0 st.data)
    {o a n : Nat} (h8o : 8 ≤ o) (h8a : 8 ≤ a) (ho : o + 24 ≤ F) (ha : a + 24 ≤ F)
    (hdisj : o + 24 ≤ a ∨ a + 24 ≤ o)
    (hdi : reg st.data .rdi = loc m0 o) (hsi : (reg st.data .rsi).toNat = n) (hdx : reg st.data .rdx = loc m0 a)
    (hw : EWAt st.data.dmem (loc m0 a) (inputValue m0 j)) (he : EW.sqIter n (inputValue m0 j) = result m0 j)
    (hout : outputOffset j = o) (hother : secondOutput j = some a)
    (cont : ∀ fin, fin.pc = next → rspOf fin.data = rspOf st.data + 8#64 →
      CalleeResult m0 j ewSqIterStack st.data fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have hpre : EWSqIterPre st.data := by
    unfold EWSqIterPre
    rw [hdi, hdx]
    exact ⟨stackOk h sq_le hf, argEW (localArgAt h sq_le hf h8o ho), argEW (localArgAt h sq_le hf h8a ha),
      localApart h ho ha hdisj⟩
  refine call_then hpc hsq hpre fun fin hp hs ⟨ho', ha', hso, hsv⟩ ↦ cont fin hp hs ⟨?_, ?_, ?_, hsv⟩
  · rwa [hdi, hdx, hsi, ewOf_of_ewAt hw, he, ← hout] at ho'
  · intro o hh
    rw [hother] at hh
    cases hh
    rwa [hdx, hsi, ewOf_of_ewAt hw, he] at ha'
  · rw [hdi, hdx, ← hout] at hso
    exact NativeRustcVm.SameOutside.mono hso fun _ hr ↦ hr.elim (fun h ↦ .inl (.inl h))
      (fun hr ↦ hr.elim (fun h ↦ .inl (.inr ⟨a, hother, h⟩)) .inr)

private theorem polyCase (h : RingTargetPre m0)
    (hs : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (j : Fin 32) (hj : op j = .evaluate) {st : MachineState} {env : Env} {next : Int64} {R : MachineState → Prop}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.PolyEval.entryLabel) next st) (hf : Ctx m0 0 st.data)
    (hdi : reg st.data .rdi = loc m0 8) (hsi : reg st.data .rsi = loc m0 128)
    (hdx : reg st.data .rdx = 64#64) (hcx : reg st.data .rcx = loc m0 32)
    (hw : EWAt st.data.dmem (loc m0 32) (inputValue m0 j)) (himgs : ImagesAt m0 st.data)
    (cont : ∀ fin, fin.pc = next → rspOf fin.data = rspOf st.data + 8#64 →
      CalleeResult m0 j polyEvalStack st.data fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have hpre : PolyEvalPre st.data := by
    unfold PolyEvalPre SliceOk EWResultOk EWResultApart
    rw [hdi, hsi, hdx, hcx]
    have hp := localArgAt h poly_le hf (by decide : 8 ≤ 32) (by decide : 32 + 24 ≤ F)
    exact ⟨stackOk h poly_le hf, by native_decide, localArgAt h poly_le hf (by native_decide) (by native_decide),
      hp.1, hp.2, localArgAt h poly_le hf (by native_decide) (by native_decide),
      localApart h (by native_decide) (by native_decide) (.inl (by native_decide)), localApart h (by native_decide) (by native_decide) (.inl (by native_decide))⟩
  refine call_then hpc hs hpre fun fin hp hsp ⟨hv, hso, hsv⟩ ↦ cont fin hp hsp ⟨?_, ?_, ?_, hsv⟩
  · unfold slice at hv
    rw [hdi, hsi, hdx, hcx, ewOf_of_ewAt hw,
      show (64#64).toNat = (images m0).toList.length by rw [Array.length_toList, images_size]; rfl,
      NativeRustcVm.ewsOf_of_ewsAt himgs, Array.toArray_toList, evalValue j hj] at hv
    simpa only [outputOffset, hj] using hv
  · intro o ho
    simp [secondOutput, hj] at ho
  · change Changes st.data fin.data polyEvalStack (reg st.data .rdi) 24 at hso
    rw [hdi] at hso
    exact NativeRustcVm.SameOutside.mono hso fun _ hq ↦
      hq.elim (fun h ↦ .inl (.inl (by simpa only [outputOffset, hj] using h))) .inr

private theorem mulCase (h : RingTargetPre m0)
    (hs : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (j : Fin 32) (hj : op j = .multiply) {st : MachineState} {env : Env} {next : Int64} {R : MachineState → Prop}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st) (hf : Ctx m0 0 st.data)
    (hdi : reg st.data .rdi = loc m0 56) (hsi : reg st.data .rsi = off (fA m0) (24 * p j))
    (hdx : reg st.data .rdx = loc m0 88) (hx : EWAt st.data.dmem (loc m0 88) (inputValue m0 j))
    (cont : ∀ fin, fin.pc = next → rspOf fin.data = rspOf st.data + 8#64 →
      CalleeResult m0 j ewMulStack st.data fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have hj' := finCoeff j
  have hpre : EWMulPre st.data := by
    unfold EWMulPre
    rw [hdi, hsi, hdx]
    exact ⟨stackOk h mul_le hf, argEW (localArgAt h mul_le hf (by native_decide) (by native_decide)),
      argEW (exteriorArg h.1 mul_le hf.frame h.2.2.1.1.1 h.2.2.1.1.2 h.2.2.1.2
        (by decide : 0 < 24) (by change 24 * p j + 24 ≤ 192; omega)),
      argEW (localArgAt h mul_le hf (by native_decide) (by native_decide))⟩
  refine call_then hpc hs hpre fun fin hp hsp ⟨hv, hso, hsv⟩ ↦ cont fin hp hsp ⟨?_, ?_, ?_, hsv⟩
  · rw [hdi, hsi, hdx, ewOf_of_ewAt hx, fSame h hf (p j) hj'] at hv
    change EWAt fin.data.dmem (loc m0 56) ((fs m0).getD (p j) 0 * inputValue m0 j) at hv
    rw [mulValue j hj] at hv
    simpa only [outputOffset, hj] using hv
  · intro o ho; simp [secondOutput, hj] at ho
  · rw [hdi] at hso
    exact NativeRustcVm.SameOutside.mono hso fun _ hq ↦
      hq.elim (fun h ↦ .inl (.inl (by simpa only [outputOffset, hj] using h))) .inr

/-- Execute one actual call block, followed by its proved callee. -/
theorem turn_call (hp : Placed code k) (h : RingTargetPre m0)
    (hsq : Spec (Labels.label NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    (hpoly : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (j : Fin 32) (hh : AtCall m0 j m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + endO j) ∧ AtCall m0 (j.val + 1) st.data)
      ⟨m, Host.addrOf (k + callO j)⟩ := by
  let ra := (Host.addrOf (k + callO j + (callB j).length)).toBitVec
  have hWF := wfBare (ret := ra) (vals := vars m0) h hh.frame.frame.kept
  refine exec_then (infix_of (call_place j) (call_nonempty j) hp) (call_run j) hWF (fun _ _ ↦ rfl)
    (hh.sym ra) fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, hal, hdi, hsi, hdx, hcx, h0, h1, h2⟩ := call_ok j
  obtain ⟨hf, hs⟩ := blockLow h hh.frame hWF hm hok (n := 128) (by native_decide) (fun w hw ↦ ⟨(hmem w hw).1, (hmem w hw).2.1⟩)
  have keep : ImagesAt m0 st.data := keepImages hs (fun i hl hr ↦ by
    simpa only [loc, off_zero] using localNoByte h (o := 0) (len := 128) (by native_decide) (by change i < 1720; omega) (.inr (by omega))) hh.images
  have hEW : EWAt st.data.dmem (loc m0 (inputEW j)) (inputValue m0 j) := by
    have hl : inputEW j + 24 ≤ 1720 := by unfold inputEW; cases op j <;> native_decide
    exact NativeRustcVmX64.Sumcheck.ewAt_written hm (r := 0) rfl hl h0 h1 h2
      (limb_eval _ 0 (by native_decide)) (limb_eval _ 1 (by native_decide)) (limb_eval _ 2 (by native_decide))
  have rdi : reg st.data .rdi = loc m0 (outputOffset j) := (hm.regs _ _ hdi).trans (ptr_eval _)
  have rsi : reg st.data .rsi = (argI j).eval (E m0 m ra) := hm.regs _ _ hsi
  have rdx : reg st.data .rdx = (argII j).eval (E m0 m ra) := hm.regs _ _ hdx
  have finish (C : Nat) (hC : F + C ≤ N) (fin : MachineState)
      (hRet : fin.pc = Host.addrOf (k + callO j + (callB j).length))
      (hSP : rspOf fin.data = rspOf st.data + 8#64) (hR : CalleeResult m0 j C st.data fin.data) :
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + endO j) ∧ AtCall m0 (j.val + 1) st.data) fin := by
    have hf' := hf.call (resultArea h hC hf) L_le hR.saved hSP hR.same slots_bounds
    refine .done _ ⟨hRet.trans (by rw [Nat.add_assoc, call_next j]), hf', ?_, fun ret ↦ ?_⟩
    · refine keepImages hR.same (fun i hlo hhi ↦ ?_) keep
      have hi : i < F + 8 := by change i < 1720; omega
      rintro ((hr | ⟨o, ho, hr⟩) | hr)
      · exact localNoByte h ((out_le j).trans (by native_decide)) hi (.inr (by have := out_le j; omega)) hr
      · exact localNoByte h ((other_le ho).trans (by native_decide)) hi (.inr (by have := other_le ho; omega)) hr
      · exact calleeNoByte h hC hf hi hr
    · rw [input, dite_eq_left j.isLt]
      exact nextMatch h hC hf hf' hm hR hmem hal
  let nextPC := Host.addrOf (k + callO j + (callB j).length)
  cases hj : op j with
  | rotate =>
    have hp' : PcOk (E m0 m ra) (.call NativeRustcVmX64.Vm.EWSqIter.entryLabel) nextPC st := by
      simpa only [callLabel, hj] using hpc
    refine sqCase h hsq j hp' hf (o := 8) (a := 32) (n := 8)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide))
      (by simpa only [outputOffset, hj] using rdi) (by rw [rsi, argI, hj]; rfl)
      (by rw [rdx, argII, hj]; exact ptr_eval 32) (by simpa only [inputEW, hj] using hEW)
      (rotateValue j hj) (by simp only [outputOffset, hj]) (by simp only [secondOutput, hj]) (finish _ sq_le)
  | evaluate =>
    have hp' : PcOk (E m0 m ra) (.call NativeRustcVmX64.Vm.PolyEval.entryLabel) nextPC st := by
      simpa only [callLabel, hj] using hpc
    exact polyCase h hpoly j hj hp' hf (by simpa only [outputOffset, hj] using rdi)
      (by rw [rsi, argI, hj]; exact ptr_eval 128) (by rw [rdx, argII, hj]; rfl)
      ((hm.regs _ _ (hcx hj)).trans (ptr_eval 32)) (by simpa only [inputEW, hj] using hEW) keep (finish _ poly_le)
  | power =>
    have hp' : PcOk (E m0 m ra) (.call NativeRustcVmX64.Vm.EWSqIter.entryLabel) nextPC st := by
      simpa only [callLabel, hj] using hpc
    have hn : (reg st.data .rsi).toNat = 8 * p j := by
      rw [rsi, argI, hj]
      change (BitVec.ofNat 64 (8 * p j)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := finCoeff j; omega)]
    exact sqCase h hsq j hp' hf (o := 88) (a := 8)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide) (.inr (by native_decide))
      (by simpa only [outputOffset, hj] using rdi) hn
      (by rw [rdx, argII, hj]; exact ptr_eval 8) (by simpa only [inputEW, hj] using hEW)
      (powerValue j hj) (by simp only [outputOffset, hj]) (by simp only [secondOutput, hj]) (finish _ sq_le)
  | multiply =>
    have hp' : PcOk (E m0 m ra) (.call NativeRustcVmX64.Vm.EWMul.entryLabel) nextPC st := by
      simpa only [callLabel, hj] using hpc
    exact mulCase h hmul j hj hp' hf (by simpa only [outputOffset, hj] using rdi)
      (rsi.trans (fPtr_eval j hj)) (by rw [rdx, argII, hj]; exact ptr_eval 88)
      (by simpa only [inputEW, hj] using hEW) (finish _ mul_le)

end
end NativeRustcVmX64.Ring.Target
