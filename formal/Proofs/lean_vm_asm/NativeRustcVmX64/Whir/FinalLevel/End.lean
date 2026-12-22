module

public import NativeRustcVmX64.Whir.FinalLevel.Steps
public import NativeRustcVmX64.Whir.MathFrame
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel

@[expose] public section

private def eqWord (i j : Nat) : SBool := .cmp .eq .W64 (.load 0 i 8) (.load 0 j 8)

private theorem eqWord_eval [Labels] {m d : MachineData} {i j : Nat} {x y : UInt64}
    (hx : NativeRustcVm.WordAt d.dmem (loc m i) x) (hy : NativeRustcVm.WordAt d.dmem (loc m j) y) :
    (eqWord i j).eval (argEnv m d 2256 24 []) = (x == y) := by
  have h1 : (argEnv m d 2256 24 []).load 0 i 8 = x.toBitVec :=
    load_ofMachine (r := 0) (o := i)
      (show ([(fa m, 2288)] : List (BitVec 64 × Nat))[0]? = some (fa m, 2288) from rfl) hx
  have h2 : (argEnv m d 2256 24 []).load 0 j 8 = y.toBitVec :=
    load_ofMachine (r := 0) (o := j)
      (show ([(fa m, 2288)] : List (BitVec 64 × Nat))[0]? = some (fa m, 2288) from rfl) hy
  simp only [eqWord, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1, h2]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]

private theorem mergeVerdict (z : BitVec 64) (v : Bool) :
    (BinOp.apply .merge .W8 z (if v then 1#64 else 0#64)).toNat % 256 = (okWord v).toNat := by
  have h (x : BitVec 64) : x.toNat % 256 = (low .W8 x).toNat := by simp [low, BitVec.toNat_setWidth]
  rw [h, BinOp.apply, low8_merge]
  cases v <;> rfl

private theorem exit38 : exec b38 body = some (after b38 body, .cond (.not (eqWord 136 32)) label_26) :=
  run_b38.trans (by rw [after_eq run_b38]; rfl)
private theorem exit39 : exec b39 body = some (after b39 body, .cond (.not (eqWord 144 120)) label_26) :=
  run_b39.trans (by rw [after_eq run_b39]; rfl)
private theorem exit40 : exec b40 body = some (after b40 body, .jump label_26) :=
  run_b40.trans (by rw [after_eq run_b40])

private theorem ok38 : MidOk 2256 8 slots (after b38 body) = true ∧
    (after b38 body).mem = [] ∧ (after b38 body).reg .r15 = some (.lit 0) := by native_decide
private theorem ok39 : MidOk 2256 8 slots (after b39 body) = true ∧
    (after b39 body).mem = [] ∧ (after b39 body).reg .r15 = some (.reg .r15) := by native_decide
private theorem ok40 : MidOk 2256 8 slots (after b40 body) = true ∧
    (after b40 body).mem = [] ∧ (after b40 body).reg .r15 = some
      (.bin .merge .W8 (.reg .r15) (.ite (eqWord 152 112) (.lit 1) (.lit 0))) := by native_decide

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : LeanVM.Parameters.Whir.Level}
  {ba : BasisAddrs} {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData} {k : Nat}

private theorem compareLimb (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    {ds : List Directive} {j i₁ i₂ : Nat} (hds : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hrun : exec ds body = some (after ds body, .cond (.not (eqWord i₁ i₂)) label_26))
    (hok : MidOk 2256 8 slots (after ds body) = true) (hmem : (after ds body).mem = [])
    {v : Sym} (hv : (after ds body).reg .r15 = some v) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hf : Fr m 8 st.data) {x y : UInt64}
    (hx : NativeRustcVm.WordAt st.data.dmem (loc m i₁) x)
    (hy : NativeRustcVm.WordAt st.data.dmem (loc m i₂) y) {R : MachineState → Prop}
    (cont : ∀ st', Fr m 8 st'.data → st'.data.dmem = st.data.dmem →
      reg st'.data .r15 = v.eval (argEnv m st.data 2256 24 []) →
      st'.pc = (if x == y then Host.addrOf (k + j + ds.length) else Host.addrOf (k + b42Offset)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hwf := c.wf0 hf.frame.kept (ret := 0)
  refine exec_at (infix_of hds hne hp) hrun hwf nofun hpc (match_body hf) fun st' hm hpc' ↦ ?_
  have he := hm.dmem_eq hwf hmem
  have hf' : Fr m 8 st'.data := ⟨Frame.of_blockA hf.frame hwf hm hok slots_le, by rw [Sm, he]; exact hf.same⟩
  apply cont st' hf' he (hm.regs .r15 _ hv)
  simp only [PcOk, SBool.eval, eqWord_eval hx hy, l26 hp] at hpc'
  cases heq : (x == y) <;> simpa [heq] using hpc'

/-- The terminal equality consumes all three product limbs, rejecting at the first mismatch. -/
theorem compareProduct (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b38Offset)) (hf : Fr m 8 st.data)
    {product claim : EW} (hprod : NativeRustcVm.EWAt st.data.dmem (loc m 136) product)
    (h0 : NativeRustcVm.WordAt st.data.dmem (loc m 32) claim.c0)
    (h1 : NativeRustcVm.WordAt st.data.dmem (loc m 120) claim.c1)
    (h2 : NativeRustcVm.WordAt st.data.dmem (loc m 112) claim.c2)
    (hverdict : (runF level b w alphas m s).isSome = (product == claim))
    (hnext : NextAt st.data.dmem (tA m) a (runF level b w alphas m s)) :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st := by
  have hp0 := hprod.limb0
  have hp1 : NativeRustcVm.WordAt st.data.dmem (loc m 144) product.c1 := by
    simpa only [loc, off_add] using hprod.limb1
  have hp2 : NativeRustcVm.WordAt st.data.dmem (loc m 152) product.c2 := by
    simpa only [loc, off_add] using hprod.limb2
  rw [ew_beq] at hverdict
  refine compareLimb hp c b38_in_code (by simp [b38]) exit38 ok38.1 ok38.2.1 ok38.2.2
    hpc hf hp0 h0 fun st1 hf1 hd1 hz1 hpc1 ↦ ?_
  by_cases hEq0 : (product.c0 == claim.c0) = true
  · simp only [hEq0, ite_true] at hpc1 hverdict
    have hb39 : st1.pc = Host.addrOf (k + b39Offset) := hpc1.trans (by rw [Nat.add_assoc]; rfl)
    refine compareLimb hp c b39_in_code (by simp [b39]) exit39 ok39.1 ok39.2.1 ok39.2.2
      hb39 hf1 (by rw [hd1]; exact hp1) (by rw [hd1]; exact h1) fun st2 hf2 hd2 hz2 hpc2 ↦ ?_
    have hd := hd2.trans hd1
    by_cases hEq1 : (product.c1 == claim.c1) = true
    · simp only [hEq1, ite_true, Bool.true_and] at hpc2 hverdict
      have hb40 : st2.pc = Host.addrOf (k + b40Offset) := hpc2.trans (by rw [Nat.add_assoc]; rfl)
      have hwf := c.wf0 hf2.frame.kept (ret := 0)
      refine exec_at (infix_of b40_in_code (by simp [b40]) hp) exit40 hwf nofun hb40
        (match_body hf2) fun st3 hm hpc3 ↦ ?_
      have hd3 : st3.data.dmem = st2.data.dmem := hm.dmem_eq hwf ok40.2.1
      have hf3 : Fr m 8 st3.data :=
        ⟨Frame.of_blockA hf2.frame hwf hm ok40.1 slots_le, by rw [Sm, hd3]; exact hf2.same⟩
      refine post42 hp c hf3 (hpc3.trans (l26 hp)) ?_ (by rw [hd3, hd]; exact hnext)
      have hz : reg st3.data .r15 = _ := hm.regs .r15 _ ok40.2.2
      rw [hverdict, hz]
      have htest := eqWord_eval (d := st2.data) (m := m) (i := 152) (j := 112)
        (by rw [hd]; exact hp2) (by rw [hd]; exact h2)
      simp only [Sym.eval, htest]
      exact mergeVerdict _ _
    · have hFalse : (product.c1 == claim.c1) = false := Bool.eq_false_of_not_eq_true hEq1
      simp only [hFalse, Bool.false_eq_true, ite_false] at hpc2
      refine post42 hp c hf2 hpc2 ?_ (by rw [hd]; exact hnext)
      simp [hverdict, hFalse, hz2, Sym.eval, hz1, okWord]
  · have hFalse : (product.c0 == claim.c0) = false := Bool.eq_false_of_not_eq_true hEq0
    simp only [hFalse, Bool.false_eq_true, ite_false] at hpc1
    refine post42 hp c hf1 hpc1 ?_ (by rw [hd1]; exact hnext)
    simp [hverdict, hFalse, hz1, Sym.eval, okWord]

omit [Host] in
private theorem runMle : exec b36 body = some (after b36 body,
    .call NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) :=
  run_b36.trans (by rw [after_eq run_b36])

omit [Host] in
private theorem mleBlock : MidOk 2256 0 slots (after b36 body) = true ∧
    Wr [(0, 8), (88, 96)] (after b36 body) ∧
    (∀ x ∈ (after b36 body).mem, x.r = 0 ∧ x.off + x.n ≤ 96) ∧
    WordW 0 88 (.load 0 24 8) (after b36 body) ∧
    (after b36 body).reg .rdi = some (.ptr 0 48) ∧
    (after b36 body).reg .r14 = some (.ptr 0 48) ∧
    (after b36 body).reg .rsi = some (.load 0 80 8) ∧
    (after b36 body).reg .rcx = some (.load 0 80 8) ∧
    (after b36 body).reg .rdx = some (.ptr 0 936) ∧
    (after b36 body).reg .r8 = some (.load 0 40 8) ∧
    (after b36 body).reg .r9 = some (.reg .rbx) := by native_decide

omit [Host] in
private theorem runMul : exec b37 body = some (after b37 body, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b37.trans (by rw [after_eq run_b37])

omit [Host] in
private theorem mulBlock : MidOk 2256 0 slots (after b37 body) = true ∧
    (∀ x ∈ (after b37 body).mem, x.r = 0 ∧ x.off + x.n ≤ 8) ∧
    (after b37 body).reg .rdi = some (.ptr 0 136) ∧
    (after b37 body).reg .rsi = some (.ptr 0 88) ∧
    (after b37 body).reg .rdx = some (.reg .r14) := by native_decide

omit [Host] in
private theorem readSlice {d : MachineData} {p n : BitVec 64} {xs : Array EW}
    (h : NativeRustcVm.EWsAt d.dmem p xs.toList) (hn : n.toNat = xs.size) :
    slice d p n = xs := by
  have hr := NativeRustcVm.ewsOf_of_ewsAt h
  rw [Array.length_toList, ← hn] at hr
  unfold slice
  rw [hr]

/-- Multiply the residual MLE by the terminal weight, then compare the whole cubic claim. -/
theorem finish (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {folded tail : Array EW} {claim : EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b36Offset))
    (h : TerminalInputs a m st.data w folded tail claim (finalWeight (laneFolds m) b w tail) t)
    (hrun : runF level b w alphas m s = (C6 (laneFolds m) b w folded (tail, claim)).run t) :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st := by
  let E := argEnv m st.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b36Offset + b36.length)).toBitVec
  have hwf : E.WF := c.wf0 h.fr.frame.kept
  refine exec_at (infix_of b36_in_code (by simp [b36]) hp) runMle hwf (fun _ _ ↦ rfl)
    hpc (match_body h.fr) fun st1 hm1 pc1 ↦ ?_
  obtain ⟨mid1, writes1, mem1, word1, di1, r141, si1, cx1, dx1, r81, r91⟩ := mleBlock
  obtain ⟨hf1, hs1⟩ := c.blk h.fr hwf hm1 mid1 (by native_decide) mem1
  have hdi : reg st1.data .rdi = loc m 48 := (hm1.regs .rdi _ di1).trans (eval_ptr0A 48)
  have h14 : reg st1.data .r14 = loc m 48 := (hm1.regs .r14 _ r141).trans (eval_ptr0A 48)
  have hdx : reg st1.data .rdx = loc m 936 := (hm1.regs .rdx _ dx1).trans (eval_ptr0A 936)
  have hEq : reg st1.data .rsi = reg st1.data .rcx := (hm1.regs .rsi _ si1).trans (hm1.regs .rcx _ cx1).symm
  have hcx : (reg st1.data .rcx).toNat = 2 ^ mu m := by
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ cx1]
    have hl : E.load 0 80 8 = (2 ^ mu m).toUInt64.toBitVec := load_ofMachine (r := 0) (o := 80) rfl h.len
    change (E.load 0 80 8).toNat = _
    rw [hl]
    change (BitVec.ofNat 64 (2 ^ mu m)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := c.folded; unfold foldedCap at this; omega
  let offset := 32 + 24 * w.alphas.size
  let tailPtr := off (pA m) offset
  have h8 : reg st1.data .r8 = tailPtr := (hm1.regs .r8 _ r81).trans
    (load_ofMachine (r := 0) (o := 40) rfl h.tailPtr)
  have h9 : (reg st1.data .r9).toNat = mu m := congrArg BitVec.toNat ((hm1.regs .r9 _ r91).trans h.residual)
  have hn := c.alphas
  unfold stackCap at hn
  have htbound : offset + 24 * mu m ≤ whirBytes := by unfold offset whirBytes; omega
  have hti : offset < whirBytes := by unfold offset whirBytes; omega
  have hfb : 24 * 2 ^ mu m ≤ 768 := Nat.mul_le_mul_left 24 c.folded
  have hle : 2256 + mleStack ≤ finalLevelStack := by native_decide
  have hat := c.at_call (by native_decide) hf1
  have hin : WhirIn st1.data (pA m) whirBytes mleStack :=
    c.whirIn hat hle ⟨⟨c.pout.1.1, c.pout.1.2.1⟩, c.pout.1.2.2.2.2.1⟩
  have hpre : MleOfMultilinearEvalPre st1.data := by
    dsimp only [MleOfMultilinearEvalPre, EWResultOk, EWResultApart]
    rw [hdi, hdx, h8, h9]
    refine ⟨(c.sctx (by native_decide)).stackOk hat hle, hEq, c.mu64, ?_, ?_,
      c.inLoc (by native_decide) hf1 hle (by native_decide) (by native_decide), ?_,
      c.apartLocWork (by native_decide) (by native_decide) hti htbound⟩
    · exact c.sliceLoc (by native_decide) hf1 hle (by native_decide) (by rw [hcx]; omega)
    · exact WhirIn.sub hin (by rw [h9]; exact htbound)
    · rw [hcx]; exact c.apartLoc (by native_decide) (by native_decide) (.inl (by native_decide))
  have hfold1 : NativeRustcVm.EWsAt st1.data.dmem (loc m 936) folded.toList :=
    c.keepAbove hs1 (by native_decide) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.foldSize]; omega) h.foldAt
  have htail1 : NativeRustcVm.EWsAt st1.data.dmem tailPtr tail.toList := by
    refine bytesAt_congr h.tailAt fun i hi ↦ hs1 _ fun hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.tailSize] at hi
    apply c.loc_not_work (j := 0) (n := 96) (by native_decide) (by simpa only [loc, off_zero] using hq)
    exact NativeRustcVm.InRange.of_sub (NativeRustcVm.inRange_add hi (by
      have := c.mu_le; have := c.alphas; unfold stackCap at *; omega))
      c.geo.pW htbound
  have hk1 {j : Nat} {u : UInt64} (hj : 8 ≤ j) (hjn : j + 8 ≤ 2208)
      (hm : j + 8 ≤ 88 ∨ 96 ≤ j) (hw : NativeRustcVm.WordAt st.data.dmem (loc m j) u) :
      NativeRustcVm.WordAt st1.data.dmem (loc m j) u :=
    bytes_blk hwf hm1 (writesIn_of_mid mid1) writes1
      (by rw [NativeRustcVm.length_wordBytes]; omega)
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rw [NativeRustcVm.length_wordBytes]; rcases hp with rfl | rfl <;> omega) hw
  let weight := finalWeight (laneFolds m) b w tail
  have hw0 : NativeRustcVm.WordAt st1.data.dmem (loc m 88) weight.c0 := by
    have hw := wordAt_write hm1 (r := 0) (o := 88) (v := .load 0 24 8) rfl (by native_decide) word1
    have hl : E.load 0 24 8 = weight.c0.toBitVec := load_ofMachine (r := 0) (o := 24) rfl h.weight0
    change NativeRustcVm.WordAt st1.data.dmem (loc m 88) (UInt64.ofBitVec (E.load 0 24 8)) at hw
    rwa [hl, UInt64.ofBitVec_toBitVec] at hw
  have hw1 : NativeRustcVm.EWAt st1.data.dmem (loc m 88) weight := by
    rw [NativeRustcVm.ewAt_iff, off_add, off_add]
    exact ⟨hw0, hk1 (by native_decide) (by native_decide) (by native_decide) h.weight1, hk1 (by native_decide) (by native_decide) (by native_decide) h.weight2⟩
  have ht1 := c.ts_frame (by native_decide) (hm1.kept hwf) hs1 h.ts
  refine call_then pc1 hmle hpre fun st2 pc2 sp2 hp2 ↦ ?_
  dsimp only [MleOfMultilinearEvalPost] at hp2
  rw [hdi, hdx, h8, readSlice hfold1 (hcx.trans h.foldSize.symm), readSlice htail1 (h9.trans h.tailSize.symm)] at hp2
  obtain ⟨hml, hch2, hsv2⟩ := hp2
  have hch2' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (loc m 48) 24 q ∨ NativeRustcVm.InRange (stackBelow st1.data mleStack) mleStack q) :=
    sameOutside_iff.mp hch2
  obtain ⟨hf2, hm2⟩ := c.call (by native_decide) hf1 hle hsv2 sp2 (lo := 48) (n := 24)
    (by native_decide) (by native_decide) (fun _ hq ↦ .inr hq) hch2'
  have ht2 := c.ts_call (by native_decide) hf1 hle hsv2 (fun _ hq ↦ c.loc_not_t (by native_decide) hq) hch2' ht1
  have hw2 := bytes_call hm2 (j := 88) (by native_decide) (by simp [NativeRustcVm.length_ewBytes])
    (by simp [NativeRustcVm.length_ewBytes]) hw1
  have claimKeep2 {j : Nat} {u : UInt64} (hj : 8 ≤ j) (hjn : j + 8 ≤ 2208)
      (hm : j + 8 ≤ 88 ∨ 96 ≤ j) (hc : j + 8 ≤ 48 ∨ 72 ≤ j)
      (hw : NativeRustcVm.WordAt st.data.dmem (loc m j) u) : NativeRustcVm.WordAt st2.data.dmem (loc m j) u :=
    bytes_call hm2 hj (by rw [NativeRustcVm.length_wordBytes]; omega)
      (by simpa only [NativeRustcVm.length_wordBytes] using hc) (hk1 hj hjn hm hw)
  have pc37 : st2.pc = Host.addrOf (k + b37Offset) := pc2.trans (by rw [Nat.add_assoc]; rfl)
  let E2 := argEnv m st2.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b37Offset + b37.length)).toBitVec
  have hwf2 : E2.WF := c.wf0 hf2.frame.kept
  refine exec_at (infix_of b37_in_code (by simp [b37]) hp) runMul hwf2 (fun _ _ ↦ rfl)
    pc37 (match_body hf2) fun st3 hm3 pc3 ↦ ?_
  obtain ⟨mid3, mem3, di3, si3, dx3⟩ := mulBlock
  obtain ⟨hf3, hs3⟩ := c.blk hf2 hwf2 hm3 mid3 (by native_decide) mem3
  have hdi3 : reg st3.data .rdi = loc m 136 := (hm3.regs .rdi _ di3).trans (eval_ptr0A 136)
  have hsi3 : reg st3.data .rsi = loc m 88 := (hm3.regs .rsi _ si3).trans (eval_ptr0A 88)
  have hdx3 : reg st3.data .rdx = loc m 48 := (hm3.regs .rdx _ dx3).trans ((hsv2.1 .r14 rfl).trans h14)
  have hle3 : 2256 + ewMulStack ≤ finalLevelStack := by native_decide
  have localArg {j : Nat} (hj : 8 ≤ j) (hn' : j + 24 ≤ 2256) :
      EWArgOk st3.data (loc m j) ewMulStack := by
    obtain ⟨⟨hm, hn⟩, ha⟩ := c.inLoc (by native_decide) hf3 hle3 hj hn'
    exact ⟨hm, hn, ha⟩
  have hp3 : EWMulPre st3.data := by
    dsimp only [EWMulPre]
    rw [hdi3, hsi3, hdx3]
    exact ⟨(c.sctx (by native_decide)).stackOk (c.at_call (by native_decide) hf3) hle3,
      localArg (by native_decide) (by native_decide), localArg (by native_decide) (by native_decide),
      localArg (by native_decide) (by native_decide)⟩
  have hw3 := c.keepAbove hs3 (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) hw2
  have hml3 := c.keepAbove hs3 (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) hml
  have ht3 := c.ts_frame (by native_decide) (hm3.kept hwf2) hs3 ht2
  refine call_then pc3 hmul hp3 fun st4 pc4 sp4 hp4 ↦ ?_
  dsimp only [EWMulPost] at hp4
  rw [hdi3, hsi3, hdx3, NativeRustcVm.ewOf_of_ewAt hw3, NativeRustcVm.ewOf_of_ewAt hml3] at hp4
  obtain ⟨prod, hs4, hsv4⟩ := hp4
  have hs4' : NativeRustcVm.SameOutside st3.data.dmem st4.data.dmem (fun q ↦
      NativeRustcVm.InRange (loc m 136) 24 q ∨ NativeRustcVm.InRange (stackBelow st3.data ewMulStack) ewMulStack q) :=
    sameOutside_iff.mp hs4
  obtain ⟨hf4, hk4⟩ := c.call (by native_decide) hf3 hle3 hsv4 sp4 (lo := 136) (n := 24)
    (by native_decide) (by native_decide) (fun _ hq ↦ .inr hq) hs4'
  have ht4 := c.ts_call (by native_decide) hf3 hle3 hsv4 (fun _ hq ↦ c.loc_not_t (by native_decide) hq) hs4' ht3
  have claimKeep4 {j : Nat} {u : UInt64} (hj : 8 ≤ j) (hjn : j + 8 ≤ 136)
      (hm : j + 8 ≤ 88 ∨ 96 ≤ j) (hc : j + 8 ≤ 48 ∨ 72 ≤ j)
      (hw : NativeRustcVm.WordAt st.data.dmem (loc m j) u) : NativeRustcVm.WordAt st4.data.dmem (loc m j) u :=
    bytes_call hk4 hj (by rw [NativeRustcVm.length_wordBytes]; omega)
      (by rw [NativeRustcVm.length_wordBytes]; omega)
      (c.keepAbove hs3 hj (by rw [NativeRustcVm.length_wordBytes]; omega)
        (claimKeep2 hj (by omega) hm hc hw))
  have hrun' : runF level b w alphas m s = if weight * multilinearEval folded tail == claim then some ((), t) else none :=
    hrun.trans (run_require _ _)
  have pc38 : st4.pc = Host.addrOf (k + b38Offset) := pc4.trans (by rw [Nat.add_assoc]; rfl)
  refine compareProduct hp c pc38 hf4 prod
    (claimKeep4 (by native_decide) (by native_decide) (by native_decide) (by native_decide) h.claim0)
    (claimKeep4 (by native_decide) (by native_decide) (by native_decide) (by native_decide) h.claim1)
    (claimKeep4 (by native_decide) (by native_decide) (by native_decide) (by native_decide) h.claim2) ?_ ?_
  · rw [hrun']
    change (if weight * multilinearEval folded tail == claim then some ((), t) else none).isSome =
      (weight * multilinearEval folded tail == claim)
    cases (weight * multilinearEval folded tail == claim) <;> rfl
  · rw [hrun']
    intro u t' heq
    split at heq
    · cases heq; exact ht4
    · cases heq

end
end NativeRustcVmX64.Whir.Levels.FL
