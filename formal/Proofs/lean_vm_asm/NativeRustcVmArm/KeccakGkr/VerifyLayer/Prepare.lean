module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Checks
public import Bridge.NativeRustcVmArm.Code.Vm.InstanceWeights.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SumE.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
import NativeVm.Equiv.KeccakRmfe

/-! Native instance-weight construction, the sum of the instance weights, and product evaluation. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region EWAt EWsAt WordAt BufEWAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)

public section

variable [Host] {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- The remapped generator's instance weights are written to the layer's local buffer. -/
theorem instance_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost)
    {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.InstanceWeights.entryLabel ∧ retOf st.data = next)
    (ho : st.data.regs.X0.toBitVec = loc m0 1352) (hi : st.data.regs.X1.toBitVec = loc m0 3712)
    {ch : EW} (hch : EWAt st.data.dmem (loc m0 3712) ch) {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → BufEWAt m'.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem → SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data instanceWeightsStack) instanceWeightsStack q ∨
          InRange (loc m0 1352) 392 q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have cx := ctx h
  have ha := hb.at_ h
  have hN : frameBytes + instanceWeightsStack ≤ verifyLayerStack := by native_decide
  have ho' := cx.outOk ha hN (show 1352 + 392 ≤ frameBytes by native_decide)
  have hi' := cx.outOk ha hN (show 3712 + 24 ≤ frameBytes by native_decide)
  have hE : EmbedAt st.data :=
    keep_ro h hb (r := embedRegion) (by simp) (Nat.le_refl _) h.2.2.2.2.1.1
  have hr0 := ro_ok h (r := embedRegion) (by simp)
  have hR : embedRegion.Ok st.data.dmem := ⟨fun i hi ↦ hb.kept _ (hr0.1 i hi), hr0.2⟩
  have hS := cx.stackOk ha hN
  have hpre : InstanceWeightsPre st.data := by
    unfold InstanceWeightsPre
    rw [ho, hi]
    refine ⟨hS, hE, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨ho'.1, ho'.2.1⟩
      · exact ⟨hi'.1, hi'.2.1⟩
      · exact hR
    · rw [NativeRustcVm.disjoint_cons_iff]
      exact ⟨fun r hr ↦ by have e := List.mem_singleton.mp hr; subst r; exact ho'.2.2.2.2.1.symm,
        List.pairwise_singleton _ _⟩
    · intro w hw r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
      rcases hw with rfl | rfl <;> rcases hr with rfl | rfl
      · exact hi'.2.2.2.2.1.symm
      · exact (cx.apart ha hN (ro_stack h (r := embedRegion) (by simp))).symm
      · exact locals_apart h (o := 1352) (n := 392) (p := 3712) (l := 24)
          (by native_decide) (by native_decide) (.inl (by native_decide))
      · exact cx.apart_of_stack (o := 1352) (k := 392) (by native_decide) (ro_stack h (r := embedRegion) (by simp))
  refine call_foot h hb hN (o := 1352) (n := 392) (by native_decide) (fun _ hw ↦ .inr hw) hs hpc hpre
    (fun m' hq ↦ ⟨?_, hq.2.2⟩) fun m' hb' hq hg hm ↦ ?_
  · have hm := hq.2.1
    rw [ho] at hm
    refine NativeRustcVm.SameOutside.mono hm fun _ hq ↦ ?_
    obtain ⟨r, hr, hq⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  · have hresult := hq.1
    rw [hi, ho, NativeRustcVm.ewOf_of_ewAt hch] at hresult
    exact cont m' hb' hresult hg hq.2.2.2.2 hm

/-- `sum_e` sums exactly the supplied cubic slice and writes a local scalar. -/
theorem sum_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    {o : Nat} (hon : o + 24 ≤ localBytes) {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.SumE.entryLabel ∧ retOf st.data = next)
    (ho : st.data.regs.X0.toBitVec = loc m0 o)
    {xs : Array EW} (hn : st.data.regs.X2.toNat = xs.size) (hsize : xs.size ≤ 16)
    (hx : EWsAt st.data.dmem st.data.regs.X1.toBitVec xs.toList)
    (hRead : SliceOk st.data st.data.regs.X1 st.data.regs.X2 sumEStack)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 o) (sumE xs) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem → SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data sumEStack) sumEStack q ∨ InRange (loc m0 o) 24 q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hN : frameBytes + sumEStack ≤ verifyLayerStack := by native_decide
  have cx := ctx h
  have ha := hb.at_ h
  have hou := cx.outOk ha hN (hon.trans (by native_decide))
  have hP : SumEPre st.data := by
    unfold SumEPre
    rw [ho]
    exact ⟨cx.stackOk ha hN, hn ▸ hsize, hRead, ⟨hou.1, hou.2.1⟩, hou.2.2.2.2.1⟩
  refine call_foot h hb hN hon (fun _ hw ↦ .inr hw) hs hpc hP (fun m' hq ↦ ⟨?_, hq.2.2⟩)
    fun m' hb' hq hg hm ↦ ?_
  · have hm := hq.2.1
    unfold Changes at hm
    rw [ho] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ hw.symm
  · have he : slice st.data st.data.regs.X1 st.data.regs.X2 = xs := by
      unfold slice
      rw [hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hx]
    have hp := hq.1
    rw [ho, he] at hp
    exact cont m' hb' hp hg hq.2.2.2.2 hm

/-- The native Horner evaluator uses the 47 product coefficients and the lifted point. -/
theorem poly_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel ∧ retOf st.data = next)
    (ho : st.data.regs.X0.toBitVec = loc m0 2488)
    (ha : st.data.regs.X1.toBitVec = loc m0 104)
    (hn : st.data.regs.X2.toNat = 47)
    (hc : st.data.regs.X3.toBitVec = loc m0 3712)
    {xs : Array EW} (hsize : xs.size = 47) (hx : EWsAt st.data.dmem (loc m0 104) xs.toList)
    {ch : EW} (hch : EWAt st.data.dmem (loc m0 3712) ch) {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 2488) (polyEval xs ch) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem → SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data polyEvalStack) polyEvalStack q ∨ InRange (loc m0 2488) 24 q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hN : frameBytes + polyEvalStack ≤ verifyLayerStack := by native_decide
  have cx := ctx h
  have hat := hb.at_ h
  have hOut := cx.outOk hat hN (show 2488 + 24 ≤ frameBytes by native_decide)
  have hArr := cx.outOk hat hN (show 104 + 24 * 47 ≤ frameBytes by native_decide)
  have hPt := cx.outOk hat hN (show 3712 + 24 ≤ frameBytes by native_decide)
  have hP : PolyEvalPre st.data := by
    unfold PolyEvalPre SliceOk
    rw [ho, ha, hn, hc]
    exact ⟨cx.stackOk hat hN, by native_decide, ⟨⟨hArr.1, hArr.2.1⟩, hArr.2.2.2.2.1⟩,
      ⟨hOut.1, hOut.2.1⟩, hOut.2.2.2.2.1, ⟨hPt.1, hPt.2.1⟩, hPt.2.2.2.2.1,
      locals_apart h (o := 2488) (n := 24) (p := 104) (l := 24 * 47) (by native_decide) (by native_decide) (.inr (by native_decide)),
      locals_apart h (o := 2488) (n := 24) (p := 3712) (l := 24) (by native_decide) (by native_decide) (.inl (by native_decide))⟩
  refine call_foot h hb hN (o := 2488) (n := 24) (by native_decide) (fun _ hw ↦ .inr hw)
    hs hpc hP (fun m' hq ↦ ⟨?_, hq.2.2⟩) fun m' hb' hq hg hm ↦ ?_
  · have hm := hq.2.1
    unfold Changes at hm
    rw [ho] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ hw.symm
  · have hslice : slice st.data st.data.regs.X1 st.data.regs.X2 = xs := by
      unfold slice
      rw [ha, hn, ← hsize, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hx]
    have hv := hq.1
    rw [ho, hc, hslice, NativeRustcVm.ewOf_of_ewAt hch] at hv
    exact cont m' hb' hv hg hq.2.2.2.2 hm

open NativeRustcVmArm.Vm.VerifyLayer

omit [Host] in
/-- In the preparation blocks, only local return slots are written. -/
private theorem just_local {m m' : MachineData} {N : Nat} {b : BitVec 64} {n : Nat}
    (hm : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange b n q)) :
    SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨
      InRange b n q ∨ InRange (tA m0) tstateBytes q) :=
  NativeRustcVm.SameOutside.mono hm fun _ hq ↦ hq.elim Or.inl (fun hq ↦ .inr (.inl hq))

/-- Get the instance weights, their sum `κ`, and the evaluated product for the fixed sumcheck. -/
theorem prepare_run {k : Nat} (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hi : Spec (Labels.label NativeRustcVmArm.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b33Offset)) (hb : Body m0 st.data)
    {xs : Array EW} (hsize : xs.size = 47) (hx : EWsAt st.data.dmem (loc m0 104) xs.toList)
    {ch : EW} (hch : EWAt st.data.dmem (loc m0 3712) ch)
    {s₁ : TState} (ht : TStateAt st.data.dmem (tA m0) a s₁)
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 2488) (polyEval xs ch) →
      TStateAt m'.dmem (tA m0) a s₁ →
      BufEWAt m'.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList →
      EWAt m'.dmem (loc m0 3736) (sumE (keccakInstanceWeights ch)) →
      (m'.regs.getXReg .X19).toBitVec = loc m0 2488 →
      (∀ r ∈ ([.X20, .X25, .X27, .X29] : List XReg), m'.regs.getXReg r = st.data.regs.getXReg r) →
      NativeRustcVm.Layout.Same st.data.dmem m'.dmem (loc m0 0) 104 →
      BeforeLocal m0 st.data.dmem m'.dmem →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨m', Host.addrOf (k + b37Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have cx := ctx h
  have hf := cx.noWrap_fr
  have nI : frameBytes + instanceWeightsStack ≤ verifyLayerStack := by native_decide
  have nS : frameBytes + sumEStack ≤ verifyLayerStack := by native_decide
  have nE : frameBytes + polyEvalStack ≤ verifyLayerStack := by native_decide
  have nZ : frameBytes + 0 ≤ verifyLayerStack := by native_decide
  have hI : (keccakInstanceWeights ch).size = 16 := by
    simp [keccakInstanceWeights, rmfeEmbedW, NativeVm.Equiv.rmfeEmbed_length]
  refine block h hb (blk hp b33_in_code (by simp [b33])) e33 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wf_fr h hb) rfl
  have ho1 : st1.data.regs.X0.toBitVec = loc m0 1352 := hm1.regs .X0 (.ptr 0 1352) rfl
  have hi1 : st1.data.regs.X1.toBitVec = loc m0 3712 := hm1.regs .X1 (.ptr 0 3712) rfl
  refine instance_call h hb1 hi (next := Host.addrOf (k + b34Offset))
    (by simpa only [PcOk, Nat.add_assoc, b33_next] using hc1) ho1 hi1 (hd1.symm ▸ hch)
    fun m2 hb2 hmu hg2 hk2 hmem2 ↦ ?_
  refine block h hb2 (blk hp b34_in_code (by simp [b34])) e34 rfl rfl (by native_decide)
    fun st2 hb3 hm2 hc2 ↦ ?_
  have hd2 : st2.data.dmem = m2.dmem := hm2.dmem_eq (wf_fr h hb2) rfl
  have hlen : WordAt m2.dmem (loc m0 1352) 16 := by
    have hw := hmu.2.1
    rw [Array.length_toList, hI] at hw
    exact hw
  have hld : (Env.ofMachine m2 [(base m0 frameBytes, frameBytes)]).load 0 1352 8 = 16#64 := load_word hlen
  have hr19 : (m2.regs.getXReg .X19).toBitVec = loc m0 1352 :=
    (congrArg UInt64.toBitVec (hg2 .X19 rfl)).trans (hm1.regs .X19 (.ptr 0 1352) rfl)
  have hsel : CmpOp.apply .ult .W64 (16#64) (17#64) = true := by native_decide
  have ho2 : st2.data.regs.X0.toBitVec = loc m0 3736 := hm2.regs .X0 (.ptr 0 3736) rfl
  have hi2 : st2.data.regs.X1.toBitVec = loc m0 1360 := by
    have hv := hm2.regs .X1 _ rfl
    simp only [Sym.eval, SBool.eval, hld, hsel, ↓reduceIte] at hv
    have hv' : st2.data.regs.X1.toBitVec =
        BinOp.add.apply .W64 (m2.regs.getXReg .X19).toBitVec (BitVec.ofNat 64 8) := hv
    rw [hr19] at hv'
    simpa only [BinOp.apply, Sym.low_W64, Sym.ext_W64, loc, NativeRustcVm.addr_add_add] using hv'
  have hn2 : st2.data.regs.X2.toNat = (keccakInstanceWeights ch).size := by
    rw [hI]
    have hv := hm2.regs .X2 _ rfl
    simp only [Sym.eval, SBool.eval, hld, hsel, ↓reduceIte] at hv
    exact congrArg BitVec.toNat hv
  have ha2 : EWsAt st2.data.dmem st2.data.regs.X1.toBitVec (keccakInstanceWeights ch).toList := by
    rw [hi2, hd2]
    simpa only [NativeRustcVm.addr_add_add, loc] using hmu.2.2
  have hr2 : SliceOk st2.data st2.data.regs.X1 st2.data.regs.X2 sumEStack := by
    unfold SliceOk
    rw [hi2, hn2, hI]
    have hc := cx.outOk (hb3.at_ h) nS (show 1360 + 24 * 16 ≤ frameBytes by native_decide)
    exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2.2.2.1⟩
  refine sum_call h hb3 hs (o := 3736) (by native_decide) (next := Host.addrOf (k + b35Offset))
    (by simpa only [PcOk, Nat.add_assoc, b34_next] using hc2)
    ho2 hn2 (by rw [hI]) ha2 hr2 fun m3 hb4 hsum hg3 hk3 hmem3 ↦ ?_
  refine block h hb4 (blk hp b35_in_code (by simp [b35])) e35 rfl rfl (by native_decide)
    fun st3 hb5 hm3 hc3 ↦ ?_
  have hd3 : st3.data.dmem = m3.dmem := hm3.dmem_eq (wf_fr h hb4) rfl
  have ho3 : st3.data.regs.X0.toBitVec = loc m0 1744 := hm3.regs .X0 (.ptr 0 1744) rfl
  have hn3 : st3.data.regs.X2.toNat = 720 := congrArg BitVec.toNat (hm3.regs .X2 (.lit 720) rfl)
  refine zero_call h hb5 hz (o := 1744) (n := 720) (by native_decide) (next := Host.addrOf (k + b36Offset))
    (by simpa only [PcOk, Nat.add_assoc, b35_next] using hc3) ho3 hn3 fun m4 hb6 hg4 hk4 hmem4 ↦ ?_
  refine block h hb6 (blk hp b36_in_code (by simp [b36])) e36 rfl rfl (by native_decide)
    fun st4 hb7 hm4 hc4 ↦ ?_
  have hd4 : st4.data.dmem = m4.dmem := hm4.dmem_eq (wf_fr h hb6) rfl
  have hsI {o n : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ 1352 ∨ 1744 ≤ o) :
      NativeRustcVm.Layout.Same st.data.dmem st2.data.dmem (loc m0 o) n := by
    rw [hd2, ← hd1]
    exact local_same h hb1 nI hon (by native_decide) hd (just_local (m0 := m0) hmem2)
  have hsS {o n : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ 3736 ∨ 3760 ≤ o) :
      NativeRustcVm.Layout.Same st2.data.dmem st3.data.dmem (loc m0 o) n := by
    rw [hd3]
    exact local_same h hb3 nS hon (by native_decide) hd (just_local (m0 := m0) hmem3)
  have hsZ {o n : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ 1744 ∨ 2464 ≤ o) :
      NativeRustcVm.Layout.Same st3.data.dmem st4.data.dmem (loc m0 o) n := by
    rw [hd4]
    exact local_same h hb5 nZ hon (by native_decide) hd (NativeRustcVm.SameOutside.mono hmem4 fun _ hq ↦ .inr (.inl hq))
  have keepP : NativeRustcVm.Layout.Same st.data.dmem st4.data.dmem (loc m0 104) 1128 :=
    (hsI (by native_decide) (.inl (by native_decide))).trans
      ((hsS (by native_decide) (.inl (by native_decide))).trans (hsZ (by native_decide) (.inl (by native_decide))))
  have keepCh : NativeRustcVm.Layout.Same st.data.dmem st4.data.dmem (loc m0 3712) 24 :=
    (hsI (by native_decide) (.inr (by native_decide))).trans
      ((hsS (by native_decide) (.inl (by native_decide))).trans (hsZ (by native_decide) (.inr (by native_decide))))
  have hxp : EWsAt st4.data.dmem (loc m0 104) xs.toList :=
    NativeRustcVm.Layout.BytesAt.of_same hx keepP (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize])
  have hchp : EWAt st4.data.dmem (loc m0 3712) ch := NativeRustcVm.Layout.EWAt.of_same hch keepCh (by native_decide)
  have ho4 : st4.data.regs.X0.toBitVec = loc m0 2488 := hm4.regs .X0 (.ptr 0 2488) rfl
  have hi4 : st4.data.regs.X1.toBitVec = loc m0 104 := hm4.regs .X1 (.ptr 0 104) rfl
  have hn4 : st4.data.regs.X2.toNat = 47 := congrArg BitVec.toNat (hm4.regs .X2 (.lit 47) rfl)
  have hp4 : st4.data.regs.X3.toBitVec = loc m0 3712 := hm4.regs .X3 (.ptr 0 3712) rfl
  refine poly_call h hb7 he (next := Host.addrOf (k + b37Offset))
    (by simpa only [PcOk, Nat.add_assoc, b36_next] using hc4)
    ho4 hi4 hn4 hp4 hsize hxp hchp fun m5 hb8 hp5 hg5 hk5 hmem5 ↦ ?_
  have hsE {o n : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ 2488 ∨ 2512 ≤ o) :
      NativeRustcVm.Layout.Same st4.data.dmem m5.dmem (loc m0 o) n :=
    local_same h hb7 nE hon (by native_decide) hd (just_local (m0 := m0) hmem5)
  have ts2 := keep_ts_local h hb1 nI (o := 1352) (n := 392) (by native_decide) hk2 hmem2 (hd1.symm ▸ ht)
  have ts3 := keep_ts_local h hb3 nS (o := 3736) (n := 24) (by native_decide) hk3 hmem3 (hd2.symm ▸ ts2)
  have ts4 := (hd3.symm ▸ ts3).frame hk4 (fun _ hw ↦
    Bus.Gkr.frame_not_tstate cx (range_sub hf (show 1744 + 720 ≤ frameBytes by native_decide) hw)) hmem4
  have ts5 := keep_ts_local h hb7 nE (o := 2488) (n := 24) (by native_decide) hk5 hmem5 (hd4.symm ▸ ts4)
  have mu5 := NativeRustcVm.Layout.BufEWAt.of_same (hd2.symm ▸ hmu)
    ((hsS (o := 1352) (n := 392) (by native_decide) (.inl (by native_decide))).trans
      ((hsZ (by native_decide) (.inl (by native_decide))).trans (hsE (by native_decide) (.inl (by native_decide))))) (by native_decide)
  have sum5 := NativeRustcVm.Layout.EWAt.of_same (hd3.symm ▸ hsum)
    ((hsZ (o := 3736) (n := 24) (by native_decide) (.inr (by native_decide))).trans (hsE (by native_decide) (.inr (by native_decide)))) (by native_decide)
  have x19 : (m5.regs.getXReg .X19).toBitVec = loc m0 2488 :=
    (congrArg UInt64.toBitVec (hg5 .X19 rfl)).trans (hm4.regs .X19 (.ptr 0 2488) rfl)
  refine cont m5 hb8 hp5 ts5 mu5 sum5 x19 ?_ ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hg5 _ rfl).trans ((Bus.Gkr.reg_of hm4 rfl).trans ((hg4 _ rfl).trans
        ((Bus.Gkr.reg_of hm3 rfl).trans ((hg3 _ rfl).trans ((Bus.Gkr.reg_of hm2 rfl).trans
          ((hg2 _ rfl).trans (Bus.Gkr.reg_of hm1 rfl)))))))
  · exact (hsI (by native_decide) (.inl (by native_decide))).trans ((hsS (by native_decide) (.inl (by native_decide))).trans
      ((hsZ (by native_decide) (.inl (by native_decide))).trans (hsE (by native_decide) (.inl (by native_decide)))))
  · have h₁ := before_call h hb1 nI (o := 1352) (n := 392) (by native_decide) (just_local (m0 := m0) hmem2)
    have h₂ := before_call h hb3 nS (o := 3736) (n := 24) (by native_decide) (just_local (m0 := m0) hmem3)
    have h₃ : BeforeLocal m0 st3.data.dmem st4.data.dmem := by
      rw [hd4]
      exact NativeRustcVm.SameOutside.mono hmem4 fun _ hq ↦
        .inl (cx.inRange_frame (range_sub hf (show 1744 + 720 ≤ frameBytes by native_decide) hq))
    have h₄ := before_call h hb7 nE (o := 2488) (n := 24) (by native_decide) (just_local (m0 := m0) hmem5)
    rw [hd1] at h₁
    rw [hd2] at h₂
    rw [hd3] at h₃
    exact (h₁.trans h₂).trans (h₃.trans h₄)

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
