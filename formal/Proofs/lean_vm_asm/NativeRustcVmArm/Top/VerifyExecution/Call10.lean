module

public import NativeRustcVmArm.Top.VerifyExecution.Eval
public import NativeRustcVmArm.Spec.Whir
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
import NativeRustcVm.Top.Work

/-! `verify_execution`'s stacked opening, followed on success by the bytecode claim. -/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm (Region)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Top (walkBytecode run_bind_eq workOodOff workAreaBytes workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff BytecodeClaimAt workBytecodePointOff)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt layoutBytes claimsBytes eqClaimBytes)
open NativeRustcVm.Ring (RingWAt ringWBytes)
open NativeRustcVm.KeccakGkr (KeccakOutAt outBytes)
open NativeRustcVm.Whir (whirBytes scalesBytes stackClaims)

public section

variable [Host] {k : Nat}

/-- A working-area range a callee writes, as `WhirOut`. -/
private theorem At.whirOut {a : Region} {m0 st : MachineData} (h : At m0 st) (g : Geo a m0)
    {o n N : Nat} (ho : o < lit% workAreaBytes) (hn : o + n ≤ lit% workAreaBytes) (hN : N ≤ 17984) :
    WhirOut st m0.regs.X0.toBitVec a (off m0.regs.X4.toBitVec o) n N :=
  ⟨h.outOk g ho hn hN, g.rodataApart ho hn⟩

/-- From `b15`, reject a failed stacked opening or continue with the bytecode claim. -/
theorem call10 (hp : Placed code k)
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b15Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h24 : st.data.regs.X24 = lit% workKeccakOff)
    (h25 : st.data.regs.X25 = lit% workClaimsOff) (h26 : st.data.regs.X26 = lit% workOodOff)
    (h27 : st.data.regs.X27 = lit% workRingOff) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L) {target : EW} {coeffs : Array EW}
    (hring : RingWAt st.data.dmem (off m0.regs.X4.toBitVec lit% workRingOff) target coeffs)
    {kp ks : Array EW} (hko : KeccakOutAt st.data.dmem (off m0.regs.X4.toBitVec lit% workKeccakOff) kp ks)
    {cs : Array ColumnClaimW} (hcl : ClaimsWAt st.data.dmem (off m0.regs.X4.toBitVec lit% workClaimsOff) cs)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off m0.regs.X4.toBitVec lit% workOodOff) ood)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe) (Done a m0
      ((verifyStackedOpening L.stackLog rate (#[ringSwitchClaim L target kp coeffs] ++
        cs.filterMap (·.onStack L) ++ #[ood]) >>= fun _ ↦
        walkBytecode (progOf m0 m0.regs.X1 m0.regs.X2) bus).run s)) st := by
  have hs := g.s
  have hF := frame_toNat g
  have hN : verifyStackedOpeningStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb15 hp) run_b15 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (envOf m0 st.data) (after b15 callS) st1.data := by
    rw [after_eq run_b15]; exact hm1
  have hWr : ∀ q, Written (envOf m0 st.data) (after b15 callS) q →
      m0.regs.SP.toBitVec.toNat - 144 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toBitVec.toNat - 144 + 8 := by
    intro q hq
    have hb := written_sub (r := 0) (lo := 0) (hi := 8) rfl
      (fun w hw ↦ ⟨(b15_keeps.2 w hw).1, Nat.zero_le _, (b15_keeps.2 w hw).2⟩) hq
    rw [hF] at hb
    simpa only [Nat.add_zero] using hb
  have h1 : At m0 st1.data := h.blockW g hm1' b15_keeps.1 fun q hq ↦ by
    have hb := hWr q hq
    refine ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩, by omega⟩
    show InRange (stackBelow m0 verifyExecutionStack) verifyExecutionStack q
    rw [verifyExecutionStack_eq, stackBelow, inRange_below hs]
    omega
  have hs1 := hm1'.sameOutside hwf
  have hsW : ∀ {o n : Nat}, o < lit% workAreaBytes → o + n ≤ lit% workAreaBytes →
      NativeRustcVm.Layout.Same st.data.dmem st1.data.dmem (off m0.regs.X4.toBitVec o) n :=
    fun ho hn ↦ g.sameW hs1 ho hn fun q hq ↦ by
      have := hWr q hq
      have := g.wS
      omega
  have r0 : st1.data.regs.X0.toBitVec = m0.regs.X0.toBitVec := by
    have hr := hm1.regs .X0 (.reg .X22) rfl
    rw [← h22]; exact hr
  have r1 : st1.data.regs.X1.toBitVec = off m0.regs.X4.toBitVec 0 :=
    hm1.regs .X1 (.ptr 1 0) rfl
  have r2 : st1.data.regs.X2.toNat = rate := by
    rw [show st1.data.regs.X2 = st.data.regs.X23 from UInt64.toBitVec_inj.mp (hm1.regs .X2 (.reg .X23) rfl)]
    exact h23
  have r3 : st1.data.regs.X3.toBitVec = off m0.regs.X4.toBitVec lit% workRingOff := by
    refine (hm1.regs .X3 (.bin .add .W64 (.ptr 1 0) (.reg .X27)) rfl).trans ?_
    rw [eval_addW]
    show _ + st.data.regs.X27.toBitVec = _
    rw [h27]; rfl
  have r4 : st1.data.regs.X4.toBitVec = off m0.regs.X4.toBitVec lit% workKeccakOff := by
    refine (hm1.regs .X4 (.bin .add .W64 (.ptr 1 0) (.reg .X24)) rfl).trans ?_
    rw [eval_addW]
    show _ + st.data.regs.X24.toBitVec = _
    rw [h24]; rfl
  have r5 : st1.data.regs.X5.toBitVec = off m0.regs.X4.toBitVec lit% workClaimsOff := by
    refine (hm1.regs .X5 (.bin .add .W64 (.ptr 1 0) (.reg .X25)) rfl).trans ?_
    rw [eval_addW]
    show _ + st.data.regs.X25.toBitVec = _
    rw [h25]; rfl
  have r6 : st1.data.regs.X6.toBitVec = off m0.regs.X4.toBitVec lit% workOodOff := by
    have he := hm1.regs .X6 _ rfl
    rw [eval_addW] at he
    refine he.trans ?_
    show _ + st.data.regs.X26.toBitVec = _
    rw [h26]; rfl
  have r7 : st1.data.regs.X7.toBitVec = off m0.regs.X4.toBitVec lit% workScalesOff :=
    hm1.regs .X7 (.ptr 1 lit% workScalesOff) rfl
  have harg : (whirStackArg st1.data 0).toBitVec = off m0.regs.X4.toBitVec lit% workWhirOff := by
    have hb := Match.bytesAt_write hm1' (r := 0) (o := 0) (n := 8) rfl (by decide)
      (v := .ptr 1 lit% workWhirOff) fun i hi ↦ by rw [Nat.zero_add]; exact b15_arg i hi
    rw [eval_ptrW, ← wordBytes_byteOf (UInt64.ofBitVec _)] at hb
    unfold whirStackArg
    rw [h1.body.sp, NativeRustcVm.wordOf_of_wordAt hb]
    rfl
  have hts1 : TStateAt st1.data.dmem m0.regs.X0.toBitVec a s :=
    hts.frame (hm1'.kept hwf) (fun q hq ↦ by
      have := hWr q hq
      have htS := g.tS
      have haS := g.aS
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have := (inRange_nat g.tN).mp hi; omega
      · have := (inRange_nat g.aN).mp hi; omega) hs1
  have hL1 : LayoutWAt st1.data.dmem (off m0.regs.X4.toBitVec 0) L :=
    NativeRustcVm.Tables.LayoutWAt.of_same (by
      show LayoutWAt st.data.dmem (m0.regs.X4.toBitVec + 0#64) L
      rwa [BitVec.add_zero])
      (hsW (o := 0) (n := layoutBytes) (by decide) (by decide))
  have hring1 := NativeRustcVm.Top.RingWAt.of_same hring (hsW (by decide) (by decide))
  have hko1 := NativeRustcVm.Top.KeccakOutAt.of_same hko (hsW (by decide) (by decide))
  have hcl1 := NativeRustcVm.Tables.ClaimsWAt.of_same hcl (hsW (by decide) (by decide))
  obtain ⟨z, hz, hood1⟩ := NativeRustcVm.Top.OodAt.of_same hood (hsW (by decide) (by decide))
  have hpre : VerifyStackedOpeningPre a s L target coeffs kp ks cs z ood.value st1.data := by
    have hin : ∀ {o n : Nat}, o < lit% workAreaBytes → o + n ≤ lit% workScalesOff →
        WhirIn st1.data (off m0.regs.X4.toBitVec o) n verifyStackedOpeningStack ∧
        NativeRustcVm.Apart (off m0.regs.X4.toBitVec o) n m0.regs.X0.toBitVec tstateBytes ∧
        NativeRustcVm.Apart (off m0.regs.X4.toBitVec o) n (off m0.regs.X4.toBitVec lit% workWhirOff) whirBytes ∧
        NativeRustcVm.Apart (off m0.regs.X4.toBitVec o) n (off m0.regs.X4.toBitVec lit% workScalesOff) scalesBytes :=
      fun ho hn ↦ ⟨⟨h1.readable g ho (by omega), h1.offStack g ho (by omega) hN⟩,
        g.apartWT ho (by omega), g.apartW ho (by decide) (Or.inl (by omega)),
        g.apartW ho (by decide) (Or.inl hn)⟩
    unfold VerifyStackedOpeningPre vsoInputs NativeRustcVm.Whir.BasisAddrs.regions WhirT
    simp only [r0, r1, r3, r4, r5, r6, r7, harg, List.tail_cons, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true,
      false_implies, implies_true]
    have hR := h1.rodataAt g hN
    refine ⟨⟨h1.stackOk g hN, hR.rcAt, hR, h1.tstateOk g hN, g.rt⟩, hts1, hroots, hop,
      hL1, hring1, hko1, hcl1, hood1, h1.readableSP g, h1.spApartT g,
      h1.spApartW g (by decide) (by decide), h1.whirOut g (by decide) (by decide) hN,
      h1.whirOut g (by decide) (by decide) hN,
      g.apartW (by decide) (by decide) (by decide),
      ⟨hin (by decide) (by decide), hin (by decide) (by decide), hin (by decide) (by decide),
        hin (by decide) (by decide), hin (by decide) (by decide)⟩, ?_⟩
    repeat' first | apply And.intro | exact g.apartW (by decide) (by decide) (by decide)
  refine call_then hpc1 (hvso a s L target coeffs kp ks cs z ood.value) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hnext, hch, hsv⟩ := hpost
  have hclaims : stackClaims L target kp coeffs cs z ood.value =
      #[ringSwitchClaim L target kp coeffs] ++ cs.filterMap (·.onStack L) ++ #[ood] := by
    obtain ⟨w, v⟩ := ood
    cases hz
    rfl
  simp only [r0, r2, hclaims] at hnext hx0
  have hch' : SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (off m0.regs.X4.toBitVec lit% workWhirOff) whirBytes q ∨
      NativeRustcVm.InRange (off m0.regs.X4.toBitVec lit% workScalesOff) scalesBytes q ∨
      NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes q ∨
      InRange (stackBelow st1.data verifyStackedOpeningStack) verifyStackedOpeningStack q) := by
    simpa only [ChangesIn, harg, r7, r0, NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil,
      NativeRustcVm.Region.Holds, or_false, or_assoc] using hch
  have h2 : At m0 st2.data := h1.call g hch' hsv fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact wr_w g (by decide) (by decide) hq
    · exact wr_w g (by decide) (by decide) hq
    · exact wr_t g hq
    · exact wr_stk h1 g hN hq
  have hbus2 := (hbus.of_same (hsW (by decide) (by decide))).of_same
    (g.sameW (o := lit% workBytecodePointOff) hch' (by decide) (by decide) fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · have := g.inW (by decide) (by decide) hq; omega
      · have := g.inW (by decide) (by decide) hq; omega
      · have := g.inT hq; have := g.tw; omega
      · have := h1.inStk g hN hq; have := g.wS; omega)
  rw [run_bind_eq]
  generalize he : (verifyStackedOpening L.stackLog rate (#[ringSwitchClaim L target kp coeffs] ++
    cs.filterMap (·.onStack L) ++ #[ood])).run s = r at hx0 hnext ⊢
  have hpc18 : st2.pc = Host.addrOf (k + b16Offset) := hpc2.trans (by rw [Nat.add_assoc, b15_next])
  refine branch hp g (hb16 hp) run_b16 (by decide) (by decide) h2 hpc18 (cbz_eval hx0) hx0
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro hb st3 h3 _ hd hpc3
  obtain ⟨⟨⟨⟩, s'⟩, hr'⟩ := Option.isSome_iff_exists.mp hb
  rw [hr', Option.bind_some]
  exact callEval hp hpe g h3 (hpc3.trans (by rw [Nat.add_assoc, b16_next]))
    (by rw [hd]; exact hnext _ _ hr') (by rw [hd]; exact hbus2)

end
end NativeRustcVmArm.Top.VerifyExecution
