module

public import NativeRustcVmX64.Spec.Whir
public import NativeRustcVm.Top.Same
public import NativeRustcVmX64.Top.VerifyExecution.Eval
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyStackedOpening.Names

/-! `verify_execution`'s stacked opening, followed on success by bytecode evaluation. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkBytecode run_bind_eq)
open NativeRustcVm.Top (workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt EqClaimAt layoutBytes claimsBytes eqClaimBytes)
open NativeRustcVm.Ring (RingWAt ringWBytes)
open NativeRustcVm.KeccakGkr (KeccakOutAt outBytes)
open NativeRustcVm.Whir (scalesBytes whirBytes stackClaims)

public section

variable [Host] {k : Nat}

/-- The placed stacked opening returns failure or continues with the bytecode claim. -/
theorem callVso (hp : Placed code k)
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b17Offset)) {s : TState}
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {rate : Nat} (hrate : (reg st.data .r13).toNat = rate)
    (hr14 : reg st.data .r14 = off (reg m0 .r8) workRingOff)
    (hrbp : reg st.data .rbp = off (reg m0 .r8) workKeccakOff)
    (hn : WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem (reg m0 .r8) bus)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L)
    {target : EW} {coeffs kp ks : Array EW} (hring : RingWAt st.data.dmem (off (reg m0 .r8) workRingOff) target coeffs)
    (hko : KeccakOutAt st.data.dmem (off (reg m0 .r8) workKeccakOff) kp ks)
    {cs : Array ColumnClaimW} (hcs : ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) cs)
    {z : Array EW} {v : EW} (hood : EqClaimAt st.data.dmem (off (reg m0 .r8) workOodOff) z v) :
    Eventually (step1 Host.exe) (Done a m0
      ((do
        verifyStackedOpening L.stackLog rate (stackClaims L target kp coeffs cs z v)
        walkBytecode (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus).run s)) st := by
  have hN : verifyStackedOpeningStack ≤ 17536 := by native_decide
  refine callBlock hp g h b17_in_code (by simp [b17]) exit_b17 ok_b17.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hw8, hw16, hw24, hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ := ok_b17
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : reg st1.data .rsi = off (reg m0 .r8) workLayoutOff := (hm1.regs .rsi _ hrsi).trans (wptr 0)
  have eRdx : (reg st1.data .rdx).toNat = rate := by
    rw [show reg st1.data .rdx = reg st.data .r13 from hm1.regs .rdx _ hrdx]
    exact hrate
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) workRingOff := (hm1.regs .rcx _ hrcx).trans hr14
  have eR8 : reg st1.data .r8 = off (reg m0 .r8) workKeccakOff := (hm1.regs .r8 _ hr8).trans hrbp
  have eR9 : reg st1.data .r9 = off (reg m0 .r8) workClaimsOff := (hm1.regs .r9 _ hr9).trans (wptr workClaimsOff)
  have ea0 : stackArg st1.data 0 = off (reg m0 .r8) workOodOff :=
    (hC.stackArg_written hm1 (by native_decide) hw8).trans (wptr workOodOff)
  have ea1 : stackArg st1.data 1 = off (reg m0 .r8) workScalesOff :=
    (hC.stackArg_written hm1 (by native_decide) hw16).trans (wptr workScalesOff)
  have ea2 : stackArg st1.data 2 = off (reg m0 .r8) workWhirOff :=
    (hC.stackArg_written hm1 (by native_decide) hw24).trans (wptr workWhirOff)
  have hsW : ∀ {o n : Nat}, o + n ≤ 801568 → NativeRustcVm.Layout.Same st.data.dmem st1.data.dmem
      (off (reg m0 .r8) o) n := fun hn ↦ g.keep (hs1.mono fun _ hq ↦ hq.chg) (by native_decide) hn (Or.inr (Nat.zero_le _))
  have hts1 := g.keepT hts hk1 hs1 (by native_decide) (by native_decide)
  have hL1 := NativeRustcVm.Tables.LayoutWAt.of_same hL (hsW (by native_decide))
  have hring1 := NativeRustcVm.Top.RingWAt.of_same hring (hsW (by native_decide))
  have hko1 := NativeRustcVm.Top.KeccakOutAt.of_same hko (hsW (by native_decide))
  have hcs1 := NativeRustcVm.Tables.ClaimsWAt.of_same hcs (hsW (by native_decide))
  have hood1 := NativeRustcVm.Top.EqClaimAt.of_same hood (hsW (by native_decide))
  have harg : ArgsOk st1.data 3 := hC.argsOk g (by native_decide)
  have ha8 : (rspOf st1.data + 8#64).toNat = vsb m0 + 17544 := by
    rw [hC.sp, off_zero]
    exact g.fo (o := 8) (by native_decide)
  have hargT : Apart (rspOf st1.data + 8#64) 24 (reg m0 .rdi) tstateBytes := by
    unfold Apart
    rw [ha8, tstateBytes_eq]
    have := g.tS
    omega
  have hargW : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      Apart (rspOf st1.data + 8#64) 24 (off (reg m0 .r8) o) n := fun ho hn ↦ by
    unfold Apart
    rw [ha8, g.wo ho]
    have := g.wS
    omega
  have hin : ∀ {o n : Nat}, o < 801568 → o + n ≤ workScalesOff →
      WhirIn st1.data (off (reg m0 .r8) o) n verifyStackedOpeningStack ∧
      Apart (off (reg m0 .r8) o) n (reg m0 .rdi) tstateBytes ∧
      Apart (off (reg m0 .r8) o) n (off (reg m0 .r8) workWhirOff) whirBytes ∧
      Apart (off (reg m0 .r8) o) n (off (reg m0 .r8) workScalesOff) scalesBytes :=
    fun ho hn ↦ by
      have hb : workScalesOff ≤ 801568 := by native_decide
      have hw : workScalesOff ≤ workWhirOff := by native_decide
      exact ⟨⟨hC.readable g ho (by omega), hC.offStack g ho (by omega) hN⟩,
        g.apartWT ho (by omega), g.apartW ho (by native_decide) (Or.inl (by omega)),
        g.apartW ho (by native_decide) (Or.inl hn)⟩
  have hinputs : vsoInputs st1.data = [⟨off (reg m0 .r8) workLayoutOff, layoutBytes⟩,
      ⟨off (reg m0 .r8) workRingOff, ringWBytes⟩, ⟨off (reg m0 .r8) workKeccakOff, outBytes⟩,
      ⟨off (reg m0 .r8) workClaimsOff, claimsBytes⟩, ⟨off (reg m0 .r8) workOodOff, eqClaimBytes⟩] := by
    unfold vsoInputs NativeRustcVm.Whir.BasisAddrs.regions
    rw [eRsi, eRcx, eR8, eR9, ea0]
    rfl
  have hpre : VerifyStackedOpeningPre a s L target coeffs kp ks cs z v st1.data := by
    unfold VerifyStackedOpeningPre
    refine ⟨?_, harg, ?_, hroots, hop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eRdi]
      exact ⟨hC.stackOk g hN, hC.rcAt g hN, hC.rodataAt g hN, hC.tstateOk g hN, g.rt⟩
    · rw [eRdi]; exact hts1
    · rw [eRsi]; exact hL1
    · rw [eRcx]; exact hring1
    · rw [eR8]; exact hko1
    · rw [eR9]; exact hcs1
    · rw [ea0]; exact hood1
    · rw [eRdi]; exact hargT
    · rw [ea1]; exact hargW (by native_decide) (by native_decide)
    · rw [ea2]; exact hargW (by native_decide) (by native_decide)
    · rw [eRdi, ea2]; exact ⟨hC.outOk g (by native_decide) (by native_decide) hN, g.wRod (by native_decide) (by native_decide)⟩
    · rw [eRdi, ea1]; exact ⟨hC.outOk g (by native_decide) (by native_decide) hN, g.wRod (by native_decide) (by native_decide)⟩
    · rw [ea2, ea1]; exact g.apartW (by native_decide) (by native_decide) (Or.inr (by native_decide))
    · rw [hinputs, eRdi, ea1, ea2]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hin (by native_decide) (by native_decide), hin (by native_decide) (by native_decide), hin (by native_decide) (by native_decide),
        hin (by native_decide) (by native_decide), hin (by native_decide) (by native_decide)⟩
    · rw [hinputs]
      simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      repeat' first | apply And.intro | exact g.apartW (by native_decide) (by native_decide) (by native_decide)
    · rw [eRdi, ea1, ea2, hinputs]
      apply hC.got g hN
      intro r hr
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
      · exact covT
      · exact covA
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact covRod hr
  refine call_then hpc1 (hvso a s L target coeffs kp ks cs z v) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hnext, hch, hsv⟩ := hpost
  simp only [eRdi, eRdx, ea1, ea2] at hok hnext hch
  have hR : ∀ q, (NativeRustcVm.InAny [⟨off (reg m0 .r8) workWhirOff, whirBytes⟩,
      ⟨off (reg m0 .r8) workScalesOff, scalesBytes⟩, ⟨reg m0 .rdi, tstateBytes⟩] q ∨
      NativeRustcVm.InRange (stackBelow st1.data verifyStackedOpeningStack) verifyStackedOpeningStack q) →
      Chg m0 32 workScalesOff workScratchOff q := by
    rintro q (hq | hq)
    · rcases inAny3 hq with hq | hq | hq
      · have hb := g.inW (o := workWhirOff) (n := whirBytes) (by native_decide) (by native_decide) hq
        have hlo : workScalesOff ≤ workWhirOff := by native_decide
        have hhi : workWhirOff + whirBytes ≤ workScratchOff := by native_decide
        exact Or.inl (Or.inr (by omega))
      · have hb := g.inW (o := workScalesOff) (n := scalesBytes) (by native_decide) (by native_decide) hq
        have hhi : workScalesOff + scalesBytes ≤ workScratchOff := by native_decide
        exact Or.inl (Or.inr (by omega))
      · exact Or.inr (g.inT hq)
    · exact hC.chgS g hN hq 32 workScalesOff workScratchOff
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 := hC.ret g hsv hrsp2 hch' (by native_decide) (by native_decide) hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 32 workScalesOff workScratchOff) :=
    (hs1.trans (hch'.mono hR)).mono fun _ hq ↦ chg_join (by native_decide) (by native_decide) hq
  have hn2 := g.keepFrame hs2 (by native_decide) (by native_decide) (by native_decide) hn
  have hb2 := hbus.of_same (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))
  rw [run_bind_eq]
  generalize he : (verifyStackedOpening L.stackLog rate (stackClaims L target kp coeffs cs z v)).run s = r at hok hnext ⊢
  refine branchAt hp g b18_in_code (by simp [b18]) exit_b18.1 exit_b18.2 h2
    (hpc2.trans (by rw [Nat.add_assoc, b17_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd _ hpc3
  obtain ⟨⟨⟨⟩, s'⟩, hr⟩ := Option.isSome_iff_exists.mp hb
  rw [hr, Option.bind_some]
  exact callEval hp hpe g h3 (hpc3.trans (by rw [Nat.add_assoc, b18_next]))
    (by rw [hd]; exact hn2) (by rw [hd]; exact hnext _ _ hr) (by rw [hd]; exact hb2)

end
end NativeRustcVmX64.Top.VerifyExecution
