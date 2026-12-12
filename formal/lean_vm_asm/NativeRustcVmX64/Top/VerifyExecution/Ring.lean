module

public import NativeRustcVmX64.Top.VerifyExecution.Vso
public import NativeRustcVmX64.Code.Vm.RingSwitch.Names

/-! `verify_execution`'s ring switch, followed on success by the stacked opening. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkRing run_bind_eq ringSwitch_point ringSwitch_roots)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt)
open NativeRustcVm.Ring (coeffCount ringWBytes)
open NativeRustcVm.KeccakGkr (KeccakOutAt slicesOff)

public section

variable [Host] {k : Nat}

/-- The placed ring switch returns the model's target and coefficients to the stacked opening. -/
theorem callRing (hp : Placed code k)
    (hrs : ∀ a s pt, Spec (Labels.label NativeRustcVmX64.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s pt))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b16Offset)) {s : TState}
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {rate : Nat} (hrate : (reg st.data .r13).toNat = rate)
    (hrbp : reg st.data .rbp = off (reg m0 .r8) 224256)
    (hn : WordAt st.data.dmem (off (fb m0) 48) (UInt64.ofBitVec (reg m0 .rdx)))
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem (reg m0 .r8) bus)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) 0) L)
    {kp ks : Array EW} (hko : KeccakOutAt st.data.dmem (off (reg m0 .r8) 224256) kp ks)
    {cs : Array ColumnClaimW} (hcs : ClaimsWAt st.data.dmem (off (reg m0 .r8) 126968) cs)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off (reg m0 .r8) 4784) ood) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkRing (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus L rate ood cs kp ks).run s)) st := by
  have hN : ringSwitchStack ≤ 17840 := by decide
  refine callBlock hp g h b16_in_code (by simp [b16]) exit_b16 ok_b16.1 (by decide) (by decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hrdi, hrsi, hrdx, hr14, hkeep⟩ := ok_b16
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : reg st1.data .rsi = off (reg m0 .r8) 224840 := (hm1.regs .rsi _ hrsi).trans (wptr 224840)
  have eRdx : reg st1.data .rdx = off (reg m0 .r8) 225864 := (hm1.regs .rdx _ hrdx).trans (wptr 225864)
  have eR14 : reg st1.data .r14 = off (reg m0 .r8) 225864 := (hm1.regs .r14 _ hr14).trans (wptr 225864)
  have hkept : ∀ r ∈ [Reg64.r13, .rbp], reg st1.data r = reg st.data r := by
    simp only [List.all_eq_true, beq_iff_eq] at hkeep
    exact fun r hr ↦ hm1.regs r _ (hkeep r hr)
  have hts1 := g.keepT hts hk1 hs1 (by decide) (by decide)
  have hko1 := NativeRustcVm.Top.KeccakOutAt.of_same hko
    (g.keep (hs1.mono fun _ hq ↦ hq.chg) (by decide) (by decide) (Or.inr (Nat.zero_le _)))
  obtain ⟨-, hks, hksE⟩ := hko1
  have hslice : NativeRustcVm.KeccakGkr.off (off (reg m0 .r8) 224256) slicesOff =
      off (reg m0 .r8) 224840 := off_off _ _ _
  rw [hslice] at hksE
  have harr : arr st1.data (reg st1.data .rsi) coeffCount = ks := by
    unfold arr
    rw [eRsi, show coeffCount = ks.toList.length by rw [Array.length_toList, hks]; rfl,
      NativeRustcVm.ewsOf_of_ewsAt hksE, Array.toArray_toList]
  have hpre : RingSwitchPre a s st1.data := by
    unfold RingSwitchPre
    refine ⟨hC.stackOk g hN, hC.rcAt g hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eRdi]; exact hts1
    · rw [eRdi]; exact hC.tstateOk g hN
    · rw [eRdi, eRdx]; exact hC.outOk g (by decide) (by decide) hN
    · rw [eRsi]; exact ⟨hC.readable g (by decide) (by decide), hC.offStack g (by decide) (by decide) hN⟩
    · rw [eRsi, eRdi]; exact g.apartWT (by decide) (by decide)
    · rw [eRsi, eRdx]; exact g.apartW (by decide) (by decide) (Or.inl (by decide))
    · rw [eRdi, eRdx, eRsi]
      apply GotAt.symbols (symbols := ["memcpy", "memset"]) (hs := by decide)
      apply hC.got g hN
      intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact covT
      · exact covA
      · exact g.covW (by decide) (by decide)
      · exact g.covW (by decide) (by decide)
      · exact covRc
  refine call_then hpc1 (hrs a s kp) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hch, hsv⟩ := hpost
  simp only [eRdi, eRdx, harr] at hok hres hch
  have hR : ∀ q, (NativeRustcVm.InRange (off (reg m0 .r8) 225864) ringWBytes q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data ringSwitchStack) ringSwitchStack q) →
      Chg m0 40 225864 226904 q := by
    rintro q (hq | hq | hq)
    · have hq' := g.inW (by decide) (by decide) hq
      rw [show ringWBytes = 1040 from rfl] at hq'
      exact Or.inl (Or.inr (by omega))
    · exact Or.inr (g.inT hq)
    · exact hC.chgS g hN hq 40 225864 226904
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 := hC.ret g hsv hrsp2 hch' (by decide) (by decide) hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 40 225864 226904) :=
    (hs1.trans (hch'.mono hR)).mono fun _ hq ↦ chg_join (by decide) (by decide) hq
  have hn2 := g.keepFrame hs2 (by decide) (by decide) (by decide) hn
  have hb2 := hbus.of_same (g.keep hs2 (by decide) (by decide) (by decide))
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same hL (g.keep hs2 (by decide) (by decide) (by decide))
  have hko2 := NativeRustcVm.Top.KeccakOutAt.of_same hko (g.keep hs2 (by decide) (by decide) (by decide))
  have hcs2 := NativeRustcVm.Tables.ClaimsWAt.of_same hcs (g.keep hs2 (by decide) (by decide) (by decide))
  have hood2 := NativeRustcVm.Top.OodAt.of_same hood (g.keep hs2 (by decide) (by decide) (by decide))
  rw [walkRing, run_bind_eq]
  generalize he : (ringSwitch kp ks).run s = r at hok hres ⊢
  refine branch hp g b17_in_code (by simp [b17]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b16_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd hk3 hpc3
  obtain ⟨⟨⟨target, pt, coeffs⟩, s'⟩, hr⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hring, hts'⟩ := hres _ _ hr
  have hpt : pt = kp := (ringSwitch_point kp ks).gives _ _ _ (he.trans hr)
  have hroot : s'.roots = s.roots := (ringSwitch_roots kp ks).keeps _ _ _ (he.trans hr)
  subst pt
  rw [hr, Option.bind_some]
  obtain ⟨z, hz, ho⟩ := hood2
  have hrew : ood = ⟨.eq z, ood.value⟩ := by cases ood; cases hz; rfl
  have hc : NativeRustcVm.Whir.stackClaims L target kp coeffs cs z ood.value =
      #[ringSwitchClaim L target kp coeffs] ++ cs.filterMap (·.onStack L) ++ #[ood] := by
    unfold NativeRustcVm.Whir.stackClaims
    exact congrArg (fun c ↦ #[ringSwitchClaim L target kp coeffs] ++ cs.filterMap (·.onStack L) ++ #[c]) hrew.symm
  have k13 := (hk3 .r13 (by simp)).trans ((hsv.1 .r13 rfl).trans (hkept .r13 (by simp)))
  have kbp := (hk3 .rbp (by simp)).trans ((hsv.1 .rbp rfl).trans (hkept .rbp (by simp)))
  have k14 := (hk3 .r14 (by simp)).trans ((hsv.1 .r14 rfl).trans eR14)
  have hfinish := callVso hp hvso hpe g h3 (hpc3.trans (by rw [Nat.add_assoc, b17_next]))
    (s := s') (by rw [hd]; exact hts') (by rw [hroot]; exact hroots) ⟨by rw [hroot]; exact hop.1, hop.2⟩
    (rate := rate) (by rw [k13]; exact hrate) k14 (kbp.trans hrbp)
    (by rw [hd]; exact hn2) (bus := bus) (by rw [hd]; exact hb2) (L := L) (by rw [hd]; exact hL2)
    (target := target) (coeffs := coeffs) (kp := kp) (ks := ks)
    (by rw [hd]; exact hring) (by rw [hd]; exact hko2) (cs := cs) (by rw [hd]; exact hcs2)
    (z := z) (v := ood.value) (by rw [hd]; exact ho)
  rw [hc] at hfinish
  exact hfinish

end
end NativeRustcVmX64.Top.VerifyExecution
