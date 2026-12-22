module

public import NativeRustcVmX64.Spec.Tables
public import NativeRustcVmX64.Top.VerifyExecution.Claims
import NativeVm.Equiv.LayoutBuild

/-! `verify_execution` checks the tables at `b8` and tests success at `b9`. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkTables run_bind_eq)
open NativeRustcVm.Top (workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt layoutBytes)
open NativeRustcVm.Tables (tableEvalsBytes)
open NativeRustcVm.Bus (BusWAt busBytes)
open LeanVM.Protocol.Verifier (memory0)

public section

variable [Host] {k : Nat}

/-- **The tables**, from `b8`: the sumcheck's evaluations feed the table-column claims. -/
theorem callTables (hp : Placed code k)
    (htp : ∀ a s layout bus, Spec (Labels.label NativeRustcVmX64.Vm.TablePhase.entryLabel)
      (TablePhasePre a s layout bus) (TablePhasePost a s layout bus))
    (htc : ∀ evals cs, Spec (Labels.label NativeRustcVmX64.Vm.TableColumnClaims.entryLabel)
      (TableColumnClaimsPre evals cs) (TableColumnClaimsPost evals cs))
    (hpi : ∀ a s layout pub cs, Spec (Labels.label NativeRustcVmX64.Vm.PublicInputPhase.entryLabel)
      (PublicInputPhasePre a s layout pub cs) (PublicInputPhasePost a s layout pub cs))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b8Offset)) {rate : Nat} (hrate : (reg st.data .r13).toNat = rate)
    (hrbp : reg st.data .rbp = reg m0 .rcx) (hr14 : reg st.data .r14 = off (reg m0 .r8) workBusOff)
    (hn : WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {P : Vector UInt64 4} (hP : NativeRustcVm.WordsAt m0.dmem (reg m0 .rcx) P.toList)
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L)
    (hvc : (L.placement memory0).variableCount ≤ 31)
    {bus : BusResultW} (hbus : BusWAt st.data.dmem (off (reg m0 .r8) workBusOff) bus)
    (hcl : ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) bus.claims) (hcs : bus.claims.size = 5)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood)
    (cont : KeccakCont k a m0 bus L rate ood) :
    Eventually (step1 Host.exe)
      (Done a m0 ((walkTables (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) P L rate ood bus).run s)) st := by
  have hN : tablePhaseStack ≤ 17568 := by native_decide
  refine callBlock hp g h b8_in_code (by simp [b8]) exit_b8 ok_b8.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hrdi, hrsi, hrdx, hrcx, hr14', hkr⟩ := ok_b8
  have kr : ∀ r ∈ [Reg64.r13, .rbp], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r (.reg r) (by simpa using List.all_eq_true.mp hkr r hr)
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : reg st1.data .rsi = off (reg m0 .r8) workLayoutOff := (hm1.regs .rsi _ hrsi).trans (wptr 0)
  have eRdx : reg st1.data .rdx = off (reg m0 .r8) workBusOff := (hm1.regs .rdx _ hrdx).trans hr14
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) workEvalsOff := (hm1.regs .rcx _ hrcx).trans (wptr workEvalsOff)
  have eR14 : reg st1.data .r14 = off (reg m0 .r8) workEvalsOff := (hm1.regs .r14 _ hr14').trans (wptr workEvalsOff)
  have hsW : ∀ {o n : Nat}, o + n ≤ 801568 →
      NativeRustcVm.Layout.Same st.data.dmem st1.data.dmem (off (reg m0 .r8) o) n :=
    fun hle ↦ g.keep (hs1.mono fun _ hq ↦ hq.chg) (by native_decide) hle (Or.inr (Nat.zero_le _))
  have hts1 := g.keepT hts hk1 hs1 (by native_decide) (by native_decide)
  have hL1 := NativeRustcVm.Tables.LayoutWAt.of_same hL (hsW (by native_decide))
  have hbus1 := NativeRustcVm.Tables.BusWAt.of_same hbus (hsW (by native_decide))
  have hws : ∀ {o n : Nat}, o + n ≤ workEvalsOff →
      ReadIn st1.data (off (reg m0 .r8) o) n tablePhaseStack
        [⟨reg m0 .rdi, tstateBytes⟩, ⟨off (reg m0 .r8) workEvalsOff, tableEvalsBytes⟩] := fun hle ↦ by
    have hb : workEvalsOff < 801568 := by native_decide
    refine ⟨hC.readable g (by omega) (by omega), hC.offStack g (by omega) (by omega) hN, ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨g.apartWT (by omega) (by omega), g.apartW (by omega) (by native_decide) (Or.inl hle)⟩
  have hRd := hC.rodataAt g hN
  have hpre : TablePhasePre a s L bus st1.data := by
    unfold TablePhasePre TablesAt
    simp only [eRdi, eRsi, eRdx, eRcx]
    refine ⟨hC.stackOk g hN, hRd.rcAt, hRd, hts1, hC.tstateOk g hN,
      hC.outOk g (by native_decide) (by native_decide) hN, g.rt, g.wRod (by native_decide) (by native_decide),
      hws (by native_decide), hL1, hws (by native_decide), hbus1, ?_⟩
    apply GotAt.symbols (symbols := ["memcpy", "memset"]) (hs := by native_decide)
    apply hC.got g hN
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨covT, covA, g.covW (by native_decide) (by native_decide), g.covW (by native_decide) (by native_decide),
      g.covW (by native_decide) (by native_decide), covRc, covRod ?_⟩
    exact List.mem_map.mpr ⟨.tables, by native_decide, rfl⟩
  refine call_then hpc1 (htp a s L bus) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hnext, hch, hsv⟩ := hpost
  simp only [eRdi, eRcx] at hres hnext hch
  have hR : ∀ q, (NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
      NativeRustcVm.InRange (off (reg m0 .r8) workEvalsOff) tableEvalsBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data tablePhaseStack) tablePhaseStack q) →
      Chg m0 40 workEvalsOff workClaimsOff q := by
    rintro q (hq | hq | hq)
    · exact Or.inr (g.inT hq)
    · have hb := g.inW (by native_decide) (by native_decide) hq
      rw [Nat.add_assoc, show workEvalsOff + tableEvalsBytes = workClaimsOff by native_decide] at hb
      exact Or.inl (Or.inr hb)
    · exact hC.chgS g hN hq 40 workEvalsOff workClaimsOff
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 := hC.ret g hsv hrsp2 hch' (by native_decide) (by native_decide) hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 40 workEvalsOff workClaimsOff) :=
    (hs1.trans (hch'.mono hR)).mono fun _ hq ↦ chg_join (by native_decide) (by native_decide) hq
  rw [walkTables, run_bind_eq]
  generalize he : (tablePhase L bus).run s = r at hok hres hnext ⊢
  refine branch hp g b9_in_code (by simp [b9]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b8_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd hk hpc3
  obtain ⟨⟨ev, s'⟩, hr⟩ := Option.isSome_iff_exists.mp hb
  rw [hr, Option.bind_some]
  have hshape := NativeRustcVm.Top.tablePhase_shape (hL.heights_size.trans nTables_eq_six)
    (hbus.forms_size.trans nTables_eq_six) (he.trans hr)
  have hroots' := (NativeVm.Math.tablePhase_roots L bus).keeps _ _ _ (he.trans hr)
  have krate : reg st3.data .r13 = reg st.data .r13 :=
    ((hk .r13 (by simp)).trans (hsv.1 .r13 rfl)).trans (kr .r13 (by simp))
  have hrate3 := (congrArg BitVec.toNat krate).trans hrate
  have hrbp3 := ((hk .rbp (by simp)).trans (hsv.1 .rbp rfl)).trans ((kr .rbp (by simp)).trans hrbp)
  have hr14' := ((hk .r14 (by simp)).trans (hsv.1 .r14 rfl)).trans eR14
  exact callClaims hp htc hpi g h3 (hpc3.trans (by rw [Nat.add_assoc, b9_next])) hrate3 hrbp3 hr14'
    (by rw [hd]; exact g.keepFrame hs2 (by native_decide) (by native_decide) (by native_decide) hn)
    hP (by rw [hd]; exact hnext _ _ hr) (by rw [hroots']; exact hroots)
    ⟨by rw [hroots']; exact hop.1, hop.2⟩
    (by rw [hd]; exact NativeRustcVm.Tables.LayoutWAt.of_same hL (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))) hvc
    (by rw [hd]; exact BytecodeClaimAt.of_bus hbus |>.of_same (g.keep hs2 (by native_decide) (by native_decide) (by native_decide)))
    (by rw [hd]; exact hres _ _ hr) hshape
    (by rw [hd]; exact NativeRustcVm.Tables.ClaimsWAt.of_same hcl (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))) hcs
    (by rw [hd]; exact NativeRustcVm.Top.OodAt.of_same hood (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))) cont

end
end NativeRustcVmX64.Top.VerifyExecution
