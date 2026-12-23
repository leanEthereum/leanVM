module

public import NativeRustcVmX64.Spec.Tables
public import NativeRustcVmX64.Spec.Whir
public import NativeRustcVm.Top.Same
public import NativeRustcVmX64.Top.VerifyExecution.Eval

/-! `verify_execution` appends the two public-input claims at `b12`, then tests success at `b13`. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkPublic walkKeccak run_bind_eq)
open NativeRustcVm.Top (workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt claimCap layoutBytes claimsBytes)
open NativeRustcVm.Tables (TableEvalsAt)
open LeanVM.Protocol.Verifier (opKeccak keccakInw keccakInputWords memory0)

public section

/-- The state handed to the Keccak check, with the public-input claims already appended. -/
abbrev KeccakCont [Host] (k : Nat) (a : Region) (m0 : MachineData) (bus : BusResultW)
    (L : LayoutW) (rate : Nat) (ood : StackClaimW) : Prop :=
  ∀ {st : MachineState}, At m0 st.data → st.pc = Host.addrOf (k + b14Offset) →
    (reg st.data .r13).toNat = rate →
    WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)) →
    BytecodeClaimAt st.data.dmem (reg m0 .r8) bus →
    ∀ {s : TState}, TStateAt st.data.dmem (reg m0 .rdi) a s → s.roots.size ≤ 1 → OpenOk a s →
    LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L →
    ∀ {ev : Array (Array EW × Array EW)},
      TableEvalsAt st.data.dmem (off (reg m0 .r8) workEvalsOff) ev →
      (ev.getD opKeccak (#[], #[])).1.size = L.tableLogHeights.getD opKeccak 0 →
      keccakInw + keccakInputWords ≤ (ev.getD opKeccak (#[], #[])).2.size →
      ∀ {cs : Array ColumnClaimW}, ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) cs →
        OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood →
        Eventually (step1 Host.exe)
          (Done a m0 ((walkKeccak (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus L rate ood cs ev).run s)) st

/-- The public input is readable, apart from the callee's stack and its two outputs. -/
private theorem pubIn [Labels] {a : Region} {m0 d : MachineData} (h : AtCall m0 d)
    (g : Geo a m0) {N : Nat} (hN : N ≤ 17568) :
    ReadIn d (reg m0 .rcx) 32 N [⟨reg m0 .rdi, tstateBytes⟩,
      ⟨off (reg m0 .r8) workClaimsOff, claimsBytes⟩] := by
  refine ⟨⟨Mapped.keeps g.mP h.frame.kept, g.pN⟩, ?_, ?_⟩
  · show _ ∨ _
    rw [h.sb g hN]
    have := g.pS
    omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨NativeRustcVm.Apart.symm g.tp, (g.apartWP (by native_decide) (by native_decide)).symm⟩

variable [Host] {k : Nat}

/-- **The public input**, from `b12`: failure or continued verification with its claims. -/
theorem callPublic (hp : Placed code k)
    (hpi : ∀ a s layout pub cs, Spec (Labels.label NativeRustcVmX64.Vm.PublicInputPhase.entryLabel)
      (PublicInputPhasePre a s layout pub cs) (PublicInputPhasePost a s layout pub cs))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) {rate : Nat} (hrate : (reg st.data .r13).toNat = rate)
    (hrbp : reg st.data .rbp = reg m0 .rcx) (hr14 : reg st.data .r14 = off (reg m0 .r8) workClaimsOff)
    (hn : WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {P : Vector UInt64 4} (hP : NativeRustcVm.WordsAt m0.dmem (reg m0 .rcx) P.toList)
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1)
    (hop : OpenOk a s) {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L)
    (hvc : (L.placement memory0).variableCount ≤ 31)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem (reg m0 .r8) bus)
    {ev : Array (Array EW × Array EW)} (hev : TableEvalsAt st.data.dmem (off (reg m0 .r8) workEvalsOff) ev)
    (hk1 : (ev.getD opKeccak (#[], #[])).1.size = L.tableLogHeights.getD opKeccak 0)
    (hk2 : keccakInw + keccakInputWords ≤ (ev.getD opKeccak (#[], #[])).2.size) {cs : Array ColumnClaimW}
    (hcl : ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) cs) (hfits : cs.size + 3 ≤ claimCap)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood)
    (cont : KeccakCont k a m0 bus L rate ood) :
    Eventually (step1 Host.exe)
      (Done a m0 ((walkPublic (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) P bus L rate ood cs ev).run s)) st := by
  have hN : publicInputPhaseStack ≤ 17568 := by native_decide
  refine callBlock hp g h b12_in_code (by simp [b12]) exit_b12 ok_b12.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1m hs1 hpc1 ↦ ?_
  obtain ⟨-, hrdi, hrsi, hrdx, hrcx, hkr⟩ := ok_b12
  have kr : ∀ r ∈ [Reg64.r13, .r14, .rbp], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r (.reg r) (by simpa using List.all_eq_true.mp hkr r hr)
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : reg st1.data .rsi = off (reg m0 .r8) workLayoutOff := (hm1.regs .rsi _ hrsi).trans (wptr 0)
  have eRdx : reg st1.data .rdx = reg m0 .rcx := (hm1.regs .rdx _ hrdx).trans hrbp
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) workClaimsOff := (hm1.regs .rcx _ hrcx).trans hr14
  have hsW : ∀ {o n : Nat}, o + n ≤ 801568 →
      NativeRustcVm.Layout.Same st.data.dmem st1.data.dmem (off (reg m0 .r8) o) n :=
    fun hle ↦ g.keep (hs1.mono fun _ hq ↦ hq.chg) (by native_decide) hle (Or.inr (Nat.zero_le _))
  have hts1 := g.keepT hts hk1m hs1 (by native_decide) (by native_decide)
  have hL1 := NativeRustcVm.Tables.LayoutWAt.of_same hL (hsW (by native_decide))
  have hcl1 := NativeRustcVm.Tables.ClaimsWAt.of_same hcl (hsW (by native_decide))
  have hP1 : NativeRustcVm.WordsAt st1.data.dmem (reg m0 .rcx) P.toList :=
    g.keepRO hC.same (by rw [Vector.length_toList]; exact ⟨g.pN, g.pS, g.tp.symm, g.pw⟩) hP
  have hpre : PublicInputPhasePre a s L P cs st1.data := by
    unfold PublicInputPhasePre
    simp only [eRdi, eRsi, eRdx, eRcx]
    refine ⟨hC.stackOk g hN, hC.rcAt g hN, hts1, hC.tstateOk g hN,
      hC.outOk g (by native_decide) (by native_decide) hN, hcl1, ⟨hC.readable g (by native_decide) (by native_decide),
        hC.offStack g (by native_decide) (by native_decide) hN, ?_⟩, hL1, hvc, pubIn hC g hN, hP1, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨g.apartWT (by native_decide) (by native_decide), g.apartW (by native_decide) (by native_decide) (by native_decide)⟩
    · refine ⟨?_, hC.rodataAt g hN, g.rt, g.wRod (by native_decide) (by native_decide)⟩
      apply hC.got g hN
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨covT, covA, g.covW (by native_decide) (by native_decide), g.covW (by native_decide) (by native_decide), covP, covRc⟩
  refine call_then hpc1 (hpi a s L P cs) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hnext, hch, hsv⟩ := hpost
  simp only [eRdi, eRcx] at hres hnext hch
  have hR : ∀ q, (NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
      NativeRustcVm.InRange (off (reg m0 .r8) workClaimsOff) claimsBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data publicInputPhaseStack) publicInputPhaseStack q) →
      Chg m0 40 workClaimsOff workKeccakOff q := by
    rintro q (hq | hq | hq)
    · exact Or.inr (g.inT hq)
    · have hb := g.inW (by native_decide) (by native_decide) hq
      rw [Nat.add_assoc, show workClaimsOff + claimsBytes = workKeccakOff from rfl] at hb
      exact Or.inl (Or.inr hb)
    · exact hC.chgS g hN hq 40 workClaimsOff workKeccakOff
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 := hC.ret g hsv hrsp2 hch' (by native_decide) (by native_decide) hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 40 workClaimsOff workKeccakOff) :=
    (hs1.trans (hch'.mono hR)).mono fun _ hq ↦ chg_join (by native_decide) (by native_decide) hq
  have hsW2 : ∀ {o n : Nat}, o + n ≤ workClaimsOff →
      NativeRustcVm.Layout.Same st.data.dmem st2.data.dmem (off (reg m0 .r8) o) n :=
    fun hle ↦ g.keep hs2 (by native_decide) (hle.trans (by native_decide)) (Or.inl hle)
  simp only [hfits, decide_true, Bool.and_true] at hok
  rw [walkPublic, run_bind_eq]
  generalize he : (publicInputPhase L P).run s = r at hok hres hnext ⊢
  refine branch hp g b13_in_code (by simp [b13]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b12_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd hk hpc3
  obtain ⟨⟨pc, s'⟩, hr⟩ := Option.isSome_iff_exists.mp hb
  rw [hr, Option.bind_some]
  have hroots' := (NativeVm.Math.publicInputPhase_roots L P).keeps _ _ _ (he.trans hr)
  have krate : reg st3.data .r13 = reg st.data .r13 :=
    ((hk .r13 (by simp)).trans (hsv.1 .r13 rfl)).trans (kr .r13 (by simp))
  have hrate3 := (congrArg BitVec.toNat krate).trans hrate
  exact cont h3 (hpc3.trans (by rw [Nat.add_assoc, b13_next])) hrate3
    (by rw [hd]; exact g.keepFrame hs2 (by native_decide) (by native_decide) (by native_decide) hn)
    (by rw [hd]; exact hbus.of_same (hsW2 (by native_decide)))
    (by rw [hd]; exact hnext _ _ hr) (by rw [hroots']; exact hroots)
    ⟨by rw [hroots']; exact hop.1, hop.2⟩
    (by rw [hd]; exact NativeRustcVm.Tables.LayoutWAt.of_same hL (hsW2 (by native_decide)))
    (by rw [hd]; exact NativeRustcVm.Top.TableEvalsAt.of_same hev (hsW2 (by native_decide))) hk1 hk2
    (by rw [hd]; exact hres _ _ hr hfits)
    (by rw [hd]; exact NativeRustcVm.Top.OodAt.of_same hood (hsW2 (by native_decide)))

end
end NativeRustcVmX64.Top.VerifyExecution
