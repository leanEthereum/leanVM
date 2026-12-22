module

public import NativeRustcVmX64.Spec.Bus
public import NativeRustcVm.Top.Walk
public import NativeRustcVm.Top.Same
public import NativeRustcVmX64.Spec.Whir
public import NativeRustcVmX64.Top.VerifyExecution.Flow

/-! `verify_execution`'s bus phase (`b6`–`b7`), before the table walk. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkBus walkTables run_bind_eq)
open NativeRustcVm.Top (workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt layoutBytes claimsBytes eqClaimBytes)
open NativeRustcVm.Bus (BusWAt busBytes)

public section

variable [Host] {k : Nat}

/-- The state handed from `b7` to the table walk at `b8`. -/
@[expose] def TablesCont (k : Nat) (a : Region) (m0 : MachineData) (program : NativeVm.Model.Program)
    (P : Vector UInt64 4) (L : LayoutW) (rate : Nat) : Prop :=
  ∀ {ood : StackClaimW} {st : MachineState}, At m0 st.data →
    st.pc = Host.addrOf (k + b8Offset) → (reg st.data .r13).toNat = rate →
    reg st.data .rbp = reg m0 .rcx → reg st.data .r14 = off (reg m0 .r8) workBusOff →
    WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)) →
    ∀ {s : TState}, TStateAt st.data.dmem (reg m0 .rdi) a s → s.roots.size ≤ 1 → OpenOk a s →
    LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L → ∀ {bus : BusResultW},
    BusWAt st.data.dmem (off (reg m0 .r8) workBusOff) bus →
    ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) bus.claims → bus.claims.size = 5 →
    OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood →
    Eventually (step1 Host.exe) (Done a m0 ((walkTables program P L rate ood bus).run s)) st

/-- The bus call and test implement phase 3 of the verifier walk. -/
theorem callBus (hp : Placed code k)
    (hbb : ∀ a s L, Spec (Labels.label NativeRustcVmX64.Vm.VerifyBusBalance.entryLabel)
      (VerifyBusBalancePre a s L) (VerifyBusBalancePost a s L))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) {rate : Nat} (h13 : (reg st.data .r13).toNat = rate)
    (hbp : reg st.data .rbp = reg m0 .rcx)
    (hn : WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1)
    (hop : OpenOk a s) {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood)
    {program : NativeVm.Model.Program} {P : Vector UInt64 4} (cont : TablesCont k a m0 program P L rate) :
    Eventually (step1 Host.exe) (Done a m0 ((walkBus program P L rate ood).run s)) st := by
  refine callBlock hp g h b6_in_code (by simp [b6]) exit_b6 ok_b6.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hrdi, hrsi, hrdx, hrcx, hr14, hk⟩ := ok_b6
  have kr : ∀ r ∈ [Reg64.r13, .rbp], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r (.reg r) (by simpa using List.all_eq_true.mp hk r hr)
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : reg st1.data .rsi = off (reg m0 .r8) workLayoutOff := (hm1.regs .rsi _ hrsi).trans (wptr 0)
  have eRdx : reg st1.data .rdx = off (reg m0 .r8) workBusOff := (hm1.regs .rdx _ hrdx).trans (wptr _)
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) workClaimsOff := (hm1.regs .rcx _ hrcx).trans (wptr _)
  have eR14 : reg st1.data .r14 = off (reg m0 .r8) workBusOff := (hm1.regs .r14 _ hr14).trans (wptr _)
  have hts1 := g.keepT hts hk1 hs1 (by native_decide) (by native_decide)
  have hs1' := hs1.mono fun _ hq ↦ hq.chg
  have hL1 : LayoutWAt st1.data.dmem (off (reg m0 .r8) workLayoutOff) L :=
    NativeRustcVm.Tables.LayoutWAt.of_same hL
      (g.keep hs1' (by native_decide) (by native_decide) (by native_decide))
  have hN : verifyBusBalanceStack ≤ 17568 := by native_decide
  have hRo := hC.rodataAt g hN
  have hpre : VerifyBusBalancePre a s L st1.data := by
    unfold VerifyBusBalancePre InOk
    simp only [eRdi, eRsi, eRdx, eRcx]
    refine ⟨hC.stackOk g hN, hRo.rcAt, hRo, hts1, hC.tstateOk g hN, hL1,
      ⟨hC.readable g (by native_decide) (by native_decide), hC.offStack g (by native_decide) (by native_decide) hN⟩,
      g.apartWT (by native_decide) (by native_decide), hC.outOk g (by native_decide) (by native_decide) hN,
      g.wRod (by native_decide) (by native_decide), g.apartW (by native_decide) (by native_decide) (by native_decide),
      hC.outOk g (by native_decide) (by native_decide) hN, g.wRod (by native_decide) (by native_decide),
      g.apartW (by native_decide) (by native_decide) (by native_decide), g.apartW (by native_decide) (by native_decide) (by native_decide),
      g.rt, ?_⟩
    apply hC.got g hN
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact covT
      · exact covA
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact g.covW (by native_decide) (by native_decide)
      · exact covRc
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      apply covRod
      exact List.mem_map.mpr ⟨i, by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide, rfl⟩
  refine call_then hpc1 (hbb a s L) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hch, hsv⟩ := hpost
  simp only [eRdi, eRdx, eRcx] at hres hch
  have hR : ∀ q, (InRange (reg m0 .rdi) tstateBytes q ∨
      InRange (off (reg m0 .r8) workBusOff) busBytes q ∨
      InRange (off (reg m0 .r8) workClaimsOff) claimsBytes q ∨
      InRange (stackBelow st1.data verifyBusBalanceStack) verifyBusBalanceStack q) →
      Chg m0 40 workBusOff workKeccakOff q := by
    rintro q (hq | hq | hq | hq)
    · exact Or.inr (g.inT hq)
    · exact Or.inl (Or.inr (by
        have := g.inW (o := workBusOff) (n := busBytes) (by native_decide) (by native_decide) hq
        have hhi : workBusOff + busBytes ≤ workKeccakOff := by native_decide
        omega))
    · exact Or.inl (Or.inr (by
        have := g.inW (o := workClaimsOff) (n := claimsBytes) (by native_decide) (by native_decide) hq
        have hlo : workBusOff ≤ workClaimsOff := by native_decide
        have hhi : workClaimsOff + claimsBytes ≤ workKeccakOff := by native_decide
        omega))
    · exact hC.chgS g hN hq _ _ _
  have h2 := hC.ret g hsv hrsp2 hch (L := 40) (lo := workBusOff) (hi := workKeccakOff)
    (by native_decide) (by native_decide) hR
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (Chg m0 40 workBusOff workKeccakOff) :=
    NativeRustcVm.SameOutside.mono hch hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 40 workBusOff workKeccakOff) :=
    (NativeRustcVm.Transcript.SameOutside.trans hs1 hch').mono
      fun _ hq ↦ chg_join (by native_decide) (by native_decide) hq
  have hn2 := g.keepFrame hs2 (by native_decide) (by native_decide) (by native_decide) hn
  have hL2 : LayoutWAt st2.data.dmem (off (reg m0 .r8) workLayoutOff) L :=
    NativeRustcVm.Tables.LayoutWAt.of_same hL (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))
  have hood2 := NativeRustcVm.Top.OodAt.of_same hood
    (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))
  rw [walkBus, run_bind_eq]
  generalize hr : (verifyBusBalance L).run s = r at hok hres
  refine branch hp g b7_in_code (by simp [b7]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b6_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd3 hk3 hpc3
  obtain ⟨⟨bus, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hts', hbus, hcl⟩ := hres _ _ rfl
  have hcs := (NativeRustcVm.Top.verifyBusBalance_claims L).gives _ _ _ hr
  have hroots' := (NativeVm.Math.verifyBusBalance_roots L).keeps _ _ _ hr
  have kept (r : Reg64) (hr : r ∈ [Reg64.r13, .rbp]) : reg st3.data r = reg st.data r := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hk3 .r13 (by simp)).trans ((hsv.1 .r13 rfl).trans (kr .r13 (by simp)))
    · obtain rfl := List.mem_singleton.mp hr
      exact (hk3 .rbp (by simp)).trans ((hsv.1 .rbp rfl).trans (kr .rbp (by simp)))
  exact cont h3 (hpc3.trans (by rw [Nat.add_assoc, b7_next]))
    (by rw [kept .r13 (by simp)]; exact h13) ((kept .rbp (by simp)).trans hbp)
    ((hk3 .r14 (by simp)).trans ((hsv.1 .r14 rfl).trans eR14))
    (by rw [hd3]; exact hn2) (by rw [hd3]; exact hts') (by rw [hroots']; exact hroots)
    (by unfold OpenOk at hop ⊢; rw [hroots']; exact hop)
    (by rw [hd3]; exact hL2) (by rw [hd3]; exact hbus) (by rw [hd3]; exact hcl) hcs
    (by rw [hd3]; exact hood2)

end

end NativeRustcVmX64.Top.VerifyExecution
