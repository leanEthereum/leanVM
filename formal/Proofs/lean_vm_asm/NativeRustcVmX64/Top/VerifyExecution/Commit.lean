module

public import NativeRustcVmX64.Spec.Layout
public import NativeRustcVm.Top.Same
public import NativeRustcVmX64.Top.VerifyExecution.Bus
import NativeVm.Equiv.Stack

/-! `verify_execution`'s commitment and out-of-domain sample (`b2`–`b5`). -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkCommit walkOod run_bind_eq commitStack_roots)
open NativeRustcVm.Top (workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt eqClaimBytes)
open LeanVM.Parameters

public section

variable [Host] {k : Nat}

omit [Host] in
private theorem commitmentOpenOk {a : Region} {s s' : TState} {logN lanes rate : Nat} {u : Unit}
    (ha : a.addr.toNat + a.size < 2 ^ 64) (he : s.roots.size = 0)
    (hr : (commitStack logN lanes rate).run s = some (u, s')) : OpenOk a s' := by
  refine ⟨?_, ha⟩
  unfold commitStack at hr
  rw [run_bind_eq] at hr
  cases hl : Whir.ladder logN rate with
  | none =>
    rw [hl] at hr
    cases (show none = some (u, s') from hr)
  | some levels =>
    rw [hl] at hr
    cases levels with
    | nil => cases (show none = some (u, s') from hr)
    | cons l rest =>
      have hf := NativeVm.Equiv.ladder_head_fold hl
      change (readCommitment (logN - l.fold + l.logInvRate) (2 ^ l.fold) lanes).run s =
        some (u, s') at hr
      rw [hf] at hr
      unfold readCommitment at hr
      rw [run_bind_eq] at hr
      cases hd : readDigest.run s with
      | none => simp [hd] at hr
      | some p =>
        obtain ⟨digest, t⟩ := p
        simp only [hd, Option.bind_some] at hr
        have ht := NativeVm.Math.KeepsRoots.readDigest.keeps _ _ _ hd
        have hnil : t.roots = #[] := Array.eq_empty_of_size_eq_zero (by rw [ht, he])
        have hs := Option.some.inj hr
        cases hs
        intro r hmem
        simp only [hnil, Array.mem_push, Array.not_mem_empty, false_or] at hmem
        subst r
        exact (by decide : 2 ^ Whir.initialFold ≤ maxLeafWords)

/-- The out-of-domain sample and its success test. -/
theorem callOod (hp : Placed code k)
    (hro : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s))
    (hbb : ∀ a s L, Spec (Labels.label NativeRustcVmX64.Vm.VerifyBusBalance.entryLabel)
      (VerifyBusBalancePre a s L) (VerifyBusBalancePost a s L))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) {rate : Nat} (h13 : (reg st.data .r13).toNat = rate)
    (hbp : reg st.data .rbp = reg m0 .rcx)
    (hn : WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L) (hsl : L.stackLog ≤ 30)
    (h14 : (reg st.data .r14).toNat = L.stackLog)
    {program : NativeVm.Model.Program} {P : Vector UInt64 4} (cont : TablesCont k a m0 program P L rate) :
    Eventually (step1 Host.exe) (Done a m0 ((walkOod program P L rate).run s)) st := by
  refine callBlock hp g h b4_in_code (by simp [b4]) exit_b4 ok_b4.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hrdi, hrsi, hrdx, hk⟩ := ok_b4
  have kr : ∀ r ∈ [Reg64.r13, .r14, .rbp], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r (.reg r) (by simpa using List.all_eq_true.mp hk r hr)
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : (reg st1.data .rsi).toNat = L.stackLog := by
    rw [show reg st1.data .rsi = reg st.data .r14 from hm1.regs .rsi _ hrsi, h14]
  have eRdx : reg st1.data .rdx = off (reg m0 .r8) workOodOff := (hm1.regs .rdx _ hrdx).trans (wptr _)
  have hts1 := g.keepT hts hk1 hs1 (by native_decide) (by native_decide)
  have hN : readOodStack ≤ 17568 := by native_decide
  have hpre : ReadOodPre a s st1.data := by
    unfold ReadOodPre
    simp only [eRdi, eRsi, eRdx]
    refine ⟨hC.stackOk g hN, hC.rcAt g hN, hts1, hC.tstateOk g hN, hsl,
      hC.outOk g (by native_decide) (by native_decide) hN, ?_⟩
    apply GotAt.symbols (symbols := ["memcpy", "memset"]) (hs := by native_decide)
    apply hC.got g hN
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact covT
    · exact covA
    · exact g.covW (by native_decide) (by native_decide)
    · exact covRc
  refine call_then hpc1 (hro a s) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hch, hsv⟩ := hpost
  simp only [eRdi, eRsi, eRdx] at hok hres hch
  have hR : ∀ q, (InRange (off (reg m0 .r8) workOodOff) eqClaimBytes q ∨
      InRange (reg m0 .rdi) tstateBytes q ∨ InRange (stackBelow st1.data readOodStack) readOodStack q) →
      Chg m0 40 workOodOff workBusOff q := by
    rintro q (hq | hq | hq)
    · exact Or.inl (Or.inr (g.inW (by native_decide) (by native_decide) hq))
    · exact Or.inr (g.inT hq)
    · exact hC.chgS g hN hq _ _ _
  have h2 := hC.ret g hsv hrsp2 hch (L := 40) (lo := workOodOff) (hi := workBusOff) (by native_decide) (by native_decide) hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 40 workOodOff workBusOff) :=
    (NativeRustcVm.Transcript.SameOutside.trans hs1
      (NativeRustcVm.SameOutside.mono hch hR)).mono fun _ hq ↦ chg_join (by native_decide) (by native_decide) hq
  have hn2 := g.keepFrame hs2 (by native_decide) (by native_decide) (by native_decide) hn
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same hL (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))
  rw [walkOod, run_bind_eq]
  generalize hr : (readOod L.stackLog).run s = r at hok hres
  refine branch hp g b5_in_code (by simp [b5]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b4_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd3 hk3 hpc3
  obtain ⟨⟨ood, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hood, hts'⟩ := hres _ _ rfl
  have hroots' := (NativeVm.Math.readOod_roots L.stackLog).keeps _ _ _ hr
  have h13' := (hk3 .r13 (by simp)).trans ((hsv.1 .r13 rfl).trans (kr .r13 (by simp)))
  have hbp' := (hk3 .rbp (by simp)).trans ((hsv.1 .rbp rfl).trans (kr .rbp (by simp)))
  exact callBus hp hbb g h3 (hpc3.trans (by rw [Nat.add_assoc, b5_next]))
    (by rw [h13']; exact h13) (hbp'.trans hbp) (by rw [hd3]; exact hn2)
    (by rw [hd3]; exact hts') (by rw [hroots']; exact hroots)
    (by unfold OpenOk at hop ⊢; rw [hroots']; exact hop)
    (by rw [hd3]; exact hL2) (by rw [hd3]; exact hood) cont

/-- The stack commitment and its success test. -/
theorem callCommit (hp : Placed code k)
    (hcs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.CommitStack.entryLabel) (CommitStackPre a s) (CommitStackPost a s))
    (hro : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s))
    (hbb : ∀ a s L, Spec (Labels.label NativeRustcVmX64.Vm.VerifyBusBalance.entryLabel)
      (VerifyBusBalancePre a s L) (VerifyBusBalancePost a s L))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) {rate : Nat} (hrdx : (reg st.data .rdx).toNat = rate)
    (hr14 : reg st.data .r14 = reg m0 .rdx) (hbp : reg st.data .rbp = reg m0 .rcx)
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size = 0)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L) (hsl : L.stackLog ≤ 30)
    {program : NativeVm.Model.Program} {P : Vector UInt64 4} (cont : TablesCont k a m0 program P L rate) :
    Eventually (step1 Host.exe) (Done a m0 ((walkCommit program P L rate).run s)) st := by
  refine callBlock hp g h b2_in_code (by simp [b2]) exit_b2 ok_b2.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hw48, hrdi, hrsi, hrdx', hrcx, hr13, hr14', hrbp⟩ := ok_b2
  have hn1 : WordAt st1.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)) := by
    have hw := wordAt_write (r := 0) (b := fb m0) (sz := 136) hm1 rfl (by native_decide) hw48
    change WordAt st1.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg st.data .r14)) at hw
    rw [hr14] at hw
    exact hw
  have hlog := hL.stack_log
  have hlanes := hL.stack_lanes
  rw [show workLayoutOff = 0 by native_decide, off_zero] at hlog hlanes
  have natWord (x : Nat) (hx : x < 2 ^ 64) : x.toUInt64.toBitVec.toNat = x := by
    rw [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx]
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRsi : (reg st1.data .rsi).toNat = L.stackLog := by
    rw [show reg st1.data .rsi = _ from (hm1.regs .rsi _ hrsi).trans (wload hlog)]
    exact natWord _ hL.stack_log_lt
  have eRdx : (reg st1.data .rdx).toNat = L.stackLanes := by
    rw [show reg st1.data .rdx = _ from (hm1.regs .rdx _ hrdx').trans (wload hlanes)]
    exact natWord _ hL.stack_lanes_lt
  have eRcx : (reg st1.data .rcx).toNat = rate := by
    rw [show reg st1.data .rcx = reg st.data .rdx from hm1.regs .rcx _ hrcx, hrdx]
  have eR13 : (reg st1.data .r13).toNat = rate := by
    rw [show reg st1.data .r13 = reg st.data .rdx from hm1.regs .r13 _ hr13, hrdx]
  have eR14 : (reg st1.data .r14).toNat = L.stackLog := by
    rw [show reg st1.data .r14 = _ from (hm1.regs .r14 _ hr14').trans (wload hlog)]
    exact natWord _ hL.stack_log_lt
  have eRbp : reg st1.data .rbp = reg m0 .rcx := (hm1.regs .rbp _ hrbp).trans hbp
  have hts1 := g.keepT hts hk1 hs1 (by native_decide) (by native_decide)
  have hN : commitStackStack ≤ 17568 := by native_decide
  have hRo := hC.rodataAt g hN
  have hpre : CommitStackPre a s st1.data := by
    unfold CommitStackPre
    simp only [eRdi]
    refine ⟨hC.stackOk g hN, hRo.rcAt, hRo, hts1, hC.tstateOk g hN, by rw [hroots]; native_decide, ?_⟩
    apply GotAt.symbols (symbols := ["memcpy", "memset"]) (hs := by native_decide)
    apply hC.got g hN
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact covT
    · exact covA
    · exact covRc
  refine call_then hpc1 (hcs a s) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hnext, hch, hsv⟩ := hpost
  simp only [eRdi, eRsi, eRdx, eRcx] at hok hnext hch
  have hR : ∀ q, (InRange (reg m0 .rdi) tstateBytes q ∨
      InRange (stackBelow st1.data commitStackStack) commitStackStack q) → Chg m0 40 0 0 q := by
    rintro q (hq | hq)
    · exact Or.inr (g.inT hq)
    · exact hC.chgS g hN hq _ _ _
  have h2 := hC.ret g hsv hrsp2 hch (L := 40) (lo := 0) (hi := 0) (by native_decide) (by native_decide) hR
  have hch' := NativeRustcVm.SameOutside.mono hch hR
  have hn2 := g.keepFrame hch' (by native_decide) (by native_decide) (by native_decide) hn1
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 48 0 0) :=
    (NativeRustcVm.Transcript.SameOutside.trans hs1 hch').mono
      fun _ hq ↦ chg_join (by native_decide) (by native_decide) hq
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same hL (g.keep hs2 (by native_decide) (by native_decide) (by native_decide))
  rw [walkCommit, run_bind_eq]
  generalize hr : (commitStack L.stackLog L.stackLanes rate).run s = r at hok hnext
  refine branch hp g b3_in_code (by simp [b3]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b2_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd3 hk3 hpc3
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  have hts' := hnext _ _ rfl
  have hroots' := (commitStack_roots L.stackLog L.stackLanes rate).grows _ _ _ hr
  have h13' := (hk3 .r13 (by simp)).trans (hsv.1 .r13 rfl)
  have h14' := (hk3 .r14 (by simp)).trans (hsv.1 .r14 rfl)
  have hbp' := (hk3 .rbp (by simp)).trans (hsv.1 .rbp rfl)
  exact callOod hp hro hbb g h3 (hpc3.trans (by rw [Nat.add_assoc, b3_next]))
    (by rw [h13']; exact eR13) (hbp'.trans eRbp) (by rw [hd3]; exact hn2)
    (by rw [hd3]; exact hts') (by omega) (commitmentOpenOk g.aN hroots hr)
    (by rw [hd3]; exact hL2) hsl (by rw [h14']; exact eR14) cont

end

end NativeRustcVmX64.Top.VerifyExecution
