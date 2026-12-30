module

public import Bridge.NativeRustcVmArm.Code.Vm.CommitStack.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PublicInputPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ReadOod.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableColumnClaims.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TablePhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate.Names
import NativeVm.Equiv.Stack
import NativeRustcVmArm.Whir.OpenOk
public import NativeRustcVmArm.Top.VerifyExecution.Call4
public import NativeRustcVmArm.Spec.Layout

/-!
# `verify_execution`: the stack's commitment and its out-of-domain sample

`b2` reads the stack's log-size from the layout and calls `commit_stack`; on `None` `b3` fails,
else `b4` calls `read_ood` into the out-of-domain claim (`call3`); on `None` `b5` fails, else the
bus (`call2`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)
open NativeVm.Math (readOod_roots)
open NativeRustcVm.Top (walkCommit walkOod run_bind_eq commitStack_roots)
open NativeRustcVm.Layout (LayoutWAt OodAt eqClaimBytes)
open LeanVM.Protocol.Verifier (memory0 opKeccak)

public section

variable [Host] {k : Nat}

/-- The callees from the bus on. -/
structure Rest : Prop where
  hbb : ∀ a s L, Spec (Labels.label NativeRustcVmArm.Vm.VerifyBusBalance.entryLabel) (VerifyBusBalancePre a s L)
    (VerifyBusBalancePost a s L)
  htp : ∀ a s layout bus, Spec (Labels.label NativeRustcVmArm.Vm.TablePhase.entryLabel) (TablePhasePre a s layout bus)
    (TablePhasePost a s layout bus)
  htc : ∀ evals cs, Spec (Labels.label NativeRustcVmArm.Vm.TableColumnClaims.entryLabel) (TableColumnClaimsPre evals cs)
    (TableColumnClaimsPost evals cs)
  hpi : ∀ a s layout pub cs, Spec (Labels.label NativeRustcVmArm.Vm.PublicInputPhase.entryLabel)
    (PublicInputPhasePre a s layout pub cs) (PublicInputPhasePost a s layout pub cs)
  hkp : ∀ a s layout evals, Spec (Labels.label NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
    (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals)
  hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
    (RingSwitchPost a s)
  hvso : ∀ a s layout target coefficients point slices cs z value,
    Spec (Labels.label NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
      (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
      (VerifyStackedOpeningPost a s layout target coefficients point cs z value)
  hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel)
    ProgramEvaluatePre ProgramEvaluatePost

omit [Host] in
private theorem commitmentOpenOk {a : Region} {s s' : TState} {logN lanes rate : Nat} {u : Unit}
    (ha : a.addr.toNat + a.size < 2 ^ 64) (he : s.roots.size = 0)
    (hln : lanes ≤ 2 ^ LeanVM.Parameters.Whir.initialFold)
    (hr : (commitStack logN lanes rate).run s = some (u, s')) : OpenOk a s' := by
  have ho : OpenOk a s := by
    refine ⟨fun r h ↦ ?_, ha⟩
    rw [Array.eq_empty_of_size_eq_zero he] at h
    simp at h
  unfold commitStack at hr
  rw [run_bind_eq] at hr
  cases hl : LeanVM.Parameters.Whir.ladder logN rate with
  | none =>
    rw [hl] at hr
    cases (show none = some (u, s') from hr)
  | some levels =>
    rw [hl] at hr
    cases levels with
    | nil => cases (show none = some (u, s') from hr)
    | cons l rest =>
      change (readCommitment (logN - l.fold + l.logInvRate) lanes).run s = some (u, s') at hr
      cases u
      exact NativeRustcVmArm.Whir.readCommitment_open
        (hln.trans (by decide : 2 ^ LeanVM.Parameters.Whir.initialFold ≤ maxLeafWords)) hr ho

/-- **The out-of-domain sample**, from `b4`: the function returns the walk's rest. -/
theorem call3 (hp : Placed code k) (hR : Rest)
    (hro : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h24 : st.data.regs.X24 = m0.regs.X3) {L : LayoutW}
    (h25 : st.data.regs.X25.toNat = L.stackLog) {P : Vector UInt64 4}
    (hP : NativeRustcVm.WordsAt m0.dmem m0.regs.X3.toBitVec P.toList) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1)
    (hop : OpenOk a s) (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L) (hsl : L.stackLog ≤ 32)
    (hvc : (L.placement memory0).variableCount ≤ 30) (hkh : 9 ≤ L.tableLogHeights.getD opKeccak 0) :
    Eventually (step1 Host.exe) (Done a m0 ((walkOod (progOf m0 m0.regs.X1 m0.regs.X2) P L rate).run s)) st := by
  have hN : readOodStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb4 hp) run_b4 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b4 (by simp)
  rw [after_eq run_b4] at hk
  obtain ⟨h1, hd1⟩ := h.block g hm1 hk.1 hk.2
  have r0 : st1.data.regs.X0.toBitVec = m0.regs.X0.toBitVec := by
    have := hm1.regs .X0 _ rfl
    rw [← h22]; exact this
  have r1 : st1.data.regs.X1 = st.data.regs.X25 := UInt64.toBitVec_inj.mp (hm1.regs .X1 _ rfl)
  have r2 : st1.data.regs.X2.toBitVec = m0.regs.X4.toBitVec + BitVec.ofNat 64 5168 := by
    have := hm1.regs .X2 _ rfl
    rw [eval_ptrW] at this; exact this
  have k22 : st1.data.regs.X22 = st.data.regs.X22 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have k23 : st1.data.regs.X23 = st.data.regs.X23 := UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)
  have k24 : st1.data.regs.X24 = st.data.regs.X24 := UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl)
  have k26 : st1.data.regs.X26 = 5168 := UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl)
  rw [← hd1] at hts hL
  have hpre : ReadOodPre a s st1.data := by
    unfold ReadOodPre
    simp only [r0, r2]
    exact ⟨h1.stackOk g hN, (h1.rodataAt g hN).rcAt, hts, h1.tstateOk g hN,
      by rw [r1, h25]; exact hsl, h1.outOk g (o := 5168) (n := eqClaimBytes) (by decide) (by decide) hN⟩
  refine call_then hpc1 (hro a s) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hres, hch, hsv⟩ := hpost
  simp only [r0, r1, r2, h25] at hres hch hx0
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact wr_w g (o := 5168) (n := eqClaimBytes) (by decide) (by decide) hq
    · exact wr_t g hq
    · exact wr_stk h1 g hN hq
  have hsW : ∀ {o n : Nat}, o + n ≤ 5168 →
      NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem
        (m0.regs.X4.toBitVec + BitVec.ofNat 64 o) n := fun hn ↦
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      rcases hq with hq | hq | hq
      · have := g.inW (o := 5168) (n := eqClaimBytes) (by decide) (by decide) hq; omega
      · have := g.inT hq; have := g.tw; omega
      · have := h1.inStk g hN hq; have := g.wS; omega
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b4Offset + b4.length = k + NativeRustcVmArm.Vm.VerifyExecution.b5Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b4_next]] at hpc2
  rw [walkOod, run_bind_eq]
  generalize hr : (readOod L.stackLog).run s = r at hx0 hres
  have bk := branch_keeps b5 (by simp)
  have ck := call_keeps b5 (by simp)
  rw [after_eq run_b5] at bk ck
  refine branch hp g (hb5 hp) run_b5 bk ck.1 h2 hpc2 (cbz_eval hx0) hx0 (fun hb ↦ ?_)
    fun hb st3 h3 hreg3 hd3 hpc3 ↦ ?_
  · cases r with
    | none => rfl
    | some _ => cases hb
  obtain ⟨⟨ood, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hood, hts'⟩ := hres _ _ rfl
  have hroots' : s'.roots = s.roots := (readOod_roots L.stackLog).keeps _ _ _ hr
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b5Offset + b5.length = k + NativeRustcVmArm.Vm.VerifyExecution.b6Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b5_next]] at hpc3
  have reg : ∀ x : XReg, calleeSaved x = true →
      st3.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    (hreg3 x).trans (hsv.1 x hx)
  have e22 : st3.data.regs.X22 = st1.data.regs.X22 := reg .X22 rfl
  have e23 : st3.data.regs.X23 = st1.data.regs.X23 := reg .X23 rfl
  have e24 : st3.data.regs.X24 = st1.data.regs.X24 := reg .X24 rfl
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [NativeRustcVm.addr_add_zero]; exact hL)
    (hsW (o := 0) (n := 5168) (by decide))
  rw [NativeRustcVm.addr_add_zero] at hL2
  exact call4 hp hR.hbb hR.htp hR.htc hR.hpi hR.hkp hR.hrs hR.hvso hR.hpe g h3 hpc3 (rate := rate)
    (by rw [e23, k23, h23]) (by rw [e22, k22, h22]) (by rw [e24, k24, h24])
    ((reg .X26 rfl).trans k26) hP (hd3 ▸ hts') (by rw [hroots']; exact hroots) (by unfold OpenOk at hop ⊢; rwa [hroots'])
    (hd3 ▸ hL2) hvc hkh (hd3 ▸ hood)

/-- **The stack's commitment**, from `b2`: the function returns the walk's rest. -/
theorem call2 (hp : Placed code k) (hR : Rest)
    (hcs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.CommitStack.entryLabel) (CommitStackPre a s) (CommitStackPost a s))
    (hro : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) {rate : Nat} (h1r : st.data.regs.X1.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h24 : st.data.regs.X24 = m0.regs.X3) {P : Vector UInt64 4}
    (hP : NativeRustcVm.WordsAt m0.dmem m0.regs.X3.toBitVec P.toList) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size = 0)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L) (hsl : L.stackLog ≤ 32)
    (hvc : (L.placement memory0).variableCount ≤ 30) (hkh : 9 ≤ L.tableLogHeights.getD opKeccak 0)
    (hln : L.stackLanes ≤ 2 ^ LeanVM.Parameters.Whir.initialFold) :
    Eventually (step1 Host.exe) (Done a m0 ((walkCommit (progOf m0 m0.regs.X1 m0.regs.X2) P L rate).run s)) st := by
  have hN : commitStackStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb2 hp) run_b2 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b2 (by simp)
  rw [after_eq run_b2] at hk
  obtain ⟨h1, hd1⟩ := h.block g hm1 hk.1 hk.2
  have r0 : st1.data.regs.X0.toBitVec = m0.regs.X0.toBitVec := by
    have := hm1.regs .X0 _ rfl
    rw [← h22]; exact this
  have hsw : NativeRustcVm.WordAt st.data.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 16)
      L.stackLog.toUInt64 := hL.stack_log
  have hlw : NativeRustcVm.WordAt st.data.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 24)
      L.stackLanes.toUInt64 := hL.stack_lanes
  have r1 : st1.data.regs.X1 = L.stackLog.toUInt64 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X1 _ rfl).trans (load_wordAt (r := 1) hsw))
  have r25 : st1.data.regs.X25 = L.stackLog.toUInt64 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X25 _ rfl).trans (load_wordAt (r := 1) hsw))
  have r2 : st1.data.regs.X2 = L.stackLanes.toUInt64 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X2 _ rfl).trans (load_wordAt (r := 1) hlw))
  have r3 : st1.data.regs.X3 = st.data.regs.X1 := UInt64.toBitVec_inj.mp (hm1.regs .X3 _ rfl)
  have k22 : st1.data.regs.X22 = st.data.regs.X22 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have k23 : st1.data.regs.X23 = st.data.regs.X1 := UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)
  have k24 : st1.data.regs.X24 = st.data.regs.X24 := UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl)
  have natWord (n : Nat) (hn : n < 2 ^ 64) : n.toUInt64.toNat = n := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  have hslN := natWord _ hL.stack_log_lt
  have hlanesN := natWord _ hL.stack_lanes_lt
  rw [← hd1] at hts hL
  have hRo := h1.rodataAt g hN
  have hpre : CommitStackPre a s st1.data := by
    unfold CommitStackPre
    simp only [r0]
    exact ⟨h1.stackOk g hN, hRo.rcAt, hRo, hts, h1.tstateOk g hN, by rw [hroots]; decide⟩
  refine call_then hpc1 (hcs a s) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hnext, hch, hsv⟩ := hpost
  simp only [r0, r1, r2, r3, hslN, hlanesN, h1r] at hx0 hnext hch
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq
    · exact wr_t g hq
    · exact wr_stk h1 g hN hq
  have hsW : NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem
      (m0.regs.X4.toBitVec + BitVec.ofNat 64 0) 5168 :=
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      rcases hq with hq | hq
      · have := g.inT hq; have := g.tw; omega
      · have := h1.inStk g hN hq; have := g.wS; omega
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b2Offset + b2.length = k + NativeRustcVmArm.Vm.VerifyExecution.b3Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b2_next]] at hpc2
  rw [walkCommit, run_bind_eq]
  generalize hr : (commitStack L.stackLog L.stackLanes rate).run s = r at hx0 hnext
  have bk := branch_keeps b3 (by simp)
  have ck := call_keeps b3 (by simp)
  rw [after_eq run_b3] at bk ck
  refine branch hp g (hb3 hp) run_b3 bk ck.1 h2 hpc2 (cbz_eval hx0) hx0 (fun hb ↦ ?_)
    fun hb st3 h3 hreg3 hd3 hpc3 ↦ ?_
  · cases r with
    | none => rfl
    | some _ => cases hb
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  have hts' := hnext _ _ rfl
  have hroots' : s'.roots.size ≤ s.roots.size + 1 :=
    (commitStack_roots L.stackLog L.stackLanes rate).grows _ _ _ hr
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b3Offset + b3.length = k + NativeRustcVmArm.Vm.VerifyExecution.b4Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b3_next]] at hpc3
  have reg : ∀ x : XReg, calleeSaved x = true →
      st3.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    (hreg3 x).trans (hsv.1 x hx)
  have e22 : st3.data.regs.X22 = st1.data.regs.X22 := reg .X22 rfl
  have e23 : st3.data.regs.X23 = st1.data.regs.X23 := reg .X23 rfl
  have e24 : st3.data.regs.X24 = st1.data.regs.X24 := reg .X24 rfl
  have e25 : st3.data.regs.X25 = st1.data.regs.X25 := reg .X25 rfl
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [NativeRustcVm.addr_add_zero]; exact hL)
    hsW
  rw [NativeRustcVm.addr_add_zero] at hL2
  exact call3 hp hR hro g h3 hpc3 (rate := rate) (by rw [e23, k23, h1r])
    (by rw [e22, k22, h22]) (by rw [e24, k24, h24]) (by rw [e25, r25, hslN])
    hP (hd3 ▸ hts') (show s'.roots.size ≤ 1 by omega)
    (commitmentOpenOk hts.proof_end hroots hln hr) (hd3 ▸ hL2) hsl hvc hkh

end

end NativeRustcVmArm.Top.VerifyExecution
