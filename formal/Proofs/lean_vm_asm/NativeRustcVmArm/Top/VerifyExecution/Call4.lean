module

public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableColumnClaims.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TablePhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Top.VerifyExecution.Call5
public import NativeRustcVmArm.Spec.Bus
import NativeRustcVm.Top.Work

/-!
# `verify_execution`: the bus

`b6` calls `verify_bus_balance` on the layout, writing the bus's result and the column claims;
on `None` `b7` fails, else the table sumcheck (`call5`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model
open NativeVm.Math (verifyBusBalance_roots)
open NativeRustcVm (Region)
open NativeRustcVm.Top (walkBus run_bind_eq workOodOff workAreaBytes workBusOff workClaimsOff)
open NativeRustcVm.Layout (LayoutWAt OodAt layoutBytes claimsBytes eqClaimBytes)
open LeanVM.Protocol.Verifier (opKeccak)
open NativeRustcVm.Bus (busBytes)

public section

variable [Host] {k : Nat}

/-- **The bus**, from `b6`: the function returns the walk's rest. -/
theorem call4 (hp : Placed code k)
    (hbb : ∀ a s L pub, Spec (Labels.label NativeRustcVmArm.Vm.VerifyBusBalance.entryLabel)
      (VerifyBusBalancePre a s L pub) (VerifyBusBalancePost a s L pub))
    (htp : ∀ a s layout bus, Spec (Labels.label NativeRustcVmArm.Vm.TablePhase.entryLabel) (TablePhasePre a s layout bus)
      (TablePhasePost a s layout bus))
    (htc : ∀ evals cs, Spec (Labels.label NativeRustcVmArm.Vm.TableColumnClaims.entryLabel) (TableColumnClaimsPre evals cs)
      (TableColumnClaimsPost evals cs))
    (hkp : ∀ a s layout evals, Spec (Labels.label NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel)
      ProgramEvaluatePre ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h24 : st.data.regs.X24 = m0.regs.X3)
    (h26 : st.data.regs.X26 = lit% workOodOff) {P : Vector UInt64 4}
    (hP : NativeRustcVm.WordsAt m0.dmem m0.regs.X3.toBitVec P.toList) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L)
    (hkh : 9 ≤ L.tableLogHeights.getD opKeccak 0) {ood : StackClaimW}
    (hood : OodAt st.data.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 lit% workOodOff) ood) :
    Eventually (step1 Host.exe)
      (Done a m0 ((walkBus (progOf m0 m0.regs.X1 m0.regs.X2) P L rate ood).run s)) st := by
  have hN : verifyBusBalanceStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb6 hp) run_b6 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b6 (by simp)
  rw [after_eq run_b6] at hk
  obtain ⟨h1, hd1⟩ := h.block g hm1 hk.1 hk.2
  have r0 : st1.data.regs.X0.toBitVec = m0.regs.X0.toBitVec := by
    have := hm1.regs .X0 _ rfl
    rw [← h22]; exact this
  have r1 : st1.data.regs.X1.toBitVec = m0.regs.X4.toBitVec + BitVec.ofNat 64 0 := by
    have := hm1.regs .X1 _ rfl
    rw [eval_ptrW] at this; exact this
  have r2 : st1.data.regs.X2.toBitVec = m0.regs.X3.toBitVec := by
    have := hm1.regs .X2 _ rfl
    rw [← h24]; exact this
  have r3 : st1.data.regs.X3.toBitVec = m0.regs.X4.toBitVec + BitVec.ofNat 64 lit% workBusOff := by
    have := hm1.regs .X3 _ rfl
    rw [eval_ptrW] at this; exact this
  have r4 : st1.data.regs.X4.toBitVec = m0.regs.X4.toBitVec + BitVec.ofNat 64 lit% workClaimsOff := by
    have := hm1.regs .X4 _ rfl
    rw [eval_ptrW] at this; exact this
  have k22 : st1.data.regs.X22 = st.data.regs.X22 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have k23 : st1.data.regs.X23 = st.data.regs.X23 := UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)
  have k26 : st1.data.regs.X26 = st.data.regs.X26 := UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl)
  have k25 : st1.data.regs.X25 = lit% workClaimsOff := UInt64.toBitVec_inj.mp (hm1.regs .X25 _ rfl)
  have k28 : st1.data.regs.X28 = lit% workBusOff := UInt64.toBitVec_inj.mp (hm1.regs .X28 _ rfl)
  rw [← hd1] at hts hL hood
  have hR := h1.rodataAt g hN
  have hpub : ∀ {o n : Nat}, o < lit% workAreaBytes → o + n ≤ lit% workAreaBytes → _ := fun ho hn ↦
    h1.pubIn g (N := verifyBusBalanceStack) ho hn hN
  have hpre : VerifyBusBalancePre a s L P st1.data := by
    unfold VerifyBusBalancePre InOk
    simp only [r0, r1, r2, r3, r4, NativeRustcVm.Bus.busBytes_eq]
    exact ⟨h1.stackOk g hN, hR.rcAt, hR, hts, h1.tstateOk g hN,
      by rwa [NativeRustcVm.addr_add_zero],
      ⟨h1.readable g (by decide) (by decide), h1.offStack g (by decide) (by decide) hN⟩,
      g.apartWT (by decide) (by decide), h1.outOk g (by decide) (by decide) hN,
      g.rodataApart (by decide) (by decide), g.apartW (by decide) (by decide) (by decide),
      h1.outOk g (by decide) (by decide) hN, g.rodataApart (by decide) (by decide),
      g.apartW (by decide) (by decide) (by decide), g.apartW (by decide) (by decide) (by decide), g.rt,
      ⟨(hpub (o := 0) (n := 0) (by decide) (by decide)).1,
        (hpub (o := 0) (n := 0) (by decide) (by decide)).2.1⟩, h1.pub g hP,
      (hpub (o := 0) (n := 0) (by decide) (by decide)).2.2 ⟨m0.regs.X0.toBitVec, tstateBytes⟩ (by simp),
      ((hpub (o := lit% workBusOff) (n := lit% busBytes) (by decide) (by decide)).2.2 _
        (List.mem_cons_of_mem _ List.mem_cons_self)).symm,
      ((hpub (o := lit% workClaimsOff) (n := claimsBytes) (by decide) (by decide)).2.2 _
        (List.mem_cons_of_mem _ List.mem_cons_self)).symm⟩
  refine call_then hpc1 (hbb a s L P) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hres, hch, hsv⟩ := hpost
  simp only [r0, r3, r4] at hres hch
  rw [NativeRustcVm.Bus.busBytes_eq] at hch
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact wr_t g hq
    · exact wr_w g (o := lit% workBusOff) (n := lit% busBytes) (by decide) (by decide) hq
    · exact wr_w g (o := lit% workClaimsOff) (n := claimsBytes) (by decide) (by decide) hq
    · exact wr_stk h1 g hN hq
  have hsW : ∀ {o n : Nat}, o + n ≤ lit% workBusOff →
      NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem
        (m0.regs.X4.toBitVec + BitVec.ofNat 64 o) n := fun hn ↦
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · have := g.inT hq; have := g.tw; omega
      · have := g.inW (o := lit% workBusOff) (n := lit% busBytes) (by decide) (by decide) hq; omega
      · have := g.inW (o := lit% workClaimsOff) (n := claimsBytes) (by decide) (by decide) hq; omega
      · have := h1.inStk g hN hq; have := g.wS; omega
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b6Offset + b6.length = k + NativeRustcVmArm.Vm.VerifyExecution.b7Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b6_next]] at hpc2
  rw [walkBus, run_bind_eq]
  generalize hr : (verifyBusBalance L P).run s = r at hx0 hres
  have bk := branch_keeps b7 (by simp)
  have ck := call_keeps b7 (by simp)
  rw [after_eq run_b7] at bk ck
  refine branch hp g (hb7 hp) run_b7 bk ck.1 h2 hpc2 (cbz_eval hx0) hx0 (fun hb ↦ ?_)
    fun hb st3 h3 hreg3 hd3 hpc3 ↦ ?_
  · cases r with
    | none => rfl
    | some _ => cases hb
  obtain ⟨⟨bus, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hts', hbus, hcl⟩ := hres _ _ rfl
  have hcs := (NativeRustcVm.Top.verifyBusBalance_claims L P).gives _ _ _ hr
  have hroots' : s'.roots = s.roots := (verifyBusBalance_roots L P).keeps _ _ _ hr
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b7Offset + b7.length = k + NativeRustcVmArm.Vm.VerifyExecution.b8Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b7_next]] at hpc3
  have reg : ∀ x : XReg, calleeSaved x = true →
      st3.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    (hreg3 x).trans (hsv.1 x hx)
  have e22 : st3.data.regs.X22 = st1.data.regs.X22 := reg .X22 rfl
  have e23 : st3.data.regs.X23 = st1.data.regs.X23 := reg .X23 rfl
  have e26 : st3.data.regs.X26 = st1.data.regs.X26 := reg .X26 rfl
  have e25 : st3.data.regs.X25 = st1.data.regs.X25 := reg .X25 rfl
  have e28 : st3.data.regs.X28 = st1.data.regs.X28 := reg .X28 rfl
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [NativeRustcVm.addr_add_zero]; exact hL)
    (hsW (o := 0) (n := layoutBytes) (by decide))
  rw [NativeRustcVm.addr_add_zero] at hL2
  exact call5 hp htp htc hkp hrs hvso hpe g h3 hpc3 (rate := rate) (by rw [e23, k23, h23])
    (by rw [e22, k22, h22]) (by rw [e25, k25]) (by rw [e28, k28]) (e26.trans (k26.trans h26))
    (hd3 ▸ hts') (by rw [hroots']; exact hroots) (by unfold OpenOk at hop ⊢; rwa [hroots'])
    (hd3 ▸ hL2) hkh (hd3 ▸ hbus) (hd3 ▸ hcl) hcs
    (hd3 ▸ NativeRustcVm.Top.OodAt.of_same hood (hsW (o := lit% workOodOff) (n := eqClaimBytes) (by decide)))

end

end NativeRustcVmArm.Top.VerifyExecution
