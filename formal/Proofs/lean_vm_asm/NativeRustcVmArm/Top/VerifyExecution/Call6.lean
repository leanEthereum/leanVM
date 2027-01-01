module

public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableColumnClaims.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Top.VerifyExecution.Call8
import NativeRustcVm.Top.Work

/-!
# `verify_execution`: the tables' column claims

`b10` calls `table_column_claims` on the tables' evaluations and the column claims; on `None`
(the claims would not fit) `b11` fails, else `KECCAK`'s validity (`call8`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.Top (workAreaBytes walkKeccak workOodOff workBusOff workClaimsOff workEvalsOff
  workBytecodePointOff BytecodeClaimAt)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt claimCap eqClaimBytes layoutBytes claimsBytes)
open NativeRustcVm.Tables (TableEvalsAt tableEvalsBytes tableEvalsBytes_eq)
open LeanVM.Protocol.Verifier (opKeccak)

public section

variable [Host] {k : Nat}

/-- **The tables' column claims**, from `b10`: the function returns the walk's rest. -/
theorem call6 (hp : Placed code k)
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
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b10Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0)
    (h27 : st.data.regs.X27 = lit% workEvalsOff) (h25 : st.data.regs.X25 = lit% workClaimsOff)
    (h26 : st.data.regs.X26 = lit% workOodOff) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L)
    (hkh : 9 ≤ L.tableLogHeights.getD opKeccak 0) {ev : Array (Array EW × Array EW)}
    (hev : TableEvalsAt st.data.dmem (off m0.regs.X4.toBitVec lit% workEvalsOff) ev)
    (hsh : ev.size = 6 ∧ ∀ t < 6, (ev.getD t (#[], #[])).2.size = NativeVm.Math.Tables.widths.getD t 0 ∧
      (ev.getD t (#[], #[])).1.size = L.tableLogHeights.getD t 0)
    {cs : Array ColumnClaimW}
    (hcl : ClaimsWAt st.data.dmem (off m0.regs.X4.toBitVec lit% workClaimsOff) cs)
    (hcs : cs.size = 5)
    {ood : StackClaimW}
    (hood : OodAt st.data.dmem (off m0.regs.X4.toBitVec lit% workOodOff) ood)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkKeccak (progOf m0 m0.regs.X1 m0.regs.X2) bus L rate ood
        (cs ++ tableColumnClaims ev) ev).run s)) st := by
  have hN : tableColumnClaimsStack ≤ 17984 := by decide
  have hsz := NativeVm.Math.Tables.tableColumnClaims_size hsh.1 fun t ht ↦ (hsh.2 t ht).1
  have hfits : cs.size + (tableColumnClaims ev).size ≤ claimCap := by
    rw [hcs, hsz]; decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb10 hp) run_b10 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b10 (by simp)
  rw [after_eq run_b10] at hk
  obtain ⟨h1, hd1⟩ := h.block g hm1 hk.1 hk.2
  have r0 : st1.data.regs.X0.toBitVec = off m0.regs.X4.toBitVec lit% workEvalsOff := by
    have he := hm1.regs .X0 _ rfl
    rw [eval_addW] at he
    refine he.trans ?_
    show _ + st.data.regs.X27.toBitVec = _
    rw [h27]; rfl
  have r1 : st1.data.regs.X1.toBitVec = off m0.regs.X4.toBitVec lit% workClaimsOff := by
    have he := hm1.regs .X1 _ rfl
    rw [eval_addW] at he
    refine he.trans ?_
    show _ + st.data.regs.X25.toBitVec = _
    rw [h25]; rfl
  rw [← hd1] at hts hL hev hcl hood hbus
  have hpre : TableColumnClaimsPre ev cs st1.data := by
    unfold TableColumnClaimsPre
    simp only [r0, r1, tableEvalsBytes_eq]
    refine ⟨h1.stackOk g hN, h1.readIn g (o := lit% workEvalsOff) (n := lit% tableEvalsBytes) (by omega)
      (by omega) hN ?_,
      hev, h1.readable g (o := lit% workClaimsOff) (n := lit% claimsBytes) (by omega) (by omega),
      h1.offStack g (o := lit% workClaimsOff) (n := lit% claimsBytes) (by omega) (by omega) hN, hcl,
      h1.rodataAt g hN, g.rodataApart (by decide) (by decide)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    exact g.apartW (o := lit% workEvalsOff) (n := lit% tableEvalsBytes) (o' := lit% workClaimsOff)
      (n' := lit% claimsBytes) (by omega) (by omega)
      (by omega)
  refine call_then hpc1 (htc ev cs) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hres, hch, hsv⟩ := hpost
  unfold Changes at hch
  simp only [r1] at hres hch
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq
    · exact wr_w g (o := lit% workClaimsOff) (n := lit% claimsBytes) (by omega) (by omega) hq
    · exact wr_stk h1 g hN hq
  have hsW : ∀ {o n : Nat}, o + n ≤ lit% workClaimsOff →
      NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem (off m0.regs.X4.toBitVec o) n := fun hn ↦
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      rcases hq with hq | hq
      · have := g.inW (o := lit% workClaimsOff) (n := lit% claimsBytes) (by omega) (by omega) hq; omega
      · have := h1.inStk g hN hq; have := g.wS; omega
  have hts2 : TStateAt st2.data.dmem m0.regs.X0.toBitVec a s :=
    hts.frame hsv.2.2 (fun q hq ↦ by
      rcases hq with hq | hq
      · exact g.notTA_w (o := lit% workClaimsOff) (n := lit% claimsBytes) (by omega) (by omega) hq
      · exact h1.notTA_stk g hN hq) hch
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b10Offset + b10.length = k + NativeRustcVmArm.Vm.VerifyExecution.b11Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b10_next]] at hpc2
  have bk := branch_keeps b11 (by simp)
  have ck := call_keeps b11 (by simp)
  rw [after_eq run_b11] at bk ck
  have hx : st2.data.regs.X0 = okWord true := by rw [hx0, decide_eq_true hfits]
  refine branch hp g (hb11 hp) run_b11 bk ck.1 h2 hpc2 (cbz_eval hx) hx (fun hb ↦ by cases hb)
    fun _ st3 h3 hreg3 hd3 hpc3 ↦ ?_
  rw [Nat.add_assoc, b11_next] at hpc3
  have hm1' : Match (envOf m0 st.data) (after b10 callS) st1.data := by
    rw [after_eq run_b10]; exact hm1
  have reg (x : XReg) (hx : calleeSaved x = true)
      (hr : (after b10 callS).reg x = some (.reg x)) :
      st3.data.regs.getXReg x = st.data.regs.getXReg x :=
    (hreg3 x).trans ((hsv.1 x hx).trans (UInt64.toBitVec_inj.mp (hm1'.regs x _ hr)))
  have e22 : st3.data.regs.X22 = st.data.regs.X22 := reg .X22 rfl (by rw [after_eq run_b10]; rfl)
  have e23 : st3.data.regs.X23 = st.data.regs.X23 := reg .X23 rfl (by rw [after_eq run_b10]; rfl)
  have e25 : st3.data.regs.X25 = st.data.regs.X25 := reg .X25 rfl (by rw [after_eq run_b10]; rfl)
  have e26 : st3.data.regs.X26 = st.data.regs.X26 := reg .X26 rfl (by rw [after_eq run_b10]; rfl)
  have e27 : st3.data.regs.X27 = st.data.regs.X27 := reg .X27 rfl (by rw [after_eq run_b10]; rfl)
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [off_zero]; exact hL)
    (hsW (o := 0) (n := lit% layoutBytes) (by omega))
  rw [off_zero] at hL2
  have hk5 := hsh.2 5 (by omega)
  exact call8 hp hkp hrs hvso hpe g h3 hpc3 (rate := rate) (by rw [e23, h23])
    (e22.trans h22) (e27.trans h27) (e25.trans h25) (e26.trans h26)
    (hd3 ▸ hts2) hroots hop (hd3 ▸ hL2)
    (hd3 ▸ NativeRustcVm.Top.TableEvalsAt.of_same hev
      (hsW (o := lit% workEvalsOff) (n := NativeRustcVm.Tables.tableEvalsBytes) (by rw [tableEvalsBytes_eq])))
    hk5.2 hkh
    (by unfold KeccakWordValuesFit; rw [show opKeccak = 5 from rfl, hk5.1]; decide)
    (hd3 ▸ hres hfits)
    (hd3 ▸ NativeRustcVm.Top.OodAt.of_same hood (hsW (o := lit% workOodOff) (n := lit% eqClaimBytes) (by omega)))
    (hd3 ▸ hbus.of_same (hsW (o := lit% workBytecodePointOff) (n := 1640) (by omega)))

end

end NativeRustcVmArm.Top.VerifyExecution
