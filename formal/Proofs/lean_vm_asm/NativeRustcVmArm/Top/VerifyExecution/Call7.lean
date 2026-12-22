module

public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PublicInputPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Top.VerifyExecution.Call8

/-!
# `verify_execution`: the public input

`b12` calls `public_input_phase` on the layout, the public input and the column claims; on `None`
`b13` fails, else `KECCAK`'s validity (`call8`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)
open NativeVm.Math (publicInputPhase_roots)
open NativeRustcVm.Top (workAreaBytes walkPublic walkKeccak run_bind_eq)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt claimCap)
open NativeRustcVm.Tables (TableEvalsAt)
open LeanVM.Protocol.Verifier (opKeccak memory0)

public section

variable [Host] {k : Nat}

/-- **The public input**, from `b12`: the function returns the walk's rest. -/
theorem call7 (hp : Placed code k)
    (hpi : ∀ a s layout pub cs, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PublicInputPhase.entryLabel)
      (PublicInputPhasePre a s layout pub cs) (PublicInputPhasePost a s layout pub cs))
    (hkp : ∀ a s layout evals, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals))
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h24 : st.data.regs.X24 = m0.regs.X3)
    (h27 : st.data.regs.X27 = 159480) (h25 : st.data.regs.X25 = 183624)
    (h26 : st.data.regs.X26 = 5168) {P : Vector UInt64 4}
    (hP : NativeRustcVm.WordsAt m0.dmem m0.regs.X3.toBitVec P.toList) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L)
    (hvc : (L.placement memory0).variableCount ≤ 31)
    (hkh : 9 ≤ L.tableLogHeights.getD opKeccak 0) {ev : Array (Array EW × Array EW)}
    (hev : TableEvalsAt st.data.dmem (off m0.regs.X4.toBitVec 159480) ev)
    (hk1 : (ev.getD opKeccak (#[], #[])).1.size = L.tableLogHeights.getD opKeccak 0)
    (hk2 : KeccakWordValuesFit (ev.getD opKeccak (#[], #[])).2) {cs : Array ColumnClaimW}
    (hcl : ClaimsWAt st.data.dmem (off m0.regs.X4.toBitVec 183624) cs)
    (hfits : cs.size + 3 ≤ claimCap)
    {ood : StackClaimW}
    (hood : OodAt st.data.dmem (off m0.regs.X4.toBitVec 5168) ood)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkPublic (progOf m0 m0.regs.X1 m0.regs.X2) P bus L rate ood cs ev).run s)) st := by
  have hN : publicInputPhaseStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb12 hp) run_b12 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b12 (by simp)
  rw [after_eq run_b12] at hk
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
  have r3 : st1.data.regs.X3.toBitVec = off m0.regs.X4.toBitVec 183624 := by
    have := hm1.regs .X3 _ rfl
    rw [eval_addW] at this; refine this.trans ?_; show _ + st.data.regs.X25.toBitVec = _
    rw [h25]; rfl
  have k22 : st1.data.regs.X22 = st.data.regs.X22 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have k23 : st1.data.regs.X23 = st.data.regs.X23 := UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)
  have k26 : st1.data.regs.X26 = st.data.regs.X26 := UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl)
  have k25 : st1.data.regs.X25 = st.data.regs.X25 := UInt64.toBitVec_inj.mp (hm1.regs .X25 _ rfl)
  have k27 : st1.data.regs.X27 = st.data.regs.X27 := UInt64.toBitVec_inj.mp (hm1.regs .X27 _ rfl)
  rw [← hd1] at hts hL hev hcl hood hbus
  have hpre : PublicInputPhasePre a s L P cs st1.data := by
    unfold PublicInputPhasePre
    simp only [r0, r1, r2, r3]
    refine ⟨h1.stackOk g hN, (h1.rodataAt g hN).rcAt, hts, h1.tstateOk g hN,
      h1.outOk g (o := 183624) (n := 144648) (by omega) (by omega) hN, hcl,
      h1.readIn g (o := 0) (n := 5168) (by omega) (by omega) hN ?_,
      by rw [NativeRustcVm.addr_add_zero]; exact hL, hvc,
      h1.pubIn g (o := 183624) (n := 144648) (by omega) (by omega) hN,
      h1.pub g hP, h1.rodataAt g hN, g.rt, g.rodataApart (by decide) (by decide)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨g.apartWT (by omega) (by omega),
      g.apartW (o := 0) (n := 5168) (o' := 183624) (n' := 144648) (by omega) (by omega) (by omega)⟩
  refine call_then hpc1 (hpi a s L P cs) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hres, hnext, hch, hsv⟩ := hpost
  simp only [r0, r3] at hres hnext hch
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact wr_t g hq
    · exact wr_w g (o := 183624) (n := 144648) (by omega) (by omega) hq
    · exact wr_stk h1 g hN hq
  have hsW : ∀ {o n : Nat}, o + n ≤ 183624 →
      NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem (off m0.regs.X4.toBitVec o) n := fun hn ↦
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      rcases hq with hq | hq | hq
      · have := g.inT hq; have := g.tw; omega
      · have := g.inW (o := 183624) (n := 144648) (by omega) (by omega) hq; omega
      · have := h1.inStk g hN hq; have := g.wS; omega
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b12Offset + b12.length = k + NativeRustcVmArm.Vm.VerifyExecution.b13Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b12_next]] at hpc2
  rw [walkPublic, run_bind_eq]
  generalize hr : (publicInputPhase L P).run s = r at hx0 hres hnext
  have bk := branch_keeps b13 (by simp)
  have ck := call_keeps b13 (by simp)
  rw [after_eq run_b13] at bk ck
  refine branch hp g (hb13 hp) run_b13 bk ck.1 h2 hpc2 (cbz_eval hx0) hx0 (fun hb ↦ ?_)
    fun hb st3 h3 hreg3 hd3 hpc3 ↦ ?_
  · cases r with
    | none => rfl
    | some _ => simp [hfits] at hb
  have hb' : r.isSome = true := by simp at hb; exact hb.1
  obtain ⟨⟨pc, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb'
  have hcl' := hres _ _ rfl hfits
  have hts' := hnext _ _ rfl
  have hroots' : s'.roots = s.roots := (publicInputPhase_roots L P).keeps _ _ _ hr
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b13Offset + b13.length = k + NativeRustcVmArm.Vm.VerifyExecution.b14Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b13_next]] at hpc3
  have reg : ∀ x : XReg, calleeSaved x = true →
      st3.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    (hreg3 x).trans (hsv.1 x hx)
  have e22 : st3.data.regs.X22 = st1.data.regs.X22 := reg .X22 rfl
  have e23 : st3.data.regs.X23 = st1.data.regs.X23 := reg .X23 rfl
  have e26 : st3.data.regs.X26 = st1.data.regs.X26 := reg .X26 rfl
  have e25 : st3.data.regs.X25 = st1.data.regs.X25 := reg .X25 rfl
  have e27 : st3.data.regs.X27 = st1.data.regs.X27 := reg .X27 rfl
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [off_zero]; exact hL)
    (hsW (o := 0) (n := 5168) (by omega))
  rw [off_zero] at hL2
  exact call8 hp hkp hrs hvso hpe g h3 hpc3 (rate := rate) (by rw [e23, k23, h23])
    (e22.trans (k22.trans h22)) (e27.trans (k27.trans h27)) (e25.trans (k25.trans h25))
    (e26.trans (k26.trans h26))
    (hd3 ▸ hts') (by rw [hroots']; exact hroots) ⟨by rw [hroots']; exact hop.1, hop.2⟩ (hd3 ▸ hL2)
    (hd3 ▸ NativeRustcVm.Top.TableEvalsAt.of_same hev
      (hsW (o := 159480) (n := NativeRustcVm.Tables.tableEvalsBytes) (by rw [tableEvalsBytes_eq])))
    hk1 hkh hk2
    (hd3 ▸ hcl')
    (hd3 ▸ NativeRustcVm.Top.OodAt.of_same hood (hsW (o := 5168) (n := 752) (by omega)))
    (hd3 ▸ hbus.of_same (hsW (o := 149928) (n := 1640) (by omega)))

end

end NativeRustcVmArm.Top.VerifyExecution
