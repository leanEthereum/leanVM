module

public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Top.VerifyExecution.Call10
public import NativeRustcVmArm.Spec.Ring

/-!
# `verify_execution`: ring switching

`b16` calls `ring_switch` on the Keccak output's slices. It always succeeds and returns to
the stacked opening (`call10`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model NativeVm.Math
open NativeRustcVm (Region)
open NativeRustcVm.Top (walkRing run_bind_eq ringSwitch_roots)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt)
open NativeRustcVm.KeccakGkr (KeccakOutAt)
open NativeRustcVm.Ring (coeffCount)

public section

variable [Host] {k : Nat}

/-- **Ring switching**, from `b16`: the function returns the walk's rest. -/
theorem call9 (hp : Placed code k)
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b16Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h24 : st.data.regs.X24 = 328272)
    (h25 : st.data.regs.X25 = 183624) (h26 : st.data.regs.X26 = 5168) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L) {kp ks : Array EW}
    (hko : KeccakOutAt st.data.dmem (off m0.regs.X4.toBitVec 328272) kp ks)
    {cs : Array ColumnClaimW}
    (hcl : ClaimsWAt st.data.dmem (off m0.regs.X4.toBitVec 183624) cs)
    {ood : StackClaimW}
    (hood : OodAt st.data.dmem (off m0.regs.X4.toBitVec 5168) ood)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkRing (progOf m0 m0.regs.X1 m0.regs.X2) bus L rate ood cs kp ks).run s)) st := by
  have hN : ringSwitchStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb16 hp) run_b16 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b16 (by simp)
  rw [after_eq run_b16] at hk
  obtain ⟨h1, hd1⟩ := h.block g hm1 hk.1 hk.2
  have r0 : st1.data.regs.X0.toBitVec = m0.regs.X0.toBitVec := by
    have := hm1.regs .X0 _ rfl
    rw [← h22]; exact this
  have r1 : st1.data.regs.X1.toBitVec = off m0.regs.X4.toBitVec 329144 := by
    have := hm1.regs .X1 _ rfl
    rw [eval_ptrW] at this; exact this
  have r2 : st1.data.regs.X2.toBitVec = off m0.regs.X4.toBitVec 330680 := by
    have := hm1.regs .X2 _ rfl
    rw [eval_ptrW] at this; exact this
  have k22 : st1.data.regs.X22 = st.data.regs.X22 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have k23 : st1.data.regs.X23 = st.data.regs.X23 := UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)
  have k24 : st1.data.regs.X24 = st.data.regs.X24 := UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl)
  have k25 : st1.data.regs.X25 = st.data.regs.X25 := UInt64.toBitVec_inj.mp (hm1.regs .X25 _ rfl)
  have k26 : st1.data.regs.X26 = st.data.regs.X26 := UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl)
  have k27 : st1.data.regs.X27 = 330680 := UInt64.toBitVec_inj.mp (hm1.regs .X27 _ rfl)
  rw [← hd1] at hts hL hko hcl hood hbus
  obtain ⟨hkp, hks, hksE⟩ := hko
  have hslice : NativeRustcVm.KeccakGkr.off (off m0.regs.X4.toBitVec 328272)
      NativeRustcVm.KeccakGkr.slicesOff = off m0.regs.X4.toBitVec 329144 := off_off _ _ _
  have hsl : NativeRustcVm.EWsAt st1.data.dmem (off m0.regs.X4.toBitVec 329144) ks.toList :=
    hslice ▸ hksE
  have harr : arr st1.data st1.data.regs.X1 coeffCount = ks := by
    unfold arr
    rw [r1, show coeffCount = ks.toList.length by rw [Array.length_toList, hks]; rfl,
      NativeRustcVm.ewsOf_of_ewsAt hsl, Array.toArray_toList]
  have hpre : RingSwitchPre a s st1.data := by
    unfold RingSwitchPre ArrOk
    simp only [r0, r1, r2]
    refine ⟨h1.stackOk g hN, (h1.rodataAt g hN).rcAt, hts, h1.tstateOk g hN,
      h1.outOk g (o := 330680) (n := 1560) (by omega) (by omega) hN,
      ⟨h1.readable g (o := 329144) (n := 1536) (by omega) (by omega),
        h1.offStack g (o := 329144) (n := 1536) (by omega) (by omega) hN⟩,
      g.apartWT (o := 329144) (n := 1536) (by omega) (by omega),
      g.apartW (o := 329144) (n := 1536) (o' := 330680) (n' := 1560) (by omega) (by omega)
        (by omega)⟩
  refine call_then hpc1 (hrs a s) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨⟨⟨target, coeffs⟩, s', hr, hring, hts'⟩, hch, hsv⟩ := hpost
  rw [harr] at hr
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq | hq
    · rw [r2] at hq; exact wr_w g (o := 330680) (n := 1560) (by omega) (by omega) hq
    · rw [r0] at hq; exact wr_t g hq
    · exact wr_stk h1 g hN hq
  have hsW : ∀ {o n : Nat}, o + n ≤ 330680 →
      NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem (off m0.regs.X4.toBitVec o) n := fun hn ↦
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      rcases hq with hq | hq | hq
      · rw [r2] at hq; have := g.inW (o := 330680) (n := 1560) (by omega) (by omega) hq; omega
      · rw [r0] at hq; have := g.inT hq; have := g.tw; omega
      · have := h1.inStk g hN hq; have := g.wS; omega
  have hpc17 : st2.pc = Host.addrOf (k + b17Offset) :=
    hpc2.trans (by rw [Nat.add_assoc, b16_next])
  have hroots' : s'.roots = s.roots := (ringSwitch_roots ks).keeps _ _ _ hr
  rw [walkRing, run_bind_eq, hr, Option.bind_some]
  have e22 : st2.data.regs.X22 = m0.regs.X0 := (hsv.1 .X22 rfl).trans (k22.trans h22)
  have e24 : st2.data.regs.X24 = 328272 := (hsv.1 .X24 rfl).trans (k24.trans h24)
  have e25 : st2.data.regs.X25 = 183624 := (hsv.1 .X25 rfl).trans (k25.trans h25)
  have e26 : st2.data.regs.X26 = 5168 := (hsv.1 .X26 rfl).trans (k26.trans h26)
  have e27 : st2.data.regs.X27 = 330680 := (hsv.1 .X27 rfl).trans k27
  rw [r0] at hts'
  rw [r2] at hring
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [off_zero]; exact hL)
    (hsW (o := 0) (n := 5168) (by omega))
  rw [off_zero] at hL2
  exact call10 hp hvso hpe g h2 hpc17 (rate := rate)
    (by rw [show st2.data.regs.X23 = st1.data.regs.X23 from hsv.1 .X23 rfl, k23, h23])
    e22 e24 e25 e26 e27 hts' (by rw [hroots']; exact hroots)
    ⟨by rw [hroots']; exact hop.1, hop.2⟩ hL2 hring
    (NativeRustcVm.Top.KeccakOutAt.of_same ⟨hkp, hks, hksE⟩
      (hsW (o := 328272) (n := 2408) (by omega)))
    (NativeRustcVm.Tables.ClaimsWAt.of_same hcl (hsW (o := 183624) (n := 144648) (by omega)))
    (NativeRustcVm.Top.OodAt.of_same hood (hsW (o := 5168) (n := 752) (by omega)))
    (hbus.of_same (hsW (o := 149928) (n := 1640) (by omega)))

end

end NativeRustcVmArm.Top.VerifyExecution
