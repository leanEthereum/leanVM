module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsEntry
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsRead
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsStore
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsHead

/-! The 25 lane turns and the 64 cubic stores per lane, ending immediately before the transpose. -/
namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm (EWAt EWsAt WordAt)
open NativeRustcVm.Transcript (off TStateAt)

public section

variable [Host] {m : MachineData} {k : Nat} {lp : Array EW} {b : EW} {before : DataMem}
  {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}

private theorem slices_loop (hp : Placed code k) (hpre : VerifyLayerPre a s c m) (g : Geo m)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hIn : WInputs m lp b before) {i : Nat} (hi : i < 25) {R : MachineState → Prop}
    (done : ∀ d', WRun m before lp b (64 * (i + 1)) d' → SliceHead m d' i 64 (laneFactor lp b i) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b71Offset)⟩) :
    ∀ n z d, 64 - z = n → z < 64 → WRun m before lp b (64 * i + z) d →
      SliceHead m d i z (laneFactor lp b i) → Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b69Offset)⟩ := by
  intro n
  induction n with
  | zero => intro z d hn hz; omega
  | succ n ih =>
    intro z d hn hz h hHd
    refine weights_slice hp hpre g hmul hIn hi hz h hHd (fun d' hz' h' hd' ↦ ?_) (fun d' hz' h' hd' ↦ ?_)
    · exact ih (z + 1) d' (by omega) hz' h' hd'
    · exact done d' h' (hz' ▸ hd')

private theorem lanes_loop (hp : Placed code k) (hpre : VerifyLayerPre a s c m) (g : Geo m)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hIn : WInputs m lp b before) {R : MachineState → Prop}
    (done : ∀ d', WRun m before lp b 1600 d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b72Offset)⟩) :
    ∀ n i d, 25 - i = n → i < 25 → WRun m before lp b (64 * i) d → LaneHead m d i →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b66Offset)⟩ := by
  intro n
  induction n with
  | zero => intro i d hn hi; omega
  | succ n ih =>
    intro i d hn hi h hHd
    refine weights_lane hp g (pre_stack hpre) hmul hIn ⟨i, hi⟩ h hHd fun d₁ h₁ hds ↦ ?_
    refine slices_loop hp hpre g hmul hIn hi (fun d₂ h₂ hss ↦ ?_) 64 0 d₁ rfl (by decide) h₁ hds
    exact weights_next_lane hp g (pre_stack hpre) hi h₂ hss
      (fun d₃ hi' h₃ hd' ↦ ih (i + 1) d₃ (by omega) hi' h₃ hd') done

/-- The placed b65–71 compute the factored cubic weights. The only new external write region is
those 1600 cubic values, and the transcript and every high frame byte except the result pointer
are preserved. -/
theorem weights_run (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {d : MachineData} (hb : Body m (wFront m) 8 d) (hlp : lp.size = 11)
    (hbeta : EWAt d.dmem (off (wBase m) 552) b)
    (hlanes : EWsAt d.dmem (off (wBase m) 576) (laneEq lp).toList)
    (hslices : EWsAt d.dmem (zScratch m) (sliceEq lp).toList)
    (hsc : WordAt d.dmem (off (wBase m) 112) (.ofBitVec (sA m)))
    (hzp : WordAt d.dmem (off (wBase m) 64) (.ofBitVec (zScratch m)))
    {s' : TState} (ht : TStateAt d.dmem (tA m) a s') {R : MachineState → Prop}
    (done : ∀ d', Body m (wWeights m) 8 d' →
      EWsAt d'.dmem (wScratch m) (layerWeights lp b).toList →
      WordAt d'.dmem (off (wBase m) 136) (.ofBitVec (wScratch m)) →
      TStateAt d'.dmem (tA m) a s' →
      (∀ o n, 112 ≤ o → o + n ≤ 3928 → (o + n ≤ 136 ∨ 144 ≤ o) → FrSame m d.dmem d'.dmem o n) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b72Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b65Offset)⟩ := by
  have g := geo_of hpre
  have hIn : WInputs m lp b d.dmem := ⟨hlp, hbeta, hlanes, hslices, hzp⟩
  refine weights_entry hp g (pre_stack hpre) hb hIn hsc fun d₁ h₁ hd₁ ↦ ?_
  refine lanes_loop hp hpre g hmul hIn (fun d₂ h₂ ↦ ?_) 25 0 d₁ rfl (by decide) h₁ hd₁
  refine done d₂ h₂.body ?_ h₂.base (weights_ts hpre h₂.kept h₂.mapped ht)
    (fun o n hlo hhi hm ↦ wPhase_frame g h₂.kept hlo hhi hm)
  rw [NativeRustcVm.ewsAt_iff]
  intro j hj
  have hj' : j < (layerWeights lp b).size := by simpa only [Array.length_toList] using hj
  rw [Array.getElem_toList]
  have hw := h₂.filled j (by simpa only [layerWeights_size] using hj')
  simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some] using hw

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
