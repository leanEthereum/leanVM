module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimCopy
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayersAll
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.Combined

/-! Compose the word batching, first claim, twelve layers and combined opening of `verify_keccak`. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Vm.VerifyKeccak
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords keccakOut keccakInw)

public section

variable [Host] {k : Nat}

omit [Host] in
private theorem run_batch {s tr : TState} {c : EW} {values inst : Array EW} (logSteps : Nat)
    (hs : sampleChallenge.run s = some (c, tr)) :
    let w := powers c wordCount
    (verifyKeccakValues logSteps inst values).run s =
      (verifyKeccak logSteps inst (keccakOutputWeights (outBatch w), outDot w values)
        (inBatch w, inDot w values)).run tr := by
  let w := powers c wordCount
  have hw : w.size = wordCount := by rw [NativeVm.Math.Tables.powers_size]
  have ho : outBatch w = w.extract 0 keccakOutputWords :=
    batchSlice_extract (by rw [hw]; native_decide)
  have hi : inBatch w = w.extract keccakOutputWords (keccakOutputWords + keccakInputWords) :=
    batchSlice_extract (Nat.le_of_eq hw.symm)
  have hbatch : (keccakClaims (batchSlice values keccakOut keccakOutputWords)
      (batchSlice values keccakInw keccakInputWords)).run s =
      some (((keccakOutputWeights (outBatch w), outDot w values), (inBatch w, inDot w values)), tr) := by
    unfold keccakClaims
    rw [StateT.run_bind, hs]
    change some (((keccakOutputWeights (w.extract 0 keccakOutputWords),
      dot (w.extract 0 keccakOutputWords) (batchSlice values keccakOut keccakOutputWords)),
      (w.extract keccakOutputWords (keccakOutputWords + keccakInputWords),
        dot (w.extract keccakOutputWords (keccakOutputWords + keccakInputWords))
          (batchSlice values keccakInw keccakInputWords))), tr) = _
    rw [← ho, ← hi]
  unfold verifyKeccakValues
  rw [StateT.run_bind, show (keccakClaims
      ((Array.range keccakOutputWords).map fun i ↦ values.getD (keccakOut + i) 0)
      ((Array.range keccakInputWords).map fun i ↦ values.getD (keccakInw + i) 0)).run s = _ from hbatch]
  rfl

set_option maxHeartbeats 600000 in
/-- `verify_keccak`'s verdict and caller frame. -/
theorem verifyKeccak_spec (hp : Placed code k)
    (hsq : SqueezeSpec) (hsc : SampleSpec) (hpw : PowersSpec) (hdot : DotSpec)
    (hrs : ReadSpec) (hfc : FirstSpec) (hcp : CopySpec)
    (hvl : ∀ a s c, Spec (Labels.label NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
      (VerifyLayerPre a s c) (VerifyLayerPost a s c))
    (hko : ∀ a s inst first claim iw, Spec (Labels.label NativeRustcVmX64.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim iw) (KeccakOpenPost a s inst first claim iw)) :
    ∀ a s inst values, Spec (Labels.label entryLabel)
      (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) := by
  intro a s inst values m hpre
  refine entry_step hp hpre hsq fun _ c tr hsample h' ↦ ?_
  refine powers_step hp hpre hpw h' fun _ hK ↦ batch_dots hp hpre hdot hK fun _ hBat ↦ ?_
  let w := powers c wordCount
  let ov := outDot w values
  let inp := (inBatch w, inDot w values)
  let out := (keccakOutputWeights (outBatch w), ov)
  have hbase : run s inst values m = (verifyKeccak (reg m .rsi).toNat inst out inp).run tr :=
    run_batch (reg m .rsi).toNat hsample
  refine sample_segment hp hpre hsc hBat fun _ tr' seg hseg hl hSeg hB ↦
    read_committed hp hpre hrs hB hl hSeg ?_ ?_
  · intro _ hFb hn
    apply fail hp hpre.1 hFb
    rw [hbase]
    simp only [verifyKeccak, StateT.run_bind, Option.bind_eq_bind, hseg, Option.bind_some, hn, Option.bind_none]
  · intro _ tr'' c hc hBat' hs' hc'
    refine first_call hp hpre hfc hBat' hl hs' hc' fun _ hCore hClaim hr' hScratch ↦ ?_
    refine claim_copies hp hpre hcp hCore hClaim hr' hScratch fun _ hL ↦ ?_
    have hfirst : (keccakFirstClaim inst seg out c).point.size = inst.size - 4 + 1 := by
      rw [NativeVm.Math.Keccak.kfc_point_size, hl, show LeanVM.Protocol.Verifier.keccakSegmentBits = 1 by native_decide]
    have hModel : run s inst values m =
        (afterFirst (reg m .rsi).toNat inst (keccakFirstClaim inst seg out c) c inp).run tr'' := by
      rw [hbase]
      simp only [verifyKeccak, StateT.run_bind, Option.bind_eq_bind, hseg, Option.bind_some, hc, afterFirst]
    exact layersStep hp hpre (hvl a) hL hfirst hModel fun _ _ _ hCarry hModel' ↦
      combined hp hpre (fun t ↦ hko a t inst) hCarry hfirst hModel'

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak

/-- info: 'NativeRustcVmX64.KeccakGkr.VerifyKeccak.verifyKeccak_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.KeccakGkr.VerifyKeccak.verifyKeccak_spec
