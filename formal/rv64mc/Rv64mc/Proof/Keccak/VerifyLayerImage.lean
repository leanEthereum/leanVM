/-
  Rv64mc.Proof.Keccak.VerifyLayerImage

  **`verify_layer` of the faithful image meets `VerifyLayerC`** (`total_image`), for every `need` at least its own
  `Gen.Needs` value, on the image's allocator. Its callees are discharged by their image theorems where they exist:
  track T's `sample` and `Sponge::duplex` (from `KeccakFData` and the stack limit's alignment), track F's `clmul`,
  `E::mul` and `poly_eval` (from `clmul`'s class mask, `ClassMaskData`), K1's `Zip::new`, closure 3, closure 4,
  closure 5 and `linear_transpose` (from `ClassMaskData` and `LtData`, which holds `DivFiveData`), the allocator's
  `allocate_first_fit`, `deallocate` and `halt`, and the panics. The link's allocator references are the image's
  allocator static by evaluation, and the eleven `None`s the second `sumcheck` reads end below the allocator's
  static, so below the stack limit.

  It still takes: T's two announced transcript lemmas (`TrKeepT`, `TrSpongeT`); the contracts with no image theorem
  yet, each at its callee's `Gen.Needs` value: T's `NextScalarsC`, `GrindCheckC`, `SumcheckC` and F's `EqKernelC`
  (K's verbatim copy in `Pending.lean`); and environment facts: the image's allocator, `verify_layer`'s static data
  (`VlData`), `ClassMaskData`, `LtData`, `KeccakFData` and the stack limit's alignment.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Keccak.VerifyLayer
import Rv64mc.Proof.Keccak.SumLocalImage
import Rv64mc.Proof.Keccak.LaneWeightsImage
import Rv64mc.Proof.Keccak.NextWeightsImage
import Rv64mc.Proof.Keccak.LinearTransposeImage
import Rv64mc.Proof.Transcript.SampleImage
import Rv64mc.Proof.Transcript.DuplexImage
import Rv64mc.Proof.Field.Clmul
import Rv64mc.Proof.Field.EMul
import Rv64mc.Proof.Multilinear.PolyEval
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.Panics
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Proof.Shared Rv64mc.Proof.Keccak.Pending

/-- **`verify_layer` of the faithful image meets `VerifyLayerC`**, from T's announced transcript lemmas, the
contracts with no image theorem yet and environment facts. -/
theorem total_image (hTK : TrKeepT) (hTS : TrSpongeT) (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hD : VlData env) (hcm : ClassMaskData env) (hlt : LinearTranspose.LtData env) (hkf : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0)
    (hNS : NextScalarsC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Transcript.NextScalars
      Gen.Needs.Verifier.Transcript.Transcript.NextScalars)
    (hGC : GrindCheckC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Transcript.GrindCheck
      Gen.Needs.Verifier.Transcript.Transcript.GrindCheck)
    (hSC : SumcheckC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Sumcheck
      Gen.Needs.Verifier.Transcript.Sumcheck)
    (hEK : EqKernelC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.EqKernel
      Gen.Needs.Verifier.Multilinear.EqKernel)
    {need : Nat} (hn : Gen.Needs.Verifier.Keccak.VerifyLayer ≤ need) :
    VerifyLayerC env (liftProg Gen.fns) Gen.Idx.Verifier.Keccak.VerifyLayer need := by
  simp only [Gen.Needs.Verifier.Keccak.VerifyLayer] at hn
  have hss := env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine total_of hTK hTS Gen.Verifier.Keccak.VerifyLayer.tmpl_eq Gen.Verifier.Keccak.VerifyLayer.wf
    ⟨⟨_, hNS, by simp only [Gen.Needs.Verifier.Transcript.Transcript.NextScalars]; omega⟩,
      ⟨_, Field.Clmul.total_image env hcm le_rfl, by omega⟩,
      ⟨_, hEK, by simp only [Gen.Needs.Verifier.Multilinear.EqKernel]; omega⟩,
      ⟨_, Alloc.Deallocate.total_image env le_rfl, by omega⟩,
      ⟨_, hGC, by simp only [Gen.Needs.Verifier.Transcript.Transcript.GrindCheck]; omega⟩,
      ⟨_, Transcript.Duplex.duplex_image hkf hsl le_rfl, by omega⟩,
      Alloc.AllocateFirstFit.total_image env,
      ⟨_, Multilinear.PolyEval.total_image env hcm le_rfl, by omega⟩,
      Alloc.Halt.capacity_overflow_image env 0,
      ⟨_, hSC, by simp only [Gen.Needs.Verifier.Transcript.Sumcheck]; omega⟩,
      ⟨0, ZipNew.total_image env 0, by omega⟩,
      ⟨_, SumLocal.total_image env hcm le_rfl, by
        simp only [Gen.Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3]; omega⟩,
      ⟨_, Field.EMul.total_image env hcm le_rfl, by omega⟩,
      ⟨_, Transcript.Sample.sample_image hkf hsl le_rfl, by omega⟩,
      ⟨_, LaneWeights.total_image env hcm hlt.2.2 le_rfl, by
        simp only [Gen.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d]; omega⟩,
      ⟨_, NextWeights.total_image env hae hcm le_rfl, by
        simp only [Gen.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter]
        omega⟩,
      ⟨_, LinearTranspose.total_image env hae hlt le_rfl, by
        simp only [Gen.Needs.Verifier.Keccak.LinearTransposeE]; omega⟩,
      Runtime.Panics.sliceIndexFail_image env 0, Runtime.Panics.panicBoundsCheck_image env 0,
      Alloc.Halt.halt_image env⟩
    hae rfl rfl rfl rfl hD.at ?_
  show 0xa0001d50 + 264 ≤ env.stackLimit.toNat
  omega

end Rv64mc.Proof.Keccak.VerifyLayer

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayer.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayer.total_image
