/-
  Rv64mc.Proof.Keccak.VerifyKeccakImage

  **`verify_keccak` of the faithful image meets `VerifyKeccakC`** (`total_image`), for every `need` at least its own
  `Gen.Needs` value, on the image's allocator. Its callees are discharged by their image theorems where they exist:
  K2's `verify_layer` and `open` (with T's `trKeepT` and `trSpongeT`), T's `grind_check`, `Sponge::duplex` and
  `next_scalars` (from `KeccakFData` and the stack limit's alignment), T's `sumcheck`, `memcpy`, `[&[E]]::concat`,
  F's `clmul`, `dot`, `E::mul`, `eq_kernel` and `multilinear_eval::<E>` (from `ClassMaskData`), `KeccakShape::segments`,
  `drop_glue::<keccak::Claim>`, the allocator's `allocate_first_fit`, `deallocate` and `halt`, and the panics. The
  link's allocator reference is the image's allocator static by evaluation, and the pack `sumcheck`'s four `None`s end
  below the allocator's static, so below the stack limit.

  It takes only environment facts: the image's allocator, `ClassMaskData`,
  `LtData`, `KeccakFData`, `verify_layer`'s static data (`VlData`), the stack limit's alignment and the four `None`s'
  words.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Keccak.VerifyKeccak
import Rv64mc.Proof.Keccak.VerifyLayerImage
import Rv64mc.Proof.Keccak.OpenImage
import Rv64mc.Proof.Transcript.GrindCheckImage
import Rv64mc.Proof.Transcript.NextScalarsImage
import Rv64mc.Proof.Runtime.ConcatSlice.ConcatSliceImage
import Rv64mc.Proof.Multilinear.Dot
import Rv64mc.Proof.Drop.DropGlueClaimImage
import Rv64mc.Proof.Shared.Lemmas.Transcript
import Rv64mc.Proof.Transcript.SumcheckImage
import Rv64mc.Proof.Multilinear.MultilinearEvalEImage
import Rv64mc.Proof.Multilinear.EqKernelImage

namespace Rv64mc.Proof.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Proof.Shared Rv64mc.Proof.Keccak.Pending

/-- The callees' generated stack needs. -/
def imageNeeds : Needs :=
  ⟨Gen.Needs.Verifier.Transcript.Transcript.GrindCheck, Gen.Needs.Verifier.Transcript.Sponge.Duplex,
    Gen.Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat, Gen.Needs.Verifier.Multilinear.EqKernel,
    Gen.Needs.Verifier.Field.Clmul, Gen.Needs.Verifier.Multilinear.Dot, Gen.Needs.Verifier.Keccak.VerifyLayer,
    Gen.Needs.Verifier.Keccak.Open, Gen.Needs.Verifier.Field.E.AsMul.Mul, Gen.Needs.Verifier.Transcript.Sumcheck,
    Gen.Needs.Verifier.Keccak.KeccakShape.Segments, Gen.Needs.Memcpy,
    Gen.Needs.Verifier.Transcript.Transcript.NextScalars, Gen.Needs.Verifier.Multilinear.MultilinearEvalE,
    Gen.Needs.Core.Ptr.DropGlueClaim⟩

theorem imageNeeds_le : ∀ k ∈ imageNeeds.all, k ≤ 32064 := by decide

/-- **`verify_keccak` of the faithful image meets `VerifyKeccakC`**, from environment facts only. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hcm : ClassMaskData env)
    (hlt : LinearTranspose.LtData env) (hkf : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hVD : VerifyLayer.VlData env)
    (hdat : DataWords env Gen.Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr
      Gen.Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)
    {need : Nat} (hn : Gen.Needs.Verifier.Keccak.VerifyKeccak ≤ need) :
    VerifyKeccakC env (liftProg Gen.fns) Gen.Idx.Verifier.Keccak.VerifyKeccak need := by
  simp only [Gen.Needs.Verifier.Keccak.VerifyKeccak] at hn
  have hSC := Transcript.Sumcheck.total_image hae hkf hsl hcm le_rfl
  have hEK : EqKernelC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.EqKernel
      Gen.Needs.Verifier.Multilinear.EqKernel := Multilinear.EqKernel.total_image env hae hcm (by decide)
  have hss := env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine total_of (L := Gen.Verifier.Keccak.VerifyKeccak.link) (n := imageNeeds) fun top m hw hal hroom =>
    { hp := Gen.Verifier.Keccak.VerifyKeccak.tmpl_eq
      hL := Gen.Verifier.Keccak.VerifyKeccak.wf
      hae := hae
      hDA := rfl
      hG := Transcript.GrindCheck.grindCheck_image hkf hsl le_rfl
      hA := Alloc.AllocateFirstFit.total_image env
      hDx := Transcript.Duplex.duplex_image hkf hsl le_rfl
      hCc := Runtime.ConcatSlice.total_image env hae le_rfl
      hE := hEK
      hD := Alloc.Deallocate.total_image env le_rfl
      hCl := Field.Clmul.total_image env hcm le_rfl
      hDt := Multilinear.Dot.total_image env hcm le_rfl
      hV := VerifyLayer.total_image trKeepT trSpongeT env hae hVD hcm hlt hkf hsl
        (Transcript.NextScalars.total_image hae hkf hsl le_rfl)
        (Transcript.GrindCheck.grindCheck_image hkf hsl le_rfl) hSC hEK le_rfl
      hO := Open.total_image trKeepT env hae hcm hSC hEK le_rfl
      hM := Field.EMul.total_image env hcm le_rfl
      hS := hSC
      hSg := Segments.total_image env _
      hMc := Mem.Closure.memcpy_image env le_rfl
      hN := Transcript.NextScalars.total_image hae hkf hsl le_rfl
      hMl := Multilinear.MultilinearEvalE.total_image env hae hcm (by decide)
      hCd := Drop.Claim.contract_image env hae le_rfl
      hSI := Runtime.Panics.sliceIndexFail_image env 0
      hPF := Alloc.Halt.panic_fmt_image env 0
      hPB := Runtime.Panics.panicBoundsCheck_image env 0
      hH := Alloc.Halt.halt_image env
      hdat := hdat
      hNB := by show 0xa00012b8 + 96 ≤ env.stackLimit.toNat; omega
      room := fun k hk => by have := imageNeeds_le k hk; omega
      al := hal
      win := hw }

end Rv64mc.Proof.Keccak.VerifyKeccak

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccak.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccak.total_image
