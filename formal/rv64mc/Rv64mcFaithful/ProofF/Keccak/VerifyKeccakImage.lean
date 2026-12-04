/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccakImage

  **`verify_keccak` of the faithful image meets `VerifyKeccakC`** (`total_image`), for every `need` at least its own
  `GenF.Needs` value, on the image's allocator. Its callees are discharged by their image theorems where they exist:
  K2's `verify_layer` and `open` (with T's `trKeepT` and `trSpongeT`), T's `grind_check`, `Sponge::duplex` and
  `next_scalars` (from `KeccakFData` and the stack limit's alignment), `memcpy`, `[&[E]]::concat`, F's `clmul`, `dot`
  and `E::mul` (from `ClassMaskData`), `KeccakShape::segments`, `drop_glue::<keccak::Claim>`, the allocator's
  `allocate_first_fit`, `deallocate` and `halt`, and the panics. The link's allocator reference is the image's
  allocator static by evaluation, and the pack `sumcheck`'s four `None`s end below the allocator's static, so below
  the stack limit.

  It still takes: the contracts with no image theorem yet, each at its callee's `GenF.Needs` value: T's `SumcheckC`,
  F's `EqKernelC` (`Shared.Contracts.EqKernelC`, which `Pending` re-exports) and F's `MultilinearEvalEC` (K's copy
  in `VerifyKeccak/Parts.lean`, to be replaced by F's contract); and environment facts: the image's allocator,
  `ClassMaskData`, `LtData`, `KeccakFData`, `verify_layer`'s static data (`VlData`), the stack limit's alignment and
  the four `None`s' words.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak
import Rv64mcFaithful.ProofF.Keccak.VerifyLayerImage
import Rv64mcFaithful.ProofF.Keccak.OpenImage
import Rv64mcFaithful.ProofF.Transcript.GrindCheckImage
import Rv64mcFaithful.ProofF.Transcript.NextScalarsImage
import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.ConcatSliceImage
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Drop.DropGlueClaimImage
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

/-- The callees' generated stack needs. -/
def imageNeeds : Needs :=
  ⟨GenF.Needs.Verifier.Transcript.Transcript.GrindCheck, GenF.Needs.Verifier.Transcript.Sponge.Duplex,
    GenF.Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat, GenF.Needs.Verifier.Multilinear.EqKernel,
    GenF.Needs.Verifier.Field.Clmul, GenF.Needs.Verifier.Multilinear.Dot, GenF.Needs.Verifier.Keccak.VerifyLayer,
    GenF.Needs.Verifier.Keccak.Open, GenF.Needs.Verifier.Field.E.AsMul.Mul, GenF.Needs.Verifier.Transcript.Sumcheck,
    GenF.Needs.Verifier.Keccak.KeccakShape.Segments, GenF.Needs.Memcpy,
    GenF.Needs.Verifier.Transcript.Transcript.NextScalars, GenF.Needs.Verifier.Multilinear.MultilinearEvalE,
    GenF.Needs.Core.Ptr.DropGlueClaim⟩

theorem imageNeeds_le : ∀ k ∈ imageNeeds.all, k ≤ 32064 := by decide

/-- **`verify_keccak` of the faithful image meets `VerifyKeccakC`**, from the contracts with no image theorem yet and
environment facts. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hcm : ClassMaskData env)
    (hlt : LinearTranspose.LtData env) (hkf : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hVD : VerifyLayer.VlData env)
    (hdat : DataWords env GenF.Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr
      GenF.Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)
    (hSC : SumcheckC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Sumcheck
      GenF.Needs.Verifier.Transcript.Sumcheck)
    (hEK : EqKernelC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.EqKernel
      GenF.Needs.Verifier.Multilinear.EqKernel)
    (hMl : MultilinearEvalEC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.MultilinearEvalE
      GenF.Needs.Verifier.Multilinear.MultilinearEvalE)
    {need : Nat} (hn : GenF.Needs.Verifier.Keccak.VerifyKeccak ≤ need) :
    VerifyKeccakC env (liftProg GenF.fns) GenF.Idx.Verifier.Keccak.VerifyKeccak need := by
  simp only [GenF.Needs.Verifier.Keccak.VerifyKeccak] at hn
  have hss := env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine total_of (L := GenF.Verifier.Keccak.VerifyKeccak.link) (n := imageNeeds) fun top m hw hal hroom =>
    { hp := GenF.Verifier.Keccak.VerifyKeccak.tmpl_eq
      hL := GenF.Verifier.Keccak.VerifyKeccak.wf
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
      hMl := hMl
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

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.total_image
