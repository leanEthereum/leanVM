/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Image

  **`verify_stacked_opening` at the faithful image**: its function in `liftProg GenF.fns` is the template at the
  image's link (`tmpl_eq`, `wf`), so `total` applies with every part proved and every callee at the image, at the
  frame's need `n = 2432 - 0x380`. Three callees of track W are not closed yet, nor is `RingWeight::evaluate`
  (`RingEvalC`), which closure 1's image takes; their contracts are hypotheses at their generated needs, and drop as
  each closes: `read_ood` (`ReadOodC`), `novel_eval` (`NovelEvalC`) and `GluedWeight::evaluate` (`GluedEvalC`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.StackedOpening
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA1
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA2
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA6
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA7
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA10
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA12
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA14
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA16d
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17f
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA19b
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PDrops
import Rv64mcFaithful.ProofF.Whir.Closure1.Image
import Rv64mcFaithful.ProofF.Whir.DeriveConfigImage
import Rv64mcFaithful.ProofF.Whir.SubspaceRootsImage
import Rv64mcFaithful.ProofF.Whir.SubspaceAtImage
import Rv64mcFaithful.ProofF.Whir.SampleQueriesImage
import Rv64mcFaithful.ProofF.Whir.LanesOfImage
import Rv64mcFaithful.ProofF.Whir.FoldRowImage
import Rv64mcFaithful.ProofF.Field.PowersImage
import Rv64mcFaithful.ProofF.Field.EMul
import Rv64mcFaithful.ProofF.Field.KInv
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalEImage
import Rv64mcFaithful.ProofF.Transcript.NextScalarsImage
import Rv64mcFaithful.ProofF.Transcript.GrindCheckImage
import Rv64mcFaithful.ProofF.Transcript.DuplexImage
import Rv64mcFaithful.ProofF.Transcript.MerkleImage
import Rv64mcFaithful.ProofF.Transcript.SumcheckImage
import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.FromElemOptImage
import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.ConcatSliceImage
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mc.GenF.Link.Verifier
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.StackedOpening

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (KeccakFData ReadOodC)

/-- **`verify_stacked_opening` of the faithful image meets `VsoC`**, on the image's allocator, from `keccak_f`'s
tables, the class mask, the de Bruijn multiplier and both tables, `WHIR_QUERIES` and the `Option` niche word in the
static data and an 8-aligned stack limit, and from the track W contracts not closed yet (three callees' and closure
1's `RingEvalC`), at every stack need from the generated `2432`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (htabS : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), SampleQueries.tabW[k]) ∈ env.data)
    (htabM : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), Transcript.Merkle.tabW[k]) ∈ env.data)
    (hcfg : ∀ q ∈ DeriveConfig.data, q ∈ env.data) (hnich : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data)
    (hOod : ReadOodC env (liftProg GenF.fns) GenF.Idx.Verifier.ReadOod GenF.Needs.Verifier.ReadOod)
    (hNv : NovelEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.NovelEval GenF.Needs.Verifier.Whir.NovelEval)
    (hRW : RingEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.RingSwitch.RingWeight.Evaluate
      GenF.Needs.Verifier.RingSwitch.RingWeight.Evaluate)
    (hGl : GluedEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.GluedWeight.Evaluate
      GenF.Needs.Verifier.Whir.GluedWeight.Evaluate)
    {need : Nat} (hn : GenF.Needs.Verifier.VerifyStackedOpening ≤ need) :
    VsoC env (liftProg GenF.fns) GenF.Idx.Verifier.VerifyStackedOpening need := by
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; decide
  obtain ⟨haff, -, -, -, hgro⟩ := Mem.Closure.alloc_image_c env htop
  obtain ⟨-, -, hgE, -, hgF, -, -, hgG, -⟩ := hgro 1536 (by omega)
  have hn' : 0x380 + 1536 ≤ need := by simp only [GenF.Needs.Verifier.VerifyStackedOpening] at hn; omega
  exact total (n := 1536) a1_proof a2_proof a3_proof a4_proof a5_proof a6_proof a7_proof a8_proof a9_proof
    a10_proof a11_proof a12_proof a13_proof a14_proof a15_proof a16_proof a17_proof a18_proof a19_proof a21_proof
    a22_proof GenF.Verifier.VerifyStackedOpening.tmpl_eq GenF.Verifier.VerifyStackedOpening.wf hae
    (GenF.Verifier.VerifyStackedOpening.wf.d_ALLOCATOR.trans rfl) haff (Alloc.Deallocate.total_image env (by omega))
    hgE hgF hgG (Transcript.Duplex.duplex_image hdata hsl (by omega)) (Field.Powers.total_image env hae hd (by omega))
    (Multilinear.Dot.total_image env hd (by omega))
    (DeriveConfig.total_image hae hcfg (Mem.Closure.memcpy_image env le_rfl) (by omega))
    (SubspaceRoots.total_image hae hd (Mem.Closure.memmove_image env le_rfl) (Mem.Closure.memcpy_image env le_rfl)
      (by omega) (by omega))
    (Field.KInv.total_image env hd (by omega))
    (Transcript.NextScalars.total_image hae hdata hsl (by decide))
    (Transcript.GrindCheck.grindCheck_image hdata hsl (by omega)) (Field.Clmul.total_image env hd (by omega))
    (fun a b live own τ => (hOod a b live own τ).mono_need (by decide))
    (SampleQueries.total_image hae hmul htabS (Transcript.Duplex.duplex_image hdata hsl (by decide)) (by decide))
    (Transcript.Merkle.total_image hae hmul htabM hdata hsl (by decide))
    (SubspaceAt.total_image hae (Field.Clmul.total_image env hd le_rfl) (by omega))
    (fun a b live own τ => (hNv a b live own τ).mono_need (by decide))
    (LanesOf.total_image hae (by decide)) (FoldRow.total_image hae hd (by decide))
    (Runtime.FromElemOpt.total_image env hae hnich (by decide))
    (Transcript.Sumcheck.total_image hae hdata hsl hd (by decide))
    (Runtime.ConcatSlice.total_image env hae (by decide))
    (Closure1.total_image hae hd hRW (by decide))
    (fun a b live own τ => (hGl a b live own τ).mono_need (by decide))
    (Field.EMul.total_image env hd (by omega)) (Multilinear.MultilinearEvalE.total_image env hae hd (by omega))
    (Alloc.Halt.capacity_overflow_image env 0) (Runtime.Panics.panicBoundsCheck_image env 0)
    (Runtime.Panics.sliceIndexFail_image env 0) (Alloc.Halt.halt_image env) hn'

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.total_image
