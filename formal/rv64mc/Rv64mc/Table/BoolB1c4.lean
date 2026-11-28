/-
  Rv64mc.Table.BoolB1c4

  Wave 8's track B1c, third batch, at the image (`liftProg Gen.fns`), each over environment facts that do not read
  the heap's end, with its heap use (`HoldsT.within`, `...W`):

  * `nextScalarsBL`: `Transcript::next_scalars` with no abort and an `Ok` vector of at most `count` elements
    (`NextScalarsB.specBL`), over `keccak_f`'s tables (`hd`) and `NEXT`'s data reference (`hnext`), as
    `BoolB1c3.nextScalarsB`; `nextScalarsWL` with its heap use `nsBudget`.
  * `eSumCopiedW`, `eMulW`: `E::sum` over a copied slice and `E::mul` keep `NEXT` (budget `0`), their total contracts
    (`TranscriptT7b.eSumCopiedSafe`, `FieldT.eMul`) through `HoldsT.within`: no no-abort contract was missing, only
    the heap use a caller's accounting reads.
  * `sumcheckRoundPolyB`: `Transcript::sumcheck_round_poly` with no abort under `Fits` of `srpBudget`
    (`SumcheckRoundPolyB.specB`), over `hd`, `hnext` and the clmul table (`hc`), its callees `nextScalarsWL`,
    `BoolB1c.nextScalarW`, `BoolB1a.allocW`, `eSumCopiedW`, `eMulW`, `BoolB1b3.concatVecEW`,
    `TranscriptT.grindingBits` and `BoolB1c.grindCheckB`; `sumcheckRoundPolyW` with its heap use `srpBudget`.

  ## Main results

  * `nextScalarsBL`, `nextScalarsWL`, `eSumCopiedW`, `eMulW`, `sumcheckRoundPolyB`, `sumcheckRoundPolyW`
-/

import Rv64mc.Table.BoolB1c3
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Proof.Transcript.SumcheckRoundPolyB

namespace Rv64mc.Table.BoolB1c4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env)

/-- **`E::sum` over a copied slice keeps `NEXT`** (its second contract `ESumCopiedSafeT.SafeT`, budget `0`). -/
theorem eSumCopiedW : SumcheckRoundPolyB.SumW env (liftProg fns) Idx.Verifier.Field.E.SumCopiedIterE
    Needs.Verifier.Field.E.SumCopiedIterE := fun len =>
  HoldsT.within (Pre := fun e => Field.ESumCopiedSafeT.PreS e len) (B := fun _ _ => 0)
    (TranscriptT7b.eSumCopiedSafe env len) (fun hE => TranscriptT7b.eSumCopiedSafe (env.lowerHeap hE) len)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, hp, _⟩, _⟩ _ => SumcheckRoundPolyB.preS_lower hp hn (by omega)

/-- **`E::mul` keeps `NEXT`** (budget `0`). -/
theorem eMulW (hc : FieldT.ClmulTable env) :
    SumcheckRoundPolyB.MulW env (liftProg fns) Idx.Verifier.Field.E.AsMul.Mul Needs.Verifier.Field.E.AsMul.Mul :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (FieldT.eMul env hc)
    (fun hE => FieldT.eMul (env.lowerHeap hE) hc) fun _ _ _ _ _ _ _ => trivial

variable (hd : HashT.KeccakTables env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hnext

/-- **`Transcript::next_scalars` with no abort and its length bounded** (function 44). -/
theorem nextScalarsBL :
    NextScalarsB.specBL env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  NextScalarsB.totalL env _ _ _ Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB1c3.scalarsIterW env hd) (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (RuntimeT.handleError env)

theorem nextScalarsWL :
    SumcheckRoundPolyB.NsW env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  HoldsT.within (Pre := NextScalarsB.PreB) (nextScalarsBL env hd hnext)
    (fun hE => nextScalarsBL (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => NextScalarsB.preB_lower h hE

/-- **`Transcript::sumcheck_round_poly` with no abort** (function 107). -/
theorem sumcheckRoundPolyB (hc : FieldT.ClmulTable env) :
    SumcheckRoundPolyB.specB env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyB.total env _ _ _ Verifier.Transcript.Transcript.SumcheckRoundPoly.tmpl_eq
    Verifier.Transcript.Transcript.SumcheckRoundPoly.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (nextScalarsWL env hd hnext) (BoolB1c.nextScalarW env hd)
    (BoolB1a.allocW env hnext) (eSumCopiedW env) (eMulW env hc) (BoolB1b3.concatVecEW env hnext)
    (TranscriptT.grindingBits env) (BoolB1c.grindCheckB env hd)

theorem sumcheckRoundPolyW (hc : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly (SumcheckRoundPolyB.PreB env)
      (fun r m r' m' => SumcheckRoundPolyT.PostT env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumcheckRoundPolyB.srpBudget r m)
      (Spec.Transcript.NextScalar.Out Layouts.ResultVecE.byteSize) :=
  HoldsT.within (Pre := SumcheckRoundPolyB.PreB) (sumcheckRoundPolyB env hd hnext hc)
    (fun hE => sumcheckRoundPolyB (env.lowerHeap hE) hd hnext hc)
    fun _ _ _ _ _ h hE => SumcheckRoundPolyB.preB_lower h hE

end Rv64mc.Table.BoolB1c4

/-- info: 'Rv64mc.Table.BoolB1c4.eSumCopiedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c4.eSumCopiedW

/-- info: 'Rv64mc.Table.BoolB1c4.eMulW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c4.eMulW

/-- info: 'Rv64mc.Table.BoolB1c4.nextScalarsBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c4.nextScalarsBL

/-- info: 'Rv64mc.Table.BoolB1c4.nextScalarsWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c4.nextScalarsWL

/-- info: 'Rv64mc.Table.BoolB1c4.sumcheckRoundPolyB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c4.sumcheckRoundPolyB

/-- info: 'Rv64mc.Table.BoolB1c4.sumcheckRoundPolyW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c4.sumcheckRoundPolyW
