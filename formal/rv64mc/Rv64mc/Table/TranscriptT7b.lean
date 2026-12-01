/-
  Rv64mc.Table.TranscriptT7b

  Wave 7's transcript and sumcheck total contracts at the image (`liftProg Gen.fns`), next to `TranscriptT4.lean`:
  each function's total theorem at its index, with the generated link, the stack `Gen.Needs` gives (a caller's bound
  over its callee's by `decide`), and its callees' total theorems. Left as hypotheses: `keccak_f`'s constant tables
  (`HashT.KeccakTables`), the carry-less multiplication table (`FieldT.ClmulTable`), the allocator's two facts
  (`NEXT`'s data reference and the heap's end), environment facts.

  ## Main results

  * `eSumCopiedSafe`, `sumcheckRoundPoly`, `sumcheck`, `eqFactorsStatic`
-/

import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.FieldT
import Rv64mc.Table.VecT6c
import Rv64mc.Table.TranscriptT
import Rv64mc.Proof.Transcript.SumcheckRoundPolyT
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Proof.Transcript.SumcheckT
import Rv64mc.Gen.Link.Verifier.Bus
import Rv64mc.Gen.Link.Verifier.Keccak

namespace Rv64mc.Table.TranscriptT7b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

omit hnext hend in
/-- **`E::sum` over a copied slice at the image**, its second contract (`ESumCopiedSafeT`). -/
theorem eSumCopiedSafe :
    Field.ESumCopiedSafeT.SafeT env (liftProg fns) Idx.Verifier.Field.E.SumCopiedIterE
      Needs.Verifier.Field.E.SumCopiedIterE :=
  Field.ESumCopiedSafeT.safe env _ _ _ Verifier.Field.E.SumCopiedIterE.tmpl_eq _ (FieldT.eSumCopied env)

/-- **`Transcript::sumcheck_round_poly` at the image.** -/
theorem sumcheckRoundPoly (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env) :
    SumcheckRoundPolyT.specT env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyT.total env _ _ _ Verifier.Transcript.Transcript.SumcheckRoundPoly.tmpl_eq
    Verifier.Transcript.Transcript.SumcheckRoundPoly.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (TranscriptT4.nextScalars env hd hnext hend) (TranscriptT3.nextScalar env hd)
    (RuntimeT.alloc env hnext hend)
    (eSumCopiedSafe env)
    (FieldT.eMul env hc) (VecT6c.concatVecE env hnext hend) (TranscriptT.grindingBits env)
    (TranscriptT3.grindCheck env hd)

/-- **`verifier::transcript::sumcheck` at the image.** -/
theorem sumcheck (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env) :
    SumcheckT.specT env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckT.total env _ _ _ Verifier.Transcript.Sumcheck.tmpl_eq Verifier.Transcript.Sumcheck.wf (by decide)
    (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend) (sumcheckRoundPoly env hnext hend hd hc)
    (TranscriptT3.sample env hd) (MultilinearT6e.polyEvalOwn env hc)

omit hnext hend in
/-- **The static `eq_factors` slices meet `SumcheckT.PreT`**: the `&[None; N]` arrays in the static data that
    `verify_bus_balance` (48, `sites2.py` step 288) and `verify_keccak` (60, step 450) pass with `a6 = 4`, and
    `verify_layer` (138, step 224) with `a6 = 11`, lie in the statement's windows and are 8-byte aligned. -/
theorem eqFactorsStatic :
    (inWindow Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91.addr (24 * 4) = true ∧
      Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91.addr.toNat % 8 = 0) ∧
    (inWindow Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr (24 * 4) = true ∧
      Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr.toNat % 8 = 0) ∧
    (inWindow Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.addr (24 * 11) = true ∧
      Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.addr.toNat % 8 = 0) := by
  decide

end Rv64mc.Table.TranscriptT7b

/-- info: 'Rv64mc.Table.TranscriptT7b.eSumCopiedSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptT7b.eSumCopiedSafe

/-- info: 'Rv64mc.Table.TranscriptT7b.sumcheckRoundPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptT7b.sumcheckRoundPoly

/-- info: 'Rv64mc.Table.TranscriptT7b.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptT7b.sumcheck

/-- info: 'Rv64mc.Table.TranscriptT7b.eqFactorsStatic' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptT7b.eqFactorsStatic
