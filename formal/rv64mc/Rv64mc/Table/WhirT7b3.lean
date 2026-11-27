/-
  Rv64mc.Table.WhirT7b3

  `verify_stacked_opening` (function 66) total at the image (`liftProg Gen.fns`), next to `WhirT7b2.lean`: its
  total theorem at its index, with the generated link, the stack `Gen.Needs` gives (its bound over each callee's by
  `decide`), and its seven callees' total theorems. Left as hypotheses: `verify_whir`'s environment facts (the
  carry-less multiplication table, `keccak_f`'s tables, the WHIR query tables, `merkle`'s and `sample_queries`'
  tables, `from_elem`'s and `Scaled::new`'s static words, the allocator's two facts).

  ## Main results

  * `verifyStackedOpening`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningT
import Rv64mc.Table.WhirT7b2
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.WhirT7b3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Whir

variable (env : Env)

/-- **`verify_stacked_opening` at the image**, its safety contract. -/
theorem verifyStackedOpening (hc : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hq : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hmt : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
    (hst : DataRef.InData env (SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
    (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    VerifyStackedOpeningT.specT env (liftProg fns) Idx.Verifier.VerifyStackedOpening
      Needs.Verifier.VerifyStackedOpening :=
  VerifyStackedOpeningT.total env _ _ _ Verifier.VerifyStackedOpening.tmpl_eq Verifier.VerifyStackedOpening.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend) (RuntimeT.handleError env)
    (TranscriptT3.sample env hk) (FieldT2.powers env hnext hend hc) (WhirT7b.dotSlice env hc)
    (WhirT7b2.verifyWhir env hc hk hq hmt hst hfe hdiv hnext hend)

end Rv64mc.Table.WhirT7b3

/-- info: 'Rv64mc.Table.WhirT7b3.verifyStackedOpening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirT7b3.verifyStackedOpening
