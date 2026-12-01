/-
  Rv64mc.Table.BoolB2c3

  `MainSpecB`'s second contract of `verify_gkr_grand_products` from wave 8's track B2c, batch 3, at the image
  (`liftProg Gen.fns`), over every `env` with `keccak_f`'s tables (`hd`), `NEXT`'s data reference (`hnext`), the clmul
  table (`hc`), `Scaled::new`'s divisor and `from_iter`'s bound (`hdiv`, `hfd`), none reading the heap's end:

  * `verifyGkrBV`, `verifyGkrWV`: `verify_gkr_grand_products` (152) with no abort and, unless `Err`, three values
    (`GkrBV.specBV`), from the shunts' residual contracts `BoolB2c3N.shuntScalarsWR` (171) and
    `BoolB2c3E.shuntEvalWR` (172); heap use `gkBudget`, below `2^30` for `depth < 64` (`GkrB.gk_lt`).

  ## Main results

  * `verifyGkrBV`, `verifyGkrWV`
-/

import Rv64mc.Table.BoolB2c2
import Rv64mc.Table.BoolB2c3N
import Rv64mc.Table.BoolB2c3E
import Rv64mc.Proof.Bus.GkrBV

namespace Rv64mc.Table.BoolB2c3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hc : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfd : DataRef.InData env
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
      Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
include hd hnext hc hdiv hfd

/-- **`verify_gkr_grand_products` with no abort and three values** (function 152). -/
theorem verifyGkrBV :
    Bus.GkrBV.specBV env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts
      Needs.Verifier.Bus.VerifyGkrGrandProducts :=
  Bus.GkrBV.totalB env _ _ _ Verifier.Bus.VerifyGkrGrandProducts.tmpl_eq Verifier.Bus.VerifyGkrGrandProducts.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1c.grindCheckW env hd) (BoolB1c.sampleW env hd) (BoolB1c4.polySafeW env hc)
    (BoolB1a4.fromIterOptionEW env hnext hfd) (BoolB1c4.sumcheckW env hd hnext hc)
    (BoolB2c3N.shuntScalarsWR env hd hnext)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (BoolB1c4.eMulW env hc) (BoolB2b4.gbW env)
    (BoolB1c.samplesW env hd hnext) (BoolB2c3E.shuntEvalWR env hnext hdiv hc) (BoolB1b3.concatVecEW env hnext)
    (BoolB1c.nextScalarW env hd)

/-- `verify_gkr_grand_products`' heap use with three values: at most `gk depth`. -/
theorem verifyGkrWV :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts Needs.Verifier.Bus.VerifyGkrGrandProducts
      (Bus.GkrB.PreB env)
      (fun r m r' m' => Bus.GkrBV.PostBV env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Bus.GkrB.gkBudget r m) Bus.GkrT.Out :=
  HoldsT.within (Pre := Bus.GkrB.PreB) (verifyGkrBV env hd hnext hc hdiv hfd)
    (fun hE => verifyGkrBV (env.lowerHeap hE) hd hnext hc hdiv hfd) fun _ _ _ _ _ h hE => Bus.GkrB.preB_lower h hE

end Rv64mc.Table.BoolB2c3

/-- info: 'Rv64mc.Table.BoolB2c3.verifyGkrBV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3.verifyGkrBV

/-- info: 'Rv64mc.Table.BoolB2c3.verifyGkrWV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3.verifyGkrWV
