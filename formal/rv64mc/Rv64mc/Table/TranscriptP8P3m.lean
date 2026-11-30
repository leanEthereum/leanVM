/-
  Rv64mc.Table.TranscriptP8P3m

  `verifier::transcript::sumcheck` (function 85) computes the mirror's sumcheck at the image: its functional total
  contract (`SumcheckW.FnT`, over `Sumcheck.PreS`) and its windowed partial contract, from `sumcheck_round_poly`'s
  functional total contract (`TranscriptP8P3l.sumcheckRoundPolyF`), `Sponge::sample`'s total and partial `Table`
  theorems combined, `poly_eval`'s second total contract and `alloc`'s. Left as hypotheses: `keccak_f`'s constant
  tables (`HashT.KeccakTables`), the carry-less multiplication table (`FieldT.ClmulTable`), the allocator's two
  facts, environment facts.

  `ring_switch` (function 61) likewise: its functional total contract (`RingSwitchW.FnT`, over
  `RingSwitch.SwitchPreR`) and its windowed partial contract, from `grind_check`'s and `samples`' total and partial
  `Table` theorems combined and `ring_coefficients`' and `ring_target`'s functional total contracts
  (`WhirP8P3h`).

  ## Main results

  * `sumcheckF`, `sumcheckW`, `ringSwitchF`, `ringSwitchW`
-/

import Rv64mc.Table.TranscriptP8P3l
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.WhirP8P3h
import Rv64mc.Proof.Transcript.SumcheckW
import Rv64mc.Proof.Whir.RingSwitchW

namespace Rv64mc.Table.TranscriptP8P3m

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hc hnext hend

/-- **`verifier::transcript::sumcheck` at the image** (function 85): the mirror's sumcheck. -/
theorem sumcheckF :
    SumcheckW.FnT env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckW.total env _ _ _ Verifier.Transcript.Sumcheck.tmpl_eq Verifier.Transcript.Sumcheck.wf (by decide)
    (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (TranscriptP8P3l.sumcheckRoundPolyF env hd hc hnext hend)
    (SumcheckW.smF_of (TranscriptT3.sample env hd) (TranscriptP8P2b.sample env hd))
    (MultilinearT6e.polyEvalOwn env hc)

/-- `sumcheck`'s windowed partial contract at the image. -/
theorem sumcheckW :
    SumcheckW.specW env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckW.ofT (sumcheckF env hd hc hnext hend)

/-- **`ring_switch` at the image** (function 61): the mirror's ring switch. -/
theorem ringSwitchF :
    Whir.RingSwitchW.FnT env (liftProg fns) Idx.Verifier.RingSwitch.RingSwitch Needs.Verifier.RingSwitch.RingSwitch :=
  Whir.RingSwitchW.total env _ _ _ Verifier.RingSwitch.RingSwitch.tmpl_eq Verifier.RingSwitch.RingSwitch.wf
    (needG := Needs.Verifier.Transcript.Transcript.GrindCheck) (needS := Needs.Verifier.Transcript.Transcript.Samples)
    (needC := Needs.Verifier.RingSwitch.RingCoefficients) (needT := Needs.Verifier.RingSwitch.RingTarget)
    (by decide) (by decide) (by decide) (by decide)
    (SumcheckRoundPolyW.gcF_of (TranscriptT3.grindCheck env hd) (TranscriptP8P2b.grindCheck env hd))
    (Whir.RingSwitchW.ssF_of (TranscriptT3.samples env hd hnext hend) (TranscriptP8P2b.samples env hd hnext hend))
    (WhirP8P3h.ringCoefficientsF env hc hnext hend) (WhirP8P3h.ringTargetF env hc hnext hend)

/-- `ring_switch`'s windowed partial contract at the image. -/
theorem ringSwitchW :
    Whir.RingSwitchW.specW env (liftProg fns) Idx.Verifier.RingSwitch.RingSwitch
      Needs.Verifier.RingSwitch.RingSwitch :=
  Whir.RingSwitchW.ofT (ringSwitchF env hd hc hnext hend)

end Rv64mc.Table.TranscriptP8P3m

/-- info: 'Rv64mc.Table.TranscriptP8P3m.sumcheckF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3m.sumcheckF

/-- info: 'Rv64mc.Table.TranscriptP8P3m.sumcheckW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3m.sumcheckW

/-- info: 'Rv64mc.Table.TranscriptP8P3m.ringSwitchF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3m.ringSwitchF

/-- info: 'Rv64mc.Table.TranscriptP8P3m.ringSwitchW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3m.ringSwitchW
