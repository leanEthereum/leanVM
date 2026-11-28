/-
  Rv64mc.Table.TranscriptP8P2b

  The sponge chain of `Table/TranscriptP8P1` with `keccak_f`'s windows-free contract proved
  (`Table/HashP8P2b.keccakF`): `Sponge::duplex`, `absorb`, `sample`, `absorb_nonce`, `next_scalar`, `grind_check`
  and `samples`, each over environment facts only: `keccak_f`'s tables (`HashT.KeccakTables`), and for `samples`
  `alloc`'s two facts about the image (`hnext`, `hend`).

  ## Main results

  * `duplex`, `absorb`, `sample`, `absorbNonce`, `nextScalar`, `grindCheck`, `samples`
-/

import Rv64mc.Table.TranscriptP8P1
import Rv64mc.Table.HashP8P2b

namespace Rv64mc.Table.TranscriptP8P2b

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
include hd

/-- **`Sponge::duplex` at the image** (function 113). -/
theorem duplex : Spec.Transcript.Duplex.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.Duplex
    Needs.Verifier.Transcript.Sponge.Duplex :=
  TranscriptP8P1.duplex env (HashP8P2b.keccakF env hd)

/-- **`Sponge::absorb` at the image** (function 112). -/
theorem absorb : Spec.Transcript.Absorb.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.Absorb
    Needs.Verifier.Transcript.Sponge.Absorb :=
  TranscriptP8P1.absorb env (HashP8P2b.keccakF env hd)

/-- **`Sponge::sample` at the image** (function 52). -/
theorem sample : Spec.Transcript.Sample.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.Sample
    Needs.Verifier.Transcript.Sponge.Sample :=
  TranscriptP8P1.sample env (HashP8P2b.keccakF env hd)

/-- **`Sponge::absorb_nonce` at the image** (function 149). -/
theorem absorbNonce : Spec.Transcript.AbsorbNonce.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.AbsorbNonce
    Needs.Verifier.Transcript.Sponge.AbsorbNonce :=
  TranscriptP8P1.absorbNonce env (HashP8P2b.keccakF env hd)

/-- **`Transcript::next_scalar` at the image** (function 109). -/
theorem nextScalar : Spec.Transcript.NextScalar.spec env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalar
    Needs.Verifier.Transcript.Transcript.NextScalar :=
  TranscriptP8P1.nextScalar env (HashP8P2b.keccakF env hd)

/-- **`Transcript::grind_check` at the image** (function 51). -/
theorem grindCheck : Spec.Transcript.GrindCheck.spec env (liftProg fns) Idx.Verifier.Transcript.Transcript.GrindCheck
    Needs.Verifier.Transcript.Transcript.GrindCheck :=
  TranscriptP8P1.grindCheck env (HashP8P2b.keccakF env hd)

/-- **`Transcript::samples` at the image** (function 132). -/
theorem samples (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Transcript.Samples.spec env (liftProg fns) 132 Needs.Verifier.Transcript.Transcript.Samples :=
  TranscriptP8P1.samples env (HashP8P2b.keccakF env hd) hnext hend

end Rv64mc.Table.TranscriptP8P2b

/-- info: 'Rv64mc.Table.TranscriptP8P2b.duplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.duplex

/-- info: 'Rv64mc.Table.TranscriptP8P2b.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.absorb

/-- info: 'Rv64mc.Table.TranscriptP8P2b.sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.sample

/-- info: 'Rv64mc.Table.TranscriptP8P2b.absorbNonce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.absorbNonce

/-- info: 'Rv64mc.Table.TranscriptP8P2b.nextScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.nextScalar

/-- info: 'Rv64mc.Table.TranscriptP8P2b.grindCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.grindCheck

/-- info: 'Rv64mc.Table.TranscriptP8P2b.samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2b.samples
