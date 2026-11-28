/-
  Rv64mc.Table.TranscriptP8P1

  The sponge chain at the image over `memset`'s corrected contract `MemsetSpecO` (`Table/RuntimeP8P1.memset`) and
  `memcpy` proved (`RuntimeP8P1.memcpy`): `Sponge::duplex` from its re-proof `Proof/Transcript/DuplexO.lean`, and
  `absorb`, `sample`, `absorb_nonce`, `next_scalar`, `grind_check` and `samples` over it, their proofs unchanged.
  These replace `Table/Transcript`'s `Duplex` section, whose hypothesis `MemsetSpec` is false of the template. Left:
  `keccak_f`'s contract (`hkf`), and for `samples` `alloc`'s two facts about the image (`hnext`, `hend`), with
  `Vec<E>::reserve` proved (`Table/AllocP8P1.reserveE`).

  ## Main results

  * `duplex`, `absorb`, `sample`, `absorbNonce`, `nextScalar`, `grindCheck`, `samples`
-/

import Rv64mc.Table.Transcript
import Rv64mc.Table.AllocP8P1
import Rv64mc.Proof.Transcript.DuplexO

namespace Rv64mc.Table.TranscriptP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)
  (hkf : Spec.Hash.KeccakF.spec env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF)
include hkf

/-- **`Sponge::duplex` at the image** (function 113), over `MemsetSpecO`. -/
theorem duplex :
    Spec.Transcript.Duplex.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.Duplex
      Needs.Verifier.Transcript.Sponge.Duplex :=
  Proof.Transcript.DuplexO.ok env _ Idx.Verifier.Transcript.Sponge.Duplex _ Verifier.Transcript.Sponge.Duplex.tmpl_eq
    Verifier.Transcript.Sponge.Duplex.wf (by decide) (by decide) (by decide) (by decide)
    (RuntimeP8P1.memcpy env) (RuntimeP8P1.memset env) hkf (Table.Runtime.sliceIndexFail env)

/-- **`Sponge::absorb` at the image** (function 112). -/
theorem absorb :
    Spec.Transcript.Absorb.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.Absorb
      Needs.Verifier.Transcript.Sponge.Absorb :=
  Proof.Transcript.Absorb.ok env _ Idx.Verifier.Transcript.Sponge.Absorb _ Verifier.Transcript.Sponge.Absorb.tmpl_eq
    Verifier.Transcript.Sponge.Absorb.wf (by decide) (by decide) (by decide) (duplex env hkf)
    (Table.Runtime.panicFmt env) (Table.Runtime.panicBoundsCheck env)

/-- **`Sponge::sample` at the image** (function 52). -/
theorem sample :
    Spec.Transcript.Sample.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.Sample
      Needs.Verifier.Transcript.Sponge.Sample :=
  Proof.Transcript.Sample.ok env _ Idx.Verifier.Transcript.Sponge.Sample _ Verifier.Transcript.Sponge.Sample.tmpl_eq
    Verifier.Transcript.Sponge.Sample.wf (by decide) (duplex env hkf)

/-- **`Sponge::absorb_nonce` at the image** (function 149). -/
theorem absorbNonce :
    Spec.Transcript.AbsorbNonce.spec env (liftProg fns) Idx.Verifier.Transcript.Sponge.AbsorbNonce
      Needs.Verifier.Transcript.Sponge.AbsorbNonce :=
  Proof.Transcript.AbsorbNonce.ok env _ Idx.Verifier.Transcript.Sponge.AbsorbNonce _
    Verifier.Transcript.Sponge.AbsorbNonce.tmpl_eq Verifier.Transcript.Sponge.AbsorbNonce.wf (by decide) (by decide)
    (absorb env hkf) (duplex env hkf)

/-- **`Transcript::next_scalar` at the image** (function 109). -/
theorem nextScalar :
    Spec.Transcript.NextScalar.spec env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalar
      Needs.Verifier.Transcript.Transcript.NextScalar :=
  Proof.Transcript.NextScalar.ok env _ Idx.Verifier.Transcript.Transcript.NextScalar _
    Verifier.Transcript.Transcript.NextScalar.tmpl_eq Verifier.Transcript.Transcript.NextScalar.wf (by decide)
    (by decide) (Table.Transcript.next env) (absorb env hkf)

/-- **`Transcript::grind_check` at the image** (function 51). -/
theorem grindCheck :
    Spec.Transcript.GrindCheck.spec env (liftProg fns) Idx.Verifier.Transcript.Transcript.GrindCheck
      Needs.Verifier.Transcript.Transcript.GrindCheck :=
  Proof.Transcript.GrindCheck.ok env _ Idx.Verifier.Transcript.Transcript.GrindCheck _
    Verifier.Transcript.Transcript.GrindCheck.tmpl_eq Verifier.Transcript.Transcript.GrindCheck.wf (by decide)
    (by decide) (Table.Transcript.next env) (absorbNonce env hkf)

/-- **`Transcript::samples` at the image** (function 132), with `reserve` proved. -/
theorem samples (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Transcript.Samples.spec env (liftProg fns) 132 Needs.Verifier.Transcript.Transcript.Samples :=
  Proof.Transcript.Samples.ok env _ 132 _ Verifier.Transcript.Transcript.Samples.tmpl_eq
    Verifier.Transcript.Transcript.Samples.wf (by decide) (by decide) (by decide) (by decide)
    (Table.Runtime.alloc env hnext hend) (AllocP8P1.reserveE env hnext hend) (Table.Runtime.handleError env)
    (sample env hkf)

end Rv64mc.Table.TranscriptP8P1

/-- info: 'Rv64mc.Table.TranscriptP8P1.duplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.duplex

/-- info: 'Rv64mc.Table.TranscriptP8P1.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.absorb

/-- info: 'Rv64mc.Table.TranscriptP8P1.sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.sample

/-- info: 'Rv64mc.Table.TranscriptP8P1.absorbNonce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.absorbNonce

/-- info: 'Rv64mc.Table.TranscriptP8P1.nextScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.nextScalar

/-- info: 'Rv64mc.Table.TranscriptP8P1.grindCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.grindCheck

/-- info: 'Rv64mc.Table.TranscriptP8P1.samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.samples
