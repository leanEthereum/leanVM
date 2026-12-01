/-
  Rv64mc.Table.BoolB1c

  `MainSpecB`'s second contracts of wave 8's track B1c (the transcript and Merkle functions) at the image
  (`liftProg Gen.fns`), each over every `env` with environment facts that do not read the heap's end (`keccak_f`'s
  tables, `HashT.KeccakTables`), and each with its `within` corollary, `NEXT` kept (`HoldsT.within`, budget `0`:
  none of these allocates but `samples`), what a caller's heap accounting reads:

  * `duplexB`, `duplexW`: `Sponge::duplex` with no abort, no scalar left waiting, the ground tag kept.
  * `absorbB`, `absorbW`: `Sponge::absorb` with no abort when no ground challenge waits.
  * `sampleB`, `sampleW`: `Sponge::sample` with no abort, no ground challenge left waiting.
  * `absorbNonceB`, `absorbNonceW`: `Sponge::absorb_nonce` with no abort when none waits, one left waiting.
  * `nextScalarB`, `nextScalarW`: `Transcript::next_scalar` with no abort when none waits, none left waiting (the
    `within` corollary also asks the stream `Placed`, `PreBP`).
  * `grindCheckB`, `grindCheckW`: `Transcript::grind_check` with no abort when none waits, none left on zero bits
    (`within` over `PreBP` likewise).
  * `samplesB`, `samplesW`: `Transcript::samples` with no abort under `Fits` of `64 count + 160` (also over
    `hnext`, `NEXT`'s data reference), none left waiting when it sampled; heap use that budget.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.TranscriptT3
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Transcript.SamplesB
import Rv64mc.Table.BoolB1a

namespace Rv64mc.Table.BoolB1c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env)
include hd

theorem duplexB :
    DuplexB.specB env (liftProg fns) Idx.Verifier.Transcript.Sponge.Duplex Needs.Verifier.Transcript.Sponge.Duplex :=
  DuplexB.total env _ _ _ Verifier.Transcript.Sponge.Duplex.tmpl_eq Verifier.Transcript.Sponge.Duplex.wf (by decide)
    (by decide) (by decide) (by decide) (CopyUseT.memcpy env) (VecT.memset env) (HashT.keccakFT env hd)
    (RuntimeT.sliceIndexFail env)

theorem duplexW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Sponge.Duplex Needs.Verifier.Transcript.Sponge.Duplex
      (DuplexT.PreT env)
      (fun r m r' m' => DuplexB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Transcript.Duplex.Out :=
  HoldsT.within (Pre := DuplexT.PreT) (B := fun _ _ => 0) (duplexB env hd) (fun hE => duplexB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ h _ => DuplexB.preT_lower h (by omega)

theorem absorbB :
    AbsorbB.specB env (liftProg fns) Idx.Verifier.Transcript.Sponge.Absorb Needs.Verifier.Transcript.Sponge.Absorb :=
  AbsorbB.total env _ _ _ Verifier.Transcript.Sponge.Absorb.tmpl_eq Verifier.Transcript.Sponge.Absorb.wf (by decide)
    (by decide) (by decide) (duplexB env hd) (RuntimeT.panicFmt env) (RuntimeT.panicBoundsCheck env)

theorem absorbW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Sponge.Absorb Needs.Verifier.Transcript.Sponge.Absorb
      (AbsorbB.PreB env)
      (fun r m r' m' => AbsorbB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Transcript.Absorb.Out :=
  HoldsT.within (Pre := AbsorbB.PreB) (B := fun _ _ => 0) (absorbB env hd) (fun hE => absorbB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ h _ => AbsorbB.preB_lower h (by omega)

theorem sampleB :
    SampleB.specB env (liftProg fns) Idx.Verifier.Transcript.Sponge.Sample Needs.Verifier.Transcript.Sponge.Sample :=
  SampleB.total env _ _ _ Verifier.Transcript.Sponge.Sample.tmpl_eq Verifier.Transcript.Sponge.Sample.wf (by decide)
    (duplexB env hd)

theorem sampleW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Sponge.Sample Needs.Verifier.Transcript.Sponge.Sample
      (SampleT.PreT env)
      (fun r m r' m' => SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Transcript.Sample.Out :=
  HoldsT.within (Pre := SampleT.PreT) (B := fun _ _ => 0) (sampleB env hd) (fun hE => sampleB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ h _ => SampleB.preT_lower h (by omega)

theorem absorbNonceB :
    AbsorbNonceB.specB env (liftProg fns) Idx.Verifier.Transcript.Sponge.AbsorbNonce
      Needs.Verifier.Transcript.Sponge.AbsorbNonce :=
  AbsorbNonceB.total env _ _ _ Verifier.Transcript.Sponge.AbsorbNonce.tmpl_eq
    Verifier.Transcript.Sponge.AbsorbNonce.wf (by decide) (by decide) (absorbB env hd) (duplexB env hd)

theorem absorbNonceW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Sponge.AbsorbNonce Needs.Verifier.Transcript.Sponge.AbsorbNonce
      (AbsorbNonceB.PreB env)
      (fun r m r' m' => AbsorbNonceB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Transcript.AbsorbNonce.Out :=
  HoldsT.within (Pre := AbsorbNonceB.PreB) (B := fun _ _ => 0) (absorbNonceB env hd)
    (fun hE => absorbNonceB (env.lowerHeap hE) hd) fun _ _ _ _ _ h _ => AbsorbNonceB.preB_lower h (by omega)

theorem nextScalarB :
    NextScalarB.specB env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalar
      Needs.Verifier.Transcript.Transcript.NextScalar :=
  NextScalarB.total env _ _ _ Verifier.Transcript.Transcript.NextScalar.tmpl_eq
    Verifier.Transcript.Transcript.NextScalar.wf (by decide) (by decide) (TranscriptT3.nextSafe env) (absorbB env hd)

theorem nextScalarW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalar
      Needs.Verifier.Transcript.Transcript.NextScalar (NextScalarB.PreBP env)
      (fun r m r' m' => NextScalarB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      (Spec.Transcript.NextScalar.Out Layouts.ResultE.byteSize) :=
  HoldsT.within (Pre := NextScalarB.PreBP) (B := fun _ _ => 0) (NextScalarB.totalP (nextScalarB env hd))
    (fun hE => NextScalarB.totalP (nextScalarB (env.lowerHeap hE) hd))
    fun _ _ _ _ _ h _ => NextScalarB.preBP_lower h (by omega)

theorem grindCheckB :
    GrindCheckB.specB env (liftProg fns) Idx.Verifier.Transcript.Transcript.GrindCheck
      Needs.Verifier.Transcript.Transcript.GrindCheck :=
  GrindCheckB.total env _ _ _ Verifier.Transcript.Transcript.GrindCheck.tmpl_eq
    Verifier.Transcript.Transcript.GrindCheck.wf (by decide) (by decide) (TranscriptT3.nextSafe env)
    (absorbNonceB env hd)

theorem grindCheckW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.GrindCheck
      Needs.Verifier.Transcript.Transcript.GrindCheck (GrindCheckB.PreBP env)
      (fun r m r' m' => GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Transcript.GrindCheck.Out :=
  HoldsT.within (Pre := GrindCheckB.PreBP) (B := fun _ _ => 0) (GrindCheckB.totalP (grindCheckB env hd))
    (fun hE => GrindCheckB.totalP (grindCheckB (env.lowerHeap hE) hd))
    fun _ _ _ _ _ h _ => GrindCheckB.preBP_lower h (by omega)

variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem samplesB :
    SamplesB.specB env (liftProg fns) Idx.Verifier.Transcript.Transcript.Samples
      Needs.Verifier.Transcript.Transcript.Samples :=
  SamplesB.total env _ _ _ Verifier.Transcript.Transcript.Samples.tmpl_eq Verifier.Transcript.Transcript.Samples.wf
    (by decide) (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext) (BoolB1a.reserveEB env hnext)
    (RuntimeT.handleError env) (sampleB env hd)

theorem samplesW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.Samples
      Needs.Verifier.Transcript.Transcript.Samples (SamplesB.PreB env)
      (fun r m r' m' => SamplesB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SamplesB.samplesBudget r m)
      (Spec.Transcript.NextScalar.Out Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := SamplesB.PreB) (samplesB env hd hnext) (fun hE => samplesB (env.lowerHeap hE) hd hnext)
    fun _ _ _ _ _ h hE => SamplesB.preB_lower h hE

end Rv64mc.Table.BoolB1c

/-- info: 'Rv64mc.Table.BoolB1c.duplexB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.duplexB

/-- info: 'Rv64mc.Table.BoolB1c.duplexW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.duplexW

/-- info: 'Rv64mc.Table.BoolB1c.absorbB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.absorbB

/-- info: 'Rv64mc.Table.BoolB1c.absorbW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.absorbW

/-- info: 'Rv64mc.Table.BoolB1c.sampleB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.sampleB

/-- info: 'Rv64mc.Table.BoolB1c.sampleW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.sampleW

/-- info: 'Rv64mc.Table.BoolB1c.absorbNonceB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.absorbNonceB

/-- info: 'Rv64mc.Table.BoolB1c.absorbNonceW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.absorbNonceW

/-- info: 'Rv64mc.Table.BoolB1c.nextScalarB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.nextScalarB

/-- info: 'Rv64mc.Table.BoolB1c.nextScalarW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.nextScalarW

/-- info: 'Rv64mc.Table.BoolB1c.grindCheckB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.grindCheckB

/-- info: 'Rv64mc.Table.BoolB1c.grindCheckW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.grindCheckW

/-- info: 'Rv64mc.Table.BoolB1c.samplesB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.samplesB

/-- info: 'Rv64mc.Table.BoolB1c.samplesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c.samplesW
