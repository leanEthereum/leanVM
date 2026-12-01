/-
  Rv64mc.Table.BoolB2b2

  Wave 8's track B2b, second batch, at the image (`liftProg Gen.fns`): `Transcript::next_scalars` returns exactly
  `count` elements on `Ok`, carried up from `next`'s error word.

  * `nextE`: `Transcript::next` with its error word `2` after a tag not `0` (`NextErrB.specE`).
  * `nextScalarE`: `Transcript::next_scalar` with no abort and that error word in its slot (`NextScalarEB.specE`),
    over `keccak_f`'s tables (`hd`).
  * `scalarsIterE`, `scalarsIterWE`: `next_scalars`' iterator with no abort and its exit, a `None` with an exhausted
    range or the residual `2` (`ScalarsIterEB.specE`); with its heap use `0`.
  * `nextScalarsE`, `nextScalarsWE`: `Transcript::next_scalars` with no abort and an `Ok` vector of exactly `count`
    elements (`NextScalarsEB.specE`), also over `NEXT`'s data reference (`hnext`); with its heap use `nsBudget`.

  ## Main results

  * `nextE`, `nextScalarE`, `scalarsIterE`, `scalarsIterWE`, `nextScalarsE`, `nextScalarsWE`
-/

import Rv64mc.Table.BoolB1c3
import Rv64mc.Proof.Transcript.NextScalarsEB

namespace Rv64mc.Table.BoolB2b2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env)

/-- **`Transcript::next` with its error word** (function 211's callee `next`). -/
theorem nextE :
    NextErrB.specE env (liftProg fns) Idx.Verifier.Transcript.Transcript.Next
      Needs.Verifier.Transcript.Transcript.Next :=
  NextErrB.totalE env _ _ _ Verifier.Transcript.Transcript.Next.tmpl_eq _

variable (hd : HashT.KeccakTables env)
include hd

/-- **`Transcript::next_scalar` with no abort and its error word.** -/
theorem nextScalarE :
    NextScalarEB.specE env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalar
      Needs.Verifier.Transcript.Transcript.NextScalar :=
  NextScalarEB.totalE env _ _ _ Verifier.Transcript.Transcript.NextScalar.tmpl_eq
    Verifier.Transcript.Transcript.NextScalar.wf (by decide) (by decide) (nextE env) (BoolB1c.absorbB env hd)

/-- **`next_scalars`' iterator with no abort and its exit.** -/
theorem scalarsIterE :
    ScalarsIterEB.specE env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next :=
  ScalarsIterEB.totalE env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next.wf (by decide) (nextScalarE env hd)

theorem scalarsIterWE :
    NextScalarsEB.IterWE env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next :=
  HoldsT.within (Pre := fun e regs m => ScalarsIterEB.PreE e regs m ∧
      TranscriptOkB.StreamPlaced e m (m.getMem (regs .x11))) (B := fun _ _ => 0)
    (ScalarsIterEB.totalPE (scalarsIterE env hd)) (fun hE => ScalarsIterEB.totalPE (scalarsIterE (env.lowerHeap hE) hd))
    fun _ _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨⟨hP, hA⟩, hsp⟩, hal⟩, hW⟩ _ =>
      have h := ScalarsIterB.preBP_lower ⟨⟨he, hs, hst, hn, ⟨hP, hsp⟩, hal⟩, hW⟩ (by omega)
      ⟨⟨h.1, hA⟩, h.2⟩

variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`Transcript::next_scalars` with no abort and an `Ok` vector of `count` elements** (function 44). -/
theorem nextScalarsE :
    NextScalarsEB.specE env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  NextScalarsEB.totalE env _ _ _ Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (scalarsIterWE env hd) (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (RuntimeT.handleError env)

theorem nextScalarsWE :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars (NextScalarsB.PreB env)
      (fun r m r' m' => NextScalarsEB.PostE env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + NextScalarsB.nsBudget r m)
      (Spec.Transcript.NextScalar.Out Layouts.ResultVecE.byteSize) :=
  HoldsT.within (Pre := NextScalarsB.PreB) (nextScalarsE env hd hnext)
    (fun hE => nextScalarsE (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => NextScalarsB.preB_lower h hE

end Rv64mc.Table.BoolB2b2

/-- info: 'Rv64mc.Table.BoolB2b2.nextE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b2.nextE

/-- info: 'Rv64mc.Table.BoolB2b2.nextScalarE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b2.nextScalarE

/-- info: 'Rv64mc.Table.BoolB2b2.scalarsIterE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b2.scalarsIterE

/-- info: 'Rv64mc.Table.BoolB2b2.scalarsIterWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b2.scalarsIterWE

/-- info: 'Rv64mc.Table.BoolB2b2.nextScalarsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b2.nextScalarsE

/-- info: 'Rv64mc.Table.BoolB2b2.nextScalarsWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b2.nextScalarsWE
