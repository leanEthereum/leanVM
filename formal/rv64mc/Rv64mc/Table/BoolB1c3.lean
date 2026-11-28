/-
  Rv64mc.Table.BoolB1c3

  `MainSpecB`'s second contracts of wave 8's track B1c, batch 2, at the image (`liftProg Gen.fns`), each over every
  `env` with `keccak_f`'s tables (`HashT.KeccakTables`) and, where it allocates, `NEXT`'s data reference (`hnext`),
  none reading the heap's end, and each with its `within` corollary (`HoldsT.within`), what a caller's heap
  accounting reads:

  * `scalarsIterB`, `scalarsIterW`: `next_scalars`' iterator (`GenericShunt<Map<Range<usize>, _>, _>::next`, 212)
    with no abort when no ground challenge waits, none left waiting; `NEXT` kept (`within` over `PreBP`, the stream
    `Placed` besides).
  * `nextScalarsB`, `nextScalarsW`: `Transcript::next_scalars` with no abort when none waits, the stream `Placed`
    and `Fits` of `nsBudget` (`71 + (48 count + 151) count`); heap use that budget.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1c
import Rv64mc.Proof.Transcript.NextScalarsB
import Rv64mc.Gen.Link.Core

namespace Rv64mc.Table.BoolB1c3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env)
include hd

theorem scalarsIterB :
    ScalarsIterB.specB env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next :=
  ScalarsIterB.total env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next.wf (by decide)
    (BoolB1c.nextScalarB env hd)

theorem scalarsIterW :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next (ScalarsIterB.PreBP env)
      (fun r m r' m' => ScalarsIterB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Transcript.ScalarsIter.Out :=
  HoldsT.within (Pre := ScalarsIterB.PreBP) (B := fun _ _ => 0) (ScalarsIterB.totalP (scalarsIterB env hd))
    (fun hE => ScalarsIterB.totalP (scalarsIterB (env.lowerHeap hE) hd))
    fun _ _ _ _ _ h _ => ScalarsIterB.preBP_lower h (by omega)

variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem nextScalarsB :
    NextScalarsB.specB env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  NextScalarsB.total env _ _ _ Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (scalarsIterW env hd) (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (RuntimeT.handleError env)

theorem nextScalarsW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars (NextScalarsB.PreB env)
      (fun r m r' m' => NextScalarsB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + NextScalarsB.nsBudget r m)
      (Spec.Transcript.NextScalar.Out Layouts.ResultVecE.byteSize) :=
  HoldsT.within (Pre := NextScalarsB.PreB) (nextScalarsB env hd hnext)
    (fun hE => nextScalarsB (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => NextScalarsB.preB_lower h hE

end Rv64mc.Table.BoolB1c3

/-- info: 'Rv64mc.Table.BoolB1c3.scalarsIterB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.scalarsIterB

/-- info: 'Rv64mc.Table.BoolB1c3.scalarsIterW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.scalarsIterW

/-- info: 'Rv64mc.Table.BoolB1c3.nextScalarsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.nextScalarsB

/-- info: 'Rv64mc.Table.BoolB1c3.nextScalarsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.nextScalarsW
