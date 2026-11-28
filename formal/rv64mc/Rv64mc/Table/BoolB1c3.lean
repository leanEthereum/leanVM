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
  * `memcmpW`: `memcmp` (no abort, `RuntimeT.memcmp`) with `NEXT` kept, from both buffers `Placed`.
  * `merkleB`, `merkleW`: `Transcript::merkle` with no abort where the root is `Placed` and the heap holds
    `merkleBudget` (`q (32 w + 32) + 16 q + 7`), also over `log2_strict`'s tables (`hdat`); heap use that budget
    (`within` over `PreBP`: the stream and the queries `Placed` besides).
  * `shuntScalarsB`, `shuntScalarsW`: the `GenericShunt` over `verify_gkr_grand_products`' `next_scalars` closure
    (171) with no abort when no ground challenge waits, the stream `Placed`, the size word owned and `Fits` of
    `next_scalars`' budget at `1 << size`; heap use that budget.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1c
import Rv64mc.Table.BoolB1c2
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Transcript.NextScalarsB
import Rv64mc.Proof.Transcript.MerkleB
import Rv64mc.Proof.Bus.ShuntScalarsB
import Rv64mc.Gen.Link.Core
import Rv64mc.Gen.Link.Verifier.Transcript

namespace Rv64mc.Table.BoolB1c3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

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

omit hd hnext in
theorem memcmpW :
    HoldsT env (liftProg fns) Idx.Memcmp Needs.Memcmp (Runtime.MemcmpB.PreBP env)
      (fun r m r' m' => Spec.Runtime.CmpPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := Runtime.MemcmpB.PreBP) (B := fun _ _ => 0)
    (Runtime.MemcmpB.totalP (RuntimeT.memcmp env))
    (fun hE => Runtime.MemcmpB.totalP (RuntimeT.memcmp (env.lowerHeap hE)))
    fun _ _ _ _ _ h _ => Runtime.MemcmpB.preBP_lower h (by omega)

theorem merkleB
    (hdat : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link)) :
    MerkleB.specB env (liftProg fns) Idx.Verifier.Transcript.Transcript.Merkle
      Needs.Verifier.Transcript.Transcript.Merkle :=
  MerkleB.total env _ _ _ Verifier.Transcript.Transcript.Merkle.tmpl_eq Verifier.Transcript.Transcript.Merkle.wf hdat
    (needR := Needs.Verifier.Merkle.MerklePath.Root) (needC := Needs.Memcmp)
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (by decide) (by decide) (by decide) (by decide)
    (BoolB1c2.rootW env hd hnext) (memcmpW env) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)

theorem merkleW
    (hdat : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link)) :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.Merkle
      Needs.Verifier.Transcript.Transcript.Merkle (MerkleB.PreBP env)
      (fun r m r' m' => Transcript.MerkleT.PostT env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MerkleB.merkleBudget r m)
      Spec.Transcript.Merkle.Out :=
  HoldsT.within (Pre := MerkleB.PreBP) (MerkleB.totalP (merkleB env hd hnext hdat))
    (fun hE => MerkleB.totalP (merkleB (env.lowerHeap hE) hd hnext hdat))
    fun _ _ _ _ _ h hE => MerkleB.preBP_lower h hE

theorem shuntScalarsB :
    Bus.ShuntScalarsB.specB env (liftProg fns)
      Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next :=
  Bus.ShuntScalarsB.total env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.wf (by decide)
    (nextScalarsB env hd hnext)

theorem shuntScalarsW :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Bus.ShuntScalarsB.PreB env)
      (fun r m r' m' => Bus.ShuntScalarsB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Bus.ShuntScalarsB.shuntBudget r m)
      Bus.ShuntScalarsT.OutT :=
  HoldsT.within (Pre := Bus.ShuntScalarsB.PreB) (shuntScalarsB env hd hnext)
    (fun hE => shuntScalarsB (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => Bus.ShuntScalarsB.preB_lower h hE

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

/-- info: 'Rv64mc.Table.BoolB1c3.memcmpW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.memcmpW

/-- info: 'Rv64mc.Table.BoolB1c3.merkleB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.merkleB

/-- info: 'Rv64mc.Table.BoolB1c3.merkleW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.merkleW

/-- info: 'Rv64mc.Table.BoolB1c3.shuntScalarsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.shuntScalarsB

/-- info: 'Rv64mc.Table.BoolB1c3.shuntScalarsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c3.shuntScalarsW
