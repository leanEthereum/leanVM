/-
  Rv64mc.Table.KeccakP8P2i

  The Keccak GKR leaves of wave 8 track P2i at the image (`liftProg Gen.fns`): `instance_weights`' functional total
  contract (`InstanceWeightsW.FnT`) at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' theorems (`FieldT.eMul`, `RuntimeT.alloc`, `RuntimeT.handleError`, `AllocT.reserveE`, and the bit-filtered
  sum's functional contract `FieldP8P3.eSumEmbedBitsF`), and the windowed partial contract from it. Left as
  hypotheses: the table `RMFE_EMBED` in the static data (`DataRef.InData`), `clmul_low`'s constant table
  (`FieldT.ClmulTable`) and the allocator's two facts, all environment facts.

  ## Main results

  * `instanceWeightsF`, `instanceWeightsW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Table.AllocT
import Rv64mc.Table.FieldP8P3
import Rv64mc.Proof.Keccak.InstanceWeightsW
import Rv64mc.Gen.Link.Verifier.Keccak

namespace Rv64mc.Table.KeccakP8P2i

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Keccak

variable (env : Env)

/-- `instance_weights` computes `Model.instanceWeightsRust`. -/
theorem instanceWeightsF (hd : FieldT.ClmulTable env)
    (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
      Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    InstanceWeightsW.FnT env (liftProg fns) Idx.Verifier.Keccak.InstanceWeights
      Needs.Verifier.Keccak.InstanceWeights :=
  InstanceWeightsW.total env _ _ _ Verifier.Keccak.InstanceWeights.tmpl_eq Verifier.Keccak.InstanceWeights.wf hemb
    (needU := Needs.Verifier.Field.E.AsMul.Mul) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needR := Needs.Alloc.Vec.VecE.Reserve)
    (needS := Needs.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (FieldP8P3.eSumEmbedBitsF env)

/-- **`Spec.Keccak.InstanceWeights`' contract, windowed, under the safety precondition.** -/
theorem instanceWeightsW (hd : FieldT.ClmulTable env)
    (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
      Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    InstanceWeightsW.specW env (liftProg fns) Idx.Verifier.Keccak.InstanceWeights
      Needs.Verifier.Keccak.InstanceWeights :=
  InstanceWeightsW.ofT (instanceWeightsF env hd hemb hnext hend)

end Rv64mc.Table.KeccakP8P2i

/-- info: 'Rv64mc.Table.KeccakP8P2i.instanceWeightsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2i.instanceWeightsF

/-- info: 'Rv64mc.Table.KeccakP8P2i.instanceWeightsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2i.instanceWeightsW
