/-
  Rv64mc.Table.BoolB2b

  `MainSpecB`'s second contracts of wave 8's track B2b (the Keccak leaves) at the image (`liftProg Gen.fns`), each
  over every `env` with environment facts that do not read the heap's end (`NEXT`'s data reference `hnext`, the
  `clmul` table `hd`, the constant tables in the static data), so that `HoldsT.within` gives each one's heap use
  (`...W`):

  * `linearTransposeB`: `linear_transpose::<E>` with no abort on a slice of `1600` elements under `Fits` of
    `ltBudget` (`LinearTransposeB.SpecB`), over `alloc`'s heap use (`BoolB1a.allocW`) and `Vec<E>::reserve`'s second
    contract (`BoolB1a.reserveEB`); `linearTransposeW` its heap use;
  * `instanceWeightsB`: `instance_weights` with no abort under `Fits` of `iwBudget` (`InstanceWeightsB.specB`), over
    the same and the bit-filtered sum's contract with no abort (`BoolB1b.eSumEmbedBitsB`); `instanceWeightsW` its
    heap use;
  * `tryFromFnLanesB`: `try_from_fn` building `verify_layer`'s lane weights with no abort on a slice of at least
    `25` elements (`TryFromFnB.SpecB`); `tryFromFnLanesW` its heap use (`NEXT` kept).

  ## Main results

  * `linearTransposeB`, `linearTransposeW`, `instanceWeightsB`, `instanceWeightsW`, `tryFromFnLanesB`,
    `tryFromFnLanesW`
-/

import Rv64mc.Table.BoolB1a
import Rv64mc.Table.VecT
import Rv64mc.Table.BoolB1b
import Rv64mc.Proof.Keccak.InstanceWeightsB
import Rv64mc.Proof.Keccak.LinearTransposeB
import Rv64mc.Proof.Keccak.TryFromFnB
import Rv64mc.Gen.Link.Core
import Rv64mc.Gen.Link.Verifier.Keccak

namespace Rv64mc.Table.BoolB2b

open MachineChecked.RiscV.Lift LeanVM.Parameters Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Keccak

variable (env : Env)

/-- **`linear_transpose` with no abort at the image** (function 36). -/
theorem linearTransposeB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
      Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
    (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
      Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
    (hrho : LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
    (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)]) :
    LinearTransposeB.SpecB env (liftProg fns) Idx.Verifier.Keccak.LinearTransposeE
      Needs.Verifier.Keccak.LinearTransposeE :=
  LinearTransposeB.total env _ _ Verifier.Keccak.LinearTransposeE.link Verifier.Keccak.LinearTransposeE.tmpl_eq
    Verifier.Keccak.LinearTransposeE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun hE => Table.VecT.memset (env.lowerHeap hE)) (BoolB1a.allocW env hnext) (BoolB1a.reserveEB env hnext)
    (fun hE => RuntimeT.panicBoundsCheck (env.lowerHeap hE)) (RuntimeT.assertFailedUsizeUsize env)
    (RuntimeT.handleError env) hpi hrhoD hrho hmagic

/-- **`linear_transpose`'s heap use**: `NEXT` at most `ltBudget` higher. -/
theorem linearTransposeW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
      Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
    (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
      Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
    (hrho : LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
    (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)]) (ws : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Keccak.LinearTransposeE Needs.Verifier.Keccak.LinearTransposeE
      (LinearTransposeB.PreB env ws)
      (fun regs m r' m' => LinearTransposeT.PostT env ws regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + LinearTransposeB.ltBudget)
      Spec.Keccak.LinearTranspose.Out :=
  LinearTransposeB.within (linearTransposeB env hnext hpi hrhoD hrho hmagic)
    (fun hE => linearTransposeB (env.lowerHeap hE) hnext hpi hrhoD hrho hmagic) ws

/-- **`instance_weights` with no abort at the image** (function 140). -/
theorem instanceWeightsB (hd : FieldT.ClmulTable env)
    (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
      Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    InstanceWeightsB.specB env (liftProg fns) Idx.Verifier.Keccak.InstanceWeights
      Needs.Verifier.Keccak.InstanceWeights :=
  InstanceWeightsB.total env _ _ _ Verifier.Keccak.InstanceWeights.tmpl_eq Verifier.Keccak.InstanceWeights.wf hemb
    (needU := Needs.Verifier.Field.E.AsMul.Mul) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needR := Needs.Alloc.Vec.VecE.Reserve)
    (needS := Needs.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun hE => FieldT.eMul (env.lowerHeap hE) hd) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)
    (BoolB1a.reserveEB env hnext) (BoolB1b.eSumEmbedBitsB env)

/-- **`instance_weights`' heap use**: `NEXT` at most `iwBudget` higher. -/
theorem instanceWeightsW (hd : FieldT.ClmulTable env)
    (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
      Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Keccak.InstanceWeights Needs.Verifier.Keccak.InstanceWeights
      (InstanceWeightsB.PreB env)
      (fun regs m r' m' => InstanceWeightsT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + InstanceWeightsB.iwBudget)
      Spec.Keccak.InstanceWeights.Out :=
  InstanceWeightsB.within (instanceWeightsB env hd hemb hnext)
    (fun hE => instanceWeightsB (env.lowerHeap hE) hd hemb hnext)

/-- **`try_from_fn` building `verify_layer`'s lane weights with no abort at the image** (function 142). -/
theorem tryFromFnLanesB (hd : FieldT.ClmulTable env)
    (hdat : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
      Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)]) :
    TryFromFnB.SpecB env (liftProg fns) Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d
      Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d :=
  TryFromFnB.total env _ _ Core.Array.TryFromFnNeverShortCircuHc949fc7d.link
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.tmpl_eq Core.Array.TryFromFnNeverShortCircuHc949fc7d.wf hdat
    (by decide) (by decide) (by decide) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env) (CopyUseT.memcpy env)

/-- **`try_from_fn`'s heap use**: `NEXT` kept. -/
theorem tryFromFnLanesW (hd : FieldT.ClmulTable env)
    (hdat : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
      Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)]) :
    HoldsT env (liftProg fns) Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d
      Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d (TryFromFnB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) TryFromFnT.OutT :=
  TryFromFnB.within (tryFromFnLanesB env hd hdat) (fun hE => tryFromFnLanesB (env.lowerHeap hE) hd hdat)

end Rv64mc.Table.BoolB2b

/-- info: 'Rv64mc.Table.BoolB2b.linearTransposeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.linearTransposeB

/-- info: 'Rv64mc.Table.BoolB2b.linearTransposeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.linearTransposeW

/-- info: 'Rv64mc.Table.BoolB2b.instanceWeightsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.instanceWeightsB

/-- info: 'Rv64mc.Table.BoolB2b.instanceWeightsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.instanceWeightsW

/-- info: 'Rv64mc.Table.BoolB2b.tryFromFnLanesB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.tryFromFnLanesB

/-- info: 'Rv64mc.Table.BoolB2b.tryFromFnLanesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.tryFromFnLanesW
