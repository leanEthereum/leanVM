/-
  Rv64mc.Table.BoolB2a5

  `MainSpecB`'s second contracts of wave 8's track B2a, batch 5, at the image, each over every `env` with
  environment facts that do not read the heap's end, with its `within` corollary:

  * `readOodB`, `readOodW`: `read_ood` with no abort from no ground challenge waiting, the stream `Placed` and
    `vars ≠ 0`, budget `roBudget`; unless it returns `Err`, the point of `vars` elements and no ground challenge left
    waiting.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1c
import Rv64mc.Proof.Whir.ReadOodB
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.BoolB2a5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hk : HashT.KeccakTables env)
include hnext hk

theorem readOodB : ReadOodB.specB env (liftProg fns) Idx.Verifier.ReadOod Needs.Verifier.ReadOod :=
  ReadOodB.total env _ _ _ Verifier.ReadOod.tmpl_eq Verifier.ReadOod.wf
    (needG := Needs.Verifier.Transcript.Transcript.GrindCheck) (needS := Needs.Verifier.Transcript.Transcript.Samples)
    (needN := Needs.Verifier.Transcript.Transcript.NextScalar) (by decide) (by decide) (by decide)
    (BoolB1c.grindCheckW env hk) (BoolB1c.samplesW env hk hnext) (BoolB1c.nextScalarW env hk)

theorem readOodW :
    HoldsT env (liftProg fns) Idx.Verifier.ReadOod Needs.Verifier.ReadOod (ReadOodB.PreB env)
      (fun regs m r' m' => ReadOodB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ReadOodB.roBudget regs m)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize) :=
  ReadOodB.within (readOodB env hnext hk) fun hE => readOodB (env.lowerHeap hE) hnext hk

end Rv64mc.Table.BoolB2a5

/-- info: 'Rv64mc.Table.BoolB2a5.readOodB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a5.readOodB

/-- info: 'Rv64mc.Table.BoolB2a5.readOodW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a5.readOodW
