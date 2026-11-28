/-
  Rv64mc.Table.BoolB1b3

  Wave 8's track B1b, second batch, at the image (`liftProg Gen.fns`), each over environment facts that do not read
  the heap's end, with its heap use (`HoldsT.within`, `...W`):

  * `powersB`: `powers` with no abort under `Fits` of `powBudget` (`PowersB.specB`), over `NEXT`'s data reference
    (`hnext`), the clmul table (`hd`) and `BoolB1a.allocW`.

  ## Main results

  * `powersB`, `powersW`
-/

import Rv64mc.Table.BoolB1a4
import Rv64mc.Table.BoolB1bI
import Rv64mc.Proof.Field.PowersB

namespace Rv64mc.Table.BoolB1b3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open RiscvZkvm.Rv64

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`powers` with no abort** (function 53). -/
theorem powersB (hd : FieldT.ClmulTable env) :
    PowersB.specB env (liftProg fns) Idx.Verifier.Field.Powers Needs.Verifier.Field.Powers :=
  PowersB.total env _ _ Verifier.Field.Powers.link Verifier.Field.Powers.tmpl_eq Verifier.Field.Powers.wf
    (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext) (FieldT.eMul env hd) (RuntimeT.handleError env)

theorem powersW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.Powers Needs.Verifier.Field.Powers (PowersB.PreB env)
      (fun regs m r' m' => PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PowersB.PreB) (B := PowersB.powBudget) (powersB env hnext hd)
    (fun hE => powersB (env.lowerHeap hE) hnext hd) fun _ _ _ _ _ h hE => PowersB.preB_lower h hE

end Rv64mc.Table.BoolB1b3

/-- info: 'Rv64mc.Table.BoolB1b3.powersB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.powersB

/-- info: 'Rv64mc.Table.BoolB1b3.powersW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b3.powersW
