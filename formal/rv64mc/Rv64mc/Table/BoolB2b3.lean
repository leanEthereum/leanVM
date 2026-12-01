/-
  Rv64mc.Table.BoolB2b3

  Wave 8's track B2b, third batch, at the image (`liftProg Gen.fns`): `keccak::open` (function 139) never aborts
  (`OpenB.specB`), over the clmul table (`hd`), `keccak_f`'s tables (`hk`), `NEXT`'s data reference (`hnext`) and the
  two static words its callees read (`hdiv`, `Scaled::new`'s divisor; `hfe`, `from_elem`'s bound), with its callees'
  second contracts and heap use (`BoolB1a3.fromElemOptionEW`, `BoolB1c4.sumcheckW`, `BoolB1bI.eqKernelW`) and the
  total contracts of those that do not abort (`memset`, `E::mul`, `memcpy`); `openW` with its heap use `opBudget`.

  ## Main results

  * `openB`, `openW`
-/

import Rv64mc.Table.BoolB1c4
import Rv64mc.Table.BoolB1bI
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Keccak.OpenB
import Rv64mc.Gen.Link.Verifier.Keccak

namespace Rv64mc.Table.BoolB2b3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
include hnext hd hk hdiv hfe

/-- **`keccak::open` with no abort** (function 139). -/
theorem openB : OpenB.specB env (liftProg fns) Idx.Verifier.Keccak.Open Needs.Verifier.Keccak.Open :=
  OpenB.totalB env _ _ _ Verifier.Keccak.Open.tmpl_eq Verifier.Keccak.Open.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a3.fromElemOptionEW env hnext hfe) (BoolB1c4.sumcheckW env hk hnext hd) (RuntimeT.sliceIndexFail env)
    (BoolB1bI.eqKernelW env hnext hdiv hd) (RuntimeT.memset env) (RuntimeT.panicBoundsCheck env)
    (FieldT.eMul env hd) (CopyUseT.memcpy env)

theorem openW :
    HoldsT env (liftProg fns) Idx.Verifier.Keccak.Open Needs.Verifier.Keccak.Open (OpenB.PreB env)
      (fun regs m r' m' => OpenB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + OpenB.opBudget regs m) OpenT.Out :=
  OpenB.within (openB env hnext hd hk hdiv hfe) fun hE => openB (env.lowerHeap hE) hnext hd hk hdiv hfe

end Rv64mc.Table.BoolB2b3

/-- info: 'Rv64mc.Table.BoolB2b3.openB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b3.openB

/-- info: 'Rv64mc.Table.BoolB2b3.openW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b3.openW
