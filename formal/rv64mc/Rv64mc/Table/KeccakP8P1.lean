/-
  Rv64mc.Table.KeccakP8P1

  `linear_transpose::<E>` at the image over `memset`'s corrected contract `MemsetSpecO` (`Table/RuntimeP8P1.memset`,
  from its re-proof `Proof/Keccak/LinearTransposeO.lean`) and `Vec<E>::reserve` proved (`Table/AllocP8P1.reserveE`).
  It replaces `Table/Keccak.linearTranspose`, whose hypothesis `MemsetSpec` is false of the template. Left: `alloc`'s
  two facts about the image (`hnext`, `hend`) and the image's pi, rho and magic tables (`hpi`, `hrho`, `hmagic`), as
  before.

  ## Main results

  * `linearTranspose`
-/

import Rv64mc.Table.Keccak
import Rv64mc.Table.AllocP8P1
import Rv64mc.Proof.Keccak.LinearTransposeO

namespace Rv64mc.Table.KeccakP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime

variable (env : Env)

/-- **`linear_transpose::<E>` at the image** (function 36), over `MemsetSpecO`. -/
theorem linearTranspose
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64)
    (hpi : DataRef.Words env Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4
      Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)
    (hrho : Proof.Keccak.LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
    (hmagic : DataRef.Words env Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words) :
    Spec.Keccak.LinearTranspose.spec env (liftProg fns) Idx.Verifier.Keccak.LinearTransposeE
      Table.Keccak.linearTransposeNeed :=
  Proof.Keccak.LinearTransposeO.ok env _ Idx.Verifier.Keccak.LinearTransposeE _ Verifier.Keccak.LinearTransposeE.tmpl_eq
    Verifier.Keccak.LinearTransposeE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeP8P1.memset env) (Runtime.alloc env hnext hend) (AllocP8P1.reserveE env hnext hend)
    (Runtime.panicBoundsCheck env) (Runtime.assertFailedUsizeUsize env) (Runtime.handleError env) hpi hrho hmagic

end Rv64mc.Table.KeccakP8P1

/-- info: 'Rv64mc.Table.KeccakP8P1.linearTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P1.linearTranspose
