/-
  Rv64mc.Table.BoolB2b

  `MainSpecB`'s second contracts of wave 8's track B2b (the Keccak leaves) at the image (`liftProg Gen.fns`), each
  over every `env` with environment facts that do not read the heap's end (`NEXT`'s data reference `hnext`, the
  `clmul` table `hd`, the constant tables in the static data), so that `HoldsT.within` gives each one's heap use
  (`...W`):

  * `linearTransposeB`: `linear_transpose::<E>` with no abort on a slice of `1600` elements under `Fits` of
    `ltBudget` (`LinearTransposeB.SpecB`), over `alloc`'s heap use (`BoolB1a.allocW`) and `Vec<E>::reserve`'s second
    contract (`BoolB1a.reserveEB`); `linearTransposeW` its heap use.

  ## Main results

  * `linearTransposeB`, `linearTransposeW`
-/

import Rv64mc.Table.BoolB1a
import Rv64mc.Table.VecT
import Rv64mc.Proof.Keccak.LinearTransposeB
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

end Rv64mc.Table.BoolB2b

/-- info: 'Rv64mc.Table.BoolB2b.linearTransposeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.linearTransposeB

/-- info: 'Rv64mc.Table.BoolB2b.linearTransposeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2b.linearTransposeW
