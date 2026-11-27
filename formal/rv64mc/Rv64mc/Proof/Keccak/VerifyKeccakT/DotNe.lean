/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.DotNe

  `dot`'s third total contract: on slices of different lengths (`a1 ≠ a3`) it never returns, ending the run through
  `assert_failed` with `a0 = 2`, whatever the slices' pointers. `verify_keccak` calls `dot` with a vector's
  elements of which only the length is known when it is empty; there `DotOwnT.specT` cannot be used.

  ## Main definitions

  * `NeSpecT`

  ## Main results

  * `neT`
-/

import Rv64mc.Proof.Multilinear.DotT

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Multilinear.Dot (Link tmpl)

/-- **`dot` on slices of different lengths**: it ends the run with `a0 = 2`. -/
def NeSpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs _ => regs .x13 ≠ regs .x11) (fun _ _ _ _ => False) (Stop := AbortStop)

/-- **`dot` aborts on slices of different lengths.** -/
theorem neT (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF : Nat} (hnF : 64 + needF ≤ need) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    NeSpecT env p i need := by
  rv_autoT hp stop [16] with [hL] using [hfail]
  exact absurd hc.symm hpre_6

end Rv64mc.Proof.Keccak.VerifyKeccakT
