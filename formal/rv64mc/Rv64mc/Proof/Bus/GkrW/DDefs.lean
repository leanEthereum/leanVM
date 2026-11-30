/-
  Rv64mc.Proof.Bus.GkrW.DDefs

  The state of `verify_gkr_grand_products` with values at the end of collecting a layer's children (instruction 202,
  pc 404), where the children's part (which ends in it) and the products' part (which starts from it) meet.

  `DInvF`: `GkrT.DInv` with `k` children collected and the grind slot `sp + 0x38` still `0`; then either the
  collecting ended on the range (`k = 3`), the residual `sp + 0xf8`'s first word `Ok`'s niche, with the combiner,
  the claim, the challenges, the three children's contents and the transcript, `G` the rest of the run from the
  products' check on (`afterChildren`); or a child failed, the residual's first word not the niche, and the mirror
  fails (`G = none`).

  ## Main definitions

  * `DInvF`
-/

import Rv64mc.Proof.Bus.GkrW.Layer
import Rv64mc.Proof.Bus.GkrT.Children
import Rv64mc.Proof.Multilinear.ShuntEvalW.Defs

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime

/-- **The children collected, with values** (instruction 202): `GkrT.DInv` with `k` children, the grind slot
    `sp + 0x38` still `0`, and either

    * `k = 3`, the residual's first word (`sp + 0xf8`) `Ok`'s niche `usize::MAX`; the combiner `cb` (its limbs at
      `sp + 0x50` and in `x22`), the claim `cl` (its limbs at `sp + 0x48`, `sp + 0x40`), the challenges `x` (pointer
      `x21`, length `x25`), the three children's contents `cs` (the header at `q + 24 j` holding the `j`th, `ESl`,
      `q` the buffer's pointer at `sp + 0xe8`), the transcript at `tj` (`TrW`), and `G` the rest of the run from
      the products' check on (`afterChildren`), the count root in `(x27, x26)` (`cntR`); or
    * the residual's first word not the niche (a child's `next_scalars` failed) and `G = none`. -/
def DInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ k, GkrT.DInv env ret top regs m layer k R M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    ((k = 3 ∧ M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64 ∧
      ∃ cb cl x cs tj, G t regs = finR (cntR R) (RestL layer.toNat (afterChildren layer.toNat cb cl x cs) tj) ∧
        TrW env t regs M tj ∧ cs.length = 3 ∧
        (∀ j (h : j < cs.length), Multilinear.ShuntEvalW.ESl env M
          (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (24 * j)) cs[j]) ∧
        M.getMem (top + 18446744073709551280#64) = (Model.limbs cb).1 ∧ R .x22 = (Model.limbs cb).2 ∧
        M.getMem (top + 18446744073709551272#64) = (Model.limbs cl).1 ∧
        M.getMem (top + 18446744073709551264#64) = (Model.limbs cl).2 ∧
        SliceArgs EListAt M (R .x21) (R .x25) (x.map Model.limbs)) ∨
      (M.getMem (top + 18446744073709551448#64) ≠ 18446744073709551615#64 ∧ G t regs = none))

end Rv64mc.Proof.Bus.GkrW
