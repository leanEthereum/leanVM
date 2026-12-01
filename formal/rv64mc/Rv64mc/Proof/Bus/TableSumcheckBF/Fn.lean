/-
  Rv64mc.Proof.Bus.TableSumcheckBF.Fn

  `table_sumcheck`'s (index 54) functional total contract with its rows' inner buffers fresh (`FnTF`), a second
  functional contract beside `TableSumcheckW.FnTB`: under both preconditions (the no-abort `TableSumcheckB.PreB` and
  the functional `TableSumcheckW.PreB`), both postconditions (`BF.PostF`: no abort's, the rows' shape and
  `RowsFresh`; `TableSumcheckW.PostF`: the mirror's rows, two-sided). `walk` (42) reads the rows after pushing the
  column claims into a buffer allocated before the call, which `RowsFresh` keeps apart from them. From `BF.specF` and
  `FnTB` by `HoldsT.and_both` (`fnTF_of`).

  ## Main definitions

  * `FnTF`

  ## Main results

  * `fnTF_of`
-/

import Rv64mc.Proof.Bus.TableSumcheckBF.Total
import Rv64mc.Proof.Bus.TableSumcheckW.FDefs

namespace Rv64mc.Proof.Bus.TableSumcheckB.BF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **`table_sumcheck`'s functional total contract with its rows' inner buffers fresh.** -/
def FnTF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    HoldsT env p i need
      (fun regs m => TableSumcheckB.PreB env regs m ∧
        TableSumcheckW.PreB env tables heights forms cps fps eqp target t regs m)
      (fun regs m r' m' => PostF env regs m r' m' ∧
        TableSumcheckW.PostF env tables heights forms cps fps eqp target t regs m r' m')
      TableSumcheckT.Out

/-- **`FnTF` from the fifth no-abort contract and the corrected functional one.** -/
theorem fnTF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : specF env p i need)
    (hF : TableSumcheckW.FnTB env p i need) : FnTF env p i need :=
  fun tables heights forms cps fps eqp target t => hB.and_both (hF tables heights forms cps fps eqp target t)

end Rv64mc.Proof.Bus.TableSumcheckB.BF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.BF.fnTF_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.BF.fnTF_of
