/-
  Rv64mcFaithful.ProofF.Walk.P5Model

  **The Model's facts part P5 reads** (labels 432 to 585): the grind at the bits of a layout `build_layout` made
  (`0`) passes and keeps the transcript, and step 4's panics past the grind (`dot`'s, `table_sumcheck`'s) are
  `walkFail` disjuncts at the run's values.

  ## Main results

  * `grind_zero`, `walkFail_of_tp`, `walkFail_of_dot`, `walkFail_of_ts`
-/

import Rv64mcFaithful.ProofF.Walk.P3Model

namespace Rv64mc.ProofF.Walk.Cut

open LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckFail)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-- **The grind at zero bits passes** and keeps the transcript. -/
theorem grind_zero (t : Model.TState) : (Model.TM.grindCheck 0).run t = some ((), t) := rfl

/-- **Step 4's panic is `walkFail`'s**, at a run past step 3. -/
theorem walkFail_of_tp (h : RunB bc pi pf v) (hf : tablePhaseFail v.l v.bus v.t4) : walkFail bc pi pf :=
  .inr ⟨_, _, h.a.ann_eq, .inr ⟨_, _, h.commit, .inr ⟨_, _, h.ood, .inr ⟨_, _, h.vbb, .inl hf⟩⟩⟩⟩

/-- **`dot`'s panic** (the target's lengths differ) is `walkFail`'s, past the grind and the sample. -/
theorem walkFail_of_dot (h : RunB bc pi pf v) {tg tx : Model.TState} {xi : E}
    (hg : (Model.TM.grindCheck (bitsOf v.l)).run v.t4 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (xi, tx))
    (hd : Model.dotRust ((xiPowers v.l xi).drop (nConstraintsOf v.l)) v.bus.totals = none) :
    walkFail bc pi pf :=
  walkFail_of_tp h (.inr ⟨(), tg, hg, xi, tx, hs, .inl hd⟩)

/-- **`table_sumcheck`'s panic** is `walkFail`'s, at a run past `xi` and the target. -/
theorem walkFail_of_ts (h : RunG bc pi pf v)
    (hf : TableSumcheckFail v.l.tables v.l.tableLogHeights v.bus.forms
      ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.target v.tx) : walkFail bc pi pf :=
  walkFail_of_tp h.b (.inr ⟨(), v.tg, h.grind, v.xi, v.tx, h.sample, .inr ⟨v.target, h.dot, hf⟩⟩)

end Rv64mc.ProofF.Walk.Cut

/-- info: 'Rv64mc.ProofF.Walk.Cut.grind_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.grind_zero

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkFail_of_tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.walkFail_of_tp

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkFail_of_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.walkFail_of_dot

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkFail_of_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.walkFail_of_ts
