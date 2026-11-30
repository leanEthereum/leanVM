/-
  Rv64mc.Table.BoolB2c2F

  `Form::evaluate` (146) with no abort and no ghost (`FormEvaluateBG`) at the image (`liftProg Gen.fns`), over every
  `env` with the multiplication table's fact, and its `within` corollary (heap use `0`), the contract
  `table_sumcheck` (54) names in its terminal loop.

  ## Main results

  * `formEvaluateG`, `formEvaluateGW`
-/

import Rv64mc.Table.BoolB1e
import Rv64mc.Proof.Layout.FormEvaluateBG

namespace Rv64mc.Table.BoolB2c2F

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env) (hd : FieldT.ClmulTable env)
include hd

theorem formEvaluateG :
    FormEvaluateBG.SpecG env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateBG.specG_of (BoolB1e.formEvaluateB env hd)

theorem formEvaluateGW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate Needs.Verifier.Layout.Form.Evaluate
      (FormEvaluateBG.PreG env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := FormEvaluateBG.PreG) (B := fun _ _ => 0) (formEvaluateG env hd)
    (fun hE => formEvaluateG (env.lowerHeap hE) hd)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, h, _⟩, _⟩ hE =>
      FormEvaluateBG.preG_lower h (by rw [ht]; omega) hn (by omega)

end Rv64mc.Table.BoolB2c2F

/-- info: 'Rv64mc.Table.BoolB2c2F.formEvaluateG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c2F.formEvaluateG

/-- info: 'Rv64mc.Table.BoolB2c2F.formEvaluateGW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c2F.formEvaluateGW
