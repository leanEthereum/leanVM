/-
  Rv64mcFaithful.ProofF.Field.ScaledMul

  **`<verifier::field::Scaled>::mul` meets `ScaledMulC`** over any program holding its template, and at the faithful
  image (`total_image`), with no hypothesis.

  The image is one straight line of 290 instructions: the 22 indices and their bounds checks, the 44 loads, the XOR
  tree, no call reached. One executor run leaves: the 22 failed bounds checks, dead because the table has at least
  `1408` entries and every index is below (`dead`, `dead_close`); each load's window and alignment (`win0`, `al0`,
  `win8`, `al8`); the frame; and the two limbs, where each load is read from the slice through the prologue's stores
  (`ld0`, `ld8`), its index named as a number (`tn_*`), and the Model unrolled (`scaledMul_unfold`), closed by
  `ac_rfl`.

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Field.ScaledMul.Blocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Verifier.Field
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.ScaledMul

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Field.Scaled.Mul (Link tmpl)

/-- An index word below `1408`. -/
local macro "idx_bnd" : tactic => `(tactic| first
  | with_reducible exact bnd_low _
  | with_reducible exact bnd_mid _ _ _ (by decide) (by decide)
  | with_reducible exact bnd_top _ _ (by decide)
  | with_reducible exact bnd_low11 _ _ (by decide))

open Lean Meta Elab Tactic in
/-- A failed bounds check (`BitVec.ofNat 64 n ≤ v` in the context) closed by `dead`, leaving `v`'s bound. -/
local elab "dead_close" : tactic => withMainContext do
  let h9 := (← getLocalDeclFromUserName `hpre_9).toExpr
  let hb := (← getLocalDeclFromUserName `hb).toExpr
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``LE.le 4 && (t.getArg! 2).isAppOf ``BitVec.ofNat do continue
    let some g ← (← getMainGoal).exfalso |> observing? | continue
    let some gs ← observing? (do g.apply (← mkAppM ``dead #[h9, hb, d.toExpr])) | continue
    replaceMainGoal gs
    return
  throwError "dead_close: no failed bounds check"

-- one executor run over 290 instructions, 44 loads read back through the prologue's stores
set_option maxHeartbeats 320000 in
set_option rv_sym.heap true in
/-- **`Scaled::mul` meets `ScaledMulC`**, with its 112 bytes of frame. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hn : 112 ≤ need) : ScaledMulC env p i need := by
  intro tabs
  rv_autoTH hp
  all_goals rw [hpre_2] at hpre_8
  all_goals have hs : ESliceH env top (regs .x10) (BitVec.ofNat 64 tabs.length) tabs m :=
    ⟨rfl, ⟨hpre_6, hpre_7⟩, hpre_8⟩
  all_goals have hb : tabs.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_left _ _)) hs.bound
  all_goals try first
    | (dead_close; idx_bnd)
    | with_reducible exact win0 hs (Nat.lt_of_lt_of_le (by idx_bnd) hpre_9)
    | with_reducible exact win8 hs (Nat.lt_of_lt_of_le (by idx_bnd) hpre_9)
    | with_reducible exact al0 hs (Nat.lt_of_lt_of_le (by idx_bnd) hpre_9)
    | with_reducible exact al8 hs (Nat.lt_of_lt_of_le (by idx_bnd) hpre_9)
  · show FrameW _ _ _
    rv_frameTH
  all_goals
    rw [scaledMul_unfold]
    simp only [Model.eAdd, Model.eZero, look_eq]
  all_goals
    repeat (first | rw [ld8 hs ?_ ?_] | rw [ld0 hs ?_ ?_])
    all_goals try first
      | rv_frameTH
      | exact Nat.lt_of_lt_of_le (by idx_bnd) hpre_9
  all_goals
    simp (disch := decide) only [tn_low, tn_mid, tn_top, tn_low11, Nat.zero_add, BitVec.ushiftRight_zero,
      BitVec.zero_xor, Model.eZero, Nat.reduceMul, Nat.reduceSub]
    ac_rfl
open MachineChecked.RiscV.Lift in
/-- **`Scaled::mul` of the faithful image meets `ScaledMulC`**, for every `need` at least its own (`GenF.Needs`'
112). -/
theorem total_image (env : EnvH) {need : Nat} (hn : 112 ≤ need) :
    ScaledMulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Scaled.Mul need :=
  total GenF.Verifier.Field.Scaled.Mul.tmpl_eq hn

end Rv64mc.ProofF.Field.ScaledMul

/-- info: 'Rv64mc.ProofF.Field.ScaledMul.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.ScaledMul.total_image

/-- info: 'Rv64mc.ProofF.Field.ScaledMul.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.ScaledMul.total
