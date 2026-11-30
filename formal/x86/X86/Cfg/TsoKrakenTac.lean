module

public import X86.Cfg.TsoKrakenSim
public meta import Lean.Elab.Tactic

/-!
# `sim_step`: the rule of `TsoKrakenSim` for the construct at the head of a simulation goal

On a goal `Sim Rm e e'` (the same code run on two memories), `sim_step` reads the head of `e` and applies its rule,
introducing the continuation's arguments. The hypotheses it uses are named: `hR` (the memory relation), `hn` (the
next instruction's continuation), `hj` (a jump's) and `hk` (a string loop's). `sim_auto` repeats it.
-/

namespace X86.Conc

open Lean Elab Tactic Meta

/-- The rule for a construct, by the head constant of the first run's effects. -/
meta def simRule (n : Name) : TacticM (Option (TSyntax `tactic)) := do
  let hR := mkIdent `hR
  let hn := mkIdent `hn
  let hk := mkIdent `hk
  if n == ``Effects.done then return some (← `(tactic| (refine sim_done $hR _ ?_; assumption)))
  if n == ``Reg.interp then
    return some (← `(tactic| (refine sim_reg ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``RegOrMem.interp then
    return some (← `(tactic| (refine sim_rm $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``Operand.interp then
    return some (← `(tactic| (refine sim_operand $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.set then
    return some (← `(tactic| (refine sim_set $hR ?_ fun _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.load then
    return some (← `(tactic| (refine sim_load $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.store then
    return some (← `(tactic| (refine sim_store $hR ?_ fun _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``RelRegOrMem.interp then
    return some (← `(tactic| (refine sim_relRm $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``AvxRegOrMem.interp then
    return some (← `(tactic| (refine sim_avxRm $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``AvxOperand.interp then
    return some (← `(tactic| (refine sim_avxOperand $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``AvxRegOrMem.interpNarrow then
    return some (← `(tactic| (refine sim_narrow $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.setAvx then
    return some (← `(tactic| (refine sim_setAvx $hR ?_ fun _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.setAvxLegacy then
    return some (← `(tactic| (refine sim_setAvxLegacy $hR ?_ fun _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.loadAvx then
    return some (← `(tactic| (refine sim_loadAvx $hR ?_ fun _ _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.storeAvx then
    return some (← `(tactic| (refine sim_storeAvx $hR ?_ fun _ _ _ ↦ ?_; assumption; try dsimp only)))
  if n == ``MachineData.repString then
    return some (← `(tactic|
      (refine sim_repString (fun _ _ _ _ _ $hk:ident ↦ ?_) ?_ $hn; rotate_left; assumption; try dsimp only)))
  if n == ``BitOffset.interp then return some (← `(tactic| (refine sim_bitOffset fun _ ↦ ?_; try dsimp only)))
  if n == ``Effects.undefined then return some (← `(tactic| (refine sim_undefined fun _ ↦ ?_; try dsimp only)))
  if n == ``ite then return some (← `(tactic| refine sim_ite (fun _ ↦ ?_) (fun _ ↦ ?_)))
  if n == ``dite then return some (← `(tactic| refine sim_dite (fun _ ↦ ?_) (fun _ ↦ ?_)))
  if n == ``Effects.unimplemented then return some (← `(tactic| exact sim_unimplemented _ _))
  if n == ``Effects.divide_error then return some (← `(tactic| exact sim_divide_error _))
  if n == ``Effects.invalid_opcode then return some (← `(tactic| exact sim_invalid_opcode _))
  if n == ``Effects.gp_unaligned then return some (← `(tactic| exact sim_gp_unaligned _ _ _))
  return none

/-- `sim_step`: the rule for the head of the goal's first run, or a continuation hypothesis at an applied local (after
splitting the conditions a state passed to it depends on). -/
elab "sim_step" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOfArity ``Sim 3 do throwError "sim_step: not a simulation goal"
  let e := tgt.getAppArgs[1]!.headBeta
  match e.getAppFn with
  | .const n _ =>
    match ← simRule n with
    | some t => evalTactic t
    | none => throwError "sim_step: no rule for {n}"
  | .fvar _ =>
    let hn := mkIdent `hn
    let hj := mkIdent `hj
    let hk := mkIdent `hk
    evalTactic (← `(tactic| first
      | (refine $hn _ _ ?_; assumption)
      | (refine $hj _ _ _ ?_; assumption)
      | (refine $hk _ _ ?_; assumption)
      | split))
  | _ => throwError "sim_step: unexpected head {e}"

/-- `sim_auto`: `sim_step` on every goal until none applies. -/
macro "sim_auto" : tactic => `(tactic| repeat' sim_step)

end X86.Conc
