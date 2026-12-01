/-
  Rv64mc.Proof.Layout.FormEvaluateBG

  `Form::evaluate` (146) with no abort and no ghost: `FormEvaluateB.EvalB` is a family over the terms `ts` and the
  column `cs`, which a caller's run cannot name (`rv_autoT … using` skips a contract with uninstantiated ghosts). Here
  the precondition is that some `ts`, `cs` satisfy `FormEvaluateB.PreB` (`PreG`, sealed so the executor keeps it
  whole), and the postcondition is `True`: `table_sumcheck` (54) needs no value. Proved from `EvalB` by
  `HoldsT.exists_ghost`. `preG_lower` is the precondition at a lower heap end, which `HoldsT.within` takes.

  ## Main definitions

  * `PreG`, `SpecG`

  ## Main results

  * `preG_iff`, `specG_of`, `preG_lower`
-/

import Rv64mc.Proof.Layout.FormEvaluateB
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Layout.FormEvaluateBG

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The precondition**: some terms and column satisfy `FormEvaluateB.PreB`. -/
@[irreducible] def PreG (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ ts cs, FormEvaluateB.PreB env ts cs regs m

theorem preG_iff {env : Env} {regs : Reg → Word} {m : MachineState} :
    PreG env regs m ↔ ∃ ts cs, FormEvaluateB.PreB env ts cs regs m := by
  unfold PreG; exact Iff.rfl

/-- **`Form::evaluate` with no abort and no ghost.** -/
def SpecG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreG env) (fun _ _ _ _ => True)

theorem specG_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FormEvaluateB.EvalB env p i need) :
    SpecG env p i need := by
  have hg := HoldsT.exists_ghost (env := env) (p := p) (f := i) (need := need)
    (P := fun (g : List (List Word × Model.Limbs) × List Model.Limbs) => FormEvaluateB.PreB env g.1 g.2)
    (R := fun g => FormEvaluateW.PostF g.1 g.2) (Out := fun _ _ _ => False) (Stop := fun _ _ _ _ => False)
    fun g => h g.1 g.2
  refine Isa.TContract.mono hg (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hX, hal⟩, hw⟩ => ?_) ?_ fun _ _ _ _ _ _ _ h => h
  · obtain ⟨ts, cs, hP⟩ := preG_iff.1 hX
    exact ⟨⟨he, hs, hst, hn, ⟨(ts, cs), hP⟩, hal⟩, hw⟩
  · intro _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, _⟩, hc⟩
    exact ⟨⟨ha, hf, hs, trivial⟩, hc⟩

/-- `PreG` at a heap end no lower than `NEXT` (`FormEvaluateB.preB_lower`). -/
theorem preG_lower {env : Env} {regs : Reg → Word} {m : MachineState} {hE : Word} (h : PreG env regs m)
    (hlim : env.stackLimit.toNat ≤ (regs .x2).toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : PreG (env.lowerHeap hE) regs m := by
  obtain ⟨ts, cs, hP⟩ := preG_iff.1 h
  exact preG_iff.2 ⟨ts, cs, FormEvaluateB.preB_lower hP hlim hn hle⟩

end Rv64mc.Proof.Layout.FormEvaluateBG

/-- info: 'Rv64mc.Proof.Layout.FormEvaluateBG.specG_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FormEvaluateBG.specG_of
