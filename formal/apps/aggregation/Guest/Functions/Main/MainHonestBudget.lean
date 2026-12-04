/-
  Guest.Functions.Main.MainHonestBudget

  `main`'s callees' predicates on a node's honest run, trees of honest shape where the budget needs
  them: its claim lists' digests (`clHonest`), each child's (`ccHonest`), `aggregate_claims`
  (`aggHonest`); `da_verify`'s and each `verify_sub`'s by given predicates.
-/

module

public import Guest.Functions.Main.MainGoalsHL5T
public import Guest.AcceptableChild
public import Guest.Functions.Main.MainGoalsHClT
public import Guest.Functions.Main.MainGoalsDvT
public import Guest.Functions.Main.AggAtT

/-!
# `main` on an honest run, for the budget

`mainPredsH w Pd Pvs`: `main`'s callees' predicates, of honest shape on its claim lists' digests,
each child's and `aggregate_claims`; `Pd` on `da_verify`'s, `Pvs c` on child `c`'s
`verify_sub`'s.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDT Returns)

@[expose] public section

/-- **`main`'s callees' predicates for the budget.** -/
def mainPredsH (s : NodeStatement) (w : NodeWitness) (Pd : Tree → Prop) (Pvs : ℕ → Tree → Prop) :
    MainPreds :=
  ⟨clHonest s.claims.xmss.length, clHonest s.claims.sphincs.length, Pd, aggHonest w.children.length,
    L5Hinted w (fun c => ccHonest (hKid s w c).ex (hMonoX s w c))
      (fun c => ccHonest (hKid s w c).es (hMonoS s w c)) Pvs⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

end
end LeanVM.Guest.Functions.Main
