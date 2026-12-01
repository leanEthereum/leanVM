/-
  LeanVM.Guest.B1.Main.MainHonestBudget

  `main`'s callees' predicates on a node's honest run, trees of honest shape where the budget needs
  them: its claim lists' digests (`clHonest`), each child's (`ccHonest`), `aggregate_claims`
  (`aggHonest`); `da_verify`'s and each `verify_sub`'s by given predicates.
-/

module

public import LeanVM.Guest.B1.Main.MainGoalsHL5T
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.B1.Main.MainGoalsHClT
public import LeanVM.Guest.B1.Main.MainGoalsDvT
public import LeanVM.Guest.B1.Main.AggAtT

open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-!
# `main` on an honest run, for the budget

`mainPredsH w Pd Pvs`: `main`'s callees' predicates, of honest shape on its claim lists' digests,
each child's and `aggregate_claims`; `Pd` on `da_verify`'s, `Pvs c` on child `c`'s
`verify_sub`'s.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDT Returns)

@[expose] public section

/-- **`main`'s callees' predicates for the budget.** -/
def mainPredsH (s : NodeStatement) (w : NodeWitness) (Pd : Tree → Prop) (Pvs : ℕ → Tree → Prop) :
    MainPreds :=
  ⟨clHonest s.claims.xmss.length, clHonest s.claims.sphincs.length, Pd, aggHonest w.children.length,
    L5Hinted w (fun c => ccHonest (hKid s w c).ex (hMonoX s w c))
      (fun c => ccHonest (hKid s w c).es (hMonoS s w c)) Pvs⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {seed : Lanes4} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

end
end LeanVM.Guest.B1.Main
