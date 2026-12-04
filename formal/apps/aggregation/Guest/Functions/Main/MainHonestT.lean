/-
  Guest.Functions.Main.MainHonestT

  The predicates on `main`'s callees' trees on a node's honest run.
-/

module

public import Guest.AcceptableChild
public import Guest.Data.NameStrings
public import Guest.Functions.Main.MainAt
public import Guest.Functions.Main.MainHonestFit
public import Guest.Functions.Main.MainGoalsF
public import Guest.Functions.Main.MainGoalsG
public import Guest.Functions.Main.MainGoalsHL5

/-!
# `main` on an honest run, its callees discharged

`log2_of_length`: a bytecode of `2^23` words has log `23`. `freshShaped_of`: the children's fresh
claims have `23` coordinates. `VerifySubGoals`: each child's `verify_sub` call complete at the words
`main`'s children's loop passes it.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest.Functions (LowDef DisjL Within)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

theorem log2_of_length (hbl : bytecode.length = 2 ^ 23) : Nat.log2 bytecode.length = 23 := by
  rw [hbl]; exact Nat.log2_two_pow

/-- **The children's fresh claims have `23` coordinates** (`kid_shapes`). -/
theorem freshShaped_of (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w) :
    FreshShaped w := fun c hc => (kid_shapes hbl hr c hc).1

/-- **Each child's `verify_sub` on the honest run**, at the words `main`'s children's loop passes
it (the function level's `verify_sub` completeness, per honest child). -/
def VerifySubGoals (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256)
    (s : NodeStatement) (w : NodeWitness) : Prop :=
  ∀ c (hc : c < w.children.length), CompleteAtD fs cert 20 fn_idx% «verify_sub» (hLmain fs fp iv s w)
    [(digestHalves (statementDigest iv w.children[c].statement)).1,
      (digestHalves (statementDigest iv w.children[c].statement)).2,
      (digestHalves iv).1, (digestHalves iv).2, (hm fs fp iv s w).et,
      (hm fs fp iv s w).a400 * gen ^ (24 * c)] (Returns [])

end
end LeanVM.Guest.Functions.Main
/-!
# The predicates on `main`'s callees' trees

`MainPreds`: the predicates on `main`'s claim lists' digests, `da_verify`'s, `aggregate_claims`'
and the children's loop's trees. `mTs m p`: those predicates aligned with `mKids`, none on the
others'.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within Kid CompleteAtD CompleteAtDT KidsDT Returns)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The predicates on `main`'s callees' trees**: on its claim lists' digests (`Px`, `Ps`),
`da_verify`'s (`Pd`), `aggregate_claims`' (`Pa`), the children's loop's (`T5`). -/
structure MainPreds where
  Px : Tree → Prop
  Ps : Tree → Prop
  Pd : Tree → Prop
  Pa : Tree → Prop
  T5 : Tree → Prop

/-- **The predicates on `main`'s callees' trees**, aligned with `mKids`. -/
def mTs (m : MainIn) (p : MainPreds) : List (Tree → Prop) :=
  [p.Px, p.Ps, fun _ => True, fun _ => True, fun _ => True, fun _ => True] ++
    (if m.nd = 1 then [p.Pd] else []) ++ [p.T5] ++
    (if m.nc = 0 then [] else [p.Pa]) ++ [fun _ => True]

variable {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {bytecode : List K}

end
end LeanVM.Guest.Functions.Main
