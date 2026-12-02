module

public import X86Bridge.PinBusSim

/-!
# A query matches only the committed rows

`Match`'s `query` case takes only the rows the committed trees answer (`answerT`), as `formal/`'s `Follows` takes
`answerOf`. Before, it took every list of rows, so no `Match` could reach a program that fails on some rows: every
WHIR opening's last level fails on a row that does not fold to the claimed polynomial, so `ProveOpen.opening` had no
instance once an `Env` existed (audit 15).

* `answerT_trees`: on the trees of the commitments `cs`, `answerT` is `formal/`'s `answerOf cs`, so `Match`'s premise
  on an opening is `Follows`'s.
* `match_reaches_fail`: the audit's step "no `Match` reaches a verifier failure" no longer holds: a `Match` of a
  program that fails on every row but the committed one.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Whir.Complete
open X86Bridge.Hash (kf)
open X86Bridge.BatchAD (vE)
open X86.Pilot.StackOpenModel (Mv)

/-- **`Match`'s answered rows are `Follows`'s**: on the trees built from the commitments, `answerT` is `answerOf`. -/
theorem answerT_trees (cs : Commits) (i : Nat) (qs : List Nat) :
    answerT (cs.map fun c => Id.run (buildTreeM kf c.1 c.2.2)) i qs = answerOf cs i qs := by
  unfold answerT answerOf
  rw [List.getElem?_map]
  cases cs[i]? with
  | none => rfl
  | some c => rfl

/-- `P` reaches, on some challenges and opened rows, a `fail` or a result in `Pr` (audit 15's `Rch`). -/
inductive Rch {α : Type} (Pr : α → Prop) : VerifierProgram α → Prop
  | ret {a : α} (h : Pr a) : Rch Pr (.ret a)
  | fail : Rch Pr .fail
  | read {k : E → VerifierProgram α} (h : ∀ x, Rch Pr (k x)) : Rch Pr (.read k)
  | sample {k : E → VerifierProgram α} (c : X86.Model.V) (h : Rch Pr (k (vE c))) : Rch Pr (.sample k)
  | grind {b : ℕ} {k : VerifierProgram α} (h : Rch Pr k) : Rch Pr (.grind b k)
  | commit {ht w : ℕ} {k : VerifierProgram α} (h : Rch Pr k) : Rch Pr (.commit ht w k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} (r : List (List K)) (h : Rch Pr (k r)) :
      Rch Pr (.query i ps k)

/-- A tree of height zero whose one row is empty. -/
def tree0 : Tree := ⟨0, fun _ => [], #[]⟩

/-- Accepts the empty row, fails on every other. -/
def onlyEmpty : List (List K) → VerifierProgram Unit
  | [[]] => .ret ()
  | _ => .fail

/-- **A `Match` reaches a verifier failure**: a query of `tree0` beside a program that fails on every row but the
committed one. The audit's `match_not_doomed` is false for the new `Match`. -/
theorem match_reaches_fail :
    Match (fun (_ : Unit) (_ : Unit) (_ : Unit) _ => True) [tree0] false (.hint [] (.ret ()))
      (.query 0 [0] onlyEmpty) (.query fun _ => .ret ()) ∧ Rch (fun _ => False) (.query 0 [0] onlyEmpty) := by
  refine ⟨Match.query Nat.zero_lt_one fun rows hr => ?_, Rch.query [[0]] Rch.fail⟩
  have e : rows = [[]] := by
    have h : answerT [tree0] 0 [0] = some [[]] := rfl
    rw [h] at hr
    exact (Option.some.inj hr).symm
  subst e
  exact Match.ret trivial

/-- **The audit's step fails**: not every `Match` keeps its program off a verifier failure. -/
theorem not_match_not_doomed : ¬ ∀ (Q : Unit → Unit → Unit → Trees → Prop) (ts : Trees) (held : Bool) (M : Mv Unit)
    (P : VerifierProgram Unit) (S : Script Unit), Match Q ts held M P S → ¬ Rch (fun _ => False) P :=
  fun h => h _ _ _ _ _ _ match_reaches_fail.1 match_reaches_fail.2

end X86Bridge.Pin

end
