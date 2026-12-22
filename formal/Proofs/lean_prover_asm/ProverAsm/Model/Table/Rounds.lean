module

public import ProverAsm.Model.Table.RoundStep
import Mathlib.Tactic.Ring

/-!
# The rounds and the claims against the specification

`rounds_eq`: from related states, the model's rounds and the specification's `sumcheckBy` make the
same moves, each ending in its continuation, given continuations that agree on related final
states. `claims_eq`: after the last round the claims the model sends are the specification's
evaluations (`tableEvals`), `mle_eval` being the high folds' last entry (`mleA_foldDown`).
`rel_init`: the initial states are related.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

section

variable {S : Setup} (hS : S.Ok)
include hS

theorem rounds_eq : ∀ (left : Nat) (d : Driver) (st : TableState), Rel S left d st →
    ∀ (K : Driver → Script Unit) (K' : List E × TableState → Script Unit),
      (∀ d' st' cs, Rel S 0 d' st' → K d' = K' (cs, st')) →
      (rounds S.zeta left d).bind K =
        (sumcheckBy (tableRound S.zeta S.logs S.terms S.sigma) (tableFold S.zeta S.logs)
          (List.replicate left none) st).bind K'
  | 0, d, st, hR, K, K', hK => hK d st [] hR
  | left + 1, d, st, hR, K, K', hK => by
    obtain ⟨hwire, hnext⟩ := round_step hS hR
    simp only [rounds, List.replicate_succ, sumcheckBy, Script.bind_assoc, round_eq, hwire]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun rk ↦ ?_))
    exact rounds_eq left _ _ (hnext rk) K (fun r ↦ K' (rk :: r.1, r.2))
      (fun d' st' cs h ↦ hK d' st' (rk :: cs) h)

/-- The claims a table sends. -/
def evalsOf (chi : List E) (T : Table) : List E := T.cols.map fun col ↦ mleK col (chi.take T.tau)

omit hS in
theorem claimsOf_bind (chi : List E) :
    ∀ ts : List Table, (claimsOf chi ts).bind (fun _ ↦ .ret ()) =
      Script.sendList (ts.flatMap (evalsOf chi))
  | [] => rfl
  | T :: ts => by
    simp only [claimsOf, Script.bind_assoc, List.flatMap_cons, ← sendList_append]
    exact congrArg _ (funext fun _ ↦ claimsOf_bind chi ts)

theorem claims_eq {d : Driver} {st : TableState} (hR : Rel S 0 d st) :
    d.tables.flatMap (evalsOf d.chi) = tableEvals st := by
  have hts : d.tables = (List.range 6).map fun t ↦ d.tables.getD t default := by
    apply List.ext_getElem (by simp [hR.length])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [hts, List.flatMap_map, tableEvals]
  refine List.flatMap_congr fun t ht ↦ ?_
  have ht := List.mem_range.1 ht
  have hT := hR.table t ht
  rw [evalsOf, hT.cols, hT.tau, finalEvals, hT.folded, Nat.sub_zero]
  apply List.ext_getElem (by simp [hS.ncols t ht])
  intro i h1 h2
  simp only [List.getElem_map, Array.getElem_toList, Array.getElem_map]
  have hi : i < (S.F t).size := by rw [← hS.ncols t ht]; simpa using h1
  have hc := hS.cols t ht i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)] at hc
  simp only [Option.getD_some] at hc
  rw [mleK, hc, mleA_foldDown d.chi (S.h t) (by rw [hR.chi]; exact hS.logs_le t ht) _
    (hS.size t ht i hi)]
  have : (S.F t).getD i #[] = (S.F t)[i] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  rw [this]

end

end ProverAsm.Model.Table

end
