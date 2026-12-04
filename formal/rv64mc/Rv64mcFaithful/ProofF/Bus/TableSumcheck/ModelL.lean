/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelL

  **`table_sumcheck`'s Model lemmas** (`campaign/faithful/maps/table_sumcheck.md`): `sumcheck`'s point has a
  coordinate per round; each table's constraints are `N_CONSTRAINTS[opcode]` long; outside `termsFail`, with the
  constraint powers covering the tables', `termsRust` is the fold of its step with total `dot`s.

  ## Main definitions

  * `termStep`

  ## Main results

  * `sumcheck_length`, `constraints_length`, `termsRust_eq`, `foldl_take_succ`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs

namespace Rv64mc.ProofF.Bus.TableSumcheck

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `sumcheck`'s fold appends a challenge per round. -/
theorem sumcheck_foldlM_length (count : Nat) :
    ∀ (eqs : List (Option E)) (acc : List E × E),
      Returns (eqs.foldlM (TM.sumcheckRound count) acc) fun r => r.1.length = acc.1.length + eqs.length
  | [], acc => Returns.pure rfl
  | e :: eqs, acc => by
    rw [List.foldlM_cons]
    refine Returns.bind (R := fun r : List E × E => r.1.length = acc.1.length + 1) ?_ fun a ha =>
      ?_
    · unfold TM.sumcheckRound
      exact Returns.bindAll fun _ => Returns.bindAll fun _ => Returns.pure (by simp)
    · intro t r t' h
      have := sumcheck_foldlM_length count eqs a t r t' h
      simp only [List.length_cons] at this ⊢; omega

/-- **`sumcheck`'s point has a coordinate per round.** -/
theorem sumcheck_length {claim : E} {count : Nat} {eqs : List (Option E)} {t t' : TState} {ch : List E} {c : E}
    (h : (TM.sumcheck claim count eqs).run t = some ((ch, c), t')) : ch.length = eqs.length := by
  have := sumcheck_foldlM_length count eqs ([], claim) t (ch, c) t' h
  simpa using this

/-- **A table's constraints are `N_CONSTRAINTS[opcode]` long.** -/
theorem constraints_length {tb : TableRust} (h : tb.opcode < 6) (columns : List E) :
    (tb.constraints columns).length = tb.nConstraints := by
  rcases tb with ⟨o, pad, fl⟩
  simp only at h
  simp only [TableRust.constraints, TableRust.nConstraints]
  interval_cases o <;> rfl

/-- **One step of the terminal's fold**, with total `dot`s: `acc + weight · (summand + values)`, the constraint
powers' cursor past the table's. -/
def termStep (cps fps : List E) (acc : E × Nat) (x : ((TableRust × (List E × List E)) × List Form) × E) :
    E × Nat :=
  (acc.1 + x.2 * (dot ((cps.drop acc.2).take x.1.1.1.nConstraints) (x.1.1.1.constraints x.1.1.2.2) +
      dot fps (x.1.2.map fun form => formEvaluateRust form x.1.1.2.2)), acc.2 + x.1.1.1.nConstraints)

theorem termsRust_foldlM (cps fps : List E) :
    ∀ (ts : List TableRust) (rows : List (List E × List E)) (bf : List (List Form)) (ws : List E) (acc : E × Nat),
      (∀ tb ∈ ts, tb.opcode < 6) → acc.2 + (ts.map TableRust.nConstraints).sum ≤ cps.length →
      (∀ x ∈ (ts.zip rows).zip bf, fps.length = x.2.length) →
      (((ts.zip rows).zip bf).zip ws).foldlM
          (fun (acc : E × ℕ) (x : ((TableRust × (List E × List E)) × List Form) × E) ↦ do
            let table := x.1.1.1
            let evaluations := x.1.1.2.2
            let n := table.nConstraints
            let summand ← dotRust ((cps.drop acc.2).take n) (table.constraints evaluations)
            let values ← dotRust fps (x.1.2.map fun form ↦ formEvaluateRust form evaluations)
            Pure.pure (acc.1 + x.2 * (summand + values), acc.2 + n)) acc =
        some ((((ts.zip rows).zip bf).zip ws).foldl (termStep cps fps) acc)
  | [], _, _, _, acc, _, _, _ => by simp
  | _ :: _, [], _, _, acc, _, _, _ => by simp
  | _ :: _, _ :: _, [], _, acc, _, _, _ => by simp
  | _ :: _, _ :: _, _ :: _, [], acc, _, _, _ => by simp
  | tb :: ts, row :: rows, f :: bf, w :: ws, acc, hop, hc, hfp => by
    simp only [List.zip_cons_cons, List.foldlM_cons, List.foldl_cons]
    simp only [List.map_cons, List.sum_cons] at hc
    rw [dotRust_eq (by
        rw [constraints_length (hop tb (by simp)), List.length_take, List.length_drop]; omega),
      dotRust_eq (by rw [List.length_map]; exact hfp ((tb, row), f) (by simp))]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact termsRust_foldlM cps fps ts rows bf ws _ (fun tb' h => hop tb' (by simp [h]))
      (by dsimp only; omega) (fun x h => hfp x (by simp [h]))

/-- **Outside `termsFail`, `termsRust` is `termStep`'s fold**, the constraint powers covering the tables'. -/
theorem termsRust_eq {tables : List TableRust} {rows : List (List E × List E)} {busForms : List (List Form)}
    {weights cps fps : List E} (hop : ∀ tb ∈ tables, tb.opcode < 6)
    (hc : (tables.map TableRust.nConstraints).sum ≤ cps.length) (hf : ¬ termsFail tables rows busForms fps) :
    termsRust tables rows busForms weights cps fps =
      some ((((tables.zip rows).zip busForms).zip weights).foldl (termStep cps fps) (0, 0)).1 := by
  unfold termsRust
  rw [termsRust_foldlM cps fps tables rows busForms weights (0, 0) hop (by simpa using hc)
    (fun x hx => by
      by_contra h
      exact hf ⟨x, hx, .inr (.inr h)⟩)]
  rfl

/-- A fold over a prefix one longer: the step at the next element (the terminal loop's invariant). -/
theorem foldl_take_succ {α β : Type} (g : β → α → β) (b : β) {l : List α} {k : Nat} (h : k < l.length) :
    (l.take (k + 1)).foldl g b = g ((l.take k).foldl g b) l[k] := by
  rw [List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.termsRust_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms termsRust_eq

end Rv64mc.ProofF.Bus.TableSumcheck
