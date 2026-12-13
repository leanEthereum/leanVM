/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqMLink

  The level's marks from `opening_queries`' meaning, and the words `level_queries` hands it: the facts `OqM`'s steps
  rest on.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Whir.HelperT
import LeanVM.Guest.B1.Opening.Marks
import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits

/-!
# The level's marks

* `marks_of_meaning`: under `opening_queries`' meaning at its `n` paths, no two queries hold one mark (`MarksInj`) and
  every query holds a path's (`MarksCover`): the paths' marks are distinct, so their `n` slots are all the queries
  (`B1.marks_cover`);
* `lq_consts`: where `level_queries`' body holds, the counts and the last query's word it hands `opening_queries`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

public section

/-- **A level's marks, from `opening_queries`' meaning** at its `n` paths, after `odd ≤ 1` alone. -/
theorem marks_of_meaning {sh : OqShape} {cd n N odd : ℕ} {ws : List QW} {rd : Reader}
    {capL flagsL coefs queries tabs nG oddG nLast zeros : E} {rets : List E}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, coefs, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hodd : odd ≤ 1) (hwl : ws.length = n) (hn : n < ordG) :
    MarksInj rd queries n ∧ MarksCover rd queries odd n := by
  obtain ⟨-, -, -, -, -, -, rounds, slots, -, -, -, hopen, -⟩ := hm
  have hs : ∀ j < n, slots.getD j 0 < n ∧ LoadHolds rd queries (qMark + slots.getD j 0) (oqMark odd j) :=
    fun j hj ↦ ⟨(hopen j (by omega)).1, (hopen j (by omega)).2.2.2.1⟩
  have hmi := oqMark_inj hodd hn
  obtain ⟨-, hcov⟩ := marks_cover (slot := fun j ↦ slots.getD j 0) hmi hs
  refine ⟨fun j hj j' hj' v h h' ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hcov j hj
    obtain ⟨k', hk', rfl⟩ := hcov j' hj'
    rw [hmi k hk k' hk' ((loadHolds_unique (hs k hk).2 h).trans (loadHolds_unique h' (hs k' hk').2))]
  · obtain ⟨k, hk, rfl⟩ := hcov j hj
    exact ⟨k, hk, (hs k hk).2⟩

/-- **The words `level_queries` hands `opening_queries`**: where its body holds at `σ`, the count of iterations, the
odd count and the last query's word, constants of the body. -/
theorem lq_consts {C : CallRel} {rd : Reader} {σ : Val} {q base folds leaf d cd mu nhs hbits fin : ℕ}
    {rets : List E} (hq : q < u128Bound)
    (hb : Stmt.HoldsList C rd σ (Whir.lqBody q base folds leaf d cd mu nhs hbits fin) False (· = rets)) :
    σ (.n Whir.lqItersG) = gen ^ Whir.lqIters q base ∧ σ (.n Whir.lqOddG) = gen ^ Whir.lqOdd q base ∧
      σ (.n Whir.lqLast) = gen ^ (q - 1) := by
  rw [Whir.lqBody, Whir.holdsList_flat_ret _ (Whir.lqBodyA_flat _ _ _ _ _ _ _ _ _ _)] at hb
  have hc : ∀ k e, Whir.osCst k e ∈ Whir.lqBodyA q base folds leaf d cd mu nhs hbits fin → σ (.n k) = e :=
    fun k e he ↦ by
      have h := hb.1 _ he
      rwa [Whir.osCst, Whir.stmtOk_atom, Whir.holds_const] at h
  have hit : Whir.lqIters q base < u128Bound :=
    lt_of_le_of_lt (by unfold Whir.lqIters; split_ifs <;> omega) hq
  have hod : Whir.lqOdd q base < u128Bound :=
    lt_of_le_of_lt (by unfold Whir.lqOdd; split_ifs <;> omega) (by decide : 2 < u128Bound)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc Whir.lqItersG (Whir.gw (Whir.lqIters q base)) (by simp [Whir.lqBodyA, Whir.lqCalls]),
      Whir.gw_eq hit]
  · rw [hc Whir.lqOddG (Whir.gw (Whir.lqOdd q base)) (by simp [Whir.lqBodyA, Whir.lqCalls]), Whir.gw_eq hod]
  · rw [hc Whir.lqLast (Whir.gw (q - 1)) (by simp [Whir.lqBodyA, Whir.lqCalls]),
      Whir.gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) hq)]

end

end LeanVM.Guest.EndExec
