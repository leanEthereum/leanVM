/-
  LeanVM.Guest.B1.Shift.Rounds

  The shift sumcheck's rounds, chained from record to record: the Spec's sumcheck run.
-/

module

public import LeanVM.Guest.B1.Shift.Interface
public import LeanVM.Guest.B1.Sumcheck.Run
import Mathlib.Tactic.Ring

/-!
# The rounds as a sumcheck run

`n` rounds of `shift_round` from the record `rounds·g^(6i)`, each at its coordinate `chi[g^j]`
and storing its challenge at `rho·g^j`, on a table's reader from a token naming `S`, are
`sumcheck claim 3` over `n` plain rounds from `⟨S, []⟩`: they read `2n` stream words at the
record's cursor, and the record `n` on holds the token of the final state, the cursor `2n` words
on, the final claim and the products after the rounds (`shift_rounds_run`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem readsAt_cons_iff {rd : K → Option E} {p x : E} {xs : List E} :
    ReadsAt rd p (x :: xs) ↔ LoadHolds rd p 0 x ∧ ReadsAt rd (p * gen) xs := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun k hk ↦ ?_⟩
    have := h (k + 1) (by simp; omega)
    rw [← pow_one gen, loadHolds_mul_gen_pow, add_comm]
    simpa using this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      have := h k (by simpa using hk)
      rw [← pow_one gen, loadHolds_mul_gen_pow, add_comm] at this
      simpa using this

/-- **`n` shift rounds from the record `i`** are `sumcheck claim 3` over `n` plain rounds. -/
theorem shift_rounds_run {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    {rounds chi rho tabs : E} :
    ∀ (n i : ℕ) (t cur claim : E) (pr : E × E × E) (S : KeccakState),
      ReadsAt rd (rounds * gen ^ (6 * i)) [t, cur, claim, pr.1, pr.2.1, pr.2.2] →
      rd.TokenOf t S →
      (∀ j, i ≤ j → j < i + n → ∃ c, LoadHolds rd chi j c ∧
        MeaningShiftRound rd [rounds * gen ^ (6 * j), c, rho, gen ^ j, tabs] []) →
      ∃ (xs cs pt : List E) (fin t' : E) (s' : Fs),
        xs.length = 2 * n ∧ ReadsAt rd cur xs ∧ cs.length = n ∧ ReadsAt rd (chi * gen ^ i) cs ∧
        pt.length = n ∧ ReadsAt rd (rho * gen ^ i) pt ∧
        RunsTo (sumcheck claim 3 (List.replicate n none)) ⟨S, []⟩ xs (pt, fin) s' ∧
        s'.pend = [] ∧ rd.TokenOf t' s'.state ∧
        ReadsAt rd (rounds * gen ^ (6 * (i + n))) [t', cur * gen ^ (2 * n), fin,
          (shiftProds pt cs pr).1, (shiftProds pt cs pr).2.1, (shiftProds pt cs pr).2.2]
  | 0, i, t, cur, claim, pr, S, hrec, ht, _ =>
    ⟨[], [], [], claim, t, ⟨S, []⟩, rfl, readsAt_nil _ _, rfl, readsAt_nil _ _, rfl,
      readsAt_nil _ _, runsTo_sumcheck_nil _ _ _, rfl, ht, by simpa [shiftProds] using hrec⟩
  | n + 1, i, t, cur, claim, pr, S, hrec, ht, hall => by
    obtain ⟨c, hc, hm⟩ := hall i le_rfl (by omega)
    obtain ⟨t0, cur0, claim0, e0, b0, n0, hrec0, t1, cur1, claim1, r, hot, hnext, hr, -⟩ := hm
    have heq := readsAt_unique hrec0 hrec rfl
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨e1, e2, e3, he, hb, hn⟩ := heq
    subst t0 cur0 claim0
    obtain ⟨c0, c2, t1', hcs, htok, hpend, hrets⟩ := MeaningOpeningTailRound.sound hf hrows hot ht
    simp only [List.cons.injEq, and_true] at hrets
    obtain ⟨e4, e5, e6, e7⟩ := hrets
    subst t1 cur1 claim1 r
    set s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve with hs
    have hnext' : ReadsAt rd (rounds * gen ^ (6 * (i + 1)))
        [t1', cur * gen ^ 2, c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2),
          (shiftStep s.squeeze.1 c pr).1, (shiftStep s.squeeze.1 c pr).2.1,
          (shiftStep s.squeeze.1 c pr).2.2] := by
      rw [show rounds * gen ^ (6 * (i + 1)) = rounds * gen ^ (6 * i) * gen ^ 6 by ring]
      have hpr : pr = (e0, b0, n0) := by rw [he, hb, hn]
      rw [hpr]
      exact hnext
    obtain ⟨xs, cs, pt, fin, t', s', hxl, hxs, hcl, hcs', hpl, hpt, hrun, hp', ht', hlast⟩ :=
      shift_rounds_run hf hrows n (i + 1) t1' (cur * gen ^ 2) _ _ s.squeeze.2.state hnext' htok
        (fun j h1 h2 ↦ hall j (by omega) (by omega))
    refine ⟨c0 :: c2 :: xs, c :: cs, s.squeeze.1 :: pt, fin, t', s', by simp [hxl]; ring,
      ?_, by simp [hcl], ?_, by simp [hpl], ?_, ?_, hp', ht', ?_⟩
    · rw [readsAt_cons_iff] at hcs
      obtain ⟨h0, hcs⟩ := hcs
      rw [readsAt_cons_iff] at hcs
      rw [readsAt_cons_iff, readsAt_cons_iff, show cur * gen * gen = cur * gen ^ 2 by ring]
      exact ⟨h0, hcs.1, hxs⟩
    · rw [readsAt_cons_iff]
      refine ⟨(loadHolds_mul_gen_pow _ _ _ _ _).mpr (by rw [add_zero]; exact hc), ?_⟩
      rw [mul_assoc, ← pow_succ]; exact hcs'
    · rw [readsAt_cons_iff]
      refine ⟨hr, ?_⟩
      rw [mul_assoc, ← pow_succ]; exact hpt
    · have h1 := runsTo_roundPolyNone (⟨S, []⟩ : Fs) claim c0 [c2] 3 rfl (by decide)
      have h2 : RunsTo (sumcheck (polyEval [c0, claim + sumE [c2], c2] s.squeeze.1) 3
          (List.replicate n none)) s.squeeze.2 xs (pt, fin) s' := by
        rw [← tail_eval]
        exact hrun
      exact (runsTo_sumcheck_cons h1 h2).of_eq rfl rfl rfl rfl
    · rw [show cur * gen ^ (2 * (n + 1)) = cur * gen ^ 2 * gen ^ (2 * n) by ring,
        show 6 * (i + (n + 1)) = 6 * (i + 1 + n) by ring]
      exact hlast

end
end LeanVM.Guest.B1
