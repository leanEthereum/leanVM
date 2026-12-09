/-
  LeanVM.Guest.B1.Sumcheck.Batch

  B1 for `batch_sumcheck`: the claim-batching sumcheck, its rounds by induction.
-/

module

public import LeanVM.Guest.B1.Sumcheck.Meaning
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc

/-!
# `batch_sumcheck`

`batch_sumcheck(fs0, msgs, running, point, tabs, 23)` (`guests/lean_ethereum.py`) per round `j`
reads `g(1)`, `g(∞)` at `msgs[2j]`, `msgs[2j + 1]`, absorbs them, squeezes the challenge
(`fs_grind_squeeze` at zero bits: one permutation, its cell `0`), stores it at `point[j]` and folds
the degree-two round; it returns the last token and claim.

`vc` computes its condition: round by round, the two words read, the permutation (`PermV`), the
challenge stored. `BsRounds` is that condition for `n` rounds from round `k`, which the kernel
compares with the computed one (`kernel_rfl`), and `bsRounds_iff` its meaning (`BsRunR`), by
induction on `n`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A run from `p·g^j`, read one word at a time. -/
private theorem readsAt_cons {rd : Reader} {p x : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (x :: xs) ↔
      LoadHolds rd p j x ∧ ReadsAt rd (p * gen ^ (j + 1)) xs := by
  simp only [ReadsAt, List.length_cons, Nat.forall_lt_succ_left', List.getElem_cons_zero,
    List.getElem_cons_succ, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem exists_length_succ {α : Type} {n : ℕ} {P : List α → Prop} :
    (∃ l : List α, l.length = n + 1 ∧ P l) ↔ ∃ x l, l.length = n ∧ P (x :: l) :=
  ⟨fun ⟨_ :: l, hl, h⟩ => ⟨_, l, by simpa using hl, h⟩,
    fun ⟨x, l, hl, h⟩ => ⟨x :: l, by simpa using hl, h⟩⟩

/-- `n` rounds of `batch_sumcheck` from round `k` on the claim `claim` and the token `t`,
returning `rets`: each round's words read at `msgs`, its permutation (`PermV`), its challenge
stored at `point`, the round folded at it. -/
private def BsRounds (rd : Reader) (msgs point : E) (rets : List E) : ℕ → ℕ → E → E → Prop
  | _, 0, claim, t => [t, claim] = rets
  | k, n + 1, claim, t =>
    ∃ a, LoadHolds rd.read msgs (2 * k) a ∧ ∃ b, LoadHolds rd.read msgs (2 * k + 1) b ∧ 3 ≤ 3 ∧
      ∃ r d t1, PermV rd [a, word 0 1, b, word 0 1, 0, 0, 0, 0, 0] t r d t1 ∧
        LoadHolds rd.read point k r ∧
        BsRounds rd msgs point rets (k + 1) n ((b * r + (claim + a + a + b)) * r + (claim + a)) t1

private theorem permV_bs {rd : Reader} (a b t r d t1 : E) :
    PermV rd [a, word 0 1, b, word 0 1, 0, 0, 0, 0, 0] t r d t1 ↔
      PermR rd t (obsMsgs [a, b] dsObserve) r d t1 := by
  rw [permV_iff rfl]
  rfl

/-- **`BsRounds` is `BsRunR`**: `n` rounds from round `k`, their words read from `msgs[2k]`, their
challenges stored from `point[k]`. -/
private theorem bsRounds_iff (rd : Reader) (msgs point : E) (rets : List E) :
    ∀ (n k : ℕ) (claim t : E),
      BsRounds rd msgs point rets k n claim t ↔
        ∃ rounds : List (E × E), rounds.length = n ∧
          ReadsAt rd (msgs * gen ^ (2 * k)) (rounds.flatMap fun g ↦ [g.1, g.2]) ∧
          ∃ (rs : List E) (fin t' : E), BsRunR rd rounds claim t rs fin t' ∧
            ReadsAt rd (point * gen ^ k) rs ∧ rets = [t', fin]
  | 0, _, _, _ => ⟨fun h => ⟨[], rfl, readsAt_nil _ _, [], _, _, ⟨rfl, rfl, rfl⟩, readsAt_nil _ _, h.symm⟩,
      fun ⟨[], _, _, _, _, _, ⟨h1, h2, h3⟩, _, h⟩ => by subst h1 h2 h3; exact h.symm⟩
  | n + 1, k, claim, t => by
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    simp only [BsRounds, bsRounds_iff rd msgs point rets n, exists_length_succ, BsRunR, permV_bs,
      Prod.exists, List.flatMap_cons, List.cons_append, List.nil_append, readsAt_cons, h2,
      le_refl, true_and]
    constructor
    · rintro ⟨a, ha, b, hb, r, d, t1, hp, hr, l, hl, hm, rs, fin, t', hrun, hrs, hret⟩
      exact ⟨a, b, l, hl, ⟨ha, hb, hm⟩, r :: rs, fin, t', ⟨r, d, t1, rs, hp, rfl, hrun⟩,
        readsAt_cons.mpr ⟨hr, hrs⟩, hret⟩
    · rintro ⟨a, b, l, hl, ⟨ha, hb, hm⟩, rs0, fin, t', ⟨r, d, t1, rs, hp, rfl, hrun⟩, hrr, hret⟩
      obtain ⟨hr, hrs⟩ := readsAt_cons.mp hrr
      exact ⟨a, ha, b, hb, r, d, t1, hp, hr, l, hl, hm, rs, fin, t', hrun, hrs, hret⟩

/-- The meaning as the rounds' condition. -/
private theorem meaningBatchSumcheck_iff (n : ℕ) (rd : Reader) (fs0 msgs running point tabs : E)
    (rets : List E) :
    MeaningBatchSumcheck n rd [fs0, msgs, running, point, tabs] rets ↔
      BsRounds rd msgs point rets 0 n running fs0 := by
  rw [bsRounds_iff, Nat.mul_zero, pow_zero, mul_one, mul_one]
  rfl

/-- **`batch_sumcheck`'s core IR is its meaning.** -/
theorem batch_sumcheck_holds : batch_sumcheck_Spec := by
  intro rd args rets
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «batch_sumcheck__L23») rfl)]
  by_cases h : ∃ fs0 msgs running point tabs, args = [fs0, msgs, running, point, tabs]
  · obtain ⟨fs0, msgs, running, point, tabs, rfl⟩ := h
    rw [meaningBatchSumcheck_iff]
    vc [word_zero, word_one]
    kernel_rfl
  · refine iff_of_false (fun ⟨σ, hp, _⟩ => h ⟨_, _, _, _, _, hp.symm⟩) fun hm => h ?_
    match args, hm with
    | [_, _, _, _, _], _ => exact ⟨_, _, _, _, _, rfl⟩

end
end LeanVM.Guest.B1
