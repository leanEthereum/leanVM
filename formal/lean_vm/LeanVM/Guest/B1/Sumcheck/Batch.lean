/-
  LeanVM.Guest.B1.Sumcheck.Batch

  B1 for `batch_sumcheck`: the claim-batching sumcheck, its rounds by induction.
-/

module

public import LeanVM.Guest.B1.Sumcheck.Meaning
public import LeanVM.Guest.B1.Fs.Steps
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc

/-!
# `batch_sumcheck`

`batch_sumcheck(fs0, msgs, running, point, 23)` (`guests/lean_ethereum.py`) per round `j`
reads `g(1)`, `g(∞)` at `msgs[2j]`, `msgs[2j + 1]`, absorbs them (`fs_next`), squeezes the
challenge (one permutation, `challenge_from_state`), stores it at `point[j]` and folds the
degree-two round; it returns a pointer to the last state and the last claim.

`vc` computes its condition: round by round, the two words read with their hinted top limbs, the
permutation (`PermFrom` of `scalarRate`, the first from the five words loaded through `fs0`), the
challenge stored, then the returned run (`RetRun`); `round_iff` reads the hints as the words' top
limbs (`permFrom_scalarRate`). `BsRounds` is that condition for `n` rounds from round `k`, which the kernel compares
with the computed one (`kernel_rfl`), and `bsRounds_some_iff` its meaning (`bsRun`) after the first
round, by induction on `n`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

private theorem exists_length_succ {α : Type} {n : ℕ} {P : List α → Prop} :
    (∃ l : List α, l.length = n + 1 ∧ P l) ↔ ∃ x l, l.length = n ∧ P (x :: l) :=
  ⟨fun ⟨_ :: l, hl, h⟩ => ⟨_, l, by simpa using hl, h⟩,
    fun ⟨x, l, hl, h⟩ => ⟨x :: l, by simpa using hl, h⟩⟩

/-- `n` rounds of `batch_sumcheck` from round `k` on the claim `claim` and the source `st`,
returning `rets`: each round's words read at `msgs`, its permutation (`PermFrom`), its challenge
stored at `point`, the round folded at it; then the returned run. -/
private def BsRounds (rd : Reader) (fs0 msgs point : E) (rets : List E) :
    ℕ → ℕ → E → Option KeccakState → Prop
  | _, 0, claim, some S => RetRun rd S fun x ↦ [x, claim] = rets
  | _, 0, _, none => False
  | k, n + 1, claim, st =>
    ∃ a, LoadHolds rd msgs (2 * k) a ∧ ∃ la, IsInK la ∧ IsInK la ∧
      ∃ b, LoadHolds rd msgs (2 * k + 1) b ∧ ∃ lb, IsInK lb ∧ IsInK lb ∧
      PermFrom rd fs0 (scalarRate [a, b] [la, lb] 1 ++ List.replicate 4 0) st fun S ↦
        LoadHolds rd point k (cellsOfState S false 0 + y * y * cellsOfState S false 1) ∧
        BsRounds rd fs0 msgs point rets (k + 1) n
          ((b * (cellsOfState S false 0 + y * y * cellsOfState S false 1) + (claim + a + a + b)) *
            (cellsOfState S false 0 + y * y * cellsOfState S false 1) + (claim + a))
          (some S)

/-- A round of `bsRun` from a sponge with nothing waiting: the permutation of its two words, its
challenge `cell₀ + y²·cell₁`. -/
private theorem bsRun_cons_eq (S0 : KeccakState) (a b : E) (rest : List (E × E)) (claim : E) :
    bsRun ((a, b) :: rest) claim ⟨S0, []⟩ =
      let P := (⟨S0, [(a, dsObserve), (b, dsObserve)]⟩ : Fs).perm
      let r := cellsOfState P false 0 + y * y * cellsOfState P false 1
      let res := bsRun rest ((b * r + (claim + a + a + b)) * r + (claim + a)) ⟨P, []⟩
      ((r :: res.1.1, res.1.2), res.2) := by
  have h : ((⟨S0, []⟩ : Fs).absorb a dsObserve).absorb b dsObserve =
      ⟨S0, [(a, dsObserve), (b, dsObserve)]⟩ := by
    rw [absorb_short S0 [] (by simp) _ dsObserve, absorb_short S0 _ (by simp) _ dsObserve]
    rfl
  rw [bsRun, h]
  simp only [Fs.squeeze, Keccak.challengeOf_cells]

/-- **`BsRounds` from a state is `bsRun`**: `n` rounds from round `k`, their words read from
`msgs[2k]`, their challenges stored from `point[k]`. -/
private theorem bsRounds_some_iff (rd : Reader) (fs0 msgs point : E) (rets : List E) :
    ∀ (n k : ℕ) (claim : E) (S : KeccakState),
      BsRounds rd fs0 msgs point rets k n claim (some S) ↔
        ∃ rounds : List (E × E), rounds.length = n ∧
          ReadsAt rd (msgs * gen ^ (2 * k)) (rounds.flatMap fun g ↦ [g.1, g.2]) ∧
          ReadsAt rd (point * gen ^ k) (bsRun rounds claim ⟨S, []⟩).1.1 ∧
          RetRun rd (bsRun rounds claim ⟨S, []⟩).2.state fun x ↦ [x, (bsRun rounds claim ⟨S, []⟩).1.2] = rets
  | 0, k, claim, S => by
    rw [BsRounds]
    constructor
    · intro h
      exact ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, h⟩
    · rintro ⟨rounds, hl, -, -, h⟩
      rw [List.length_eq_zero_iff.mp hl] at h
      exact h
  | n + 1, k, claim, S => by
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [BsRounds, packedPair_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hp⟩
      rw [permFrom_iff (pend := [(a, 1), (b, 1)]) (by simp), startOf_some] at hp
      obtain ⟨hpt, hrest⟩ := hp
      obtain ⟨rounds, hl, hm, hp', hr⟩ := (bsRounds_some_iff rd fs0 msgs point rets n (k + 1) _ _).mp hrest
      refine ⟨(a, b) :: rounds, by simp [hl], ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, readsAt_two_pow, h2]
        exact ⟨ha, hb, hm⟩
      · simp only [bsRun_cons_eq]
        exact readsAt_cons_pow.mpr ⟨hpt, hp'⟩
      · simp only [bsRun_cons_eq]
        exact hr
    · rintro ⟨_ | ⟨⟨a, b⟩, rounds⟩, hl, hm, hp', hr⟩
      · simp at hl
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, readsAt_two_pow, h2] at hm
      simp only [bsRun_cons_eq] at hp' hr
      obtain ⟨hpt, hp'⟩ := readsAt_cons_pow.mp hp'
      refine ⟨a, hm.1, b, hm.2.1, ?_⟩
      rw [permFrom_iff (pend := [(a, 1), (b, 1)]) (by simp), startOf_some]
      exact ⟨hpt, (bsRounds_some_iff rd fs0 msgs point rets n (k + 1) _ _).mpr
        ⟨rounds, by simpa using hl, hm.2.2, hp', hr⟩⟩

/-- The meaning as the rounds' condition. -/
private theorem meaningBatchSumcheck_iff (n : ℕ) (rd : Reader) (fs0 msgs running point : E)
    (rets : List E) :
    MeaningBatchSumcheck (n + 1) rd [fs0, msgs, running, point] rets ↔
      BsRounds rd fs0 msgs point rets 0 (n + 1) running none := by
  rw [BsRounds, packedPair_iff, MeaningBatchSumcheck]
  constructor
  · rintro ⟨_ | ⟨⟨a, b⟩, rounds⟩, hl, hm, ws, hw, hp', p, hs, hr⟩
    · simp at hl
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, ← mul_one msgs,
      ← pow_zero gen, readsAt_two_pow] at hm
    simp only [Fs.ofWords, bsRun_cons_eq] at hp' hs hr
    rw [← mul_one point, ← pow_zero gen, readsAt_cons_pow] at hp'
    refine ⟨a, by simpa [dsObserve] using hm.1, b, by simpa [dsObserve] using hm.2.1, ?_⟩
    rw [permFrom_iff (pend := [(a, 1), (b, 1)]) (by simp)]
    refine ⟨ws, hw, by simpa [dsObserve] using hp'.1, (bsRounds_some_iff rd fs0 msgs point rets n 1 _ _).mpr
      ⟨rounds, by simpa [dsObserve] using hl, by simpa [dsObserve] using hm.2.2, by simpa [dsObserve] using hp'.2, retRun_iff.mpr ⟨p, hs, hr.symm⟩⟩⟩
  · rintro ⟨a, ha, b, hb, hp⟩
    rw [permFrom_iff (pend := [(a, 1), (b, 1)]) (by simp)] at hp
    obtain ⟨ws, hw, hpt, hrest⟩ := hp
    obtain ⟨rounds, hl, hm, hp', hr⟩ := (bsRounds_some_iff rd fs0 msgs point rets n 1 _ _).mp hrest
    obtain ⟨p, hs, hr⟩ := retRun_iff.mp hr
    refine ⟨(a, b) :: rounds, by simp [hl], ?_, ws, hw, ?_, p, ?_, ?_⟩
    · rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, ← mul_one msgs,
        ← pow_zero gen, readsAt_two_pow]
      exact ⟨by simpa [dsObserve] using ha, by simpa [dsObserve] using hb, by simpa [dsObserve] using hm⟩
    · simp only [Fs.ofWords, bsRun_cons_eq]
      rw [← mul_one point, ← pow_zero gen, readsAt_cons_pow]
      exact ⟨by simpa [dsObserve] using hpt, by simpa [dsObserve] using hp'⟩
    · simp only [Fs.ofWords, bsRun_cons_eq]
      exact hs
    · simp only [Fs.ofWords, bsRun_cons_eq]
      exact hr.symm

/-- **`batch_sumcheck`'s core IR is its meaning.** -/
theorem batch_sumcheck_holds : batch_sumcheck_Spec := by
  intro rd args rets
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «batch_sumcheck__L23») rfl)]
  by_cases h : ∃ fs0 msgs running point, args = [fs0, msgs, running, point]
  · obtain ⟨fs0, msgs, running, point, rfl⟩ := h
    refine Iff.trans ?_ (meaningBatchSumcheck_iff 22 rd fs0 msgs running point rets).symm
    vc [word_zero, word_one, word_y_sq]
    kernel_rfl
  · refine iff_of_false (fun ⟨σ, hp, _⟩ => h ⟨_, _, _, _, hp.symm⟩) fun hm => h ?_
    match args, hm with
    | [_, _, _, _], _ => exact ⟨_, _, _, _, rfl⟩

end
end LeanVM.Guest.B1
