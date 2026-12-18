module

public import LeanVM.Pcs.Sound.TreeSafeOff
import LeanVM.Protocol.Extraction.Extract
import Common.Log2Ceil

/-!
# The extractor is correct given the static condition

`extract_of_static`: on a log of the random oracles without the engine's failure (`Fail R`, for
leanPCS's reading `R` of the hash inputs, which programs the 47-byte inputs), whose prefix of
length `k` holds the commit log's evaluations, with no root hit after `k` (iii), no out-of-domain
collision (iv) and no non-constant fit after `k` (v), if the log answers both out-of-domain points
of the root and some member of the list of the word under the root satisfies the claim and both
out-of-domain claims (`Static`), the extractor (`extractWith`, `Pcs/Sound/Extractor.lean`)
returns words of which the claim holds. `extract_of_static_deployed` is the same at the certified
parameters.

The failure condition does not read the answers at the 47-byte inputs, and the extractor reads
its tree off the other evaluations (`treeEvals`): the word under the root is then stable from the
commitment on (`wordAt_take_eq_of_not_fail`), and it is the word the extractor computes
(`treeWord_eq`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Extraction

/-- **The evaluations a tree is read off answer the inputs that are not of 47 bytes**, as the
evaluations do. -/
theorem lookupEvaluation_treeEvals (evals : List (Bytes × Digest256)) (x : Bytes) :
    lookupEvaluation (treeEvals evals) x =
      if x.length = 47 then none else lookupEvaluation evals x := by
  unfold lookupEvaluation treeEvals
  rw [List.find?_filter]
  split
  · rename_i hx
    rw [List.find?_eq_none.mpr fun e _ ↦ by
      simp only [decide_eq_true_eq, not_and]
      rintro h rfl
      exact h hx]
    rfl
  · rename_i hx
    congr 2
    funext e
    by_cases he : e.1 = x
    · subst he
      simp [hx]
    · simp [he]

/-- **The word the extractor computes is the word under the root** at the commitment: on a log
without failure whose prefix of length `k` holds the evaluations, the tree read off the
evaluations at inputs that are not of 47 bytes is the tree of the prefix. -/
theorem treeWord_eq {R : HashRefs} [DecidablePred R.prog] (hprog : ∀ x, R.prog x ↔ x.length = 47)
    {evals : List (Bytes × Digest256)} {ℓ : Log} {k : ℕ}
    (hpre : lookupEvaluation evals = lookH (ℓ.take k)) (hf : ¬ Fail R ℓ) (level : Level)
    (shape : Shape) (root : Digest256) :
    committedWordC (lookupEvaluation (treeEvals evals)) ((treeEvals evals).map (·.1)) root
        level.logDomain shape.lanes = wordAt (ℓ.take k) level shape root := by
  have hlook : lookupEvaluation (treeEvals evals) = restrictOff R.prog (lookH (ℓ.take k)) := by
    funext x
    rw [lookupEvaluation_treeEvals, hpre]
    unfold restrictOff
    by_cases hx : x.length = 47
    · rw [ite_eq_left hx, ite_eq_left ((hprog x).mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx ((hprog x).mp h)]
  rw [MerkleProofs.committedWordC_eq (hlook ▸ answersInj_restrictOff_lookH (not_fail_take hf k))
    (ExtractProofs.keysCover_hashesOf _), hlook]
  exact wordAt_restrictOff R (ℓ.take k) level shape root

/-- **Correctness of the extractor given the static condition.** On a log `ℓ` without the
engine's failure whose prefix of length `k` holds the evaluations `evals`, with no root hit
after `k` (iii), no out-of-domain collision (iv) and no non-constant fit after `k` (v), if the log
answers both out-of-domain points of the root (`o₀`, `o₁`) and the static condition holds at the
word under the root, the extractor returns words of which the claim holds. `A` must exceed the
degree `D`, below the lane length of level `0`, as the Johnson bound makes it. -/
theorem extract_of_static {R : HashRefs} [DecidablePred R.prog] (hR : PcsRefs R)
    (hprog : ∀ x : Bytes, x.length = 47 → R.prog x) {A D : Shape → ℕ} {shape : Shape}
    {level : Level} (h0 : levelZero shape = some level) (hDA : D shape < A shape)
    (hD : D shape < 2 ^ level.logLaneLen)
    {commitment : Commitment} {claim : PcsClaim shape.n} {evals : List (Bytes × Digest256)}
    {ℓ : Log} {k : ℕ} (hpre : lookupEvaluation evals = lookH (ℓ.take k))
    (hfail : ¬ Fail R ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hcoll : ¬ OodColl shape.logInvRate A D ℓ) (hfit : ¬ NonConstFit A D shape commitment k ℓ)
    {o₀ o₁ : List E} (hp₀ : partialPoint (lookH ℓ) shape commitment.root 0 = o₀.map some)
    (hp₁ : partialPoint (lookH ℓ) shape commitment.root 1 = o₁.map some)
    (hst : Static level (A shape) (D shape) (wordAt ℓ level shape commitment.root) commitment
      claim o₀ o₁) :
    ∃ words, extractWith A D shape commitment evals = some words ∧ claim.Holds words := by
  classical
  obtain ⟨hdom, -, hn, hκ⟩ := levelZero_facts h0
  obtain ⟨fs, hfs, hclaim, hv₀, hv₁⟩ := hst
  have hWk : wordAt (ℓ.take k) level shape commitment.root =
      wordAt ℓ level shape commitment.root :=
    wordAt_take_eq_of_not_fail hfail k level shape (hEntriesBeforeOff_of_not_rootHit hroot)
  have hmem : ∀ {W : ℕ → List K} {f : List E}, f ∈ list0 level (A shape) (D shape) W →
      f.length = 2 ^ shape.n ∧ ∀ e ∈ f, IsInK e := by
    intro W f hf
    rw [list0_eq hdom] at hf
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨by rw [length_mainCells, hn], isInK_mainCells hdom hκ hDA hD hU⟩
  -- (v): the static member fits each value on the point as far as the commitment knows it
  have hfit_k : ∀ index, index < 2 →
      FitsOn fs (partialPoint (lookH (ℓ.take k)) shape commitment.root index)
        (if index = 0 then commitment.oodValues.1 else commitment.oodValues.2) := by
    intro index hidx
    have hfinal : FitsOn fs (partialPoint (lookH (ℓ.take ℓ.length)) shape commitment.root index)
        (if index = 0 then commitment.oodValues.1 else commitment.oodValues.2) := by
      rw [List.take_length]
      interval_cases index
      · rw [hp₀]; intro z hz; rw [completes_map_some.mp hz]; exact hv₀
      · rw [hp₁]; intro z hz; rw [completes_map_some.mp hz]; exact hv₁
    by_contra hnot
    rcases le_or_gt ℓ.length k with hkl | hkl
    · rw [List.take_length] at hfinal
      rw [List.take_of_length_le hkl] at hnot
      exact hnot hfinal
    obtain ⟨t, hkt, -, hnt, ht⟩ := exists_transition (P := fun t ↦
      FitsOn fs (partialPoint (lookH (ℓ.take t)) shape commitment.root index)
        (if index = 0 then commitment.oodValues.1 else commitment.oodValues.2))
      hnot ℓ.length hkl.le hfinal
    obtain ⟨htl, u, b, hb, het⟩ := partialPoint_take_succ (fun he ↦ hnt (he ▸ ht))
    apply hfit
    refine ⟨level, h0, t, htl, hkt, ?_⟩
    rw [het]
    refine ⟨index, b, hidx, hb, rfl, fs, by rw [hWk]; exact hfs, hnt, ?_⟩
    rw [take_succ_eq htl, het] at ht
    exact ht
  have hsurv : fs ∈ survivors level (A shape) (D shape) (wordAt ℓ level shape commitment.root)
      (lookH (ℓ.take k)) shape commitment := by
    simp only [survivors, Finset.mem_filter]
    refine ⟨hfs, ?_, ?_⟩
    · simpa using hfit_k 0 (by norm_num)
    · simpa using hfit_k 1 (by norm_num)
  -- (iv): no other survivor
  have huniq : ∀ g ∈ survivors level (A shape) (D shape) (wordAt ℓ level shape commitment.root)
      (lookH (ℓ.take k)) shape commitment, g = fs := by
    intro g hg
    simp only [survivors, Finset.mem_filter] at hg
    obtain ⟨hgl, hg0, -⟩ := hg
    by_contra hne
    have hagree : AgreeOn g fs (partialPoint (lookH (ℓ.take k)) shape commitment.root 0) :=
      fun z hz ↦ (hg0 z hz).trans (by
        have h := hfit_k 0 (by norm_num) z hz
        simp only [↓reduceIte] at h
        exact h.symm)
    have hnot0 : ¬ AgreeOn g fs (partialPoint (lookH (ℓ.take 0)) shape commitment.root 0) := by
      rw [List.take_zero]
      exact (partialPoint_nil shape commitment.root 0) ▸
        not_agreeOn_replicate (hmem hgl).1 (hmem hfs).1 hne
    obtain ⟨t, -, -, hnt, ht⟩ := exists_transition (P := fun t ↦
      AgreeOn g fs (partialPoint (lookH (ℓ.take t)) shape commitment.root 0))
      hnot0 k (Nat.zero_le _) hagree
    obtain ⟨htl, u, b, hb, het⟩ := partialPoint_take_succ (fun he ↦ hnt (he ▸ ht))
    have hWt : wordAt (ℓ.take t) level shape commitment.root =
        wordAt ℓ level shape commitment.root :=
      wordAt_take_eq_of_not_fail hfail t level shape (hEntriesBeforeOff_of_ood hR hfail htl het)
    apply hcoll
    refine ⟨t, htl, ?_⟩
    rw [het]
    refine ⟨shape.n, level, commitment.root, 0, b, h0, by norm_num, hb, rfl, g, ?_, fs, ?_, hne,
      hnt, ?_⟩
    · show g ∈ list0 level (A shape) (D shape) (wordAt (ℓ.take t) level shape commitment.root)
      rw [hWt]; exact hgl
    · show fs ∈ list0 level (A shape) (D shape) (wordAt (ℓ.take t) level shape commitment.root)
      rw [hWt]; exact hfs
    · rw [take_succ_eq htl, het] at ht
      exact ht
  have hword : committedWordC (lookupEvaluation (treeEvals evals))
      ((treeEvals evals).map (·.1)) commitment.root level.logDomain
        shape.lanes = wordAt ℓ level shape commitment.root :=
    (treeWord_eq (fun x ↦ ⟨hR.prog x, hprog x⟩) hpre hfail level shape commitment.root).trans hWk
  have hS : survivors level (A shape) (D shape)
      (committedWordC (lookupEvaluation (treeEvals evals))
        ((treeEvals evals).map (·.1)) commitment.root level.logDomain shape.lanes)
      (lookupEvaluation evals) shape commitment = {fs} := by
    rw [hword, hpre]
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hsurv, huniq⟩
  have key : ∀ S : Finset (List E), S = {fs} →
      (if h : S.card = 1 then some (wordsOf shape.n (Finset.card_eq_one.mp h).choose) else none) =
        some (wordsOf shape.n fs) := by
    rintro S rfl
    simp only [Finset.card_singleton, ↓reduceDIte]
    have hspec := (Finset.card_eq_one.mp (Finset.card_singleton fs)).choose_spec
    rw [Finset.singleton_inj] at hspec
    rw [← hspec]
  refine ⟨wordsOf shape.n fs, ?_, ?_⟩
  · simp only [extractWith, h0]
    exact key _ hS
  · unfold PcsClaim.Holds
    rw [map_ofK_wordsOf (hmem hfs).1 (hmem hfs).2]
    exact hclaim

/-- **Correctness of the deployed extractor given the static condition**: `extract_of_static` at
level `0`'s certified threshold and degree (`pcsCodes`). -/
theorem extract_of_static_deployed {R : HashRefs} [DecidablePred R.prog] (hR : PcsRefs R)
    (hprog : ∀ x : Bytes, x.length = 47 → R.prog x) {shape : Shape} {level : Level}
    (h0 : levelZero shape = some level) {commitment : Commitment} {claim : PcsClaim shape.n}
    {evals : List (Bytes × Digest256)} {ℓ : Log} {k : ℕ}
    (hpre : lookupEvaluation evals = lookH (ℓ.take k))
    (hfail : ¬ Fail R ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hcoll : ¬ OodColl shape.logInvRate (fun s ↦ (pcsCodes s 0).A) (fun s ↦ (pcsCodes s 0).D) ℓ)
    (hfit : ¬ NonConstFit (fun s ↦ (pcsCodes s 0).A) (fun s ↦ (pcsCodes s 0).D) shape commitment
      k ℓ)
    {o₀ o₁ : List E} (hp₀ : partialPoint (lookH ℓ) shape commitment.root 0 = o₀.map some)
    (hp₁ : partialPoint (lookH ℓ) shape commitment.root 1 = o₁.map some)
    (hst : Static level (pcsCodes shape 0).A (pcsCodes shape 0).D
      (wordAt ℓ level shape commitment.root) commitment claim o₀ o₁) :
    ∃ words, pcsExtract shape commitment evals = some words ∧ claim.Holds words := by
  have hv := valid_of_levelZero h0
  obtain ⟨hlev, hi⟩ := pcsCodes_zero h0
  have hDA := D_lt_A hv hi
  have hD : (pcsCodes shape 0).D < 2 ^ level.logLaneLen := by
    rw [D_eq hv hi, hlev, show level.logLaneLen = Nat.clog 2 level.laneLen from
      log2Ceil_eq_clog _]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) level.laneLen
    have := Nat.two_pow_pos (Nat.clog 2 level.laneLen)
    omega
  exact extract_of_static hR hprog (A := fun s ↦ (pcsCodes s 0).A)
    (D := fun s ↦ (pcsCodes s 0).D) h0 hDA hD hpre hfail hroot hcoll hfit hp₀ hp₁ hst

end LeanPcs

end
