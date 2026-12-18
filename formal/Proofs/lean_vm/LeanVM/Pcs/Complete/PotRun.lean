module

public import LeanVM.Pcs.Complete.PotProgram
public import LeanVM.Pcs.Complete.WithHash
public import LeanVM.Protocol.Compile.Rom.Complete

/-!
# The runs of leanPCS against a log's answers

With every call answered from a log `ℓ` (`lookH ℓ`, `lookF ℓ`, in `Option`):

* `runWithHash_sampled`: every value a verifier's program returns that only continues with
  challenges of the log (`Draws`) meets its postcondition, as every challenge a run samples is the
  challenge of a permutation answer of the log (`Sampled`);
* `runFromWithHash_eq_some_none`: the prover's run fails only at a proof-of-work search that finds
  no nonce, at a sponge the prover keeps (`ProverSp`);
* `one_le_powPot_of_findNonceM`: such a search failing against the log costs a whole proof of
  work.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom
open LeanVM.Prover (Script Tree findNonceM buildTreeWithHash)

/-! ## The challenges of a run -/

/-- **A challenge of the log**: the challenge of a permutation answer it holds. -/
def Sampled (ℓ : Log) (c : E) : Prop := ∃ t u, lookF ℓ t = some u ∧ challengeOf u = c

/-- A sponge whose waiting challenge, if any, is one of the log. -/
def GoodSp (ℓ : Log) (sp : Sponge) : Prop := ∀ c, sp.ground = some c → Sampled ℓ c

theorem goodSp_of_ground_none {ℓ : Log} {sp : Sponge} (h : sp.ground = none) : GoodSp ℓ sp := by
  intro c hc
  rw [h] at hc
  cases hc

theorem absorb_option_ground {F : KeccakState → Option KeccakState} {sp sp' : Sponge} {x : E} {tag : Nat}
    (h : Compile.absorb (m := Option) F sp x tag = some sp') : sp'.ground = sp.ground := by
  rw [absorb_option] at h
  split at h
  · obtain ⟨u, -, rfl⟩ := h
    rfl
  · subst h
    rfl

theorem squeeze_sampled {ℓ : Log} {sp : Sponge} (hsp : GoodSp ℓ sp) {r : E × Sponge}
    (h : squeeze (m := Option) (lookF ℓ) sp = some r) : Sampled ℓ r.1 ∧ r.2.ground = none := by
  rcases hg : sp.ground with _ | c
  · obtain ⟨u, hu, rfl⟩ := (squeeze_option _ hg r).mp h
    exact ⟨⟨_, u, hu, rfl⟩, rfl⟩
  · rw [squeeze_ground _ hg] at h
    cases h
    exact ⟨hsp c hg, rfl⟩

theorem absorbNonce_sampled {ℓ : Log} {sp : Sponge} {n : E} {r : UInt64 × Sponge}
    (h : absorbNonce (m := Option) (lookF ℓ) sp n = some r) : GoodSp ℓ r.2 := by
  obtain ⟨sp1, -, u, hu, rfl⟩ := (absorbNonce_option _ _ _ _).mp h
  intro c hc
  cases hc
  exact ⟨_, u, hu, rfl⟩

/-- **Every challenge a run samples is one of the log.** If the program only continues with the
log's challenges (`Draws`) and its run against the log returns, the value meets the
postcondition. -/
theorem runWithHash_sampled (ℓ : Log) {A : Type} {Q : A → Prop} :
    ∀ (P : PcsProgram A) (s : VerifierProgramState), Draws (Sampled ℓ) Q P → GoodSp ℓ s.sponge →
      ∀ a s', runWithHash (M := Option) (lookH ℓ) (lookF ℓ) P s = some (some (a, s')) → Q a := by
  intro P
  induction P with
  | ret a =>
    intro s hd _ a' s' h
    simp only [runWithHash] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hd
  | fail =>
    intro s _ _ a s' h
    simp [runWithHash] at h
  | read k ih =>
    intro s hd hs a s' h
    simp only [runWithHash] at h
    split at h
    · have hg : s.sponge.ground = none := by assumption
      obtain ⟨sp', hsp', h⟩ := Option.bind_eq_some_iff.mp h
      refine ih _ _ (hd _) ?_ a s' h
      exact goodSp_of_ground_none (by dsimp only; rw [absorb_option_ground hsp']; exact hg)
    · simp at h
  | sample k ih =>
    intro s hd hs a s' h
    simp only [runWithHash] at h
    obtain ⟨⟨c, sp'⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc, hg⟩ := squeeze_sampled hs hr
    exact ih c _ (hd c hc) (goodSp_of_ground_none hg) a s' h
  | grind bits k ih =>
    intro s hd hs a s' h
    simp only [runWithHash] at h
    split at h
    · obtain ⟨⟨pow, sp'⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · exact ih _ hd (absorbNonce_sampled hr) a s' h
      · simp at h
    · simp at h
  | commit height width row k ih =>
    intro s hd hs a s' h
    simp only [runWithHash] at h
    split at h
    · have hg : s.sponge.ground = none := by assumption
      obtain ⟨sp0, h0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      refine ih _ hd ?_ a s' h
      exact goodSp_of_ground_none (by
        dsimp only; rw [absorb_option_ground h1, absorb_option_ground h0]; exact hg)
    · simp at h
  | query i ps c k ih =>
    intro s hd hs a s' h
    simp only [runWithHash] at h
    split at h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      rcases r with _ | ⟨openings, rest⟩
      · simp at h
      · dsimp only at h
        refine ih _ _ (hd _) ?_ a s' h
        exact hs
    · simp at h

/-! ## Where the prover's run fails -/

/-- **The prover's run fails only at a proof of work.** If every proof of work of the program asks
for `b` bits and the prover's run, with the calls answered in `Option`, fails, then some
proof-of-work search of `b` bits finds no nonce below the fuel, at a sponge the prover keeps. -/
theorem runFromWithHash_eq_some_none {H : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} (fuel b : Nat) {A B : Type} :
    ∀ (P : PcsProgram A) (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      Grinds b P → ProverSp sp → runFromWithHash (M := Option) H F fuel P S sp cs = some none →
      ∃ sp', ProverSp sp' ∧ findNonceM F b sp' fuel = some none := by
  intro P
  induction P with
  | ret a => intro S sp cs _ _ h; simp [runFromWithHash] at h
  | fail => intro S sp cs _ _ h; simp [runFromWithHash] at h
  | read k ih =>
    intro S sp cs hg hsp h
    simp only [runFromWithHash] at h
    obtain ⟨sp', hsp', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    rcases r with _ | r
    · exact ih _ _ _ _ (hg _) (proverSp_absorb hsp hsp') hr
    · simp at h
  | sample k ih =>
    intro S sp cs hg hsp h
    simp only [runFromWithHash] at h
    obtain ⟨⟨c, sp'⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih c _ _ _ (hg c) (proverSp_squeeze hsp hr) h
  | grind bits k ih =>
    intro S sp cs hg hsp h
    simp only [runFromWithHash] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    rcases o with _ | n
    · exact ⟨sp, hsp, hg.1 ▸ ho⟩
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      have hsp' : ProverSp r.2 := by
        obtain ⟨sp', -, u, -, rfl⟩ := (absorbNonce_option _ _ _ _).mp hr
        exact ⟨by simp, by simp⟩
      rcases t with _ | t
      · exact ih _ _ _ hg.2 hsp' ht
      · simp at h
  | commit height width row k ih =>
    intro S sp cs hg hsp h
    simp only [runFromWithHash] at h
    obtain ⟨tree, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sp0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    rcases r with _ | r
    · exact ih _ _ _ hg (proverSp_absorb (proverSp_absorb hsp h0) h1) hr
    · simp at h
  | query i ps c k ih =>
    intro S sp cs hg hsp h
    simp only [runFromWithHash] at h
    split at h
    · simp at h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      rcases r with _ | r
      · exact ih _ _ _ _ (hg _) hsp hr
      · simp at h

/-! ## The cost of a failed search -/

/-- **A failed proof-of-work search costs a whole proof of work.** If the prover's search of `b ≤
bits` bits finds no nonce below the fuel with every query answered from the log `ℓ`, the proof-of-work
potential of `ℓ` is at least one. -/
theorem one_le_powPot_of_findNonceM {bits fuel b : ℕ} (hfuel : fuel ≤ 2 ^ 64) (hfuel0 : fuel ≠ 0)
    (hbB : b ≤ bits) {ℓ : Log} {sp : Sponge} (hsp : ProverSp sp)
    (hf : findNonceM (lookF ℓ) b sp fuel = some none) : 1 ≤ powPot bits fuel ℓ := by
  have hall' := findNonceM_eq_some_none hf
  have hall : ∀ n < fuel, ∃ r, absorbNonce (lookF ℓ) sp (nonceOf n) = some r ∧
      passK bits r.2.state = false ∧ r.1 = Keccak.lane r.2.state 3 := fun n hn ↦ by
    obtain ⟨r, hr, hp⟩ := hall' n hn
    obtain ⟨-, -, u, -, hru, hsu, -⟩ := absorbNonce_option' hr
    refine ⟨r, hr, ?_, by rw [hru, hsu]⟩
    by_contra hB
    have := powOk_of_passK hbB (by simpa using hB)
    rw [hru] at hp
    rw [hsu, hp] at this
    cases this
  obtain ⟨κ, hκ, hnon⟩ : ∃ κ : PowKey, KeyOk κ ∧ ∀ n < fuel, ∃ u,
      lookF ℓ (nonceInput κ.1 κ.2 n) = some u ∧ passK bits u = false := by
    by_cases h4 : sp.pending.length = 4
    · obtain ⟨r0, hr0, -⟩ := hall 0 (Nat.pos_of_ne_zero hfuel0)
      obtain ⟨c0, ps0, u0, -, -, -, -, hif⟩ := absorbNonce_option' hr0
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨-, v, hv, -⟩ := hif
      refine ⟨(capOf v, []), ⟨by simp, by simp⟩, fun n hn ↦ ?_⟩
      obtain ⟨r, hr, hp, -⟩ := hall n hn
      obtain ⟨c, ps, u, hu, -, hsu, -, hif⟩ := absorbNonce_option' hr
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨rfl, v', hv', rfl⟩ := hif
      rw [hv] at hv'
      cases hv'
      exact ⟨u, hu, by rw [← hsu]; exact hp⟩
    · refine ⟨(capOf sp.state, sp.pending), ⟨by dsimp only; have := hsp.1; omega, hsp.2⟩,
        fun n hn ↦ ?_⟩
      obtain ⟨r, hr, hp, -⟩ := hall n hn
      obtain ⟨c, ps, u, hu, -, hsu, -, hif⟩ := absorbNonce_option' hr
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨rfl, rfl⟩ := hif
      exact ⟨u, hu, by rw [← hsu]; exact hp⟩
  have hS : ¬ Solved bits fuel ℓ κ := by
    rintro ⟨n, hn, d, hd, hp⟩
    obtain ⟨d', hd', hp'⟩ := hnon n hn
    rw [hd'] at hd
    cases hd
    rw [hp'] at hp
    cases hp
  have hT : (tried fuel ℓ κ).card = fuel := by
    have : tried fuel ℓ κ = Finset.range fuel := by
      refine Finset.filter_true_of_mem fun n hn ↦ ?_
      obtain ⟨d, hd, -⟩ := hnon n (Finset.mem_range.mp hn)
      simp [hd]
    rw [this, Finset.card_range]
  have hterm : powTerm bits fuel ℓ κ = 1 := by
    simp [powTerm, hS, hT]
  have hmem : κ ∈ keys fuel ℓ := by
    obtain ⟨u, hu, -⟩ := hnon 0 (Nat.pos_of_ne_zero hfuel0)
    obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ u).mp hu
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, mem_fIns_of_getElem hi hei,
      keyOf_nonceInput hfuel hκ (Nat.pos_of_ne_zero hfuel0)⟩)
  rw [← hterm]
  exact Finset.single_le_sum (fun _ _ ↦ bot_le) hmem

end LeanPcs.Complete

end
