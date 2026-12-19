module

public import LeanVM.Pcs.Complete.Honest
public import LeanVM.Protocol.Compile.Rom.Complete

/-!
# The rejections of the honest side in the random-oracle model

Against the two random oracles, the honest side (`honestV`) says false only at a proof of work
whose `2^25` nonces all fail. leanVM's potential of the oracles' log bounds it (`powPot`,
`Compile/Rom/Complete.lean`): over the proof-of-work positions in the log, the chance that the
untried nonces all fail a grind of `Whir.queryGrindingBits` bits, which every grind of the
opening is at most.

* `grindRun_eq_some_false`: the run with the roots given says false only at a proof-of-work
  search that finds no nonce, at a sponge the prover keeps;
* `one_le_powPot_of_findNonceBelow`: such a search failing against a log costs a whole proof of
  work;
* `prEvent_romExperiment_le`: after any adversary of `QA` queries, the honest side says false on
  a valid shape with probability at most `(QA + 2^47) (1 - 2^-17)^(2^25)`.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound (Moves)
open LeanVM.Prover (Script findNonceBelow grindTries)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Where the run fails -/

/-- **The run with the roots given says false only at a proof of work.** If every proof of work
of the program asks for at most `B` bits and the run, with the calls answered in `Option`, says
false, then some proof-of-work search of at most `B` bits finds no nonce below the fuel, at a
sponge the prover keeps. -/
theorem grindRun_eq_some_false {F : KeccakState → Option KeccakState} (fuel B : ℕ)
    {A B' : Type} {c : Prop} {Q G : A → Prop} :
    ∀ (P : VerifierProgram A) (S : Option (Script B')) (sp : Sponge) (cs : List (ℕ × Word))
      (roots : List Digest320), Moves (· ≤ B) c Q G P → ProverSp sp →
      grindRun (M := Option) F fuel P S sp cs roots = some false →
      ∃ b sp', b ≤ B ∧ ProverSp sp' ∧ findNonceBelow F b sp' fuel = some none := by
  intro P
  induction P with
  | ret a => intro S sp cs roots _ _ h; simp [grindRun] at h
  | fail => intro S sp cs roots _ _ h; simp [grindRun] at h
  | read k ih =>
    intro S sp cs roots hm hsp h
    simp only [grindRun] at h
    obtain ⟨sp', hsp', h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ _ (hm _) (proverSp_absorb hsp hsp') h
  | sample k ih =>
    intro S sp cs roots hm hsp h
    simp only [grindRun] at h
    obtain ⟨⟨ch, sp'⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih ch _ _ _ _ (hm ch) (proverSp_squeeze hsp hr) h
  | grind bits k ih =>
    intro S sp cs roots hm hsp h
    simp only [grindRun] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    rcases o with _ | n
    · exact ⟨bits, sp, hm.1, hsp, ho⟩
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      have hsp' : ProverSp r.2 := by
        obtain ⟨sp', -, u, -, rfl⟩ := (absorbNonce_option _ _ _ _).mp hr
        exact ⟨by simp, by simp⟩
      exact ih _ _ _ _ hm.2.2 hsp' h
  | commit height width row k ih =>
    intro S sp cs roots hm hsp h
    simp only [grindRun] at h
    obtain ⟨sp0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ hm.2 (proverSp_absorb (proverSp_absorb hsp h0) h1) h
  | query i ps k ih =>
    intro S sp cs roots hm hsp h
    simp only [grindRun] at h
    split at h
    · simp at h
    · exact ih _ _ _ _ _ (hm _) hsp h

/-! ## The cost of a failed search -/

/-- **A failed proof-of-work search costs a whole proof of work.** If the prover's search of `b ≤
bits` bits finds no nonce below the fuel with every query answered from the log `ℓ`, the proof-of-work
potential of `ℓ` is at least one. -/
theorem one_le_powPot_of_findNonceBelow {bits fuel b : ℕ} (hfuel : fuel ≤ 2 ^ 64)
    (hfuel0 : fuel ≠ 0) (hbB : b ≤ bits) {ℓ : Log 4} {sp : Sponge} (hsp : ProverSp sp)
    (hf : findNonceBelow (lookF ℓ) b sp fuel = some none) : 1 ≤ powPot bits fuel ℓ := by
  have hall' := findNonceBelow_eq_some_none hf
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

/-! ## The honest side against a log -/

/-- **A false of the honest side costs a whole proof of work.** If, on a valid shape, with every
query answered from the log `ℓ`, the honest side says false, the potential of `ℓ` is at least
`1`. -/
theorem one_le_powPot_of_honestV {t : Ticket} (hs : t.shape.Valid) {ℓ : Log 4}
    (h : simulateQ (lookImpl ℓ) (honestV t) = some false) :
    1 ≤ powPot Whir.queryGrindingBits grindTries ℓ := by
  obtain ⟨first, rest, hl, -, -, -, hq⟩ := exists_ladder hs
  rw [honestV, honestWith_natural (fun x ↦ simulateQ (lookImpl ℓ) x) (fun a ↦ simulateQ_pure _ a)
    (fun x f ↦ simulateQ_bind _ x f)] at h
  have hF : (fun x ↦ simulateQ (lookImpl ℓ) (callKeccakF1600 x)) = lookF ℓ := by
    funext x
    rw [simulateQ_queryF]
    rfl
  rw [hF] at h
  unfold honestWith at h
  simp only [hl] at h
  obtain ⟨seed, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, sp', hb, hsp', hf⟩ := grindRun_eq_some_false grindTries Whir.queryGrindingBits _ _ _ _
    _ (moves_verifyWhir le_rfl _ hq _ _ _ _ _) ⟨by simp, by simp⟩ h
  exact one_le_powPot_of_findNonceBelow (by norm_num [grindTries]) (by norm_num [grindTries]) hb
    hsp' hf

/-- **The honest side's rejections in the random-oracle model**: after an adversary of at most
`QA` queries to the two random oracles, the honest side says false on a ticket of a valid shape
with probability at most `(QA + 2^47) (1 - 2^-17)^(2^25)`. -/
theorem prEvent_romExperiment_le (A : OracleComp KeccakCalls Ticket) {QA : ℕ}
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A honestV}[z.1.1.shape.Valid ∧ z.1.2 = false] ≤
      ((QA + 2 ^ 47 : ℕ) : ℝ≥0∞) * missProb Whir.queryGrindingBits ^ grindTries :=
  prEvent_romExperiment_le_powPot (by decide) (by norm_num [grindTries]) A honestV hA
    isTotalQueryBound_honestV (fun t ↦ t.shape.Valid)
    fun _ _ hE _ hV ↦ one_le_powPot_of_honestV hE hV

end LeanPcs.Complete

end
