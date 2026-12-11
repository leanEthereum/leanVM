module

public import LeanSphincs.Proof.Own.Pay
public import LeanSphincs.Proof.ScanSigner.Scan

@[expose] public section

/-! The count of cached digests at the adversary's own count (`CountInvOwn`) through the steps of a run: a paid
query adds at most one cached digest and takes one unit, a signing call adds at most `digestAttemptLimit`
cached digests of its message and none of the others. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {parameter : PublicParameter} {data : PublicData} {Qtot : ℕ} {L : QueryLog SigningSpec} {s : State} {y : ℕ}

/-- A message whose signature was not requested has at most `Qtot - y` cached digests. -/
theorem countInvOwn_live (hC : CountInvOwn parameter data Qtot L s y) (m : Message)
    (hm : ∀ entry ∈ L, entry.1 ≠ m) : cachedCount parameter data m s + y ≤ Qtot := by
  have h := hC m
  rwa [ite_eq_left hm, Nat.add_zero] at h

/-- Every message has at most `Qtot + digestAttemptLimit` cached digests. -/
theorem countInvOwn_le (hC : CountInvOwn parameter data Qtot L s y) (m : Message) :
    cachedCount parameter data m s ≤ Qtot + digestAttemptLimit := by
  have h := hC m
  split_ifs at h <;> omega

/-- A message has at most as many cached digests as there are randomizers: the count invariant of the
interpreter budget holds for a total large enough. -/
theorem countInv_card (parameter : PublicParameter) (data : PublicData) (s : State) (budget : ℕ) :
    CountInv parameter data (Fintype.card Randomness + budget) s budget := fun m => by
  have h : cachedCount parameter data m s ≤ Fintype.card Randomness :=
    (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
  omega

/-- A new pair adds at most one cached digest and takes one unit. -/
theorem countInvOwn_withPair (hC : CountInvOwn parameter data Qtot L s (y + 1)) (p : Pair)
    (u : DigestCall → HashOutput) : CountInvOwn parameter data Qtot L (withPair parameter data s p u) y :=
  fun m => by
    have h1 := count_withPair (parameter := parameter) (data := data) m s p u
    exact le_trans (by omega) (hC m)

/-- A paid query adds at most one cached digest and takes one unit. -/
theorem countInvOwn_ordinary (x : HashInput) (hC : CountInvOwn parameter data Qtot L s (y + 1))
    (r : HashOutput × State) (hr : r ∈ support (ordinaryStep model x s.known s)) :
    CountInvOwn parameter data Qtot L r.2 y := by
  intro m
  have h1 : cachedCount parameter data m r.2 ≤ cachedCount parameter data m s + 1 := by
    rw [cachedCount_eq, cachedCount_eq]
    exact costStep_card_le model _ (.inl (.inr (.inl x))) s r (by rw [costStep_ordinary]; exact hr)
  have h2 := hC m
  omega

/-- The scan from `ρ` caches a digest block of its message only at a randomizer it tries: `ρ`, `ρ + 1`, … -/
theorem scan_cached (m : Message) : ∀ (attempts : ℕ) (ρ : Randomness) (budget : ℕ) (s : State)
    (out : Run HashInput Coordinate (Option Signature) × State),
    out ∈ support (interp tg initial model (signCostSourceLoop parameter data m attempts ρ) budget s) →
    ∀ ρ', out.2.cache (blk parameter data m ρ') ≠ none →
      s.cache (blk parameter data m ρ') ≠ none ∨ ∃ j < attempts, ρ' = (nextRand ^ j) ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro ρ budget s out hout ρ' h
      rw [signCostSourceLoop, interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout] at h
      exact Or.inl h
  | succ attempts ih =>
      intro ρ budget s out hout ρ' h
      rw [signCostSourceLoop_succ, interp_ordinary] at hout
      split_ifs at hout with hb
      · rw [support_bind] at hout
        obtain ⟨res, hres, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        have hrest := ordinaryStep_cache_ne model _ s res hres
        by_cases hρ : ρ' = ρ
        · exact Or.inr ⟨0, Nat.succ_pos _, by rw [hρ]; rfl⟩
        · have hne : blk parameter data m ρ' ≠ blk parameter data m ρ := blk_ne_of_ne parameter data m hρ
          by_cases hl : Landed (blockIndex res.1)
          · rw [ite_eq_left hl] at ho
            have hkeep := finish_keeps_msg tg initial model parameter data m ρ (budget - 1) res.2 o ho
              (blk parameter data m ρ') (msgInput_digestInput parameter data.root m ρ' firstCall)
              (fun call => GraphView.pblk_ne_of_ne parameter data m hρ firstCall call)
            left
            change o.2.cache (blk parameter data m ρ') ≠ none at h
            rwa [hkeep, hrest _ hne] at h
          · rw [ite_eq_right hl] at ho
            rcases ih (nextRand ρ) (budget - 1) res.2 o ho ρ' h with h1 | ⟨j, hj, hj'⟩
            · left
              rwa [hrest _ hne] at h1
            · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by rw [hj', pow_succ, Equiv.Perm.mul_apply]⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at h
        exact Or.inl h

/-- A scan of `attempts` trials adds at most `attempts` cached digests of its message. -/
theorem scan_cachedCount_le (m : Message) (attempts : ℕ) (ρ : Randomness) (budget : ℕ) (s : State)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSourceLoop parameter data m attempts ρ) budget s)) :
    cachedCount parameter data m out.2 ≤ cachedCount parameter data m s + attempts := by
  unfold cachedCount
  have hsub : (Finset.univ.filter fun ρ' : Randomness => out.2.cache (blk parameter data m ρ') ≠ none) ⊆
      (Finset.univ.filter fun ρ' : Randomness => s.cache (blk parameter data m ρ') ≠ none) ∪
        (Finset.range attempts).image fun j => (nextRand ^ j) ρ := by
    intro ρ' h
    rw [Finset.mem_filter] at h
    rcases scan_cached tg initial model m attempts ρ budget s out hout ρ' h.2 with h1 | ⟨j, hj, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_image_le.trans (by rw [Finset.card_range])) _

/-- A signing call adds at most `digestAttemptLimit` cached digests of its message. -/
theorem sign_cachedCount_le (m : Message) (budget : ℕ) (s : State)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s)) :
    cachedCount parameter data m out.2 ≤ cachedCount parameter data m s + digestAttemptLimit := by
  have heq : interp tg initial model (signCostSource parameter data m) budget s = _ :=
    interp_liftProb_bind tg initial model _ _ budget s
  rw [heq, support_bind] at hout
  obtain ⟨ρ, _, hout⟩ := Set.mem_iUnion₂.1 hout
  exact scan_cachedCount_le tg initial model m _ ρ budget s out hout

/-- A signing call keeps the cached digests of the other messages. -/
theorem sign_cachedCount_other (m : Message) (budget : ℕ) (s : State)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (m' : Message) (hm' : m' ≠ m) :
    cachedCount parameter data m' out.2 = cachedCount parameter data m' s := by
  unfold cachedCount
  refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
  have hk : out.2.cache (blk parameter data m' ρ) = s.cache (blk parameter data m' ρ) := by
    refine interp_avoids_cache tg initial model _ _ (avoids_source parameter data m) budget s out hout _ ⟨?_, ?_⟩
    · exact msgInput_digestInput parameter data.root m' ρ firstCall
    · intro ρ' call h
      exact hm' (congrArg Prod.fst
        (pblk_injective parameter data
          (show pblk parameter data (m', ρ) firstCall = pblk parameter data (m, ρ') call from h)).1)
  rw [hk]

/-- A signing call on a message whose signature was not requested adds at most `digestAttemptLimit` cached
digests of this message, and none of the others. -/
theorem countInvOwn_sign (m : Message) (hC : CountInvOwn parameter data Qtot L s y)
    (hm : ∀ entry ∈ L, entry.1 ≠ m) (budget : ℕ)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) :
    CountInvOwn parameter data Qtot (L ++ [⟨m, r⟩]) out.2 y := by
  intro m'
  by_cases hm' : m' = m
  · subst hm'
    have h1 := sign_cachedCount_le tg initial model m' budget s out hout
    have h2 := countInvOwn_live hC m' hm
    rw [ite_eq_right fun h => h ⟨m', r⟩ (List.mem_append_right _ (List.mem_singleton_self _)) rfl]
    omega
  · rw [sign_cachedCount_other tg initial model m budget s out hout m' hm']
    have hiff : (∀ entry ∈ L ++ [(⟨m, r⟩ : (message : Message) × Option Signature)], entry.1 ≠ m') ↔
        ∀ entry ∈ L, entry.1 ≠ m' := by
      constructor
      · exact fun h entry he => h entry (List.mem_append_left _ he)
      · intro h entry he
        rcases List.mem_append.1 he with he | he
        · exact h entry he
        · rw [List.mem_singleton.1 he]
          exact fun heq => hm' heq.symm
    have h := hC m'
    simp only [hiff]
    exact h

/-- At the start no digest is cached. -/
theorem countInvOwn_start (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (known : HiddenReveal.Knowledge Coordinate) (Qtot : ℕ) :
    CountInvOwn parameter data Qtot [] (DebtState.start initial known) Qtot := by
  intro m
  have h0 : cachedCount parameter data m (DebtState.start initial known) = 0 := by
    unfold cachedCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ρ _ h
    exact h (hclean (m, ρ) firstCall)
  rw [h0, zero_add]
  exact Nat.le_add_right _ _

end leanSphincs.Security.ForsPotential
