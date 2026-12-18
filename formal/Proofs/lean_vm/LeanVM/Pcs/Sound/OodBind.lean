module

public import LeanVM.Pcs.Sound.Extractor
public import LeanVM.Protocol.ToVCVio.Rom.CostPotential
import LeanVM.Protocol.Compile.Rom.Encoding
import ToCslib.Probability.UniformOn

/-!
# The commitment binds: the probabilities of the extractor's events

The events of `extractOn_of_static` (`Pcs/Sound/ExtractStatic.lean`) are rare in the random-oracle
experiment split at the commitment (`commitRun`): a commit phase `A₁`, then a second phase `B` (the
opening phase and the verifier) from the log the commit phase left, against the lazily sampled
hash oracle and permutation over one ordered log (`Rom.loggedRO`); the outcome holds the two
outputs, the length `k` of the log at the commitment and the final log.

* `prEvent_ood_le`: **(iv) and (v), paid by the out-of-domain queries alone.** A coordinate answer
  is uniform in `E` (the last 24 bytes of the first 256 bits of a uniform answer,
  `card_coordinateOf_preimage_le`), and at most `C(L, 2)` of its values make two candidates agree
  that did not, at most `L` make a candidate fit that did not (`card_colliding_le`,
  `card_fitting_le`), `L` a bound on the candidates of a word (`listMax0`). So
  `Pr[OodColl ∨ NonConstFit] ≤ δ · E[K]`, with `δ = (C(L, 2) + L)/2^192` (`oodCost`) and `K` the
  number of entries of the final log at hash inputs of 55 bytes, the length of the input of an
  out-of-domain coordinate with its suffix byte (`oodEntries`): no other query pays. It is
  the potential bound paid by a cost (`Rom.lintegral_run_loggedRO_add_le_of_costStep`) on each
  phase, the second phase's bound the first's leaf condition.
* `oodCost_le`, `prEvent_ood_pcsEps_le`: at the deployed list bound `2^11`, `δ ≤ 2^-160`, the
  cost of a query in the round-by-round analysis (`pcsEps`).
* `lintegral_oodEntries_le`, `prEvent_ood_queries_le`: `E[K]` is at most the number of queries,
  so the events have probability at most `2^-160` for each query.
* `prEvent_rootHit_le` (iii): each fresh hash answer after the commitment is the committed root
  with probability `2^-320`, so `RootHit` has probability at most `Q/2^320` over the `Q` queries
  of the second phase.
-/

@[expose] public section

/- The enumerations of the digests and of the states must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState instFintypeVector

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable (rd : WordReading)

/-! ## The experiment split at the commitment -/

/-- **The logged experiment split at the commitment**: the commit phase `A₁` against the logged
oracles (`Rom.loggedRO`) from the empty log, then the second phase `B` on its output, from the log
the commit phase left. The outcome is the two outputs, the length of the log at the commitment,
and the final log. -/
noncomputable def commitRun {γ β : Type} (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) : ProbComp ((γ × β) × ℕ × Rom.Log 5) :=
  (simulateQ Rom.loggedRO A₁).run [] >>= fun p ↦
    (fun r : β × Rom.Log 5 ↦ ((p.1, r.1), p.2.length, r.2)) <$>
      (simulateQ Rom.loggedRO (B p.1)).run p.2

/-! ## The counts of one fresh answer -/

/-- **The out-of-domain entries of a log**: its hash entries at inputs of 55 bytes, the length of
the input of an out-of-domain coordinate (`oodInput`) with its suffix byte. -/
def oodEntries (ℓ : Rom.Log 5) : ℕ :=
  Rom.countL (fun x : Bytes ↦ x.length = 55) ℓ

/-- **The cost of an out-of-domain query** for the out-of-domain events, at a bound `L` on the
candidates of a word: `(C(L, 2) + L)/2^192`. -/
noncomputable def oodCost (L : ℕ) : ℝ≥0∞ := ((L.choose 2 + L : ℕ) : ℝ≥0∞) / 2 ^ 192

theorem oodCost_ne_top (L : ℕ) : oodCost L ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)

/-- **At the deployed list bound, an out-of-domain query costs at most `2^-160`.** -/
theorem oodCost_le : oodCost (2 ^ 11) ≤ 2⁻¹ ^ 160 := by
  rw [oodCost, ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have h : (2 ^ 11).choose 2 + 2 ^ 11 ≤ 2 ^ 32 := by decide +kernel
  calc (((2 ^ 11).choose 2 + 2 ^ 11 : ℕ) : ℝ≥0∞) * 2 ^ 160 ≤ ((2 ^ 32 : ℕ) : ℝ≥0∞) * 2 ^ 160 := by
        gcongr
    _ = 2 ^ 192 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

/-- `X / 2^320 ≤ M / 2^192` for `X ≤ M·2^128`, `2^320` the number of answers. -/
private theorem div_card_le {X M : ℕ} (h : X ≤ M * 2 ^ 128) :
    (X : ℝ≥0∞) / Fintype.card Digest320 ≤ (M : ℝ≥0∞) / 2 ^ 192 := by
  rw [Compile.Rom.card_vec 5 _]
  calc (X : ℝ≥0∞) / ((2 ^ (64 * 5) : ℕ) : ℝ≥0∞) ≤ ((M * 2 ^ 128 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        gcongr
    _ = (M : ℝ≥0∞) / 2 ^ 192 := by
        rw [show (2 : ℝ≥0∞) ^ 320 = 2 ^ 192 * 2 ^ 128 by rw [← pow_add], Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

open Classical in
/-- **At most `C(L, 2)·2^128` answers to a fresh query make two candidates collide**, `L` a bound
on the candidates of a word at the rate. -/
theorem card_collStep_le {logInvRate L : ℕ}
    (hL : ∀ n, Shape.Valid ⟨n, logInvRate⟩ → listMax0 ⟨n, logInvRate⟩ ≤ L) {ℓ : Rom.Log 5}
    {x : Bytes} (hx : Rom.lookL ℓ x = none) :
    (Finset.univ.filter fun u : Digest320 ↦ CollStep rd logInvRate ℓ (.inl (x, u))).card ≤
      L.choose 2 * 2 ^ 128 := by
  by_cases hex : ∃ (n : ℕ) (root : Digest320) (b : ℕ), Shape.Valid ⟨n, logInvRate⟩ ∧ b < n ∧
      x = oodInput n root b ++ [keccakTag]
  · obtain ⟨n, root, b, hv, hb, rfl⟩ := hex
    have hn : n < 256 := hv.n_lt
    obtain ⟨hfin, hcard⟩ := candidates_facts hv (rd (Rom.lookL ℓ) ⟨n, logInvRate⟩ root)
    let T : Finset E := Finset.univ.filter fun c ↦
      ∃ q ∈ candsAt rd ℓ ⟨n, logInvRate⟩ root, ∃ q' ∈ candsAt rd ℓ ⟨n, logInvRate⟩ root,
        ¬ AgreeOn q q' (pointAt ℓ n root) ∧ AgreeOn q q' ((pointAt ℓ n root).set b (some c))
    have hT : T.card ≤ L.choose 2 :=
      (card_colliding_le hfin (pointAt_getElem?_fresh hb hx)).trans
        (Nat.choose_le_choose 2 (hcard.trans (hL n hv)))
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_)
      ((card_coordinateOf_preimage_le T).trans (Nat.mul_le_mul_right _ hT))
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨n', root', b', hv', hb', hxe, q, hq, q', hq', hnag, hag⟩ := hu.2
    have hn' : n' < 256 := hv'.n_lt
    obtain ⟨rfl, rfl, rfl⟩ := oodInput_inj hn hn' (by omega) (by omega)
      (List.append_cancel_right hxe)
    rw [pointAt_append_fresh hn hb hx] at hag
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, q', hq', hnag, hag⟩
  · refine le_of_eq_of_le (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
      (Nat.zero_le _)
    rintro u - ⟨n, root, b, hv, hb, hxe, -⟩
    exact hex ⟨n, root, b, hv, hb, hxe⟩

open Classical in
/-- **At most `|S|·2^128` answers to a fresh query make a stack of `S` fit**, for a finite set `S`
of stacks at a valid shape. -/
theorem card_fitStep_le {shape : Shape} (hv : shape.Valid) (commitment : Commitment)
    {S : Set (Column shape.n)} (hS : S.Finite) {ℓ : Rom.Log 5} {x : Bytes}
    (hx : Rom.lookL ℓ x = none) :
    (Finset.univ.filter fun u : Digest320 ↦ FitStep shape commitment S ℓ (.inl (x, u))).card ≤
      S.ncard * 2 ^ 128 := by
  by_cases hex : ∃ b, b < shape.n ∧ x = oodInput shape.n commitment.root b ++ [keccakTag]
  · obtain ⟨b, hb, rfl⟩ := hex
    have hn := hv.n_lt
    let T : Finset E := Finset.univ.filter fun c ↦
      ∃ q ∈ S, ¬ FitsOn q (pointAt ℓ shape.n commitment.root) commitment.oodValue ∧
        FitsOn q ((pointAt ℓ shape.n commitment.root).set b (some c)) commitment.oodValue
    have hT : T.card ≤ S.ncard := card_fitting_le hS (pointAt_getElem?_fresh hb hx) _
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_)
      ((card_coordinateOf_preimage_le T).trans (Nat.mul_le_mul_right _ hT))
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨b', hb', hxe, q, hq, hnf, hfit⟩ := hu.2
    obtain ⟨-, -, rfl⟩ := oodInput_inj hn hn (by omega) (by omega) (List.append_cancel_right hxe)
    rw [pointAt_append_fresh hn hb hx] at hfit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hnf, hfit⟩
  · refine le_of_eq_of_le (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
      (Nat.zero_le _)
    rintro u - ⟨b, hb, hxe, -⟩
    exact hex ⟨b, hb, hxe⟩

/-! ## The entries of the out-of-domain events -/

/-- **A fresh entry appended to `ℓ` makes an out-of-domain event**, for a commitment output at a
log of length `k`: a collision (`CollStep`), or, from the commitment on and at a valid shape, a
fit of a candidate of the committed word (`FitStep`). -/
def OodStep (shape : Shape) (commitment : Commitment) (k : ℕ) (ℓ : Rom.Log 5) (e : Rom.Entry 5) :
    Prop :=
  CollStep rd shape.logInvRate ℓ e ∨ (shape.Valid ∧ k ≤ ℓ.length ∧
    FitStep shape commitment (candsAt rd (ℓ.take k) shape commitment.root) ℓ e)

/-- The out-of-domain events are the event that some entry of the log is an `OodStep`. -/
theorem badAt_oodStep {shape : Shape} {commitment : Commitment} {k : ℕ} {ℓ : Rom.Log 5} :
    Rom.BadAt (OodStep rd shape commitment k) ℓ ↔
      OodColl rd shape.logInvRate ℓ ∨ NonConstFit rd shape commitment k ℓ := by
  constructor
  · rintro ⟨j, hj, hc | ⟨hv, hkj, hf⟩⟩
    · exact Or.inl ⟨j, hj, hc⟩
    · rw [List.length_take, min_eq_left hj.le] at hkj
      rw [List.take_take, min_eq_left hkj] at hf
      exact Or.inr ⟨hv, j, hj, hkj, hf⟩
  · rintro (⟨j, hj, hc⟩ | ⟨hv, j, hj, hkj, hf⟩)
    · exact ⟨j, hj, Or.inl hc⟩
    · refine ⟨j, hj, Or.inr ⟨hv, ?_, ?_⟩⟩
      · rw [List.length_take, min_eq_left hj.le]
        exact hkj
      · rw [List.take_take, min_eq_left hkj]
        exact hf

/-- At the commitment no fit has occurred: the out-of-domain events of the log are its
collisions. -/
theorem oodColl_of_badAt_oodStep {shape : Shape} {commitment : Commitment} {ℓ : Rom.Log 5}
    (h : Rom.BadAt (OodStep rd shape commitment ℓ.length) ℓ) : OodColl rd shape.logInvRate ℓ := by
  rcases (badAt_oodStep rd).mp h with h | ⟨-, j, hj, hkj, -⟩
  · exact h
  · omega

open Classical in
/-- **The out-of-domain events are paid by the out-of-domain entries**: the indicator that some
entry of the log is an `OodStep` rises, at a fresh query, by at most `oodCost L` for a hash query
of 55 bytes and not at all for another. -/
theorem logCostStep_oodStep (shape : Shape) (commitment : Commitment) (k : ℕ) {L : ℕ}
    (hL : ∀ n, Shape.Valid ⟨n, shape.logInvRate⟩ → listMax0 ⟨n, shape.logInvRate⟩ ≤ L) :
    Rom.LogCostStep
      (fun ℓ : Rom.Log 5 ↦ if Rom.BadAt (OodStep rd shape commitment k) ℓ then 1 else 0)
      (fun ℓ ↦ oodCost L * oodEntries ℓ) := by
  refine Rom.logCostStep_badAt _ _ _ (fun ℓ e h ↦ ?_) (fun ℓ x u h ↦ ?_) fun ℓ x hx _ ↦ ?_
  · rcases h with h | ⟨-, -, h⟩ <;> exact h
  · rcases h with ⟨n, root, b, -, -, rfl, -⟩ | ⟨-, -, b, -, rfl, -⟩ <;> simp [length_oodInput]
  · refine (div_card_le (M := L.choose 2 + L) ?_).trans (le_of_eq rfl)
    refine (Finset.card_le_card (t := (Finset.univ.filter fun u : Digest320 ↦
        CollStep rd shape.logInvRate ℓ (.inl (x, u))) ∪ Finset.univ.filter fun u : Digest320 ↦
        shape.Valid ∧ FitStep shape commitment (candsAt rd (ℓ.take k) shape commitment.root) ℓ
          (.inl (x, u))) fun u hu ↦ ?_).trans ((Finset.card_union_le _ _).trans ?_)
    · rw [Finset.mem_filter] at hu
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hu.2 with h | ⟨hv, -, h⟩
      · exact Or.inl ⟨Finset.mem_univ _, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, hv, h⟩
    · rw [add_mul]
      refine Nat.add_le_add (card_collStep_le rd hL hx) ?_
      by_cases hv : shape.Valid
      · obtain ⟨hfin, hcard⟩ :=
          candidates_facts hv (rd (Rom.lookL (ℓ.take k)) shape commitment.root)
        simp only [hv, true_and]
        exact (card_fitStep_le hv commitment hfin hx).trans
          (Nat.mul_le_mul_right _ (hcard.trans (hL shape.n hv)))
      · simp [hv]

/-! ## The bounds -/

/-- **(iv) and (v), paid by the out-of-domain queries.** In the experiment split at the commitment,
an out-of-domain collision or a non-constant fit after the commitment has probability at most
`oodCost L` times the expected number of out-of-domain entries of the final log, `L` a bound on the
candidates of a word at the rate. -/
theorem prEvent_ood_le {γ β : Type} [MeasurableSpace ((γ × β) × ℕ × Rom.Log 5)]
    [DiscreteMeasurableSpace ((γ × β) × ℕ × Rom.Log 5)] (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) (logInvRate : ℕ) (n : γ → ℕ) (commitment : γ → Commitment)
    {L : ℕ} (hL : ∀ n, Shape.Valid ⟨n, logInvRate⟩ → listMax0 ⟨n, logInvRate⟩ ≤ L) :
    Pr{let z ← commitRun A₁ B}[OodColl rd logInvRate z.2.2 ∨
      NonConstFit rd ⟨n z.1.1, logInvRate⟩ (commitment z.1.1) z.2.1 z.2.2] ≤
      oodCost L * ∫⁻ z, (oodEntries z.2.2 : ℝ≥0∞) ∂𝒟[commitRun A₁ B] := by
  classical
  let _ : MeasurableSpace (γ × Rom.Log 5) := ⊤
  let _ : MeasurableSpace (β × Rom.Log 5) := ⊤
  let c : Rom.Log 5 → ℝ≥0∞ := fun ℓ ↦ oodCost L * oodEntries ℓ
  have hc : ∀ ℓ, c ℓ ≠ ⊤ := fun ℓ ↦
    ENNReal.mul_ne_top (oodCost_ne_top L) (ENNReal.natCast_ne_top _)
  let Φ : γ → ℕ → Rom.Log 5 → ℝ≥0∞ := fun a k ℓ ↦
    if Rom.BadAt (OodStep rd ⟨n a, logInvRate⟩ (commitment a) k) ℓ then 1 else 0
  let ev : (γ × β) × ℕ × Rom.Log 5 → Prop := fun z ↦ OodColl rd logInvRate z.2.2 ∨
    NonConstFit rd ⟨n z.1.1, logInvRate⟩ (commitment z.1.1) z.2.1 z.2.2
  have hev : ∀ z, Set.indicator {z | ev z} (1 : (γ × β) × ℕ × Rom.Log 5 → ℝ≥0∞) z =
      Φ z.1.1 z.2.1 z.2.2 := fun z ↦ by
    rw [Set.indicator_apply]
    exact if_congr (badAt_oodStep rd (shape := ⟨n z.1.1, logInvRate⟩)).symm rfl rfl
  -- the second phase, from the log `p.2` of the commitment
  have hsecond : ∀ p : γ × Rom.Log 5,
      ∫⁻ r, Φ p.1 p.2.length r.2 ∂𝒟[(simulateQ Rom.loggedRO (B p.1)).run p.2] + c p.2 ≤
        (if OodColl rd logInvRate p.2 then 1 else 0) +
          ∫⁻ r, c r.2 ∂𝒟[(simulateQ Rom.loggedRO (B p.1)).run p.2] := by
    intro p
    refine (Rom.lintegral_run_loggedRO_add_le_of_costStep hc
      (logCostStep_oodStep rd ⟨n p.1, logInvRate⟩ (commitment p.1) p.2.length hL) (B p.1) p.2
      (fun r ↦ Φ p.1 p.2.length r.2) (fun r ↦ c r.2) fun _ _ ↦ le_rfl).trans ?_
    gcongr
    by_cases h : Rom.BadAt (OodStep rd ⟨n p.1, logInvRate⟩ (commitment p.1) p.2.length) p.2
    · rw [ite_eq_left h, ite_eq_left (oodColl_of_badAt_oodStep rd h)]
    · rw [ite_eq_right h]
      exact zero_le
  -- the commit phase, from the empty log
  have hfirst := Rom.lintegral_run_loggedRO_add_le_of_costStep hc
    (Rom.logCostStep_badAt (CollStep rd logInvRate) _ (oodCost L) (fun _ _ h ↦ h)
      (fun ℓ x u h ↦ by obtain ⟨_, _, _, -, -, rfl, -⟩ := h; simp [length_oodInput])
      fun ℓ x hx _ ↦ (div_card_le (card_collStep_le rd hL hx)).trans
        (ENNReal.div_le_div_right (by exact_mod_cast Nat.le_add_right _ _) _))
    A₁ []
    (fun p ↦ ∫⁻ r, Φ p.1 p.2.length r.2 ∂𝒟[(simulateQ Rom.loggedRO (B p.1)).run p.2])
    (fun p ↦ ∫⁻ r, c r.2 ∂𝒟[(simulateQ Rom.loggedRO (B p.1)).run p.2])
    fun p _ ↦ hsecond p
  rw [ite_eq_right Rom.not_badAt_nil, zero_add] at hfirst
  have hzero : c [] = 0 := by simp [c, oodEntries]
  rw [hzero, add_zero] at hfirst
  -- the two sides, phase by phase
  rw [prEvent_eq_evalDist_of_discrete _ ev, ← lintegral_indicator_one MeasurableSet.of_discrete,
    ← lintegral_const_mul' _ _ (oodCost_ne_top L)]
  unfold commitRun
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  simp only [lintegral_evalDist_map_of_discrete, hev]
  exact hfirst

/-- The candidates of a word at a valid shape are at most `2^11`. -/
theorem listMax0_le {shape : Shape} (hv : shape.Valid) : listMax0 shape ≤ 2 ^ 11 := by
  obtain ⟨_, _, F⟩ := level0Facts hv
  exact F.hL11

/-- **(iv) and (v), at the deployed list bound**: an out-of-domain collision or a non-constant fit
after the commitment has probability at most `2^-160` times the expected number of out-of-domain
entries of the final log. -/
theorem prEvent_ood_pcsEps_le {γ β : Type} [MeasurableSpace ((γ × β) × ℕ × Rom.Log 5)]
    [DiscreteMeasurableSpace ((γ × β) × ℕ × Rom.Log 5)] (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) (logInvRate : ℕ) (n : γ → ℕ) (commitment : γ → Commitment) :
    Pr{let z ← commitRun A₁ B}[OodColl rd logInvRate z.2.2 ∨
      NonConstFit rd ⟨n z.1.1, logInvRate⟩ (commitment z.1.1) z.2.1 z.2.2] ≤
      pcsEps * ∫⁻ z, (oodEntries z.2.2 : ℝ≥0∞) ∂𝒟[commitRun A₁ B] :=
  (prEvent_ood_le rd A₁ B logInvRate n commitment fun _ hv ↦ listMax0_le hv).trans
    (mul_le_mul_left (oodCost_le.trans_eq (by rw [pcsEps, securityBits])) _)

/-- **The out-of-domain entries are at most the queries**: the expected number of such entries
of the final log is at most the number of queries of the two phases. -/
theorem lintegral_oodEntries_le {γ β : Type} [MeasurableSpace ((γ × β) × ℕ × Rom.Log 5)]
    [DiscreteMeasurableSpace ((γ × β) × ℕ × Rom.Log 5)] (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) (Q₁ Q : ℕ) (hA₁ : IsTotalQueryBound A₁ Q₁)
    (hB : ∀ a, IsTotalQueryBound (B a) Q) :
    ∫⁻ z, (oodEntries z.2.2 : ℝ≥0∞) ∂𝒟[commitRun A₁ B] ≤ ((Q₁ + Q : ℕ) : ℝ≥0∞) := by
  let _ : MeasurableSpace (γ × Rom.Log 5) := ⊤
  let _ : MeasurableSpace (β × Rom.Log 5) := ⊤
  have hstep : ∀ c : ℝ≥0∞,
      Rom.LogFreshStepBound (fun ℓ : Rom.Log 5 ↦ (oodEntries ℓ : ℝ≥0∞) + c) 1 := by
    intro c
    rw [Rom.logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s _ ↦ ?_⟩
    · simp only [oodEntries, Rom.countL_append_inl, Rom.sum_const_div_card]
      rw [add_right_comm]
      gcongr ?_ + _
      split <;> simp
    · simp only [oodEntries, Rom.countL_append_inr, Rom.sum_const_div_card]
      exact le_self_add
  have hsecond : ∀ p : γ × Rom.Log 5,
      ∫⁻ r, (oodEntries r.2 : ℝ≥0∞) ∂𝒟[(simulateQ Rom.loggedRO (B p.1)).run p.2] ≤
        (oodEntries p.2 : ℝ≥0∞) + Q := fun p ↦ by
    have h := Rom.lintegral_run_le_of_freshStepBound Rom.loggedRO_isLazySampler (hstep 0) (B p.1)
      Q (hB p.1) p.2 (fun r ↦ (oodEntries r.2 : ℝ≥0∞)) fun _ _ ↦ le_self_add
    rwa [add_zero, mul_one] at h
  have hfirst := Rom.lintegral_run_le_of_freshStepBound Rom.loggedRO_isLazySampler (hstep Q) A₁ Q₁
    hA₁ [] (fun p ↦ ∫⁻ r, (oodEntries r.2 : ℝ≥0∞) ∂𝒟[(simulateQ Rom.loggedRO (B p.1)).run p.2])
    fun p _ ↦ hsecond p
  unfold commitRun
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  simp only [lintegral_evalDist_map_of_discrete]
  refine hfirst.trans (le_of_eq ?_)
  simp [oodEntries, add_comm]

/-- **(iv) and (v), paid by every query**: an out-of-domain collision or a non-constant fit after
the commitment has probability at most `2^-160` for each query of the two phases. -/
theorem prEvent_ood_queries_le {γ β : Type} (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) (logInvRate : ℕ) (n : γ → ℕ) (commitment : γ → Commitment)
    (Q₁ Q : ℕ) (hA₁ : IsTotalQueryBound A₁ Q₁) (hB : ∀ a, IsTotalQueryBound (B a) Q) :
    Pr{let z ← commitRun A₁ B}[OodColl rd logInvRate z.2.2 ∨
      NonConstFit rd ⟨n z.1.1, logInvRate⟩ (commitment z.1.1) z.2.1 z.2.2] ≤
      ((Q₁ + Q : ℕ) : ℝ≥0∞) * pcsEps := by
  let _ : MeasurableSpace ((γ × β) × ℕ × Rom.Log 5) := ⊤
  rw [mul_comm]
  exact (prEvent_ood_pcsEps_le rd A₁ B logInvRate n commitment).trans
    (mul_le_mul_right (lintegral_oodEntries_le A₁ B Q₁ Q hA₁ hB) _)

/-- **(iii) The root is hit after the commitment** with probability at most `Q/2^320`, `Q` the
queries of the second phase. -/
theorem prEvent_rootHit_le {γ β : Type} (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) (root : γ → Digest320) (Q : ℕ)
    (hB : ∀ a, IsTotalQueryBound (B a) Q) :
    Pr{let z ← commitRun A₁ B}[RootHit (root z.1.1) z.2.1 z.2.2] ≤ (Q : ℝ≥0∞) / 2 ^ 320 := by
  classical
  unfold commitRun
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  obtain ⟨bad, hbad⟩ : ∃ bad : Rom.Log 5 → Rom.Entry 5 → Prop, ∀ ℓ e,
      bad ℓ e ↔ p.2.length ≤ ℓ.length ∧ ∃ x, e = .inl (x, root p.1) := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hstep : Rom.LogFreshStepBound (fun ℓ : Rom.Log 5 ↦ if Rom.BadAt bad ℓ then (1 : ℝ≥0∞) else 0)
      (1 / 2 ^ 320) := by
    refine Rom.logFreshStepBound_badAt bad _ (fun ℓ e h ↦ ?_) fun ℓ x _ ↦ ?_
    · obtain ⟨-, _, h⟩ := (hbad ℓ _).mp h
      cases h
    rw [Compile.Rom.card_vec 5 _, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun a ha b hb ↦ ?_)
    obtain ⟨-, _, ha⟩ := (hbad ℓ _).mp (Finset.mem_filter.mp ha).2
    obtain ⟨-, _, hb⟩ := (hbad ℓ _).mp (Finset.mem_filter.mp hb).2
    rw [(Prod.mk.inj (Sum.inl.inj ha)).2, (Prod.mk.inj (Sum.inl.inj hb)).2]
  have h := Rom.prEvent_run_loggedRO_le_of_freshStepBound hstep (B p.1) Q (hB p.1) p.2
    (fun _ ℓ ↦ RootHit (root p.1) p.2.length ℓ) fun z _ ⟨j, hj, hkj, hx⟩ ↦
      (ite_eq_left (show Rom.BadAt bad z.2 from
        ⟨j, hj, (hbad _ _).mpr ⟨by rw [List.length_take, min_eq_left hj.le]; exact hkj, hx⟩⟩)).ge
  have hnot : ¬ Rom.BadAt bad p.2 := fun ⟨j, hj, hb⟩ ↦ by
    have hkj := ((hbad _ _).mp hb).1
    rw [List.length_take, min_eq_left hj.le] at hkj
    omega
  rw [ite_eq_right hnot, zero_add, mul_one_div] at h
  exact h

end LeanPcs

end
