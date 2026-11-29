module

public import LeanVM.Protocol.Whir.Sound.Lanes
import LeanVM.Protocol.ToArkLib.Whir.Ood
import LeanVM.Protocol.ToArkLib.Whir.Counting
public import LeanVM.Protocol.Whir.Sound.Weights
public import LeanVM.Protocol.Whir.Sound.Tuple
import LeanVM.Protocol.ToCompPoly.Multilinear
public import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.Parameters.Field
import LeanVM.ToMathlib.List

-- LeanVM/Protocol/Whir/Sound/Escape.lean
section

/-!
# Escapes at the level interface

Annex B (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`), proof of Theorem `thm:rbr`, "The
level interface", "OOD points", "Query message", "Batching challenge", for the deployed order of
messages (`verify_whir`, `crates/verifier/src/whir.rs`): the next oracle `Q'` and the
folded lane's high part, a grind, the out-of-domain point `z` and answer `y`, a grind, the queries
and `λ`, the openings. The level's claims are glued with powers of `λ`: the running claim with
`λ⁰`, the out-of-domain claim with `λ`, the `t` consistency claims with `λ^(2+q)`.

The next level's members are tuples `U` of `ℓ'` lanes of degree at most the next level's
`d' = 2^κ' − 1 + ℓ'`; `msgT κ' U` is their messages (the low parts, all the claims weigh) and
`joinMsg` the message on the current level's `κ = ℓ' + κ'` variables. Members with the same
messages make the same claims.

* `OodSep P' Q' z`: members of the list of `Q'` with distinct messages differ at `z`;
  `card_oodSep_bad_le`: at most `C(L, 2) κ |E|^(κ−1)` points break it, `L` the list's size (a
  bound on its distinct messages).
* `QDoom`: after the positions `qs`, every member violates the running claim, the out-of-domain
  claim, or the consistency claim at a queried column, `c' q` being the value the verifier
  derives from the opened row (`P(x_q)` corrected by the high part).
* `exists_agreeSet`: positions breaking `QDoom` all lie in a set of at most `A − 1` columns: the
  agreement set of the one message `g*` consistent with the answer, through the polynomial
  `P* = P_(g*) + Ŵ_κ H` of degree at most `2^κ − 1 + ℓ` (`H` the high part).
* `card_lambda_bad_le`: from `QDoom`, at most `(t + 1)·|list|` values `λ` let a member satisfy
  the glued claim.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset Polynomial CompPoly
  CMlPolynomialEval

@[expose] public section

/-! ## Messages of tuples -/

/-- The messages of a tuple's lanes. -/
noncomputable def msgT {m : ℕ} (κ : ℕ) (U : (Fin m → Bool) → E[X]) :
    (Fin m → Bool) → (Fin κ → Bool) → E :=
  fun u ↦ lowMsg κ (U u)

/-! ## Out-of-domain separation -/

/-- The out-of-domain value of a message: its claim against `eq_eval(z, ·)`. -/
def oodVal {m κ : ℕ} (z : List E) (g : (Fin m → Bool) → (Fin κ → Bool) → E) : E :=
  claimSum (eqEval z) g

/-- Members of the list of `Q'` with distinct messages differ at `z`. -/
def OodSep (P' : LevelCode) {m : ℕ} (Q : (Fin m → Bool) → Fin P'.n → E) (z : List E) : Prop :=
  ∀ U ∈ tlist P'.dom Q (P'.thr 0) P'.deg, ∀ U' ∈ tlist P'.dom Q (P'.thr 0) P'.deg,
    msgT P'.κ U ≠ msgT P'.κ U' → oodVal z (msgT P'.κ U) ≠ oodVal z (msgT P'.κ U')

/-- The out-of-domain claim against a vector point reads the extension of the table. -/
theorem sum_eqEval_vec {κ : ℕ} (v : Vector E κ) (G : (Fin κ → Bool) → E) :
    ∑ p, eqEval v.toList (bitsL p) * G p = evalMle (tableOf G) v := by
  rw [evalMle_eq_sum, ← Equiv.sum_comp (bitsEquiv κ)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ht : (tableOf G)[bitsEquiv κ p] = G p := by
    simp [tableOf, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  have hl : (lagrangeBasis v)[bitsEquiv κ p] = eqEval v.toList (bitsL p) := by
    rw [Fin.getElem_fin, lagrangeBasis_getElem_nat _ (bitsEquiv κ p).isLt,
      eqEval_bitsL v.toList (by simp)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [bitsEquiv_val, testBit_bitsToNat]
    simp [List.getD_eq_getElem?_getD]
  rw [ht, hl, mul_comm]

/-- The table of a message is injective in the message. -/
theorem tableOf_injective {κ : ℕ} : Function.Injective (tableOf (n := κ)) := by
  intro G G' h
  funext p
  have := congrArg (fun t : CMlPolynomialEval E κ ↦ t[bitsEquiv κ p]) h
  simpa [tableOf, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply] using this

/-- Joining is injective in the split message. -/
theorem joinMsg_injective {n m κ' : ℕ} (hn : n = m + κ') :
    Function.Injective (fun g : (Fin m → Bool) → (Fin κ' → Bool) → E ↦ joinMsg hn g) := by
  subst hn
  intro g g' h
  funext u x
  have := congrFun h (Fin.append u x)
  simpa [joinMsg] using this

open Classical in
/-- **Out-of-domain separation of the next list** (Annex B, `lem:ood`): at most
`C(|list|, 2) κ |E|^(κ−1)` points break `OodSep`, two members with distinct messages agreeing
there. -/
theorem card_oodSep_bad_le (P' : LevelCode) {m κ : ℕ} (hκ : κ = m + P'.κ)
    (Q : (Fin m → Bool) → Fin P'.n → E) :
    (univ.filter fun f : Fin κ → E ↦ ¬ OodSep P' Q (List.ofFn f)).card ≤
      (tlist P'.dom Q (P'.thr 0) P'.deg).card.choose 2 * (κ * Fintype.card E ^ (κ - 1)) := by
  set L := tlist P'.dom Q (P'.thr 0) P'.deg
  set M := L.image (msgT P'.κ)
  let dec : ((Fin m → Bool) → (Fin P'.κ → Bool) → E) → CMlPolynomialEval E κ :=
    fun g ↦ tableOf (joinMsg hκ g)
  have hval : ∀ U (f : Fin κ → E), oodVal (List.ofFn f) (msgT P'.κ U) =
      evalMle (dec (msgT P'.κ U)) (Vector.ofFn f) := by
    intro U f
    rw [oodVal, ← sum_joinMsg hκ, ← sum_eqEval_vec, Vector.toList_ofFn]
  have hinj : Set.InjOn dec M := fun g _ g' _ h ↦ joinMsg_injective hκ (tableOf_injective h)
  refine (card_le_card_of_injOn Vector.ofFn (fun f hf ↦ ?_) fun f _ f' _ h ↦ ?_).trans
    ((card_ood_collision_image_le M dec hinj).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 card_image_le)))
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, OodSep, not_forall,
      exists_prop, not_not] at hf ⊢
    obtain ⟨U, hU, U', hU', hne, heq⟩ := hf
    exact ⟨_, mem_image_of_mem _ hU, _, mem_image_of_mem _ hU', hne,
      by rw [← hval, ← hval, heq]⟩
  · funext k
    have := congrArg (fun v : Vector E κ ↦ v[k]) h
    simpa using this

/-! ## Batching sums -/

/-- The batched sum with `powers λ`: `Σ_q λ^q f(q)`. -/
theorem sum_zip_powersFrom (lam acc : E) (qs : List ℕ) (f : ℕ → E) :
    (((powersFrom acc lam qs.length).zip qs).map fun wq ↦ wq.1 * f wq.2).sum =
      ∑ k : Fin qs.length, acc * lam ^ (k : ℕ) * f qs[k] := by
  induction qs generalizing acc with
  | nil => simp
  | cons q qs ih =>
    simp only [List.length_cons, powersFrom, List.zip_cons_cons, List.map_cons, List.sum_cons, ih,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [pow_succ]
    ring_nf
    rfl

theorem sum_zip_powers (lam : E) (qs : List ℕ) (f : ℕ → E) :
    (((powers lam qs.length).zip qs).map fun wq ↦ wq.1 * f wq.2).sum =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) * f qs[k] := by
  rw [powers, sum_zip_powersFrom]
  simp

/-- `powers λ t` has `t` entries. -/
theorem length_powers (lam : E) (t : ℕ) : (powers lam t).length = t := by
  rw [powers]
  suffices h : ∀ acc, (powersFrom acc lam t).length = t from h 1
  induction t with
  | zero => intro; rfl
  | succ t ih => intro acc; simp [powersFrom, ih]

/-! ## The query step -/

/-- The normalized subspace polynomial `Ŵ_κ` over `E`. -/
noncomputable def hatE (κ : ℕ) : E[X] := (normVanishing κ).map (algebraMap K E)

theorem hatE_eq (κ : ℕ) :
    hatE κ = vanE κ * C (ofK (vanishingAt κ (basisVec κ))⁻¹) := by
  rw [hatE, normVanishing, Polynomial.map_mul, Polynomial.map_C, vanE, mul_comm]
  rfl

theorem eval_hatE (κ : ℕ) (x : K) : (hatE κ).eval (ofK x) = ofK (normVanishingAt κ x) := by
  rw [hatE, eval_map, show ofK x = algebraMap K E x from rfl, eval₂_hom, eval_normVanishing]
  rfl

theorem natDegree_hatE_mul_le {κ : ℕ} (hκ : κ < 64) (H : E[X]) :
    (hatE κ * H).natDegree ≤ 2 ^ κ + H.natDegree := by
  refine natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
  rw [hatE, natDegree_map, natDegree_normVanishing hκ]

/-- The low part of `P_g + Ŵ_κ H` is `g`. -/
theorem lowMsg_msgPoly_add_hat {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → E) (H : E[X]) :
    lowMsg κ (msgPoly κ g + hatE κ * H) = g := by
  rw [hatE_eq, mul_assoc]
  exact lowMsg_msgPoly_add hκ g _

/-- **The doom after the query positions**, relativised to `Bn`: every member of the list of the
next oracle `Q'` satisfying `Bn` violates the running claim `(Φ, σ)`, the out-of-domain claim
`(eq(z, ·), y)`, or the consistency claim at a queried column, whose value the verifier derives is
`c' q`. -/
def QDoom (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ) (Q' : (Fin P'.ℓ → Bool) → Fin P'.n → E)
    (Φ : List E → E) (σ : E) (z : List E) (y : E) (c' : ℕ → E)
    (Bn : ((Fin P'.ℓ → Bool) → E[X]) → Prop) (qs : List ℕ) : Prop :=
  ∀ U ∈ tlist P'.dom Q' (P'.thr 0) P'.deg, Bn U →
    ∑ x, Φ (bitsL x) * joinMsg hκ (msgT P'.κ U) x ≠ σ ∨ oodVal z (msgT P'.κ U) ≠ y ∨
      ∃ q ∈ qs, encAt P.κ P.R (joinMsg hκ (msgT P'.κ U)) q ≠ c' q

/-- **The query step** (Annex B, proof of `thm:rbr`, "Query message"). Let every tuple of degree
at most `2^κ − 1 + ℓ` close to the folded word `C` violate the running claim, the out-of-domain
point separate the next list, and `c' q` be `C` at `x_q` corrected by the high part `Ŵ_κ H`
(`deg H < ℓ`). The positions that break `QDoom` all lie in a set of at most `A − 1` columns. -/
theorem exists_agreeSet (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ) (hA : 1 ≤ P.A)
    (Q' : (Fin P'.ℓ → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (H : E[X]) (hH : H.natDegree + 1 ≤ P.ℓ) (c' : ℕ → E)
    (hc' : ∀ q (h : q < P.n), c' q = C ⟨q, h⟩ + (hatE P.κ * H).eval (P.dom ⟨q, h⟩))
    {Bfin : ((Fin 0 → Bool) → E[X]) → Prop} {Bn : ((Fin P'.ℓ → Bool) → E[X]) → Prop}
    (hBn : ∀ U, Bn U → Bfin fun _ ↦ msgPoly P.κ (joinMsg hκ (msgT P'.κ U)) + hatE P.κ * H)
    (hviol : TViol P.κ P.dom (fun _ : Fin 0 → Bool ↦ C) Φ σ (P.thr P.ℓ) P.deg Bfin)
    (hsep : OodSep P' Q' z) :
    ∃ S : Finset (Fin P.n), S.card + 1 ≤ P.A ∧ ∀ qs : List ℕ,
      ¬ QDoom P P' hκ Q' Φ σ z y c' Bn qs → ∀ q ∈ qs, ∀ h : q < P.n,
        (⟨q, h⟩ : Fin P.n) ∈ S := by
  classical
  have h64 := P.κ_lt
  set L := tlist P'.dom Q' (P'.thr 0) P'.deg
  by_cases hex : ∃ U ∈ L, oodVal z (msgT P'.κ U) = y
  · obtain ⟨U₀, hU₀, ho⟩ := hex
    set g := joinMsg hκ (msgT P'.κ U₀)
    set Pst := msgPoly P.κ g + hatE P.κ * H
    -- The one message consistent with the answer, as a single polynomial.
    have huniq : ∀ U ∈ L, oodVal z (msgT P'.κ U) = y → msgT P'.κ U = msgT P'.κ U₀ := by
      intro U hU h₁
      by_contra hne
      exact hsep U hU U₀ hU₀ hne (h₁.trans ho.symm)
    have hdeg : DegLE P.deg (fun _ : Fin 0 → Bool ↦ Pst) := fun _ ↦ by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have := natDegree_msgPoly_lt (show P.κ ≤ 64 by omega) g
        have h1 := Nat.one_le_two_pow (n := P.κ)
        have : (msgPoly P.κ g).natDegree < 2 ^ P.κ := by
          by_cases h0 : msgPoly P.κ g = 0
          · rw [h0, natDegree_zero]; omega
          · exact (natDegree_lt_iff_degree_lt h0).mpr (by exact_mod_cast this)
        simp only [LevelCode.deg]; omega
      · have := natDegree_hatE_mul_le h64 H
        have h1 := Nat.one_le_two_pow (n := P.κ)
        simp only [LevelCode.deg]; omega
    have hclaim : tclaim P.κ Φ (fun _ : Fin 0 → Bool ↦ Pst) = ∑ x, Φ (bitsL x) * g x := by
      rw [tclaim, claimSum_zero, lowMsg_msgPoly_add_hat (by omega)]
    set S := agreeT P.dom (fun _ : Fin 0 → Bool ↦ Pst) (fun _ ↦ C)
    -- A member answering `y` has `P*` as its polynomial.
    have hPst : ∀ U ∈ L, oodVal z (msgT P'.κ U) = y →
        (fun _ : Fin 0 → Bool ↦ msgPoly P.κ (joinMsg hκ (msgT P'.κ U)) + hatE P.κ * H) =
          fun _ ↦ Pst := fun U hU h₁ ↦ by rw [huniq U hU h₁]
    by_cases hB : Bfin fun _ ↦ Pst
    swap
    · -- `P*` is not bad: no member answering `y` satisfies `Bn`, so no escape.
      refine ⟨∅, by simpa using hA, fun qs hqs ↦ absurd ?_ hqs⟩
      intro U hU hBU
      by_cases h₁ : oodVal z (msgT P'.κ U) = y
      · have h := hBn U hBU
        rw [hPst U hU h₁] at h
        exact absurd h hB
      · exact Or.inr (Or.inl h₁)
    by_cases hS : P.A ≤ S.card
    · -- `P*` is close, so it violates the running claim, and so does every member: no escape.
      have hv := hviol _ hdeg (by simpa [LevelCode.thr] using hS) hB
      rw [hclaim] at hv
      refine ⟨∅, by simpa using hA, fun qs hqs ↦ absurd ?_ hqs⟩
      intro U hU _
      by_cases h₁ : oodVal z (msgT P'.κ U) = y
      · rw [huniq U hU h₁]; exact Or.inl hv
      · exact Or.inr (Or.inl h₁)
    · refine ⟨S, by omega, fun qs hqs q hq hlt ↦ ?_⟩
      simp only [QDoom, not_forall, not_or, not_not, exists_prop, not_exists, not_and] at hqs
      obtain ⟨U, hU, -, -, h₁, hall⟩ := hqs
      have he := hall q hq
      rw [huniq U hU h₁] at he
      rw [encAt, dite_eq_left_of_eq_true (eq_true hlt), hc' q hlt,
        enc_eq_evalOnPoints (show P.κ + P.R ≤ 64 from P.h64)] at he
      rw [mem_agreeT]
      intro _
      change (msgPoly P.κ g).eval (P.dom ⟨q, hlt⟩) = _ at he
      simp only [Pst, Polynomial.eval_add]
      rw [he]
      linear_combination (CharTwo.two_eq_zero (R := E)) *
        (eval (P.dom ⟨q, hlt⟩) (hatE P.κ * H))
  · refine ⟨∅, by simpa using hA, fun qs hqs ↦ absurd ?_ hqs⟩
    intro U hU _
    by_contra h
    simp only [not_or, not_not] at h
    exact hex ⟨U, hU, h.2.1⟩

/-! ## The batching challenge -/

/-- The glued claim's weight against a member: the running weight, `λ` times the out-of-domain
weight and `λ²` times the consistency weight. -/
def gluedW (Φ : List E → E) (z : List E) (mu : ℕ) (qs : List ℕ) (lam : E) (x : List E) : E :=
  Φ x + lam * eqEval z x + lam * lam * Verifier.inducedWeight mu qs (powers lam qs.length) x

/-- The glued claim's value. -/
def gluedV (σ y : E) (qs : List ℕ) (c' : ℕ → E) (lam : E) : E :=
  σ + lam * y + lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * c' qs[k]

open Classical in
/-- **The batching step** (Annex B, proof of `thm:rbr`, "Batching challenge"): from `QDoom`, at
most `(t + 1)·|list|` values `λ` let a member of the next list satisfy the glued claim. -/
theorem card_lambda_bad_le (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ)
    (Q' : (Fin P'.ℓ → Bool) → Fin P'.n → E) (Φ : List E → E) (σ : E) (z : List E)
    (y : E) (c' : ℕ → E) (Bn : ((Fin P'.ℓ → Bool) → E[X]) → Prop) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q < P.n) (hQ : QDoom P P' hκ Q' Φ σ z y c' Bn qs) :
    (univ.filter fun lam : E ↦ ∃ U ∈ tlist P'.dom Q' (P'.thr 0) P'.deg, Bn U ∧
        ∑ x, gluedW Φ z P.κ qs lam (bitsL x) * joinMsg hκ (msgT P'.κ U) x =
          gluedV σ y qs c' lam).card ≤
      (tlist P'.dom Q' (P'.thr 0) P'.deg).card * (qs.length + 1) := by
  set L := tlist P'.dom Q' (P'.thr 0) P'.deg
  refine card_filter_exists_le L _ fun U hU ↦ ?_
  by_cases hBU : Bn U
  swap
  · simp [hBU]
  set g := joinMsg hκ (msgT P'.κ U)
  have h64 : P.κ ≤ 64 := by have := P.h64; omega
  have hood : oodVal z (msgT P'.κ U) = ∑ x, eqEval z (bitsL x) * g x := by
    rw [oodVal, ← sum_joinMsg hκ]
  -- The discrepancy's coefficients: residual, the out-of-domain claim, the queries.
  let e : Fin qs.length → E := fun k ↦ encAt P.κ P.R g qs[k] - c' qs[k]
  let d : Fin (qs.length + 2) → E :=
    Fin.cons (∑ x, Φ (bitsL x) * g x - σ) (Fin.cons (oodVal z (msgT P'.κ U) - y) e)
  have hd : ∃ k, d k ≠ 0 := by
    rcases hQ U hU hBU with h | h | ⟨q, hqm, hne⟩
    · exact ⟨0, by simpa [d, sub_eq_zero] using h⟩
    · exact ⟨1, by simpa [d, sub_eq_zero] using h⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hqm
      exact ⟨(⟨k, hk⟩ : Fin qs.length).succ.succ, by
        simp only [d, Fin.cons_succ, e, ne_eq, sub_eq_zero]; exact hne⟩
  refine (card_le_card fun lam hlam ↦ ?_).trans
    ((card_powerBatch_eq_zero_le d hd).trans (by simp))
  simp only [mem_filter, mem_univ, true_and] at hlam ⊢
  replace hlam := hlam.2
  have hind : ∑ x, Verifier.inducedWeight P.κ qs (powers lam qs.length) (bitsL x) * g x =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R g qs[k] := by
    rw [sum_inducedWeight_mul P.R h64 qs _ (length_powers lam _) hq, sum_zip_powers]
  have hsplit : ∑ x, gluedW Φ z P.κ qs lam (bitsL x) * g x =
      ∑ x, Φ (bitsL x) * g x + lam * oodVal z (msgT P'.κ U) +
        lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R g qs[k] := by
    rw [hood, ← hind]
    simp only [gluedW, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsplit, gluedV] at hlam
  have hs : ∑ k : Fin qs.length, e k * lam ^ ((k : ℕ) + 1 + 1) =
      lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R g qs[k] -
        lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * c' qs[k] := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [e]; ring
  simp only [d, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, hs]
  linear_combination hlam

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/Novel.lean
section

/-!
# The novel basis in the verifier

`novel_basis` and `novel_eval` (`crates/verifier/src/whir.rs`,
`LeanVM.Protocol.Verifier.novelBasis`, `novelEval`) evaluate a polynomial given by its
novel-basis coefficients at a domain point from the values `Ŵ_i(x)` (`subspaceAt`):

* `novel_add_two_pow`: `X_(c + 2^k) = X_c Ŵ_k` for `c < 2^k`;
* `novelBasis_subspaceAt`: `novelBasis (subspaceAt μ x) count = [X_0(x), …, X_(count−1)(x)]` for
  `count ≤ 2^(μ+1)`;
* `polyOf cs = Σ_c cs_c X_c` and `novelEval_eq`: `novelEval cs (subspaceAt μ x) = (polyOf cs)(x)`;
* `polyOf_split`: a list of `2^μ + ℓ` coefficients, `ℓ ≤ 2^μ`, is
  `P_low + Ŵ_μ · polyOf(high)`, `P_low` the message polynomial of the first `2^μ`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset Polynomial

@[expose] public section

/-! ## Doubling the basis -/

theorem testBit_add_two_pow {c k i : ℕ} (hc : c < 2 ^ k) :
    (c + 2 ^ k).testBit i = (c.testBit i || i = k) := by
  rw [Nat.add_comm, two_pow_add_eq_xor hc, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst hi
    rw [Nat.testBit_lt_two_pow hc]
    simp
  · simp [hi, Ne.symm hi]

/-- `X_(c + 2^k) = X_c Ŵ_k` for `c < 2^k`, `k < 64`. -/
theorem novelAt_add_two_pow {c k : ℕ} (hc : c < 2 ^ k) (hk : k < 64) (a : K) :
    novelAt (c + 2 ^ k) a = novelAt c a * normVanishingAt k a := by
  have hmem : k ∈ Finset.range 64 := Finset.mem_range.mpr hk
  rw [novelAt, novelAt, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
    testBit_add_two_pow hc, Nat.testBit_lt_two_pow hc]
  simp only [Bool.false_or, decide_true, ite_true, Bool.false_eq_true, ite_false, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [testBit_add_two_pow hc]
  simp [Finset.ne_of_mem_erase hi]

theorem novel_add_two_pow {c k : ℕ} (hc : c < 2 ^ k) (hk : k < 64) :
    novel (c + 2 ^ k) = novel c * normVanishing k := by
  have hmem : k ∈ Finset.range 64 := Finset.mem_range.mpr hk
  rw [novel, novel, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
    testBit_add_two_pow hc, Nat.testBit_lt_two_pow hc]
  simp only [Bool.false_or, decide_true, ite_true, Bool.false_eq_true, ite_false, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [testBit_add_two_pow hc]
  simp [Finset.ne_of_mem_erase hi]

/-- The invariant of `novel_basis`'s loop after `k` values. -/
private theorem novelBasis_loop (x : K) (count : ℕ) : ∀ (n k : ℕ) (L : List K),
    k + n ≤ 64 →
    L = (List.range L.length).map (fun c ↦ novelAt c x) → (L.length = 2 ^ k ∨ count ≤ L.length) →
    ∃ L', ((List.range' k n).map fun i ↦ normVanishingAt i x).foldl (fun basis value ↦
        if count ≤ basis.length then basis else basis ++ basis.map (· * value)) L = L' ∧
      L' = (List.range L'.length).map (fun c ↦ novelAt c x) ∧
      (L'.length = 2 ^ (k + n) ∨ count ≤ L'.length)
  | 0, k, L, _, hL, hlen => ⟨L, rfl, hL, by simpa using hlen⟩
  | n + 1, k, L, hkn, hL, hlen => by
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    by_cases hc : count ≤ L.length
    · simp only [hc, ↓reduceIte]
      exact novelBasis_loop x count n (k + 1) L (by omega) hL (Or.inr hc) |>.imp
        fun L' h ↦ ⟨h.1, h.2.1, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h.2.2⟩
    · simp only [hc, ↓reduceIte]
      have hk : L.length = 2 ^ k := hlen.resolve_right hc
      refine novelBasis_loop x count n (k + 1) _ (by omega) ?_ (Or.inl ?_) |>.imp
        fun L' h ↦ ⟨h.1, h.2.1, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h.2.2⟩
      · rw [List.length_append, List.length_map, hk, List.range_add, List.map_append, List.map_map]
        congr 1
        · rw [← hk]; exact hL
        · conv_lhs => rw [hL, hk, List.map_map]
          refine List.map_congr_left fun i hi ↦ ?_
          simp only [Function.comp_apply]
          rw [show 2 ^ k + i = i + 2 ^ k by omega,
            novelAt_add_two_pow (List.mem_range.mp hi) (by omega)]
      · rw [List.length_append, List.length_map, hk, ← two_mul, ← pow_succ']

/-- **`novel_basis` of the subspace polynomials** is the novel basis at the point. -/
theorem novelBasis_subspaceAt {mu count : ℕ} (hmu : mu < 64) (hc : count ≤ 2 ^ (mu + 1))
    (x : K) : novelBasis (subspaceAt mu x) count = (List.range count).map fun c ↦ novelAt c x := by
  have h1 : ([1] : List K) = (List.range [1].length).map fun c ↦ novelAt c x := by
    simp [novelAt]
  obtain ⟨L', hfold, hL', hlen⟩ := novelBasis_loop x count (mu + 1) 0 [1] (by omega) h1
    (Or.inl (by simp))
  rw [novelBasis, subspaceAt_eq, List.range_eq_range', hfold]
  have hcount : count ≤ L'.length := by
    rcases hlen with h | h
    · rw [h]; simpa using hc
    · exact h
  rw [hL', ← List.map_take, List.take_range, min_eq_left hcount]

/-! ## Polynomials of coefficient lists -/

/-- The polynomial `Σ_c cs_c X_c` of a coefficient list. -/
noncomputable def polyOf (cs : List E) : E[X] :=
  ∑ c ∈ Finset.range cs.length, cs.getD c 0 • novelE c

theorem eval_polyOf (cs : List E) (x : K) :
    (polyOf cs).eval (ofK x) = ∑ c ∈ Finset.range cs.length, cs.getD c 0 * ofK (novelAt c x) := by
  rw [polyOf, eval_finsetSum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [eval_smul, smul_eq_mul, novelE, eval_map, show ofK x = algebraMap K E x from rfl,
    eval₂_hom, eval_novel]
  rfl

/-- **`novel_eval`** of the subspace polynomials is the polynomial's value. -/
theorem novelEval_eq {mu : ℕ} (hmu : mu < 64) (cs : List E) (hc : cs.length ≤ 2 ^ (mu + 1))
    (x : K) : novelEval cs (subspaceAt mu x) = (polyOf cs).eval (ofK x) := by
  rw [novelEval, novelBasis_subspaceAt hmu hc, eval_polyOf, sumE, List.foldl_add_eq_add_sum, zero_add]
  have hz : List.zipWith (fun p b ↦ p * ofK b) cs
      ((List.range cs.length).map fun c ↦ novelAt c x) =
      (List.range cs.length).map fun c ↦ cs.getD c 0 * ofK (novelAt c x) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h₂)]
  rw [hz, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem novelE_add_two_pow {c k : ℕ} (hc : c < 2 ^ k) (hk : k < 64) :
    novelE (c + 2 ^ k) = novelE c * hatE k := by
  rw [novelE, novel_add_two_pow hc hk, Polynomial.map_mul]
  rfl

/-- The message polynomial as a sum over the integers below `2^μ`. -/
theorem msgPoly_eq_sum_range (mu : ℕ) (cs : List E) :
    msgPoly mu (fun u ↦ cs.getD (bitsToNat u) 0) =
      ∑ c ∈ Finset.range (2 ^ mu), cs.getD c 0 • novelE c := by
  rw [msgPoly, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range]
  exact Fintype.sum_equiv (bitsEquiv mu) _ _ fun u ↦ by rw [bitsEquiv_val]

/-- **The low and high parts of a lane** of `2^μ + ℓ` coefficients, `ℓ ≤ 2^μ`. -/
theorem polyOf_split {mu : ℕ} (hmu : mu < 64) (cs : List E) {ℓ : ℕ}
    (hlen : cs.length = 2 ^ mu + ℓ) (hℓ : ℓ ≤ 2 ^ mu) :
    polyOf cs = msgPoly mu (fun u ↦ cs.getD (bitsToNat u) 0) + hatE mu * polyOf (cs.drop (2 ^ mu)) := by
  rw [polyOf, hlen, Finset.sum_range_add, msgPoly_eq_sum_range, polyOf, List.length_drop, hlen,
    Nat.add_sub_cancel_left, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < 2 ^ mu := lt_of_lt_of_le (Finset.mem_range.mp hj) hℓ
  rw [show 2 ^ mu + j = j + 2 ^ mu by omega, novelE_add_two_pow hj' hmu, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul, show j + 2 ^ mu = 2 ^ mu + j by omega]
  ring

/-- The degree of `polyOf`: below its length. -/
theorem natDegree_polyOf_le (cs : List E) (hcs : cs.length ≤ 2 ^ 64) :
    (polyOf cs).natDegree + 1 ≤ max cs.length 1 := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · simp [polyOf, h0]
  have : (polyOf cs).natDegree ≤ cs.length - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
    refine (natDegree_smul_le _ _).trans ?_
    rw [novelE, natDegree_map, natDegree_novel (by have := Finset.mem_range.mp hc; omega)]
    have := Finset.mem_range.mp hc
    omega
  omega

end
end LeanVM.Protocol.Whir.Sound

end
