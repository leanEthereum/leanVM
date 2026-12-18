module

public import LeanVM.Pcs.Zk.Alg.Conds
public import LeanVM.Pcs.Zk.Alg.Count

/-!
# Few challenges are bad

The bad challenges (`Bad`) are counted among the fold challenges of level `0` and the
out-of-domain points: the three kinds of badness are one coordinate fixed to one value, one
coordinate tied to a function of the others, and a zero of a nonzero multilinear extension.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs.ZkAlg Finset

private theorem getD_ofFn {n : ℕ} (f : Fin n → E) (i : ℕ) (h : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The lane of a vector of coefficients at each point of `S`, as a `K`-linear map. -/
private def laneEvalLin {r : ℕ} (Wh : Fin r → K → K) (S : Finset K) :
    ((Fin r → Bool) → K) →ₗ[K] (S → K) where
  toFun g y := laneEval Wh g y
  map_add' g h := by funext y; simp [laneEval, ZkAlg.novel_add]
  map_smul' a g := by
    funext y
    simp only [laneEval, ZkAlg.novel, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Lanes of `2^r` cells that vanish on fewer than `2^r` points are not all zero: `2^r`
coefficients, fewer conditions. -/
private theorem exists_ne_zero_mem_GQ {r : ℕ} (Wh : Fin r → K → K) (S : Finset K)
    (hS : S.card < 2 ^ r) : ∃ U ∈ GQ Wh (S : Set K), U ≠ 0 := by
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := laneEvalLin Wh S) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simpa using hS)
  obtain ⟨U, hU, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨U, fun y hy ↦ congrFun (LinearMap.mem_ker.1 hU) ⟨y, hy⟩, hne⟩

/-- A lane of `2^lowBits` cells that vanishes on the points of fewer than `2^lowBits` rows is not
zero. -/
private theorem vanishingLane_ne_zero (Q : List ℕ) (hQ : Q.length < 2 ^ lowBits) :
    vanishingLane (rowPoints Q) ≠ 0 := by
  classical
  have hcard : (Q.toFinset.image K.ofBits).card < 2 ^ lowBits :=
    lt_of_le_of_lt (card_image_le.trans (List.toFinset_card_le Q)) hQ
  obtain ⟨U, hU, hne⟩ := exists_ne_zero_mem_GQ (hatW lowBits) _ hcard
  have hrow : (↑(Q.toFinset.image K.ofBits) : Set K) = rowPoints Q := by
    ext y
    simp [rowPoints, eq_comm]
  have h : ∃ U ∈ GQ (hatW lowBits) (rowPoints Q), U ≠ 0 := ⟨U, hrow ▸ hU, hne⟩
  simp only [vanishingLane, h, ↓reduceDIte]
  exact h.choose_spec.2

open Classical in
/-- **Few challenges are bad**: among the fold challenges of level `0` and the out-of-domain
points, at most `42 |E|^(e+12)` of the `|E|^(e+13)` are bad, for query positions that give fewer
than `2^lowBits` points. -/
theorem card_bad_le {e : ℕ} (he : lowBits ≤ e) (p : Vector E (e + 5)) (Q : List ℕ)
    (hQ : Q.length < 2 ^ lowBits) :
    (Finset.univ.filter fun c : (Fin 6 → E) × (Fin (e + 7) → E) ↦
      Bad p (List.ofFn c.1) (List.ofFn c.2) Q).card ≤ 42 * Fintype.card E ^ (e + 12) := by
  classical
  let Ω := (Fin 6 → E) × (Fin (e + 7) → E)
  have hΩ : Fintype.card Ω = Fintype.card E ^ (e + 12) * Fintype.card E := by
    simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hpos : 0 < Fintype.card E := Fintype.card_pos
  -- the first kind: a fold challenge is a conjugate of a lane coordinate of the point
  let SA : Fin 5 × Fin 3 → Ω → Prop := fun i c ↦
    c.1 ⟨i.1 + 1, by omega⟩ = frob^[i.2] (p.toList.getD (e + i.1) 0)
  have hA : ∀ i ∈ (univ : Finset (Fin 5 × Fin 3)), (univ.filter (SA i)).card * Fintype.card E ≤
      1 * Fintype.card Ω := fun i _ ↦ by
    refine card_filter_update (F := E) (ι := Fin 6) (R := Fin (e + 7) → E) ⟨i.1 + 1, by omega⟩
      (SA i) 1 fun f q ↦ ?_
    refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
    simp only [SA, mem_filter, mem_univ, true_and, Function.update_self] at hx hy
    rw [hx, hy]
  have hA' := card_filter_exists_mul_le (univ : Finset (Fin 5 × Fin 3)) SA (Fintype.card E)
    (fun _ ↦ 1) hA
  -- the second kind: a lane coordinate of the out-of-domain point is a conjugate of a fold
  -- challenge
  let SB : Fin 6 × Fin 3 → Ω → Prop := fun i c ↦
    c.2 ⟨e + 1 + i.1, by omega⟩ = frob^[i.2] (c.1 i.1)
  have hB : ∀ i ∈ (univ : Finset (Fin 6 × Fin 3)), (univ.filter (SB i)).card * Fintype.card E ≤
      1 * Fintype.card Ω := fun i _ ↦ by
    refine card_filter_update_right (F := E) (ι := Fin (e + 7)) (R := Fin 6 → E)
      ⟨e + 1 + i.1, by omega⟩ (SB i) 1 fun f q ↦ ?_
    refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
    simp only [SB, mem_filter, mem_univ, true_and, Function.update_self] at hx hy
    rw [hx, hy]
  have hB' := card_filter_exists_mul_le (univ : Finset (Fin 6 × Fin 3)) SB (Fintype.card E)
    (fun _ ↦ 1) hB
  -- the third kind: the extension of the vanishing lane is zero at the low cell coordinates
  let SC : Ω → Prop := fun c ↦
    mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ c.2 ⟨b, by omega⟩) = 0
  have hC : (univ.filter SC).card * Fintype.card E ≤ 9 * Fintype.card Ω := by
    let lo : Fin lowBits ↪ Fin (e + 7) :=
      ⟨fun b ↦ ⟨b, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
    have hne : (fun x ↦ algebraMap K E (vanishingLane (rowPoints Q) x)) ≠ 0 := fun h ↦
      vanishingLane_ne_zero Q hQ (funext fun x ↦ (algebraMap K E).injective
        (by simpa using congrFun h x))
    have h := card_filter_block (F := E) (R := Fin 6 → E) lo
      (fun x : (Fin (e + 7) → E) × (Fin 6 → E) ↦ SC (x.2, x.1)) (Fintype.card E) 9 fun f q ↦ by
      have hfib : (univ.filter fun x : Fin lowBits → E ↦ SC ((q, fill lo f x))).card =
          (univ.filter fun x : Fin lowBits → E ↦
            mle (fun y ↦ algebraMap K E (vanishingLane (rowPoints Q) y)) x = 0).card := by
        refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
        simp only [SC, mleK]
        rw [show (fun b : Fin lowBits ↦ fill lo f x ⟨b, by omega⟩) = x from
          funext fun b ↦ fill_lo lo f x b]
      calc _ = (univ.filter fun x : Fin lowBits → E ↦ mle (fun y ↦ algebraMap K E
              (vanishingLane (rowPoints Q) y)) x = 0).card * Fintype.card E := by
            rw [← hfib]
        _ ≤ lowBits * Fintype.card E ^ lowBits := card_mle_eq_zero _ hne
        _ ≤ 9 * Fintype.card E ^ lowBits := Nat.mul_le_mul_right _ (by decide)
    have h2 : (univ.filter fun x : (Fin (e + 7) → E) × (Fin 6 → E) ↦ SC (x.2, x.1)).card =
        (univ.filter SC).card :=
      Finset.card_equiv (Equiv.prodComm _ _)
        (fun x ↦ by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)
    rw [h2, Fintype.card_prod] at h
    simpa only [Ω, Fintype.card_prod, mul_comm (Fintype.card (Fin (e + 7) → E))] using h
  -- the union
  have hBad : ∀ c : Ω, Bad p (List.ofFn c.1) (List.ofFn c.2) Q →
      (∃ i ∈ (univ : Finset (Fin 5 × Fin 3)), SA i c) ∨
        (∃ i ∈ (univ : Finset (Fin 6 × Fin 3)), SB i c) ∨ SC c := by
    rintro c (⟨b, t, ht⟩ | ⟨b, t, ht⟩ | hC)
    · left
      refine ⟨(b, t), mem_univ _, ?_⟩
      rw [getD_ofFn c.1 _ (show (b : ℕ) + 1 < 6 by omega)] at ht
      exact ht
    · right; left
      refine ⟨(b, t), mem_univ _, ?_⟩
      rw [getD_ofFn c.2 _ (show e + 1 + (b : ℕ) < e + 7 by omega),
        getD_ofFn c.1 _ (show (b : ℕ) < 6 by omega)] at ht
      exact ht
    · right; right
      have : (fun b : Fin lowBits ↦ (List.ofFn c.2).getD b 0) =
          fun b : Fin lowBits ↦ c.2 ⟨(b : ℕ), by have := b.2; omega⟩ :=
        funext fun b ↦ getD_ofFn c.2 b (by have := b.2; omega)
      rw [this] at hC
      exact hC
  have hfin : (univ.filter fun c : Ω ↦ Bad p (List.ofFn c.1) (List.ofFn c.2) Q).card *
      Fintype.card E ≤ ((∑ _i ∈ (univ : Finset (Fin 5 × Fin 3)), 1) +
        ((∑ _i ∈ (univ : Finset (Fin 6 × Fin 3)), 1) + 9)) * Fintype.card Ω :=
    card_filter_mul_le_of_imp' hBad
    (card_filter_or_mul_le _ _ (Fintype.card E) _ _ hA'
      (card_filter_or_mul_le _ _ (Fintype.card E) _ _ hB' hC))
  have h42 : ((∑ _i ∈ (univ : Finset (Fin 5 × Fin 3)), 1) +
      ((∑ _i ∈ (univ : Finset (Fin 6 × Fin 3)), 1) + 9)) = 42 := by simp
  rw [h42, hΩ] at hfin
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc _ ≤ _ := hfin
    _ = _ := by ring

end LeanPcs.Zk

end
