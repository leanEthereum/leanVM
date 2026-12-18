module

public import LeanVM.Pcs.Zk.Alg.Cube

/-!
# Counting: fibers, blocks of coordinates, zeros of a multilinear extension

Bad sets are counted over finite spaces of challenges, in the multiplicative form
`#S * w ≤ b * |Ω|` (so `#S / |Ω| ≤ b / w`, with no division).

* `card_filter_mul_le` (fibers): for `Ω ≃ X × Y`, if each fiber `{x | S (x, y)}` has at most
  `b |X| / w` points, then `S` has at most `b |Ω| / w`.
* `splitEquiv`, `fill` (a block of coordinates): a function `ι → F` split along an embedding
  `Fin r ↪ ι` into the block's values and the rest; `card_filter_block` (the block varies, the
  rest fixed) and `card_filter_update` (one coordinate).
* `card_mle_eq_zero` (Schwartz-Zippel for a multilinear extension): a nonzero `G` on the cube
  `{0,1}^r` has `mle G p = 0` at most at `r |F|^(r-1)` points `p ∈ F^r`.
-/

@[expose] public section

namespace LeanPcs.ZkAlg

open Finset

/-! ## Fibers -/

/-- A count as a sum of fibers. -/
theorem card_filter_eq_sum {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] (e : Ω ≃ X × Y)
    (S : Ω → Prop) [DecidablePred S] :
    (univ.filter S).card = ∑ y : Y, (univ.filter fun x ↦ S (e.symm (x, y))).card := by
  classical
  rw [card_filter, ← e.symm.sum_comp (fun ω ↦ if S ω then 1 else 0), Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun y _ ↦ (card_filter _ _).symm

/-- **The fiber bound**: if every fiber `{x | S (e⁻¹ (x, y))}` has at most `b |X| / w` points,
`S` has at most
`b |Ω| / w`. -/
theorem card_filter_mul_le {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] (e : Ω ≃ X × Y)
    (S : Ω → Prop) [DecidablePred S] (w b : ℕ)
    (h : ∀ y, (univ.filter fun x ↦ S (e.symm (x, y))).card * w ≤ b * Fintype.card X) :
    (univ.filter S).card * w ≤ b * Fintype.card Ω := by
  classical
  rw [card_filter_eq_sum e, Finset.sum_mul, Fintype.card_congr e, Fintype.card_prod]
  calc ∑ y : Y, (univ.filter fun x ↦ S (e.symm (x, y))).card * w ≤ ∑ _y : Y, b * Fintype.card X :=
        Finset.sum_le_sum fun y _ ↦ h y
    _ = b * (Fintype.card X * Fintype.card Y) := by
        rw [Finset.sum_const, card_univ, smul_eq_mul]; ring

/-- The union bound, in the multiplicative form. -/
theorem card_filter_exists_mul_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (S : ι → Ω → Prop)
    [∀ i, DecidablePred (S i)] (w : ℕ) (b : ι → ℕ)
    (h : ∀ i ∈ s, (univ.filter (S i)).card * w ≤ b i * Fintype.card Ω) :
    (univ.filter fun ω ↦ ∃ i ∈ s, S i ω).card * w ≤ (∑ i ∈ s, b i) * Fintype.card Ω := by
  classical
  have hsub : (univ.filter fun ω ↦ ∃ i ∈ s, S i ω) ⊆ s.biUnion fun i ↦ univ.filter (S i) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨i, hi, hS⟩ := hω
    exact mem_biUnion.2 ⟨i, hi, by simp [hS]⟩
  calc (univ.filter fun ω ↦ ∃ i ∈ s, S i ω).card * w
      ≤ (∑ i ∈ s, (univ.filter (S i)).card) * w :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i ∈ s, (univ.filter (S i)).card * w := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ s, b i * Fintype.card Ω := Finset.sum_le_sum h
    _ = (∑ i ∈ s, b i) * Fintype.card Ω := (Finset.sum_mul _ _ _).symm

/-- Two events: `#(S ∨ T) · w ≤ (b + b') |Ω|`. -/
theorem card_filter_or_mul_le {Ω : Type*} [Fintype Ω] (S T : Ω → Prop) [DecidablePred S]
    [DecidablePred T]
    (w b b' : ℕ) (hS : (univ.filter S).card * w ≤ b * Fintype.card Ω)
    (hT : (univ.filter T).card * w ≤ b' * Fintype.card Ω) :
    (univ.filter fun ω ↦ S ω ∨ T ω).card * w ≤ (b + b') * Fintype.card Ω := by
  classical
  rw [filter_or]
  calc (univ.filter S ∪ univ.filter T).card * w
      ≤ ((univ.filter S).card + (univ.filter T).card) * w :=
        Nat.mul_le_mul_right _ (card_union_le _ _)
    _ ≤ (b + b') * Fintype.card Ω := by rw [add_mul, add_mul]; exact Nat.add_le_add hS hT

/-- Monotonicity: a smaller event has a smaller count. -/
theorem card_filter_mul_le_of_imp {Ω : Type*} [Fintype Ω] {S T : Ω → Prop} [DecidablePred S]
    [DecidablePred T]
    (hST : ∀ ω, S ω → T ω) {w b : ℕ} (hT : (univ.filter T).card * w ≤ b * Fintype.card Ω) :
    (univ.filter S).card * w ≤ b * Fintype.card Ω :=
  (Nat.mul_le_mul_right _ (card_le_card fun ω hω ↦ by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact hST ω hω)).trans hT

/-- `card_filter_mul_le_of_imp` with the decidability instances taken from the arguments. -/
theorem card_filter_mul_le_of_imp' {Ω : Type*} [Fintype Ω] {S T : Ω → Prop} {iS : DecidablePred S}
    {iT : DecidablePred T} (hST : ∀ ω, S ω → T ω) {w b : ℕ}
    (hT : (univ.filter T).card * w ≤ b * Fintype.card Ω) :
    (univ.filter S).card * w ≤ b * Fintype.card Ω :=
  card_filter_mul_le_of_imp hST hT

/-! ## A block of coordinates -/

section Block

variable {ι F : Type*} {r : ℕ}

/-- The preimage of `i` under the embedding, when `i` is in its range. -/
noncomputable def preOf (lo : Fin r ↪ ι) {i : ι} (h : i ∈ Set.range lo) : Fin r :=
  Classical.choose h

/-- The preimage of a point of the range is sent back by the embedding. -/
theorem lo_preOf (lo : Fin r ↪ ι) {i : ι} (h : i ∈ Set.range lo) : lo (preOf lo h) = i :=
  Classical.choose_spec h

/-- The preimage of the image of `j` is `j`. -/
theorem preOf_lo (lo : Fin r ↪ ι) (j : Fin r) (h : lo j ∈ Set.range lo) : preOf lo h = j :=
  lo.injective (lo_preOf lo h)

open scoped Classical in
/-- **A function split along a block**: its values on the block (in the embedding's order) and
elsewhere. -/
noncomputable def splitEquiv (lo : Fin r ↪ ι) :
    (ι → F) ≃ (Fin r → F) × ({i // i ∉ Set.range lo} → F) where
  toFun f := (fun j ↦ f (lo j), fun i ↦ f i.1)
  invFun p i := if h : i ∈ Set.range lo then p.1 (preOf lo h) else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i ∈ Set.range lo
    · simp only [h, dite_true, lo_preOf]
    · simp only [h, dite_false]
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · simp only [Set.mem_range_self, dite_true, preOf_lo]
    · simp only [i.2, dite_false]

/-- **`f` with its block replaced by `x`.** -/
noncomputable def fill (lo : Fin r ↪ ι) (f : ι → F) (x : Fin r → F) : ι → F :=
  (splitEquiv lo).symm (x, ((splitEquiv lo) f).2)

/-- `fill` puts the block's values on the block. -/
theorem fill_lo (lo : Fin r ↪ ι) (f : ι → F) (x : Fin r → F) (j : Fin r) :
    fill lo f x (lo j) = x j := by
  simp only [fill, splitEquiv, Equiv.coe_fn_symm_mk, Set.mem_range_self, dite_true, preOf_lo]

/-- `fill` leaves the coordinates outside the block. -/
theorem fill_of_notMem (lo : Fin r ↪ ι) (f : ι → F) (x : Fin r → F) {i : ι} (h : i ∉ Set.range lo) :
    fill lo f x i = f i := by
  simp only [fill, splitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, h, dite_false]

/-- **The block bound**: the event `S` on `(ι → F) × R`, each set of block values making it true
(the rest and
`R` fixed) at most `b |F|^r / w`. -/
theorem card_filter_block [Fintype ι] [DecidableEq ι] [Fintype F] {R : Type*} [Fintype R]
    (lo : Fin r ↪ ι)
    (S : (ι → F) × R → Prop) [DecidablePred S] (w b : ℕ)
    (h : ∀ f q, (univ.filter fun x : Fin r → F ↦ S (fill lo f x, q)).card * w ≤
      b * Fintype.card F ^ r) :
    (univ.filter S).card * w ≤ b * Fintype.card ((ι → F) × R) := by
  classical
  rcases isEmpty_or_nonempty (Fin r → F) with hE | hne
  · have : (univ.filter S) = ∅ := filter_eq_empty_iff.2 fun ω _ _ ↦
      hE.false (fun j ↦ ω.1 (lo j))
    rw [this, card_empty, zero_mul]
    exact Nat.zero_le _
  let x0 : Fin r → F := Classical.arbitrary _
  let e : (ι → F) × R ≃ (Fin r → F) × (({i // i ∉ Set.range lo} → F) × R) :=
    ((splitEquiv lo).prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _)
  refine card_filter_mul_le e S w b fun y ↦ ?_
  obtain ⟨g, q⟩ := y
  have hfill : ∀ x, e.symm (x, (g, q)) = (fill lo ((splitEquiv lo).symm (x0, g)) x, q) := by
    intro x
    simp only [e, fill, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map, Equiv.apply_symm_apply]
  simp_rw [hfill]
  rw [Fintype.card_fun, Fintype.card_fin]
  exact h _ q

/-- The one-coordinate embedding. -/
def single (i : ι) : Fin 1 ↪ ι := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Filling the one-coordinate block is updating that coordinate. -/
theorem fill_single [DecidableEq ι] (i : ι) (f : ι → F) (x : Fin 1 → F) :
    fill (single i) f x = Function.update f i (x 0) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact fill_lo (single j) f x 0
  · rw [Function.update_of_ne hj]
    exact fill_of_notMem _ f x (by rintro ⟨_, h⟩; exact hj h.symm)

/-- **The one-coordinate bound**: each fiber `{x | S (update f i x, q)}` at most `a`, so
`#S · |F| ≤ a |Ω|`. -/
theorem card_filter_update [Fintype ι] [DecidableEq ι] [Fintype F] {R : Type*} [Fintype R] (i : ι)
    (S : (ι → F) × R → Prop) [DecidablePred S] (a : ℕ)
    (h : ∀ f q, (univ.filter fun x : F ↦ S (Function.update f i x, q)).card ≤ a) :
    (univ.filter S).card * Fintype.card F ≤ a * Fintype.card ((ι → F) × R) := by
  classical
  refine card_filter_block (single i) S (Fintype.card F) a fun f q ↦ ?_
  rw [pow_one]
  refine Nat.mul_le_mul_right _ ?_
  simp_rw [fill_single]
  calc (univ.filter fun x : Fin 1 → F ↦ S (Function.update f i (x 0), q)).card
      = (univ.filter fun x : F ↦ S (Function.update f i x, q)).card := by
        refine Finset.card_bij (fun x _ ↦ x 0) (by simp) (fun x _ y _ hxy ↦ ?_) (fun x hx ↦ ?_)
        · funext k; rw [Subsingleton.elim k 0]; exact hxy
        · exact ⟨fun _ ↦ x, by simpa using hx, rfl⟩
    _ ≤ a := h f q

/-- The one-coordinate bound with the coordinate's function on the right: each fiber
`{x | S (q, update f i x)}` at most `a`, so `#S · |F| ≤ a |Ω|`. -/
theorem card_filter_update_right [Fintype ι] [DecidableEq ι] [Fintype F] {R : Type*} [Fintype R]
    (i : ι) (S : R × (ι → F) → Prop) [DecidablePred S] (a : ℕ)
    (h : ∀ f q, (univ.filter fun x : F ↦ S (q, Function.update f i x)).card ≤ a) :
    (univ.filter S).card * Fintype.card F ≤ a * Fintype.card (R × (ι → F)) := by
  classical
  have h1 := card_filter_update i (fun x : (ι → F) × R ↦ S x.swap) a
    (fun f q ↦ by simpa using h f q)
  have h2 : (univ.filter fun x : (ι → F) × R ↦ S x.swap).card = (univ.filter S).card :=
    Finset.card_equiv (Equiv.prodComm _ _) (fun x ↦ by simp)
  rw [h2] at h1
  rw [Fintype.card_prod] at h1 ⊢
  rwa [mul_comm (Fintype.card R)]

end Block

/-! ## Schwartz-Zippel for multilinear extensions -/

section SZ

variable {F : Type*} [Field F]

/-- `mle` along the first coordinate: `G(a, p') = (1 - a) G(0, ·)(p') + a G(1, ·)(p')`. -/
theorem mle_cons {r : ℕ} (G : (Fin (r + 1) → Bool) → F) (a : F) (p : Fin r → F) :
    mle G (Fin.cons a p) =
      (1 - a) * mle (fun x ↦ G (Fin.cons false x)) p + a * mle (fun x ↦ G (Fin.cons true x)) p := by
  have hsum : ∀ f : (Fin (r + 1) → Bool) → F,
      ∑ x, f x = ∑ x : Fin r → Bool, (f (Fin.cons false x) + f (Fin.cons true x)) := by
    intro f
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Bool)).sum_comp f, Fintype.sum_prod_type,
      Fintype.sum_bool, Finset.sum_add_distrib, add_comm]
    rfl
  unfold mle
  rw [hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [cubeEq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [ite_true, ite_false, Bool.false_eq_true]
  ring

/-- One coordinate's fiber: `{a | A + a B = 0}` has one point when `B ≠ 0`, every point or none
when `B = 0`. -/
theorem card_affine_zero_le [Fintype F] [DecidableEq F] (A B : F) :
    (univ.filter fun a : F ↦ A + a * B = 0).card ≤
      1 + Fintype.card F * (if A = 0 ∧ B = 0 then 1 else 0) := by
  by_cases hB : B = 0
  · by_cases hA : A = 0
    · simp only [hA, hB, and_self, ite_true, mul_one]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
    · have : (univ.filter fun a : F ↦ A + a * B = 0) = ∅ :=
        filter_eq_empty_iff.2 fun a _ h ↦ hA (by simpa [hB] using h)
      simp [this]
  · refine (card_le_one.2 fun a ha b hb ↦ ?_).trans (Nat.le_add_right _ _)
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have := ha.trans hb.symm
    have h2 : (a - b) * B = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hB)

/-- **Schwartz-Zippel for a multilinear extension**: a nonzero `G` on `{0,1}^r` has `mle G p = 0`
at no more than
`r |F|^(r - 1)` points of `F^r`. -/
theorem card_mle_eq_zero [Fintype F] [DecidableEq F] : ∀ {r : ℕ} (G : (Fin r → Bool) → F), G ≠ 0 →
    (univ.filter fun p : Fin r → F ↦ mle G p = 0).card * Fintype.card F ≤ r * Fintype.card F ^ r
  | 0, G, hG => by
    have hm : ∀ p : Fin 0 → F, mle G p = G (fun i ↦ i.elim0) := by
      intro p
      unfold mle cubeEq
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact (Fintype.sum_unique _).trans (congrArg G (Subsingleton.elim _ _))
    have hG' : G (fun i ↦ i.elim0) ≠ 0 := by
      intro h0
      exact hG (funext fun x ↦ by rw [Subsingleton.elim x (fun i ↦ i.elim0)]; exact h0)
    have : (univ.filter fun p : Fin 0 → F ↦ mle G p = 0) = ∅ :=
      filter_eq_empty_iff.2 fun p _ h ↦ hG' (by rw [← hm p]; exact h)
    rw [this, card_empty, zero_mul]
    exact Nat.zero_le _
  | r + 1, G, hG => by
    classical
    set G0 : (Fin r → Bool) → F := fun x ↦ G (Fin.cons false x) with hG0d
    set G1 : (Fin r → Bool) → F := fun x ↦ G (Fin.cons true x) with hG1d
    have hsplit : ∀ a p, mle G (Fin.cons a p) = mle G0 p + a * mle (G1 - G0) p := by
      intro a p
      have hsub : mle (G1 - G0) p = mle G1 p - mle G0 p := by
        rw [sub_eq_add_neg, mle_add, show -G0 = (-1 : F) • G0 by simp, mle_smul]; ring
      rw [mle_cons, ← hG0d, ← hG1d, hsub]
      ring
    -- `Z p`: both parts vanish at `p`; it lies in the zeros of a nonzero `G0` or `G1 - G0`
    have hZ : (univ.filter fun p : Fin r → F ↦ mle G0 p = 0 ∧ mle (G1 - G0) p = 0).card *
        Fintype.card F ≤
        r * Fintype.card F ^ r := by
      have hc : Fintype.card (Fin r → F) = Fintype.card F ^ r := by simp
      rw [← hc]
      by_cases h10 : G1 - G0 = 0
      · have hG0 : G0 ≠ 0 := by
          intro h0
          apply hG
          funext x
          rw [← Fin.cons_self_tail x]
          have h1 : G1 = G0 := sub_eq_zero.1 h10
          cases hx : x 0
          · exact congrFun h0 (Fin.tail x)
          · exact (congrFun h1 (Fin.tail x)).trans (congrFun h0 (Fin.tail x))
        exact card_filter_mul_le_of_imp (fun p h ↦ h.1) (by rw [hc]; exact card_mle_eq_zero G0 hG0)
      · exact card_filter_mul_le_of_imp (fun p h ↦ h.2)
          (by rw [hc]; exact card_mle_eq_zero (G1 - G0) h10)
    let e : (Fin (r + 1) → F) ≃ F × (Fin r → F) := (Fin.consEquiv (fun _ : Fin (r + 1) ↦ F)).symm
    rw [card_filter_eq_sum e]
    have hfib : ∀ p : Fin r → F, (univ.filter fun a ↦ mle G (e.symm (a, p)) = 0).card ≤
        1 + Fintype.card F * (if mle G0 p = 0 ∧ mle (G1 - G0) p = 0 then 1 else 0) := by
      intro p
      rw [Finset.filter_congr (q := fun a ↦ mle G0 p + a * mle (G1 - G0) p = 0)
        (fun a _ ↦ by rw [show e.symm (a, p) = Fin.cons a p from rfl, hsplit])]
      exact card_affine_zero_le _ _
    calc (∑ p, (univ.filter fun a ↦ mle G (e.symm (a, p)) = 0).card) * Fintype.card F
        ≤ (∑ p : Fin r → F, (1 + Fintype.card F *
            (if mle G0 p = 0 ∧ mle (G1 - G0) p = 0 then 1 else 0))) * Fintype.card F :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum fun p _ ↦ hfib p)
      _ = Fintype.card F ^ r * Fintype.card F + Fintype.card F *
            ((univ.filter fun p : Fin r → F ↦ mle G0 p = 0 ∧ mle (G1 - G0) p = 0).card *
              Fintype.card F) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← card_filter]
          simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
            mul_one]
          ring
      _ ≤ Fintype.card F ^ r * Fintype.card F + Fintype.card F * (r * Fintype.card F ^ r) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hZ) _
      _ = (r + 1) * Fintype.card F ^ (r + 1) := by ring

end SZ

end LeanPcs.ZkAlg

end
