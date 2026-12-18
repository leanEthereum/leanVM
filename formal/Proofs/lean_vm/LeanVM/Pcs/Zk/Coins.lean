module

public import Security.LeanPcsCompleteness
public import Common.Probability
public import Common.FieldLaws
public import LeanVM.Pcs.Zk.Iop

/-!
# The honest prover's coins

The honest prover's samplers (`uniformWord`, `uniformElement`, `sampleCommitRandomness`,
`sampleProveRandomness`) are coin computations (`Rpm.Coins`). This module proves:

* the law of a coin computation (`Rpm.Coins.UniformOn`, `Rpm.Coins.SameLaw`), and its closure
  under products, injective maps and `mapM`;
* `uniformWord` is uniform on `K`, `uniformElement` on `E`;
* the samplers of a level, of `commit` and of `prove` are uniform on the well-formed randomness,
  of the lengths of the level;
* the componentwise sum of randomness (`LaneRandomness.add`, `SwitchRandomness.add`) and the
  translation invariance of these laws;
* two independent samples commute (`Pr_bind_comm`, and in the model `Pr_run_liftCoins_comm`);
* the lengths and sums named here (`Sized`, `CommitWellFormed`, `ProveWellFormed`, `add`) are
  those `Iop.lean` names (`WellFormed`, `CoinsWellFormed`, `ProverInput.WellFormed`, `+`).
-/

@[expose] public section

namespace Rpm

variable {α β γ : Type}

/-! ## Probabilities of binds and maps -/

section Basic

open Classical

theorem Pr_bind_pure (a : α) (f : α → Coins β) (p : β → Prop) :
    Pr (Free.pure a >>= f) p = Pr (f a) p := rfl

theorem Pr_bind_query (n : Nat) (k : Fin (n + 1) → Coins α) (f : α → Coins β) (p : β → Prop) :
    Pr (Free.query n k >>= f) p = (List.ofFn fun i ↦ Pr (k i >>= f) p).sum / (n + 1) := rfl

/-- The probability of a mapped computation is that of the preimage event. -/
theorem Pr_map (f : α → β) (c : Coins α) (p : β → Prop) :
    Pr (f <$> c) p = Pr c fun a ↦ p (f a) := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Pr (Free.query n fun r ↦ f <$> k r) p = _
    rw [Pr_query, Pr_query]
    simp only [ih]

/-- An event that no value satisfies has probability `0`. -/
theorem Pr_false (c : Coins α) : Pr c (fun _ ↦ False) = 0 := by
  induction c with
  | pure a => simp [Pr_pure]
  | query n k ih => simp [Pr_query, ih]

/-- Equivalent events have the same probability. -/
theorem Pr_congr (c : Coins α) {p q : α → Prop} (h : ∀ a, p a ↔ q a) : Pr c p = Pr c q := by
  rw [show p = q from funext fun a ↦ propext (h a)]

/-- The probability of a certain event is `1`. -/
theorem Pr_true (c : Coins α) : Pr c (fun _ ↦ True) = 1 := by
  induction c with
  | pure a => simp [Pr_pure]
  | query n k ih =>
    simp only [Pr_query, ih, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    exact div_self (by positivity)

/-- **A probability as a sum over the values**: if the values outside the finite set `T` have
probability `0`, an event's probability is the sum of its values'. -/
theorem Pr_eq_sum (c : Coins α) (T : Finset α) (h : ∀ a ∉ T, Pr c (· = a) = 0) (p : α → Prop) :
    Pr c p = ∑ a ∈ T, if p a then Pr c (· = a) else 0 := by
  induction c with
  | pure a₀ =>
    have ha₀ : a₀ ∈ T := by
      by_contra hn
      have := h a₀ hn
      simp [Pr_pure] at this
    rw [Finset.sum_eq_single a₀]
    · simp [Pr_pure]
    · intro b _ hb
      simp [Pr_pure, Ne.symm hb]
    · intro hn; exact absurd ha₀ hn
  | query n k ih =>
    have hk : ∀ i, ∀ a ∉ T, Pr (k i) (· = a) = 0 := by
      intro i a ha
      have h0 := h a ha
      rw [Pr_query, List.sum_ofFn, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Pr_nonneg _ _).mp h0 i (Finset.mem_univ i)
      · exact absurd h0 (by positivity)
    rw [Pr_query, List.sum_ofFn]
    simp only [ih _ (hk _), Pr_query, List.sum_ofFn]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp

end Basic

/-! ## Laws of coin computations -/

open Classical in
/-- **A coin computation is uniform on `S`**: `S` is finite and nonempty, and the computation
returns each element of `S` with probability `1 / |S|` and nothing else. -/
def Coins.UniformOn (c : Coins α) (S : Set α) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ a, Pr c (· = a) = if a ∈ S then 1 / (S.ncard : Rat) else 0

/-- **Two coin computations have the same law**: every event has the same probability. -/
def Coins.SameLaw (c d : Coins α) : Prop := ∀ p : α → Prop, Pr c p = Pr d p

open Classical in
/-- Every value of `S` has probability `q`, and no value outside `S` is possible. -/
def Coins.ConstOn (c : Coins α) (S : Set α) (q : Rat) : Prop :=
  ∀ a, Pr c (· = a) = if a ∈ S then q else 0

open Classical in
/-- A computation with a constant probability on a finite nonempty `S` and none outside is
uniform on `S`: the probabilities add up to `1`. -/
theorem Coins.UniformOn.of_constOn {c : Coins α} {S : Set α} {q : Rat} (hS : S.Finite)
    (hne : S.Nonempty) (h : c.ConstOn S q) : c.UniformOn S := by
  refine ⟨hS, hne, fun a ↦ ?_⟩
  have h1 := Pr_true c
  rw [Pr_eq_sum c hS.toFinset (fun a ha ↦ by
    have : a ∉ S := by simpa using ha
    simp [h a, this])] at h1
  replace h1 : ∑ x ∈ hS.toFinset, Pr c (· = x) = 1 := by simpa using h1
  have hsum : ∑ x ∈ hS.toFinset, Pr c (· = x) = hS.toFinset.card * q := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ q) fun x hx ↦ by
      have : x ∈ S := by simpa using hx
      simp [h x, this]]
    simp
  rw [hsum] at h1
  have hc : (S.ncard : Rat) = hS.toFinset.card := by
    rw [Set.ncard_eq_toFinset_card S hS]
  have hpos : (0 : Rat) < S.ncard := by exact_mod_cast (Set.ncard_pos hS).mpr hne
  have hq : q = 1 / S.ncard := by
    rw [hc] at hpos ⊢
    field_simp
    linarith
  rw [h a, hq]

open Classical in
/-- Two computations uniform on the same set have the same law. -/
theorem Coins.SameLaw.of_uniformOn {c d : Coins α} {S : Set α} (hc : c.UniformOn S)
    (hd : d.UniformOn S) : c.SameLaw d := by
  intro p
  have key : ∀ e : Coins α, e.UniformOn S → Pr e p =
      ∑ a ∈ hc.1.toFinset, if p a then (if a ∈ S then 1 / (S.ncard : Rat) else 0) else 0 := by
    intro e he
    rw [Pr_eq_sum e hc.1.toFinset (fun a ha ↦ by
      have : a ∉ S := by simpa using ha
      simp [he.2.2 a, this])]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [he.2.2 a]
  rw [key c hc, key d hd]

/-- A returned value is uniform on its singleton. -/
theorem uniformOn_pure (a : α) : Coins.UniformOn (Free.pure a : Coins α) {a} := by
  classical
  refine ⟨Set.finite_singleton a, Set.singleton_nonempty a, fun b ↦ ?_⟩
  simp [Pr_pure, eq_comm]

/-- A coin of `n` is uniform on every answer. -/
theorem uniformOn_coin (n : Nat) : (coin n).UniformOn Set.univ := by
  classical
  refine ⟨Set.finite_univ, Set.univ_nonempty, fun b ↦ ?_⟩
  have hc : (Set.univ : Set (Fin (n + 1))).ncard = n + 1 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [coin, Free.ask, Pr_query, Pr_pure, List.sum_ofFn, Set.mem_univ, hc]
  rw [Finset.sum_eq_single b (fun i _ hi ↦ by simp [hi]) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp [one_div]

/-- The probability that two independent computations return a given pair is the product. -/
theorem Pr_prod_point (c : Coins α) (d : Coins β) (a₀ : α) (b₀ : β) :
    Pr (do let a ← c; let b ← d; pure (a, b) : Coins (α × β)) (· = (a₀, b₀)) =
      Pr c (· = a₀) * Pr d (· = b₀) := by
  classical
  induction c with
  | pure a =>
    show Pr ((Prod.mk a) <$> d) _ = _
    rw [Pr_map, Pr_pure]
    by_cases h : a = a₀
    · subst h; simp
    · have : ∀ b, ¬ (a, b) = (a₀, b₀) := fun b hb ↦ h (congrArg Prod.fst hb)
      simp [h, this, Pr_false]
  | query n k ih =>
    rw [Pr_bind_query, Pr_query]
    simp only [ih, List.sum_ofFn, Finset.sum_mul, Finset.sum_div, div_mul_eq_mul_div]

/-- **Independent samples**: two computations uniform on `S` and `T`, in order, give a pair
uniform on `S ×ˢ T`. -/
theorem uniformOn_prod {c : Coins α} {d : Coins β} {S : Set α} {T : Set β} (hc : c.UniformOn S)
    (hd : d.UniformOn T) : (do let a ← c; let b ← d; pure (a, b) : Coins (α × β)).UniformOn
      (S ×ˢ T) := by
  classical
  refine Coins.UniformOn.of_constOn (q := 1 / S.ncard * (1 / T.ncard)) (hc.1.prod hd.1)
    (hc.2.1.prod hd.2.1) ?_
  rintro ⟨a, b⟩
  rw [Pr_prod_point, hc.2.2 a, hd.2.2 b]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;> simp [ha, hb]

/-- **An injective map** of a uniform computation is uniform on the image. -/
theorem uniformOn_map {c : Coins α} {S : Set α} (hc : c.UniformOn S) {f : α → β}
    (hf : Set.InjOn f S) : (f <$> c).UniformOn (f '' S) := by
  classical
  refine Coins.UniformOn.of_constOn (q := 1 / S.ncard) (hc.1.image f) (hc.2.1.image f) ?_
  intro b
  rw [Pr_map, Pr_eq_sum c hc.1.toFinset (fun a ha ↦ by
    have : a ∉ S := by simpa using ha
    simp [hc.2.2 a, this])]
  by_cases hb : b ∈ f '' S
  · obtain ⟨a₀, ha₀, rfl⟩ := hb
    rw [Finset.sum_eq_single a₀ (fun a ha hne ↦ ?_) (fun h ↦ absurd (by simpa using ha₀) h)]
    · simp [hc.2.2 a₀, ha₀, Set.mem_image_of_mem f ha₀]
    · have haS : a ∈ S := by simpa using ha
      have : f a ≠ f a₀ := fun h ↦ hne (hf haS ha₀ h)
      simp [this]
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haS : a ∈ S := by simpa using ha
    have : f a ≠ b := fun h ↦ hb ⟨a, haS, h⟩
    simp [this]

/-- An injective map of `S` into itself keeps a uniform computation uniform on `S`. -/
theorem uniformOn_map_self {c : Coins α} {S : Set α} (hc : c.UniformOn S) {f : α → α}
    (hmaps : Set.MapsTo f S S) (hf : Set.InjOn f S) : (f <$> c).UniformOn S := by
  have himg : f '' S = S := Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps)
    (by rw [hf.ncard_image]) hc.1
  simpa [himg] using uniformOn_map hc hf

/-- **Sampling then consing**: a uniform head and a uniform tail give a uniform list. -/
theorem uniformOn_cons {c : Coins α} {cs : Coins (List α)} {S : Set α} {SS : Set (List α)}
    (hc : c.UniformOn S) (hcs : cs.UniformOn SS) :
    (do let a ← c; let as ← cs; pure (a :: as) : Coins (List α)).UniformOn
      {r | ∃ a ∈ S, ∃ as ∈ SS, r = a :: as} := by
  have h := uniformOn_map (uniformOn_prod hc hcs) (f := fun p : α × List α ↦ p.1 :: p.2)
    (fun p _ q _ hpq ↦ Prod.ext (List.cons.inj hpq).1 (List.cons.inj hpq).2)
  have e : (fun p : α × List α ↦ p.1 :: p.2) <$> (do let a ← c; let b ← cs; pure (a, b) :
      Coins (α × List α)) = (do let a ← c; let as ← cs; pure (a :: as) : Coins (List α)) := by
    show Free.bind (Free.bind c fun a ↦ Free.bind cs fun b ↦ Free.pure (a, b))
      (fun p ↦ Free.pure (p.1 :: p.2)) = _
    rw [Free.bind_bind_eq]
    refine congrArg (Free.bind c) (funext fun a ↦ ?_)
    rw [Free.bind_bind_eq]
    rfl
  rw [e] at h
  convert h using 1
  ext r
  simp [eq_comm]

/-- **`mapM` of independent uniform computations**: the list is uniform on the lists whose
entries are in the respective sets. -/
theorem uniformOn_mapM {ι : Type} (g : ι → Coins α) (S : ι → Set α) (l : List ι)
    (h : ∀ x ∈ l, (g x).UniformOn (S x)) :
    (l.mapM g).UniformOn {r | List.Forall₂ (fun a x ↦ a ∈ S x) r l} := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    convert uniformOn_pure ([] : List α) using 1
    ext r
    simp
  | cons x l ih =>
    rw [List.mapM_cons]
    convert uniformOn_cons (h x (List.mem_cons_self ..))
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) using 1
    ext r
    cases r <;> simp [eq_comm]

/-- **Two independent samples, combined by an injective `F`**: uniform on the combinations. -/
theorem uniformOn_map2 {c : Coins α} {d : Coins β} {S : Set α} {T : Set β} (hc : c.UniformOn S)
    (hd : d.UniformOn T) {F : α → β → γ}
    (hF : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T, ∀ b' ∈ T, F a b = F a' b' → a = a' ∧ b = b') :
    (do let a ← c; let b ← d; pure (F a b) : Coins γ).UniformOn
      {r | ∃ a ∈ S, ∃ b ∈ T, r = F a b} := by
  have h := uniformOn_map (uniformOn_prod hc hd) (f := fun p : α × β ↦ F p.1 p.2)
    (fun p hp q hq hpq ↦ Prod.ext (hF _ hp.1 _ hq.1 _ hp.2 _ hq.2 hpq).1
      (hF _ hp.1 _ hq.1 _ hp.2 _ hq.2 hpq).2)
  have e : (fun p : α × β ↦ F p.1 p.2) <$> (do let a ← c; let b ← d; pure (a, b) :
      Coins (α × β)) = (do let a ← c; let b ← d; pure (F a b) : Coins γ) := by
    show Free.bind (Free.bind c fun a ↦ Free.bind d fun b ↦ Free.pure (a, b))
      (fun p ↦ Free.pure (F p.1 p.2)) = _
    rw [Free.bind_bind_eq]
    refine congrArg (Free.bind c) (funext fun a ↦ ?_)
    rw [Free.bind_bind_eq]
    rfl
  rw [e] at h
  convert h using 1
  ext r
  simp [eq_comm]

/-- **Three independent samples, combined by an injective `F`**. -/
theorem uniformOn_map3 {δ : Type} {c : Coins α} {d : Coins β} {e : Coins γ} {S : Set α}
    {T : Set β} {U : Set γ} (hc : c.UniformOn S) (hd : d.UniformOn T) (he : e.UniformOn U)
    {F : α → β → γ → δ}
    (hF : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T, ∀ b' ∈ T, ∀ x ∈ U, ∀ x' ∈ U, F a b x = F a' b' x' →
      a = a' ∧ b = b' ∧ x = x') :
    (do let a ← c; let b ← d; let x ← e; pure (F a b x) : Coins δ).UniformOn
      {r | ∃ a ∈ S, ∃ b ∈ T, ∃ x ∈ U, r = F a b x} := by
  have h := uniformOn_map2 hc (uniformOn_map2 hd he (F := fun b x ↦ (b, x))
    (fun b hb b' hb' x hx x' hx' h ↦ ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩))
    (F := fun a p ↦ F a p.1 p.2) (by
      rintro a ha a' ha' _ ⟨b, hb, x, hx, rfl⟩ _ ⟨b', hb', x', hx', rfl⟩ h
      obtain ⟨h1, h2, h3⟩ := hF a ha a' ha' b hb b' hb' x hx x' hx' h
      exact ⟨h1, by rw [h2, h3]⟩)
  have e' : Free.bind c (fun a ↦ Free.bind (Free.bind d fun b ↦ Free.bind e fun x ↦
      Free.pure (b, x)) fun p ↦ Free.pure (F a p.1 p.2)) =
      (do let a ← c; let b ← d; let x ← e; pure (F a b x) : Coins δ) := by
    refine congrArg (Free.bind c) (funext fun a ↦ ?_)
    rw [Free.bind_bind_eq]
    refine congrArg (Free.bind d) (funext fun b ↦ ?_)
    rw [Free.bind_bind_eq]
    rfl
  rw [← e']
  have h2 : Coins.UniformOn (Free.bind c (fun a ↦ Free.bind (Free.bind d fun b ↦ Free.bind e
      fun x ↦ Free.pure (b, x)) fun p ↦ Free.pure (F a p.1 p.2)))
      {r | ∃ a ∈ S, ∃ b ∈ {r | ∃ a ∈ T, ∃ b ∈ U, r = (a, b)}, r = F a b.1 b.2} := h
  convert h2 using 1
  exact Set.ext fun r ↦ ⟨fun ⟨a, ha, b, hb, x, hx, hr⟩ ↦ ⟨a, ha, (b, x), ⟨b, hb, x, hx, rfl⟩, hr⟩,
    fun ⟨a, ha, _, ⟨b, hb, x, hx, hp⟩, hr⟩ ↦ ⟨a, ha, b, hb, x, hx, by rw [hr, hp]⟩⟩

/-- Binding a coin query. -/
theorem Pr_bind_query_comm (n : Nat) (c : Coins α) (g : α → Fin (n + 1) → Coins β) (p : β → Prop) :
    Pr (c >>= fun a ↦ Free.query n (g a)) p =
      (List.ofFn fun i ↦ Pr (c >>= fun a ↦ g a i) p).sum / (n + 1) := by
  induction c with
  | pure a => rfl
  | query m k ih =>
    simp only [Pr_bind_query, ih, List.sum_ofFn, ← Finset.sum_div]
    rw [Finset.sum_comm]
    ring

/-- **Independent samples commute**: `c₂` does not depend on `c₁`'s value, so the order of the
two draws does not change the probability of any event. -/
theorem Pr_bind_comm (c₁ : Coins α) (c₂ : Coins β) (f : α → β → Coins γ) (p : γ → Prop) :
    Pr (do let a ← c₁; let b ← c₂; f a b) p = Pr (do let b ← c₂; let a ← c₁; f a b) p := by
  induction c₁ with
  | pure a => rfl
  | query n k ih =>
    rw [show (Free.query n k >>= fun a ↦ c₂ >>= f a) =
      Free.query n fun i ↦ (k i >>= fun a ↦ c₂ >>= f a) from rfl, Pr_query]
    simp only [ih]
    rw [show (c₂ >>= fun b ↦ Free.query n k >>= fun a ↦ f a b) =
      (c₂ >>= fun b ↦ Free.query n fun i ↦ k i >>= fun a ↦ f a b) from rfl,
      Pr_bind_query_comm]

/-- A coin computation lifted into the model and run against the lazily sampled permutation
flips the same coins and leaves the edges. -/
theorem liftCoins_interp (c : Coins α) (E : Edges) :
    ((liftCoins c).interp lazyPermutation).run E = (fun a ↦ (a, E)) <$> c := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show ((Free.bind (Free.ask (Query.coin n) : Comp (Fin (n + 1))) fun r ↦
      liftCoins (k r)).interp lazyPermutation).run E = _
    rw [Free.interp_bind, Free.interp_ask, StateT.run_bind]
    show ((StateT.lift (coin n) : StateT Edges Coins _).run E >>= _) = _
    simp only [StateT.run_lift]
    show Free.bind (Free.bind (coin n) fun a ↦ Free.pure (a, E)) _ = _
    rw [Free.bind_bind_eq]
    refine congrArg (Free.query n) (funext fun r ↦ ?_)
    exact ih r

/-- **A coin sample commutes past any computation of the model that does not use it**, in the
game's run against the lazily sampled permutation. -/
theorem Pr_run_liftCoins_comm (c : Coins α) (d : Comp β) (f : α → β → Comp γ) (p : γ → Prop) :
    Pr (run (do let a ← liftCoins c; let b ← d; f a b)) p =
      Pr (run (do let b ← d; let a ← liftCoins c; f a b)) p := by
  have hL : run (do let a ← liftCoins c; let b ← d; f a b) =
      (do let a ← c; let bE : β × Edges ← (d.interp lazyPermutation).run []
          Prod.fst <$> ((f a bE.1).interp lazyPermutation).run bE.2 : Coins γ) := by
    simp only [run, Free.bind_def, Free.interp_bind, StateT.run'_eq, StateT.run_bind,
      liftCoins_interp]
    simp only [← Free.bind_def, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  have hR : run (do let b ← d; let a ← liftCoins c; f a b) =
      (do let bE : β × Edges ← (d.interp lazyPermutation).run []
          let a ← c; Prod.fst <$> ((f a bE.1).interp lazyPermutation).run bE.2 : Coins γ) := by
    simp only [run, Free.bind_def, Free.interp_bind, StateT.run'_eq, StateT.run_bind,
      liftCoins_interp]
    simp only [← Free.bind_def, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rw [hL, hR]
  exact Pr_bind_comm c _ (fun a (bE : β × Edges) ↦ Prod.fst <$> ((f a bE.1).interp lazyPermutation).run bE.2) p

end Rpm

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## `uniformWord` and `uniformElement` -/

/-- `K.ofBits ∘ Fin.val` enumerates `K`. -/
theorem ofBits_bijective : Function.Bijective fun i : Fin (2 ^ 64) ↦ K.ofBits i.val := by
  have h : ∀ i : Fin (2 ^ 64), K.ofBits i.val = K.equivFin.symm i := fun i ↦ by
    apply K.equivFin.injective
    rw [Equiv.apply_symm_apply]
    refine Fin.ext ?_
    simp [K.equivFin, K.ofBits]
  have : (fun i : Fin (2 ^ 64) ↦ K.ofBits i.val) = K.equivFin.symm := funext h
  rw [this]
  exact K.equivFin.symm.bijective

/-- **`uniformWord` is uniform on `K`**: each word with probability `2^-64`. -/
theorem uniformWord_uniformOn : uniformWord.UniformOn Set.univ := by
  have hb : Function.Bijective fun i : Fin (2 ^ 64 - 1 + 1) ↦ K.ofBits i.val :=
    ofBits_bijective.comp (finCongr (by norm_num)).bijective
  have := Rpm.uniformOn_map (Rpm.uniformOn_coin (2 ^ 64 - 1)) hb.injective.injOn
  rwa [Set.image_univ, hb.surjective.range_eq] at this

theorem uniformWord_pr (a : K) : Rpm.Pr uniformWord (· = a) = 1 / 2 ^ 64 := by
  rw [uniformWord_uniformOn.2.2 a, Set.ncard_univ, Nat.card_eq_fintype_card, K.card]
  norm_num

/-- **`uniformElement` is uniform on `E`**: each element with probability `2^-192`. -/
theorem uniformElement_uniformOn : uniformElement.UniformOn Set.univ := by
  have h := Rpm.uniformOn_map3 uniformWord_uniformOn uniformWord_uniformOn uniformWord_uniformOn
    (F := E.ofLimbs) (by
      intro a _ a' _ b _ b' _ c _ c' _ h
      simpa using h)
  have h' : uniformElement.UniformOn {r | ∃ a ∈ (Set.univ : Set K), ∃ b ∈ (Set.univ : Set K),
      ∃ x ∈ (Set.univ : Set K), r = E.ofLimbs a b x} := h
  have hs : {r | ∃ a ∈ (Set.univ : Set K), ∃ b ∈ (Set.univ : Set K), ∃ x ∈ (Set.univ : Set K),
      r = E.ofLimbs a b x} = Set.univ := by
    exact Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x.c0, trivial, x.c1, trivial, x.c2, trivial, rfl⟩⟩
  rwa [hs] at h'

theorem uniformElement_pr (x : E) : Rpm.Pr uniformElement (· = x) = 1 / 2 ^ 192 := by
  rw [uniformElement_uniformOn.2.2 x, Set.ncard_univ, Nat.card_eq_fintype_card, E.card]
  norm_num

/-- **`uniformWord` as VCVio's**: its law is the uniform one on `K`. -/
theorem prEvent_uniformWord (a : K) :
    Pr{let x ← uniformWord.toProbComp}[x = a] = ((2 : ENNReal) ^ 64)⁻¹ := by
  rw [Rpm.prEvent_toProbComp, uniformWord_pr]
  rw [one_div, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  simp

theorem prEvent_uniformElement (x : E) :
    Pr{let y ← uniformElement.toProbComp}[y = x] = ((2 : ENNReal) ^ 192)⁻¹ := by
  rw [Rpm.prEvent_toProbComp, uniformElement_pr]
  rw [one_div, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  simp

/-! ## Rows of cells -/

/-- **`ls` is `m` lists of `n` cells each.** -/
def Shaped {A : Type} (m n : Nat) (ls : List (List A)) : Prop :=
  ls.length = m ∧ ∀ s ∈ ls, s.length = n

/-- **The columns** of the first `n` positions of the rows `ls`: list `u` collects the entry `u`
of each row. -/
def columns {A : Type} (n : Nat) (ls : List (List A)) : List (List A) :=
  (List.range n).map fun u ↦ ls.filterMap (·[u]?)

namespace Shaped

variable {A : Type} {m n u : Nat} {ls : List (List A)}

theorem getElem?_filterMap :
    ∀ {ls : List (List A)}, (∀ s ∈ ls, u < s.length) → ∀ j : Nat,
      (ls.filterMap (·[u]?))[j]? = ls[j]?.bind (·[u]?)
  | [], _, j => by simp
  | s :: ls, h, j => by
    have hs : s[u]? = some (s[u]'(h s (by simp))) := List.getElem?_eq_getElem (h s (by simp))
    rw [List.filterMap_cons_some (f := fun x : List A ↦ x[u]?) hs]
    cases j with
    | zero => simp [hs]
    | succ j =>
      simpa using getElem?_filterMap (fun t ht ↦ h t (List.mem_cons_of_mem _ ht)) j

theorem length_filterMap :
    ∀ {ls : List (List A)}, (∀ s ∈ ls, u < s.length) → (ls.filterMap (·[u]?)).length = ls.length
  | [], _ => rfl
  | s :: ls, h => by
    have hs : s[u]? = some (s[u]'(h s (by simp))) := List.getElem?_eq_getElem (h s (by simp))
    rw [List.filterMap_cons_some (f := fun x : List A ↦ x[u]?) hs, List.length_cons, List.length_cons,
      length_filterMap fun t ht ↦ h t (List.mem_cons_of_mem _ ht)]

theorem getElem?_columns (n : Nat) (ls : List (List A)) (u : Nat) :
    (LeanPcs.columns n ls)[u]? = if u < n then some (ls.filterMap (·[u]?)) else none := by
  by_cases hu : u < n
  · simp [LeanPcs.columns, hu]
  · simp [LeanPcs.columns, hu]

/-- The columns of `m` rows of `n` cells are `n` lists of `m` cells. -/
theorem columns (h : Shaped m n ls) : Shaped n m (columns n ls) := by
  refine ⟨by simp [LeanPcs.columns], fun s hs ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  rw [length_filterMap fun t ht ↦ by rw [h.2 t ht]; exact List.mem_range.mp hu, h.1]

/-- Taking columns twice gives back the rows. -/
theorem columns_columns (h : Shaped m n ls) : LeanPcs.columns m (LeanPcs.columns n ls) = ls := by
  have h1 := h.1
  refine List.ext_getElem? fun j ↦ ?_
  by_cases hj : j < m
  · obtain ⟨s, hs⟩ : ∃ s, ls[j]? = some s := ⟨ls[j]'(h1 ▸ hj), List.getElem?_eq_getElem _⟩
    have hsn : s.length = n := h.2 s (List.mem_of_getElem? hs)
    rw [hs, getElem?_columns]
    simp only [hj, ↓reduceIte]
    congr 1
    refine List.ext_getElem? fun u ↦ ?_
    rw [getElem?_filterMap fun t ht ↦ by rw [h.columns.2 t ht]; exact hj, getElem?_columns]
    by_cases hu : u < n
    · simp only [hu, ↓reduceIte]
      rw [Option.bind_some, getElem?_filterMap fun t ht ↦ by rw [h.2 t ht]; exact hu, hs]
      rfl
    · simp only [hu, ↓reduceIte]
      rw [List.getElem?_eq_none (show s.length ≤ u by omega)]
      rfl
  · rw [getElem?_columns]
    simp only [hj, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]

end Shaped

/-! ## Drawing lists -/

theorem forall₂_replicate {A : Type} {S : Set A} (c : Rpm.Coins A) :
    ∀ (n : Nat) (r : List A), List.Forall₂ (fun a (_ : Rpm.Coins A) ↦ a ∈ S) r (List.replicate n c) ↔
      r.length = n ∧ ∀ x ∈ r, x ∈ S
  | 0, r => by cases r <;> simp
  | n + 1, r => by
    cases r with
    | nil => simp
    | cons a r =>
      rw [List.replicate_succ, List.forall₂_cons, forall₂_replicate c n r]
      simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
      grind

/-- **`n` independent draws** are uniform on the lists of `n` entries of `S`. -/
theorem draws_uniformOn {A : Type} {c : Rpm.Coins A} {S : Set A} (h : c.UniformOn S) (n : Nat) :
    (draws n c).UniformOn {l | l.length = n ∧ ∀ x ∈ l, x ∈ S} := by
  have := Rpm.uniformOn_mapM (α := A) (ι := Rpm.Coins A) id (fun _ ↦ S) (List.replicate n c)
    (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact h)
  have hs : {l : List A | l.length = n ∧ ∀ x ∈ l, x ∈ S} = {r | List.Forall₂
      (fun a (_ : Rpm.Coins A) ↦ a ∈ S) r (List.replicate n c)} :=
    Set.ext fun r ↦ (forall₂_replicate c n r).symm
  rw [hs]
  exact this

/-- `m` draws of `n` independent draws are uniform on the `m` rows of `n` cells. -/
theorem draws_draws_uniformOn {A : Type} {c : Rpm.Coins A} (h : c.UniformOn Set.univ)
    (m n : Nat) : (draws m (draws n c)).UniformOn {ls | Shaped m n ls} := by
  convert draws_uniformOn (draws_uniformOn h n) m using 1
  ext ls
  simp [Shaped]

theorem draws_length_uniformOn {A : Type} {c : Rpm.Coins A} (h : c.UniformOn Set.univ) (n : Nat) :
    (draws n c).UniformOn {l | l.length = n} := by
  convert draws_uniformOn h n using 1
  ext l
  simp

/-! ## The structure of the randomness -/

namespace Prover

namespace LaneRandomness

variable {A : Type}

/-- **A level's randomness has the level's lengths**: `2^(ℓ_i)` seed lists of `ω_i + 1` cells and
`ℓ_i + 1` mask lists of `p_i` cells. -/
def Sized (level : Level) (r : LaneRandomness A) : Prop :=
  Shaped (2 ^ level.fold) level.seedLen r.seeds ∧ Shaped (level.fold + 1) level.maskLen r.sigma

/-- **The componentwise sum** of two lane randomness, cell by cell. -/
def add [Add A] (r r' : LaneRandomness A) : LaneRandomness A :=
  ⟨List.zipWith (List.zipWith (· + ·)) r.seeds r'.seeds,
    List.zipWith (List.zipWith (· + ·)) r.sigma r'.sigma⟩

end LaneRandomness

end Prover

namespace Shaped

variable {A : Type} {m n : Nat}

theorem zipWith_row [Add A] {x y : List A} (hx : x.length = n) (hy : y.length = n) :
    (List.zipWith (· + ·) x y).length = n := by
  rw [List.length_zipWith, hx, hy, min_self]

theorem row_cancel [Add A] [IsRightCancelAdd A] :
    ∀ {x y z : List A}, x.length = z.length → y.length = z.length →
      List.zipWith (· + ·) x z = List.zipWith (· + ·) y z → x = y
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _ :: _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _ => by cases ‹List A› <;> simp_all
  | a :: x, b :: y, c :: z, hx, hy, h => by
    simp only [List.zipWith_cons_cons, List.cons.injEq] at h
    simp only [List.length_cons, add_left_inj] at hx hy
    rw [add_right_cancel h.1, row_cancel hx hy h.2]
  | a :: x, b :: y, [], hx, _, _ => by simp at hx

theorem zipWith_rows [Add A] :
    ∀ {a b : List (List A)}, (∀ s ∈ a, s.length = n) → (∀ s ∈ b, s.length = n) →
      ∀ s ∈ List.zipWith (List.zipWith (· + ·)) a b, s.length = n
  | [], _, _, _, s, hs => by simp at hs
  | _ :: _, [], _, _, s, hs => by simp at hs
  | x :: a, y :: b, ha, hb, s, hs => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact zipWith_row (ha x (by simp)) (hb y (by simp))
    · exact zipWith_rows (fun t ht ↦ ha t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hb t (List.mem_cons_of_mem _ ht)) s hs

theorem zipWith_add [Add A] {a b : List (List A)} (ha : Shaped m n a) (hb : Shaped m n b) :
    Shaped m n (List.zipWith (List.zipWith (· + ·)) a b) :=
  ⟨by rw [List.length_zipWith, ha.1, hb.1, min_self], zipWith_rows ha.2 hb.2⟩

theorem rows_cancel [Add A] [IsRightCancelAdd A] :
    ∀ {a b η : List (List A)}, a.length = η.length → b.length = η.length →
      (∀ s ∈ a, s.length = n) → (∀ s ∈ b, s.length = n) → (∀ s ∈ η, s.length = n) →
      List.zipWith (List.zipWith (· + ·)) a η = List.zipWith (List.zipWith (· + ·)) b η → a = b
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, ha, hb, _, _, _, _ => by
    simp only [List.length_nil, List.length_cons] at ha hb; omega
  | _ :: _, [], _, ha, hb, _, _, _, _ => by
    simp only [List.length_nil, List.length_cons] at ha hb; omega
  | _ :: _, _ :: _, [], ha, _, _, _, _, _ => by simp at ha
  | x :: a, y :: b, z :: η, ha, hb, hxa, hyb, hzη, h => by
    simp only [List.zipWith_cons_cons, List.cons.injEq] at h
    simp only [List.length_cons, add_left_inj] at ha hb
    rw [row_cancel (by rw [hxa x (by simp), hzη z (by simp)])
      (by rw [hyb y (by simp), hzη z (by simp)]) h.1,
      rows_cancel ha hb (fun t ht ↦ hxa t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hyb t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hzη t (List.mem_cons_of_mem _ ht)) h.2]

theorem zipWith_add_right_cancel [Add A] [IsRightCancelAdd A] {a b η : List (List A)}
    (ha : Shaped m n a) (hb : Shaped m n b) (hη : Shaped m n η)
    (h : List.zipWith (List.zipWith (· + ·)) a η = List.zipWith (List.zipWith (· + ·)) b η) :
    a = b :=
  rows_cancel (ha.1.trans hη.1.symm) (hb.1.trans hη.1.symm) ha.2 hb.2 hη.2 h

end Shaped

namespace Prover.LaneRandomness

variable {A : Type} {level : Level}

theorem Sized.add [Add A] {r r' : LaneRandomness A} (h : r.Sized level)
    (h' : r'.Sized level) : (r.add r').Sized level :=
  ⟨h.1.zipWith_add h'.1, h.2.zipWith_add h'.2⟩

theorem add_right_cancel [Add A] [IsRightCancelAdd A] {r r' η : LaneRandomness A}
    (h : r.Sized level) (h' : r'.Sized level) (hη : η.Sized level)
    (e : r.add η = r'.add η) : r = r' := by
  obtain ⟨s, t⟩ := r
  obtain ⟨s', t'⟩ := r'
  simp only [add, LaneRandomness.mk.injEq] at e
  simp only [LaneRandomness.mk.injEq]
  exact ⟨h.1.zipWith_add_right_cancel h'.1 hη.1 e.1, h.2.zipWith_add_right_cancel h'.2 hη.2 e.2⟩

end Prover.LaneRandomness

/-! ## A level's sampler -/

/-- **A level's sampler is uniform** on the well-formed randomness, given a uniform cell. -/
theorem sampleLaneRandomness_uniformOn {A : Type} (level : Level) {draw : Rpm.Coins A}
    (h : draw.UniformOn Set.univ) :
    (sampleLaneRandomness level draw).UniformOn {r | r.Sized level} := by
  have h2 := Rpm.uniformOn_map2 (draws_draws_uniformOn h level.seedLen (2 ^ level.fold))
    (draws_draws_uniformOn h (level.fold + 1) level.maskLen)
    (F := fun cells sigma ↦ (⟨columns (2 ^ level.fold) cells, sigma⟩ : Prover.LaneRandomness A))
    (by
      intro a ha a' ha' b _ b' _ e
      simp only [Prover.LaneRandomness.mk.injEq] at e
      refine ⟨?_, e.2⟩
      rw [← ha.columns_columns, ← ha'.columns_columns, e.1])
  have h3 : (sampleLaneRandomness level draw).UniformOn
      {r | ∃ cells ∈ {ls | Shaped level.seedLen (2 ^ level.fold) ls},
        ∃ sigma ∈ {ls | Shaped (level.fold + 1) level.maskLen ls},
        r = (⟨columns (2 ^ level.fold) cells, sigma⟩ : Prover.LaneRandomness A)} := h2
  convert h3 using 1
  refine Set.ext fun r ↦ ⟨fun hr ↦ ⟨columns level.seedLen r.seeds, hr.1.columns, r.sigma, hr.2, ?_⟩,
    fun ⟨cells, hc, sigma, hs, hr⟩ ↦ ?_⟩
  · rw [hr.1.columns_columns]
  · subst hr
    exact ⟨hc.columns, hs⟩

/-- **Translation invariance of a level's sampler**: adding a well-formed `η` to the sampled
randomness does not change the law. -/
theorem sampleLaneRandomness_add {A : Type} [Add A] [IsRightCancelAdd A] (level : Level)
    {draw : Rpm.Coins A} (h : draw.UniformOn Set.univ) {η : Prover.LaneRandomness A}
    (hη : η.Sized level) :
    ((fun r ↦ r.add η) <$> sampleLaneRandomness level draw).SameLaw
      (sampleLaneRandomness level draw) := by
  have hu := sampleLaneRandomness_uniformOn level h
  exact Rpm.Coins.SameLaw.of_uniformOn (Rpm.uniformOn_map_self hu
    (fun r hr ↦ hr.add hη)
    (fun r hr r' hr' e ↦ Prover.LaneRandomness.add_right_cancel hr hr' hη e)) hu

/-! ## A code switch's sampler -/

namespace Prover.SwitchRandomness

/-- **A code switch's randomness has the lengths of its levels**: the pad of `level.padLen`
cells, the next level's randomness, and the mask lane of `next.laneLen` cells if `next` is the
last level and none otherwise. -/
def Sized (level next : Level) (isLast : Prop) [Decidable isLast] (r : SwitchRandomness) :
    Prop :=
  r.pad.length = level.padLen ∧ r.nextRandomness.Sized next ∧
    r.baseCaseMask.length = if isLast then next.laneLen else 0

/-- **The componentwise sum** of two code switches' randomness. -/
def add (r r' : SwitchRandomness) : SwitchRandomness :=
  ⟨List.zipWith (· + ·) r.pad r'.pad, r.nextRandomness.add r'.nextRandomness,
    List.zipWith (· + ·) r.baseCaseMask r'.baseCaseMask⟩

/-- The componentwise sum of two lists of code switches' randomness. -/
def addList (rs rs' : List SwitchRandomness) : List SwitchRandomness :=
  List.zipWith add rs rs'

variable {level next : Level} {isLast : Prop} [Decidable isLast] {r r' η : SwitchRandomness}

theorem Sized.add (h : r.Sized level next isLast) (h' : r'.Sized level next isLast) :
    (r.add r').Sized level next isLast :=
  ⟨Shaped.zipWith_row h.1 h'.1, h.2.1.add h'.2.1, by
    simp only [SwitchRandomness.add, List.length_zipWith, h.2.2, h'.2.2, min_self]⟩

theorem add_right_cancel (h : r.Sized level next isLast) (h' : r'.Sized level next isLast)
    (hη : η.Sized level next isLast) (e : r.add η = r'.add η) : r = r' := by
  obtain ⟨p, n, m⟩ := r
  obtain ⟨p', n', m'⟩ := r'
  simp only [SwitchRandomness.add, SwitchRandomness.mk.injEq] at e ⊢
  exact ⟨Shaped.row_cancel (h.1.trans hη.1.symm) (h'.1.trans hη.1.symm) e.1,
    LaneRandomness.add_right_cancel h.2.1 h'.2.1 hη.2.1 e.2.1,
    Shaped.row_cancel (h.2.2.trans hη.2.2.symm) (h'.2.2.trans hη.2.2.symm) e.2.2⟩

end Prover.SwitchRandomness

/-- **`commit`'s randomness is well formed**: the lengths of level `0`; with no level, empty. -/
def CommitWellFormed (shape : Shape) (r : Prover.LaneRandomness K) : Prop :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => r.Sized first
  | _ => r = ⟨[], []⟩

/-- **`prove`'s randomness is well formed**: one well-formed switch for each pair of consecutive
levels. -/
def ProveWellFormed (shape : Shape) (rs : List Prover.SwitchRandomness) : Prop :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  List.Forall₂ (fun r (x : (Level × Level) × Nat) ↦
      r.Sized x.1.1 x.1.2 (x.2 + 2 = levels.length)) rs (levels.zip levels.tail).zipIdx

/-- A draw that is a given list when its condition is false. -/
theorem cond_draws_uniformOn {A : Type} {draw : Rpm.Coins A} (h : draw.UniformOn Set.univ)
    (c : Prop) [Decidable c] (n : Nat) :
    (if c then draws n draw else pure []).UniformOn {l | l.length = if c then n else 0} := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact draws_length_uniformOn h n
  · simp only [hc, ↓reduceIte]
    convert Rpm.uniformOn_pure ([] : List A) using 1
    ext l
    simp

/-- **The coins of one code switch**, as `sampleProveRandomness` draws them: the pad, the next
level's randomness, and the mask lane if the next level is the last. -/
def switchStep (level next : Level) (isLast : Prop) [Decidable isLast] :
    Rpm.Coins Prover.SwitchRandomness := do
  let pad ← draws level.padLen uniformElement
  let nextRandomness ← sampleLaneRandomness next uniformElement
  let baseCaseMask ← if isLast then draws next.laneLen uniformElement else pure []
  return ⟨pad, nextRandomness, baseCaseMask⟩

/-- **A code switch's sampler is uniform** on the well-formed randomness. -/
theorem switchStep_uniformOn (level next : Level) (isLast : Prop) [Decidable isLast] :
    (switchStep level next isLast).UniformOn {r | r.Sized level next isLast} := by
  have h := Rpm.uniformOn_map3 (draws_length_uniformOn uniformElement_uniformOn level.padLen)
    (sampleLaneRandomness_uniformOn next uniformElement_uniformOn)
    (cond_draws_uniformOn uniformElement_uniformOn isLast next.laneLen)
    (F := fun pad nr m ↦ (⟨pad, nr, m⟩ : Prover.SwitchRandomness)) (by
      intro a _ a' _ b _ b' _ x _ x' _ e
      simpa using e)
  have e : switchStep level next isLast = (do
      let pad ← draws level.padLen uniformElement
      let nr ← sampleLaneRandomness next uniformElement
      let m ← (if isLast then draws next.laneLen uniformElement else pure [] : Rpm.Coins (List E))
      pure (⟨pad, nr, m⟩ : Prover.SwitchRandomness)) := by
    unfold switchStep
    by_cases hc : isLast <;> simp [hc]
  rw [e]
  refine Eq.subst (motive := fun S ↦ Rpm.Coins.UniformOn _ S) (Set.ext fun r ↦ ?_) h
  refine ⟨fun ⟨pad, hp, nr, hn, m, hm, hr⟩ ↦ ?_, fun hr ↦ ⟨r.pad, hr.1, r.nextRandomness, hr.2.1,
    r.baseCaseMask, hr.2.2, rfl⟩⟩
  subst hr
  exact ⟨hp, hn, hm⟩

/-- **`prove`'s coins are uniform** on the well-formed lists of code switches' randomness. -/
theorem sampleProveRandomness_uniformOn (shape : Shape) :
    (sampleProveRandomness shape).UniformOn {rs | ProveWellFormed shape rs} := by
  have h := Rpm.uniformOn_mapM (α := Prover.SwitchRandomness)
    (fun x : (Level × Level) × Nat ↦ match x with
      | ((level, next), i) =>
        switchStep level next (i + 2 = ((ladder shape.n shape.logInvRate).getD []).length))
    (fun x ↦ {r | r.Sized x.1.1 x.1.2
      (x.2 + 2 = ((ladder shape.n shape.logInvRate).getD []).length)})
    (((ladder shape.n shape.logInvRate).getD []).zip
      ((ladder shape.n shape.logInvRate).getD []).tail).zipIdx
    (by rintro ⟨⟨level, next⟩, i⟩ _; exact switchStep_uniformOn level next _)
  exact h

/-! ## `commit`'s sampler -/

/-- **`commit`'s coins are uniform** on the well-formed randomness. -/
theorem sampleCommitRandomness_uniformOn (shape : Shape) :
    (sampleCommitRandomness shape).UniformOn {r | CommitWellFormed shape r} := by
  unfold sampleCommitRandomness CommitWellFormed
  generalize ladder shape.n shape.logInvRate = L
  rcases L with _ | _ | ⟨first, rest⟩
  · exact Rpm.uniformOn_pure (⟨[], []⟩ : Prover.LaneRandomness K)
  · exact Rpm.uniformOn_pure (⟨[], []⟩ : Prover.LaneRandomness K)
  · exact sampleLaneRandomness_uniformOn first uniformWord_uniformOn

theorem CommitWellFormed.add {shape : Shape} {r r' : Prover.LaneRandomness K}
    (h : CommitWellFormed shape r) (h' : CommitWellFormed shape r') :
    CommitWellFormed shape (r.add r') := by
  unfold CommitWellFormed at *
  generalize ladder shape.n shape.logInvRate = L at *
  rcases L with _ | _ | ⟨first, rest⟩
  all_goals first | exact h.add h' | (subst h h'; rfl)

theorem CommitWellFormed.add_right_cancel {shape : Shape} {r r' η : Prover.LaneRandomness K}
    (h : CommitWellFormed shape r) (h' : CommitWellFormed shape r')
    (hη : CommitWellFormed shape η) (e : r.add η = r'.add η) : r = r' := by
  unfold CommitWellFormed at *
  generalize ladder shape.n shape.logInvRate = L at *
  rcases L with _ | _ | ⟨first, rest⟩
  all_goals first | exact Prover.LaneRandomness.add_right_cancel h h' hη e | exact h.trans h'.symm

/-- **Translation invariance of `commit`'s coins.** -/
theorem sampleCommitRandomness_add (shape : Shape) {η : Prover.LaneRandomness K}
    (hη : CommitWellFormed shape η) :
    ((fun r ↦ r.add η) <$> sampleCommitRandomness shape).SameLaw
      (sampleCommitRandomness shape) := by
  have hu := sampleCommitRandomness_uniformOn shape
  exact Rpm.Coins.SameLaw.of_uniformOn (Rpm.uniformOn_map_self hu
    (fun r hr ↦ hr.add hη)
    (fun r hr r' hr' e ↦ CommitWellFormed.add_right_cancel hr hr' hη e)) hu

/-! ## `prove`'s sampler -/

theorem forall₂_zipWith {α ι : Type} {R : α → ι → Prop} {f : α → α → α}
    (hf : ∀ a b x, R a x → R b x → R (f a b) x) {as bs : List α} {l : List ι}
    (h : List.Forall₂ R as l) (h' : List.Forall₂ R bs l) : List.Forall₂ R (List.zipWith f as bs) l := by
  induction h generalizing bs with
  | nil => cases h'; exact .nil
  | cons ha _ ih =>
    cases h' with
    | cons hb hbs => exact .cons (hf _ _ _ ha hb) (ih hbs)

theorem forall₂_zipWith_cancel {α ι : Type} {R : α → ι → Prop} {f : α → α → α}
    (hf : ∀ a b c x, R a x → R b x → R c x → f a c = f b c → a = b) {as bs cs : List α}
    {l : List ι} (h : List.Forall₂ R as l) (h' : List.Forall₂ R bs l) (h'' : List.Forall₂ R cs l)
    (e : List.zipWith f as cs = List.zipWith f bs cs) : as = bs := by
  induction h generalizing bs cs with
  | nil => cases h'; rfl
  | cons ha _ ih =>
    cases h' with
    | cons hb hbs =>
      cases h'' with
      | cons hc hcs =>
        simp only [List.zipWith_cons_cons, List.cons.injEq] at e
        rw [hf _ _ _ _ ha hb hc e.1, ih hbs hcs e.2]

theorem ProveWellFormed.add {shape : Shape} {rs rs' : List Prover.SwitchRandomness}
    (h : ProveWellFormed shape rs) (h' : ProveWellFormed shape rs') :
    ProveWellFormed shape (Prover.SwitchRandomness.addList rs rs') :=
  forall₂_zipWith (fun _ _ _ ha hb ↦ ha.add hb) h h'

theorem ProveWellFormed.add_right_cancel {shape : Shape} {rs rs' η : List Prover.SwitchRandomness}
    (h : ProveWellFormed shape rs) (h' : ProveWellFormed shape rs')
    (hη : ProveWellFormed shape η)
    (e : Prover.SwitchRandomness.addList rs η = Prover.SwitchRandomness.addList rs' η) :
    rs = rs' := by
  unfold ProveWellFormed at h h' hη
  exact forall₂_zipWith_cancel (R := fun r (x : (Level × Level) × Nat) ↦ r.Sized x.1.1 x.1.2
      (x.2 + 2 = ((ladder shape.n shape.logInvRate).getD []).length))
    (f := Prover.SwitchRandomness.add)
    (fun _ _ _ _ ha hb hc e ↦ Prover.SwitchRandomness.add_right_cancel ha hb hc e) h h' hη e

/-- **Translation invariance of `prove`'s coins.** -/
theorem sampleProveRandomness_add (shape : Shape) {η : List Prover.SwitchRandomness}
    (hη : ProveWellFormed shape η) :
    ((fun rs ↦ Prover.SwitchRandomness.addList rs η) <$> sampleProveRandomness shape).SameLaw
      (sampleProveRandomness shape) := by
  have hu := sampleProveRandomness_uniformOn shape
  exact Rpm.Coins.SameLaw.of_uniformOn (Rpm.uniformOn_map_self hu
    (fun r hr ↦ hr.add hη)
    (fun r hr r' hr' e ↦ ProveWellFormed.add_right_cancel hr hr' hη e)) hu


/-! ## The lengths and sums of `Iop.lean` -/

/-- The lengths of a level's coins, as the samplers name them and as the honest prover's inputs
do. -/
theorem Prover.LaneRandomness.sized_iff_wellFormed {A : Type} (level : Level)
    (r : Prover.LaneRandomness A) : r.Sized level ↔ r.WellFormed level :=
  ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

/-- The sum of two levels' coins is their `+`. -/
theorem Prover.LaneRandomness.add_eq_add {A : Type} [Add A] (r r' : Prover.LaneRandomness A) :
    r.add r' = r + r' :=
  rfl

/-- The lengths of a code switch's coins, as the samplers name them and as the honest prover's
inputs do. -/
theorem Prover.SwitchRandomness.sized_iff_wellFormed (level next : Level) (isLast : Prop)
    [Decidable isLast] (last : Bool) (h : isLast ↔ last = true) (r : Prover.SwitchRandomness) :
    r.Sized level next isLast ↔ r.WellFormed level next last := by
  unfold Prover.SwitchRandomness.Sized Prover.SwitchRandomness.WellFormed
  rw [Prover.LaneRandomness.sized_iff_wellFormed]
  by_cases hl : isLast
  · simp [hl, h.mp hl]
  · have hlast : ¬last = true := fun e ↦ hl (h.mpr e)
    simp [hl, hlast]

/-- The sum of two code switches' coins is their `+`. -/
theorem Prover.SwitchRandomness.add_eq_add (r r' : Prover.SwitchRandomness) : r.add r' = r + r' :=
  rfl

/-- The sum of two lists of code switches' coins is their sum cell by cell. -/
theorem Prover.SwitchRandomness.addList_eq_zipWith (rs rs' : List Prover.SwitchRandomness) :
    Prover.SwitchRandomness.addList rs rs' = List.zipWith (· + ·) rs rs' :=
  rfl

private theorem forall₂_sized_iff : ∀ (levels : List Level) (rs : List Prover.SwitchRandomness)
    (k total : Nat), total = k + levels.length →
    (List.Forall₂ (fun r (x : (Level × Level) × Nat) ↦ r.Sized x.1.1 x.1.2 (x.2 + 2 = total)) rs
        ((levels.zip levels.tail).zipIdx k) ↔ CoinsWellFormed levels rs)
  | [], rs, _, _, _ => by cases rs <;> simp [CoinsWellFormed]
  | [_], rs, _, _, _ => by cases rs <;> simp [CoinsWellFormed]
  | _ :: _ :: _, [], _, _, _ => by simp [CoinsWellFormed]
  | level :: next :: rest, r :: rs, k, total, h => by
    have ih := forall₂_sized_iff (next :: rest) rs (k + 1) total (by
      simp only [List.length_cons] at h ⊢
      omega)
    have hlast : k + 2 = total ↔ rest.isEmpty = true := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
      simp only [List.length_cons] at h
      omega
    simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons, List.forall₂_cons,
      CoinsWellFormed]
    exact and_congr (Prover.SwitchRandomness.sized_iff_wellFormed level next _ _ hlast r) ih

/-- **`prove`'s coins have the samplers' lengths exactly when they have the levels'**
(`CoinsWellFormed`). -/
theorem proveWellFormed_iff {shape : Shape} {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels)
    (rs : List Prover.SwitchRandomness) : ProveWellFormed shape rs ↔ CoinsWellFormed levels rs := by
  unfold ProveWellFormed
  rw [hlevels]
  exact forall₂_sized_iff levels rs 0 levels.length (Nat.zero_add _).symm

/-- **`commit`'s coins have the samplers' lengths exactly when they have those of level `0`.** -/
theorem commitWellFormed_iff {shape : Shape} {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (r : Prover.LaneRandomness K) : CommitWellFormed shape r ↔ r.WellFormed first := by
  unfold CommitWellFormed
  rw [hlevels]
  exact Prover.LaneRandomness.sized_iff_wellFormed first r

/-- **An input of the honest prover has the lengths of the levels of `shape`** exactly when its
coins have the samplers' lengths. -/
theorem ProverInput.wellFormed_iff {shape : Shape} {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) {n : Nat} (input : ProverInput n) :
    input.WellFormed levels ↔
      CommitWellFormed shape input.randomness ∧ ProveWellFormed shape input.coins := by
  unfold ProverInput.WellFormed
  rw [proveWellFormed_iff hlevels]
  refine and_congr_left' ?_
  cases levels with
  | nil =>
    unfold CommitWellFormed
    rw [hlevels]
    obtain ⟨seeds, sigma⟩ := input.randomness
    simp
  | cons first rest => exact (commitWellFormed_iff hlevels _).symm

/-- **Translation invariance of `commit`'s coins**, with the sum `+`. -/
theorem sampleCommitRandomness_add_eq (shape : Shape) {η : Prover.LaneRandomness K}
    (hη : CommitWellFormed shape η) :
    ((· + η) <$> sampleCommitRandomness shape).SameLaw (sampleCommitRandomness shape) :=
  sampleCommitRandomness_add shape hη

/-- **Translation invariance of `prove`'s coins**, with the sum `+` cell by cell. -/
theorem sampleProveRandomness_add_eq (shape : Shape) {η : List Prover.SwitchRandomness}
    (hη : ProveWellFormed shape η) :
    ((fun rs ↦ List.zipWith (· + ·) rs η) <$> sampleProveRandomness shape).SameLaw
      (sampleProveRandomness shape) :=
  sampleProveRandomness_add shape hη

end LeanPcs

end
