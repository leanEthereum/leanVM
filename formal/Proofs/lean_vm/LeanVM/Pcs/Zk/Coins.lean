module

public import Security.LeanPcsCompleteness
public import Common.Probability
public import Common.FieldLaws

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
* two independent samples commute (`Pr_bind_comm`, and in the model `Pr_run_liftCoins_comm`).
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

/-! ## The structure of the randomness -/

namespace Prover

namespace LaneRandomness

variable {A : Type}

/-- **A level's randomness has the level's lengths**: `2^(ℓ_i)` seed lists of `ω_i + 1` cells and
`ℓ_i + 1` mask lists of `p_i` cells. -/
def WellFormed (level : Level) (r : LaneRandomness A) : Prop :=
  r.seeds.length = 2 ^ level.fold ∧ (∀ s ∈ r.seeds, s.length = level.seedLen) ∧
    r.sigma.length = level.fold + 1 ∧ ∀ s ∈ r.sigma, s.length = level.maskLen

/-- **The componentwise sum** of two lane randomness, cell by cell. -/
def add [Add A] (r r' : LaneRandomness A) : LaneRandomness A :=
  ⟨List.zipWith (List.zipWith (· + ·)) r.seeds r'.seeds,
    List.zipWith (List.zipWith (· + ·)) r.sigma r'.sigma⟩

end LaneRandomness

namespace SwitchRandomness

/-- **A code switch's randomness has the lengths of its levels**: the pad of `level.padLen`
cells, the next level's randomness, and the mask lane of `next.laneLen` cells if `next` is the
last level and none otherwise. -/
def WellFormed (level next : Level) (isLast : Prop) [Decidable isLast] (r : SwitchRandomness) :
    Prop :=
  r.pad.length = level.padLen ∧ r.nextRandomness.WellFormed next ∧
    r.baseCaseMask.length = if isLast then next.laneLen else 0

/-- **The componentwise sum** of two code switches' randomness. -/
def add (r r' : SwitchRandomness) : SwitchRandomness :=
  ⟨List.zipWith (· + ·) r.pad r'.pad, r.nextRandomness.add r'.nextRandomness,
    List.zipWith (· + ·) r.baseCaseMask r'.baseCaseMask⟩

/-- The componentwise sum of two lists of code switches' randomness. -/
def addList (rs rs' : List SwitchRandomness) : List SwitchRandomness :=
  List.zipWith add rs rs'

end SwitchRandomness

end Prover

/-- **`commit`'s randomness is well formed**: the lengths of level `0`; with no level, empty. -/
def CommitWellFormed (shape : Shape) (r : Prover.LaneRandomness K) : Prop :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => r.WellFormed first
  | _ => r = ⟨[], []⟩

/-- **`prove`'s randomness is well formed**: one well-formed switch for each pair of consecutive
levels. -/
def ProveWellFormed (shape : Shape) (rs : List Prover.SwitchRandomness) : Prop :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  List.Forall₂ (fun r (x : (Level × Level) × Nat) ↦
      r.WellFormed x.1.1 x.1.2 (x.2 + 2 = levels.length)) rs (levels.zip levels.tail).zipIdx

/-! ## The samplers are uniform -/

/-- **A level's sampler is uniform** on the well-formed randomness, given a uniform cell. -/
theorem sampleLaneRandomness_uniformOn {A : Type} (level : Level) {draw : Rpm.Coins A}
    (h : draw.UniformOn Set.univ) :
    (sampleLaneRandomness level draw).UniformOn {r | r.WellFormed level} := sorry

/-- **`commit`'s coins are uniform** on the well-formed randomness. -/
theorem sampleCommitRandomness_uniformOn (shape : Shape) :
    (sampleCommitRandomness shape).UniformOn {r | CommitWellFormed shape r} := sorry

/-- **`prove`'s coins are uniform** on the well-formed lists of code switches' randomness. -/
theorem sampleProveRandomness_uniformOn (shape : Shape) :
    (sampleProveRandomness shape).UniformOn {rs | ProveWellFormed shape rs} := sorry

/-! ## Translation invariance -/

/-- **Translation invariance of a level's sampler**: adding a well-formed `η` to the sampled
randomness does not change the law. -/
theorem sampleLaneRandomness_add {A : Type} [Add A] [IsRightCancelAdd A] (level : Level)
    {draw : Rpm.Coins A} (h : draw.UniformOn Set.univ) {η : Prover.LaneRandomness A}
    (hη : η.WellFormed level) :
    ((fun r ↦ r.add η) <$> sampleLaneRandomness level draw).SameLaw
      (sampleLaneRandomness level draw) := sorry

/-- **Translation invariance of `commit`'s coins.** -/
theorem sampleCommitRandomness_add (shape : Shape) {η : Prover.LaneRandomness K}
    (hη : CommitWellFormed shape η) :
    ((fun r ↦ r.add η) <$> sampleCommitRandomness shape).SameLaw
      (sampleCommitRandomness shape) := sorry

/-- **Translation invariance of `prove`'s coins.** -/
theorem sampleProveRandomness_add (shape : Shape) {η : List Prover.SwitchRandomness}
    (hη : ProveWellFormed shape η) :
    ((fun rs ↦ Prover.SwitchRandomness.addList rs η) <$> sampleProveRandomness shape).SameLaw
      (sampleProveRandomness shape) := sorry

end LeanPcs

end
