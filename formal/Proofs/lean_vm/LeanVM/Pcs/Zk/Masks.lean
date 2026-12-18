module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The law of the honest prover's masks

The masks of the zero-knowledge layout (`draws zkAttempts (uniformTable m)`) are uniform on the
lists of `zkAttempts` tables, so a bijection of these lists keeps their law, as VCVio's.
-/

@[expose] public section

namespace Rpm

variable {α β γ : Type}

section Basic

open Classical

theorem Pr_bind_query (n : Nat) (k : Fin (n + 1) → Coins α) (f : α → Coins β) (p : β → Prop) :
    Pr (Free.query n k >>= f) p = (List.ofFn fun i ↦ Pr (k i >>= f) p).sum / (n + 1) := rfl

/-- The probability of a mapped computation is that of the preimage event. -/
theorem Pr_mapZ (f : α → β) (c : Coins α) (p : β → Prop) :
    Pr (f <$> c) p = Pr c fun a ↦ p (f a) := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Pr (Free.query n fun r ↦ f <$> k r) p = _
    rw [Pr_query, Pr_query]
    simp only [ih]

/-- An event that no value satisfies has probability `0`. -/
theorem Pr_falseZ (c : Coins α) : Pr c (fun _ ↦ False) = 0 := by
  induction c with
  | pure a => simp [Pr_pure]
  | query n k ih => simp [Pr_query, ih]

/-- Equivalent events have the same probability. -/
theorem Pr_congrZ (c : Coins α) {p q : α → Prop} (h : ∀ a, p a ↔ q a) : Pr c p = Pr c q := by
  rw [show p = q from funext fun a ↦ propext (h a)]

/-- The probability of a certain event is `1`. -/
theorem Pr_trueZ (c : Coins α) : Pr c (fun _ ↦ True) = 1 := by
  induction c with
  | pure a => simp [Pr_pure]
  | query n k ih =>
    simp only [Pr_query, ih, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    exact div_self (by positivity)

/-- **A probability as a sum over the values**: if the values outside the finite set `T` have
probability `0`, an event's probability is the sum of its values'. -/
theorem Pr_eq_sumZ (c : Coins α) (T : Finset α) (h : ∀ a ∉ T, Pr c (· = a) = 0) (p : α → Prop) :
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
def Coins.ZUniformOn (c : Coins α) (S : Set α) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ a, Pr c (· = a) = if a ∈ S then 1 / (S.ncard : Rat) else 0

/-- **Two coin computations have the same law**: every event has the same probability. -/
def Coins.ZSameLaw (c d : Coins α) : Prop := ∀ p : α → Prop, Pr c p = Pr d p

open Classical in
/-- Every value of `S` has probability `q`, and no value outside `S` is possible. -/
def Coins.ZConstOn (c : Coins α) (S : Set α) (q : Rat) : Prop :=
  ∀ a, Pr c (· = a) = if a ∈ S then q else 0

open Classical in
/-- A computation with a constant probability on a finite nonempty `S` and none outside is
uniform on `S`: the probabilities add up to `1`. -/
theorem Coins.ZUniformOn.of_constOn {c : Coins α} {S : Set α} {q : Rat} (hS : S.Finite)
    (hne : S.Nonempty) (h : c.ZConstOn S q) : c.ZUniformOn S := by
  refine ⟨hS, hne, fun a ↦ ?_⟩
  have h1 := Pr_trueZ c
  rw [Pr_eq_sumZ c hS.toFinset (fun a ha ↦ by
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
theorem Coins.ZSameLaw.of_uniformOn {c d : Coins α} {S : Set α} (hc : c.ZUniformOn S)
    (hd : d.ZUniformOn S) : c.ZSameLaw d := by
  intro p
  have key : ∀ e : Coins α, e.ZUniformOn S → Pr e p =
      ∑ a ∈ hc.1.toFinset, if p a then (if a ∈ S then 1 / (S.ncard : Rat) else 0) else 0 := by
    intro e he
    rw [Pr_eq_sumZ e hc.1.toFinset (fun a ha ↦ by
      have : a ∉ S := by simpa using ha
      simp [he.2.2 a, this])]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [he.2.2 a]
  rw [key c hc, key d hd]

/-- A returned value is uniform on its singleton. -/
theorem zUniformOn_pure (a : α) : Coins.ZUniformOn (Free.pure a : Coins α) {a} := by
  classical
  refine ⟨Set.finite_singleton a, Set.singleton_nonempty a, fun b ↦ ?_⟩
  simp [Pr_pure, eq_comm]

/-- A coin of `n` is uniform on every answer. -/
theorem zUniformOn_coin (n : Nat) : (coin n).ZUniformOn Set.univ := by
  classical
  refine ⟨Set.finite_univ, Set.univ_nonempty, fun b ↦ ?_⟩
  have hc : (Set.univ : Set (Fin (n + 1))).ncard = n + 1 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [coin, Free.ask, Pr_query, Pr_pure, List.sum_ofFn, Set.mem_univ, hc]
  rw [Finset.sum_eq_single b (fun i _ hi ↦ by simp [hi]) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp [one_div]

/-- The probability that two independent computations return a given pair is the product. -/
theorem Pr_prod_pointZ (c : Coins α) (d : Coins β) (a₀ : α) (b₀ : β) :
    Pr (do let a ← c; let b ← d; pure (a, b) : Coins (α × β)) (· = (a₀, b₀)) =
      Pr c (· = a₀) * Pr d (· = b₀) := by
  classical
  induction c with
  | pure a =>
    show Pr ((Prod.mk a) <$> d) _ = _
    rw [Pr_mapZ, Pr_pure]
    by_cases h : a = a₀
    · subst h; simp
    · have : ∀ b, ¬ (a, b) = (a₀, b₀) := fun b hb ↦ h (congrArg Prod.fst hb)
      simp [h, this, Pr_falseZ]
  | query n k ih =>
    rw [Pr_bind_query, Pr_query]
    simp only [ih, List.sum_ofFn, Finset.sum_mul, Finset.sum_div, div_mul_eq_mul_div]

/-- **Independent samples**: two computations uniform on `S` and `T`, in order, give a pair
uniform on `S ×ˢ T`. -/
theorem zUniformOn_prod {c : Coins α} {d : Coins β} {S : Set α} {T : Set β} (hc : c.ZUniformOn S)
    (hd : d.ZUniformOn T) : (do let a ← c; let b ← d; pure (a, b) : Coins (α × β)).ZUniformOn
      (S ×ˢ T) := by
  classical
  refine Coins.ZUniformOn.of_constOn (q := 1 / S.ncard * (1 / T.ncard)) (hc.1.prod hd.1)
    (hc.2.1.prod hd.2.1) ?_
  rintro ⟨a, b⟩
  rw [Pr_prod_pointZ, hc.2.2 a, hd.2.2 b]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;> simp [ha, hb]

/-- **An injective map** of a uniform computation is uniform on the image. -/
theorem zUniformOn_map {c : Coins α} {S : Set α} (hc : c.ZUniformOn S) {f : α → β}
    (hf : Set.InjOn f S) : (f <$> c).ZUniformOn (f '' S) := by
  classical
  refine Coins.ZUniformOn.of_constOn (q := 1 / S.ncard) (hc.1.image f) (hc.2.1.image f) ?_
  intro b
  rw [Pr_mapZ, Pr_eq_sumZ c hc.1.toFinset (fun a ha ↦ by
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
theorem zUniformOn_map_self {c : Coins α} {S : Set α} (hc : c.ZUniformOn S) {f : α → α}
    (hmaps : Set.MapsTo f S S) (hf : Set.InjOn f S) : (f <$> c).ZUniformOn S := by
  have himg : f '' S = S := Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps)
    (by rw [hf.ncard_image]) hc.1
  simpa [himg] using zUniformOn_map hc hf

/-- **Sampling then consing**: a uniform head and a uniform tail give a uniform list. -/
theorem zUniformOn_cons {c : Coins α} {cs : Coins (List α)} {S : Set α} {SS : Set (List α)}
    (hc : c.ZUniformOn S) (hcs : cs.ZUniformOn SS) :
    (do let a ← c; let as ← cs; pure (a :: as) : Coins (List α)).ZUniformOn
      {r | ∃ a ∈ S, ∃ as ∈ SS, r = a :: as} := by
  have h := zUniformOn_map (zUniformOn_prod hc hcs) (f := fun p : α × List α ↦ p.1 :: p.2)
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
theorem zUniformOn_mapM {ι : Type} (g : ι → Coins α) (S : ι → Set α) (l : List ι)
    (h : ∀ x ∈ l, (g x).ZUniformOn (S x)) :
    (l.mapM g).ZUniformOn {r | List.Forall₂ (fun a x ↦ a ∈ S x) r l} := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    convert zUniformOn_pure ([] : List α) using 1
    ext r
    simp
  | cons x l ih =>
    rw [List.mapM_cons]
    convert zUniformOn_cons (h x (List.mem_cons_self ..))
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) using 1
    ext r
    cases r <;> simp [eq_comm]

end Rpm

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp

/-! ## The masks are uniform -/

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

/-- `n` independent draws are uniform on the lists of `n` entries of `S`. -/
theorem draws_zUniformOn {A : Type} {c : Rpm.Coins A} {S : Set A} (h : c.ZUniformOn S) (n : Nat) :
    (draws n c).ZUniformOn {l | l.length = n ∧ ∀ x ∈ l, x ∈ S} := by
  have := Rpm.zUniformOn_mapM (α := A) (ι := Rpm.Coins A) id (fun _ ↦ S) (List.replicate n c)
    (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact h)
  have hs : {l : List A | l.length = n ∧ ∀ x ∈ l, x ∈ S} = {r | List.Forall₂
      (fun a (_ : Rpm.Coins A) ↦ a ∈ S) r (List.replicate n c)} :=
    Set.ext fun r ↦ (forall₂_replicate c n r).symm
  rw [hs]
  exact this

/-- `K.ofBits ∘ Fin.val` enumerates `K`. -/
theorem ofBits_bijective' : Function.Bijective fun i : Fin (2 ^ 64) ↦ K.ofBits i.val := by
  refine ⟨fun i j h ↦ Fin.ext ?_, fun x ↦ ⟨⟨x.1.toNat, x.1.toNat_lt⟩, ?_⟩⟩
  · have := congrArg (fun x : K ↦ x.1.toNat) h
    simpa [K.ofBits, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this
  · cases x with | ofLane v => simp [K.ofBits]

/-- **`uniformWord` is uniform on `K`.** -/
theorem uniformWord_zUniformOn : uniformWord.ZUniformOn Set.univ := by
  have hb : Function.Bijective fun i : Fin (2 ^ 64 - 1 + 1) ↦ K.ofBits i.val :=
    ofBits_bijective'.comp (finCongr (by norm_num)).bijective
  have := Rpm.zUniformOn_map (Rpm.zUniformOn_coin (2 ^ 64 - 1)) hb.injective.injOn
  rwa [Set.image_univ, hb.surjective.range_eq] at this

/-- **A table of uniform words is uniform on the tables.** -/
theorem uniformTable_zUniformOn (m : Nat) : (uniformTable m).ZUniformOn Set.univ := by
  let F : List K → Vector K (2 ^ m) := fun words ↦ Vector.ofFn fun i ↦ words.getD i.val 0
  have hD := draws_zUniformOn uniformWord_zUniformOn (2 ^ m)
  have hinj : Set.InjOn F {l | l.length = 2 ^ m ∧ ∀ x ∈ l, x ∈ (Set.univ : Set K)} := by
    intro l₁ h₁ l₂ h₂ h
    refine List.ext_getElem (h₁.1.trans h₂.1.symm) fun i hi₁ hi₂ ↦ ?_
    have := congrArg (fun v : Vector K (2 ^ m) ↦ v[i]'(h₁.1 ▸ hi₁)) h
    simpa [F, hi₁, hi₂] using this
  have := Rpm.zUniformOn_map hD hinj
  have himg : F '' {l | l.length = 2 ^ m ∧ ∀ x ∈ l, x ∈ (Set.univ : Set K)} = Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ ⟨v.toList, ⟨by simp, fun _ _ ↦ trivial⟩, ?_⟩
    ext i hi
    simp [F]
  rwa [himg] at this

/-- **The masks are uniform on the lists of `zkAttempts` tables.** -/
theorem draws_zkAttempts_zUniformOn (m : Nat) :
    (draws zkAttempts (uniformTable m)).ZUniformOn {l | l.length = zkAttempts} := by
  have := draws_zUniformOn (uniformTable_zUniformOn m) zkAttempts
  simpa using this

/-- The masks' law, in VCVio. -/
noncomputable def masksLaw (m : Nat) : ProbComp (List (Vector K (2 ^ m))) :=
  (draws zkAttempts (uniformTable m)).toProbComp

/-- Every draw of the masks has `zkAttempts` tables. -/
theorem length_of_mem_support_masksLaw {m : Nat} {masks : List (Vector K (2 ^ m))}
    (h : masks ∈ support (masksLaw m)) : masks.length = zkAttempts := by
  by_contra hne
  have h0 : Rpm.Pr (draws zkAttempts (uniformTable m)) (· = masks) = 0 := by
    classical
    rw [(draws_zkAttempts_zUniformOn m).2.2 masks]
    simp [hne]
  have := Rpm.prEvent_toProbComp (draws zkAttempts (uniformTable m)) (· = masks)
  rw [h0] at this
  simp only [Rat.cast_zero, ENNReal.ofReal_zero] at this
  exact ((OracleComp.prEvent_eq_zero_iff _ _).mp this) masks h rfl

/-- **A bijection of the lists of `zkAttempts` tables keeps the masks' law.** -/
theorem masksLaw_map_evalDistEq {m : Nat} (f : List (Vector K (2 ^ m)) → List (Vector K (2 ^ m)))
    (hf : Set.BijOn f {l | l.length = zkAttempts} {l | l.length = zkAttempts}) :
    f <$> masksLaw m =ᵈ masksLaw m := by
  have hU := draws_zkAttempts_zUniformOn m
  have hmap := Rpm.zUniformOn_map_self hU hf.mapsTo hf.injOn
  have hsame := Rpm.Coins.ZSameLaw.of_uniformOn hmap hU
  rw [masksLaw, ← Rpm.Coins.toProbComp_map]
  refine evalDistEq_of_forall_prEvent_eq_output fun x ↦ ?_
  rw [Rpm.prEvent_toProbComp, Rpm.prEvent_toProbComp, hsame]

/-- **Replacing one table of the masks by a bijective image keeps their law.** -/
theorem masksLaw_modify_evalDistEq {m : Nat} (i : Nat) {g : Vector K (2 ^ m) → Vector K (2 ^ m)}
    (hg : Function.Bijective g) : (fun masks ↦ masks.modify i g) <$> masksLaw m =ᵈ masksLaw m := by
  classical
  refine masksLaw_map_evalDistEq _ ⟨fun l hl ↦ by simpa using hl, fun l₁ h₁ l₂ h₂ h ↦ ?_,
    fun l hl ↦ ⟨l.modify i (Function.invFun g), by simpa using hl, ?_⟩⟩
  · refine List.ext_getElem (h₁.trans h₂.symm) fun j hj₁ hj₂ ↦ ?_
    have := congrArg (fun l ↦ l[j]?) h
    simp only [List.getElem?_modify] at this
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    by_cases hij : i = j
    · subst hij
      simpa [hj₁, hj₂, hg.injective.eq_iff] using this
    · simpa [hij, hj₁, hj₂] using this
  · refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [Function.rightInverse_invFun hg.surjective _]
    · simp [hij]

end LeanPcs.Zk
