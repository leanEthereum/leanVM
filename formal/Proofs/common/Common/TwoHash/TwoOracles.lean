module

public import Mathlib.Data.List.GetD
public import Common.RomComm
public import Common.Fold
public import Common.Prob

@[expose] public section

/-!
# One random oracle on blocks is two independent random oracles

A game with honest calls of two functions and an adversary's queries of their blocks (`MixedSpec`)
has one output distribution with one random oracle on blocks (`WideSpec`) and with two independent
random oracles (`NarrowSpec`): `mixed_wide_evalDistEq_narrow`.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open scoped ENNReal

namespace Common.TwoHash


/-! ## Discarded random-oracle queries -/

section Dummy

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)]

theorem hq_eq (t : ι) : hq (hs := hs) t = liftM ((unifSpec + hs).query (.inr t)) := rfl

theorem run'_hq_bind_evalDistEq {α : Type} (t : ι) (oa : OracleComp (unifSpec + hs) α)
    (c : hs.QueryCache) :
    (simulateQ hs.romImpl (hq t >>= fun _ ↦ oa)).run' c =ᵈ (simulateQ hs.romImpl oa).run' c := by
  have h := (run_query_bind_evalDistEq t oa c).map Prod.fst
  rw [StateT.run'_eq, StateT.run'_eq]
  refine h.trans ?_
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure,
    run_hq]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun z ↦ EvalDistEq.bind_const _ _

theorem run'_bind_discard {α γ : Type} (D : OracleComp (unifSpec + hs) γ)
    (oa : OracleComp (unifSpec + hs) α) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (D >>= fun _ ↦ oa)).run' c =ᵈ (simulateQ hs.romImpl oa).run' c := by
  have h := (run_bind_bind_comm D oa (fun _ a ↦ pure a) c).map Prod.fst
  rw [StateT.run'_eq, StateT.run'_eq]
  simp only [bind_pure] at h
  refine h.trans ?_
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun z ↦ EvalDistEq.bind_const _ _

/-- A discarded hash query `d t` after each step `impl t` changes no output distribution. -/
theorem run'_simulateQ_dummy {κ : Type} {spec : OracleSpec.{0, 0} κ} {α : Type}
    (impl impl' : QueryImpl spec (OracleComp (unifSpec + hs))) (d : κ → Option ι)
    (h : ∀ t, impl' t = impl t >>= fun u ↦
      match d t with
      | some s => hq s >>= fun _ ↦ pure u
      | none => pure u)
    (Y : OracleComp spec α) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (simulateQ impl' Y)).run' c =ᵈ
      (simulateQ hs.romImpl (simulateQ impl Y)).run' c := by
  induction Y using OracleComp.inductionOn generalizing c with
  | pure a => simp only [simulateQ_pure]; exact EvalDistEq.rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    change (simulateQ hs.romImpl (impl' t >>= fun u ↦ simulateQ impl' (k u))).run' c =ᵈ
      (simulateQ hs.romImpl (impl t >>= fun u ↦ simulateQ impl (k u))).run' c
    rw [h t, bind_assoc, simulateQ_bind, simulateQ_bind, StateT.run'_eq, StateT.run'_eq,
      StateT.run_bind, StateT.run_bind, map_bind, map_bind]
    refine EvalDistEq.bind_right _ fun z ↦ ?_
    rw [← StateT.run'_eq, ← StateT.run'_eq]
    rcases d t with _ | s
    · simp only [pure_bind]
      exact ih z.1 z.2
    · simp only [bind_assoc, pure_bind]
      exact (run'_hq_bind_evalDistEq s _ z.2).trans (ih z.1 z.2)

/-- A discarded computation `D t` before each step `impl t` changes no output distribution. -/
theorem run'_simulateQ_pre {κ : Type} {spec : OracleSpec.{0, 0} κ} {α γ : Type}
    (impl impl' : QueryImpl spec (OracleComp (unifSpec + hs)))
    (D : κ → OracleComp (unifSpec + hs) γ) (h : ∀ t, impl' t = D t >>= fun _ ↦ impl t)
    (Y : OracleComp spec α) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (simulateQ impl' Y)).run' c =ᵈ
      (simulateQ hs.romImpl (simulateQ impl Y)).run' c := by
  induction Y using OracleComp.inductionOn generalizing c with
  | pure a => simp only [simulateQ_pure]; exact EvalDistEq.rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    change (simulateQ hs.romImpl (impl' t >>= fun u ↦ simulateQ impl' (k u))).run' c =ᵈ
      (simulateQ hs.romImpl (impl t >>= fun u ↦ simulateQ impl (k u))).run' c
    rw [h t, bind_assoc]
    refine (run'_bind_discard (D t) _ c).trans ?_
    rw [simulateQ_bind, simulateQ_bind, StateT.run'_eq, StateT.run'_eq,
      StateT.run_bind, StateT.run_bind, map_bind, map_bind]
    refine EvalDistEq.bind_right _ fun z ↦ ?_
    rw [← StateT.run'_eq, ← StateT.run'_eq]
    exact ih z.1 z.2

theorem pairStep_eq {γ : Type} {c : hs.QueryCache} {p q : ι} (hpq : p ≠ q)
    (hc : c p = none ↔ c q = none) (f : hs.Range p → hs.Range q → γ) :
    (roStep p c >>= fun v ↦ roStep q v.2 >>= fun w ↦ pure (f v.1 w.1, w.2)) =
      match c p, c q with
      | some a, some b => pure (f a b, c)
      | _, _ => ($ᵗ hs.Range p) >>= fun a ↦ ($ᵗ hs.Range q) >>= fun b ↦
          pure (f a b, (c.cacheQuery p a).cacheQuery q b) := by
  rcases hK : c p with _ | a
  · have hE : c q = none := hc.mp hK
    rw [roStep_of_none hK, hE]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun a ↦ ?_
    rw [roStep_cacheQuery_of_none hE hpq a]
    simp only [bind_assoc, pure_bind]
  · rcases hE : c q with _ | b
    · exact absurd (hc.mpr hE) (by simp [hK])
    · rw [roStep_of_some hK]
      simp only [pure_bind]
      rw [roStep_of_some hE]
      simp only [pure_bind]

theorem pairStep_support {γ : Type} {c : hs.QueryCache} {p q : ι} (hpq : p ≠ q)
    (hc : c p = none ↔ c q = none) (f : hs.Range p → hs.Range q → γ) {z : γ × hs.QueryCache}
    (hz : z ∈ support (roStep p c >>= fun v ↦ roStep q v.2 >>= fun w ↦ pure (f v.1 w.1, w.2))) :
    z.2 = c ∨ ∃ a b, z.2 = (c.cacheQuery p a).cacheQuery q b := by
  rw [pairStep_eq hpq hc] at hz
  rcases hK : c p with _ | a
  · have hE : c q = none := hc.mp hK
    rw [hK, hE] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨a, -, b, -, rfl⟩ := hz
    exact Or.inr ⟨a, b, rfl⟩
  · rcases hE : c q with _ | b
    · exact absurd (hc.mpr hE) (by simp [hK])
    · rw [hK, hE] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl

theorem run_romImpl_coin (n : ℕ) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (liftM ((unifSpec + hs).query (.inl n)))).run c =
      (fun u ↦ (u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [simulateQ_spec_query]
  exact roSim.run_apply_inl _ n c

end Dummy

section AddEquiv

variable {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂] {hs₁ : OracleSpec.{0, 0} ι₁}
  {hs₂ : OracleSpec.{0, 0} ι₂} [∀ t : hs₁.Domain, SampleableType (hs₁.Range t)]
  [∀ t : hs₂.Domain, SampleableType (hs₂.Range t)]

theorem roStep_addEquiv_inl (t : ι₁) (c₁ : hs₁.QueryCache) (c₂ : hs₂.QueryCache) :
    roStep (hs := hs₁ + hs₂) (.inl t) (QueryCache.addEquiv hs₁ hs₂ (c₁, c₂)) =
      (fun p ↦ (p.1, QueryCache.addEquiv hs₁ hs₂ (p.2, c₂))) <$> roStep (hs := hs₁) t c₁ := by
  rcases h : c₁ t with _ | u
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inl t) = none := h
    rw [roStep_of_none h, roStep_of_none h']
    simp only [map_bind, map_pure, QueryCache.addEquiv_cacheQuery_inl]
    rfl
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inl t) = some u := h
    rw [roStep_of_some h, roStep_of_some h']
    simp only [map_pure]

theorem roStep_addEquiv_inr (t : ι₂) (c₁ : hs₁.QueryCache) (c₂ : hs₂.QueryCache) :
    roStep (hs := hs₁ + hs₂) (.inr t) (QueryCache.addEquiv hs₁ hs₂ (c₁, c₂)) =
      (fun p ↦ (p.1, QueryCache.addEquiv hs₁ hs₂ (c₁, p.2))) <$> roStep (hs := hs₂) t c₂ := by
  rcases h : c₂ t with _ | u
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inr t) = none := h
    rw [roStep_of_none h, roStep_of_none h']
    simp only [map_bind, map_pure, QueryCache.addEquiv_cacheQuery_inr]
    rfl
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inr t) = some u := h
    rw [roStep_of_some h, roStep_of_some h']
    simp only [map_pure]

end AddEquiv

/-! ## Uniform samples -/

section Uniform

theorem uniform_pair_evalDistEq {W A B γ : Type} [SampleableType W] [SampleableType A]
    [SampleableType B] (j : W ≃ A × B) (F : W → ProbComp γ) :
    (($ᵗ A) >>= fun a ↦ ($ᵗ B) >>= fun b ↦ F (j.symm (a, b))) =ᵈ (($ᵗ W) >>= F) := by
  have h1 : (($ᵗ A) >>= fun a ↦ ($ᵗ B) >>= fun b ↦ F (j.symm (a, b))) =
      ((fun p : A × B ↦ j.symm p) <$> ($ᵗ (A × B))) >>= F := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind, bind_map_left]
  rw [h1]
  exact EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective j.symm.bijective) F

noncomputable def sampleList (α : Type) [SampleableType α] : ℕ → ProbComp (List α)
  | 0 => pure []
  | n + 1 => ($ᵗ α) >>= fun a ↦ sampleList α n >>= fun l ↦ pure (a :: l)

theorem sampleList_evalDistEq (α : Type) [SampleableType α] :
    ∀ n : ℕ, sampleList α n =ᵈ (List.ofFn <$> ($ᵗ (Fin n → α)) : ProbComp (List α))
  | 0 => by
    have h : (List.ofFn : (Fin 0 → α) → List α) = fun _ ↦ [] := by
      funext f
      simp
    rw [h, sampleList]
    exact (EvalDistEq.map_const _ _).symm
  | n + 1 => by
    have hbij : Function.Bijective
        (fun p : α × (Fin n → α) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → α)) :=
      (Fin.consEquiv fun _ ↦ α).bijective
    have h1 : (($ᵗ α) >>= fun a ↦ ($ᵗ (Fin n → α)) >>= fun f ↦
        (pure (a :: List.ofFn f) : ProbComp (List α))) =
        List.ofFn <$> ((fun p : α × (Fin n → α) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → α)) <$>
          ($ᵗ (α × (Fin n → α)))) := by
      rw [SampleableType.uniformSample_prod_eq_bind]
      simp only [map_bind, map_pure, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    calc sampleList α (n + 1)
        =ᵈ (($ᵗ α) >>= fun a ↦ (List.ofFn <$> ($ᵗ (Fin n → α))) >>= fun l ↦
            (pure (a :: l) : ProbComp (List α))) := by
          rw [sampleList]
          exact EvalDistEq.bind_right _ fun a ↦
            EvalDistEq.bind_left (sampleList_evalDistEq α n) _
      _ = _ := by
          simp only [bind_map_left]
          exact h1
      _ =ᵈ _ := EvalDistEq.map
          (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij) List.ofFn

end Uniform

/-! ## Blocks of bytes -/

section Bytes

variable {r : ℕ}

theorem getD_flatMap_toList (hr : 0 < r) :
    ∀ (l : List (Vector UInt8 r)) (p : ℕ),
      (l.flatMap Vector.toList).getD p 0 =
        (l.getD (p / r) (Vector.replicate r 0)).toList.getD (p % r) 0
  | [], p => by
    have hlt : p % r < r := Nat.mod_lt _ hr
    simp [hlt]
  | a :: l, p => by
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge p r with h | h
    · rw [List.getD_append _ _ _ _ (by simpa using h), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simpa using h), Vector.length_toList,
        getD_flatMap_toList hr l (p - r)]
      have hdiv : p / r = (p - r) / r + 1 := by
        rw [← Nat.sub_add_cancel h, Nat.add_div_right _ hr, Nat.add_sub_cancel]
      have hmod : (p - r) % r = p % r := by
        conv_rhs => rw [← Nat.sub_add_cancel h, Nat.add_mod_right]
      rw [hdiv, hmod, List.getD_cons_succ]

theorem length_flatMap_toList (l : List (Vector UInt8 r)) :
    (l.flatMap Vector.toList).length = r * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_succ, Nat.add_comm]

end Bytes

/-! ## The models -/

section Split

variable {X Y A B W₂ K : Type} [DecidableEq X] [DecidableEq Y]
  [SampleableType A] [SampleableType B] [SampleableType W₂] {r nb n₂ : ℕ}

/-- The honest calls: the first function, and the second read to a kind. -/
abbrev CallSpec (X Y A W₂ K : Type) := (X →ₒ A) + ((Y × K) →ₒ W₂)

/-- The two random oracles. -/
abbrev NarrowSpec (X Y A W₂ : Type) := (X →ₒ A) + (Y →ₒ W₂)

/-- The block oracle: the first function's block at `.inl x`, block `i` of the second at
`.inr (y, i)`. -/
abbrev WideSpec (X Y : Type) (r : ℕ) := (X ⊕ (Y × ℕ)) →ₒ Vector UInt8 r

/-- A game's queries: coins, honest calls of the two functions, the adversary's block queries. -/
abbrev MixedSpec (X Y A W₂ K : Type) (r : ℕ) := unifSpec + (CallSpec X Y A W₂ K + WideSpec X Y r)

/-- The private oracles: the `B` parts, the tails, the second function's blocks past its answer. -/
abbrev PrivSpec (X Y B : Type) (r tl : ℕ) :=
  (X →ₒ B) + ((Y →ₒ Vector UInt8 tl) + ((Y × ℕ) →ₒ Vector UInt8 r))

/-- The adversary's tables of the private parts, in the two-oracle model. -/
abbrev Priv (X Y B : Type) (r nb n₂ : ℕ) := (PrivSpec X Y B r (r * nb - n₂)).QueryCache

/-- Uniform sampling of the private parts, stated for the sum to keep the instance search small. -/
noncomputable instance instSampleableTypePrivSpec {X Y B : Type} [SampleableType B] {r tl : ℕ} :
    ∀ t : (PrivSpec X Y B r tl).Domain, SampleableType ((PrivSpec X Y B r tl).Range t)
  | .inl _ => inferInstanceAs (SampleableType B)
  | .inr (.inl _) => inferInstanceAs (SampleableType (Vector UInt8 tl))
  | .inr (.inr _) => inferInstanceAs (SampleableType (Vector UInt8 r))

/-- The two oracles and the three private ones. -/
abbrev FiveSpec (X Y A B W₂ : Type) (r tl : ℕ) := NarrowSpec X Y A W₂ + PrivSpec X Y B r tl

/-- How the second function's long answer is read: the answer is the first `n₂` bytes of the output,
which lie in the first `nb` blocks of `r` bytes; a call of kind `k` reads `len k` of them. -/
structure XofReading (W₂ K : Type) (r nb n₂ : ℕ) where
  /-- The long answer, read off its `n₂` bytes. -/
  e₂ : Vector UInt8 n₂ ≃ W₂
  len : K → ℕ
  /-- What a call of a kind keeps of the long answer. -/
  cut : K → W₂ → W₂
  /-- What a call of a kind reads off its bytes. -/
  rd : K → List UInt8 → W₂
  len_le : ∀ k, len k ≤ n₂
  le_blocks : n₂ ≤ r * nb
  rate_pos : 0 < r
  long_pos : 0 < n₂
  cut_eq : ∀ k (w : Vector UInt8 n₂), cut k (e₂ w) = rd k (w.toList.take (len k))

namespace XofReading

theorem bytes_eq (R : XofReading W₂ K r nb n₂) : nb * r = n₂ + (r * nb - n₂) := by
  have := R.le_blocks
  rw [Nat.mul_comm nb r]
  omega

theorem blocks_pos (R : XofReading W₂ K r nb n₂) : 0 < nb := by
  have h1 := R.le_blocks
  have h2 := R.long_pos
  rcases Nat.eq_zero_or_pos nb with h | h
  · subst h
    simp at h1
    omega
  · exact h

theorem readBlocks_le (R : XofReading W₂ K r nb n₂) (k : K) : (R.len k - 1) / r + 1 ≤ nb := by
  have h1 := R.len_le k
  have h2 := R.le_blocks
  have h3 := R.long_pos
  have h4 : R.len k - 1 < r * nb := by omega
  have h5 : (R.len k - 1) / r < nb := (Nat.div_lt_iff_lt_mul R.rate_pos).mpr (by
    rwa [Nat.mul_comm] at h4)
  omega

end XofReading

/-- The `nb` blocks of the second function are the `n₂` bytes of the long answer, then a tail. -/
def xofJoin (R : XofReading W₂ K r nb n₂) :
    (Fin nb → Vector UInt8 r) ≃ W₂ × Vector UInt8 (r * nb - n₂) :=
  (Equiv.arrowCongr (Equiv.refl (Fin nb)) (arrayVectorEquivFin UInt8 r)).trans <|
    (Equiv.curry (Fin nb) (Fin r) UInt8).symm.trans <|
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl UInt8)).trans <|
    (Equiv.arrowCongr (finCongr R.bytes_eq) (Equiv.refl UInt8)).trans <|
    (Fin.appendEquiv n₂ (r * nb - n₂)).symm.trans <|
    Equiv.prodCongr ((arrayVectorEquivFin UInt8 n₂).symm.trans R.e₂)
      (arrayVectorEquivFin UInt8 (r * nb - n₂)).symm

theorem xofJoin_fst (R : XofReading W₂ K r nb n₂) (v : Fin nb → Vector UInt8 r) :
    (xofJoin R v).1 = R.e₂ (Vector.ofFn fun q : Fin n₂ ↦
      (v ⟨q.val / r, (Nat.div_lt_iff_lt_mul R.rate_pos).mpr
        (lt_of_lt_of_le q.isLt (by rw [Nat.mul_comm]; exact R.le_blocks))⟩)[q.val % r]'(
          Nat.mod_lt _ R.rate_pos)) := rfl

theorem cut_xofJoin (R : XofReading W₂ K r nb n₂) (k : K) (v : Fin nb → Vector UInt8 r) :
    R.cut k (xofJoin R v).1 =
      R.rd k ((((List.ofFn v).take ((R.len k - 1) / r + 1)).flatMap Vector.toList).take
        (R.len k)) := by
  rw [xofJoin_fst, R.cut_eq]
  congr 1
  have hr := R.rate_pos
  have hL := R.len_le k
  have hm := R.readBlocks_le k
  have hlen : R.len k ≤ r * ((R.len k - 1) / r + 1) := by
    have := Nat.lt_mul_div_succ (R.len k - 1) hr
    rw [Nat.mul_succ] at *
    omega
  refine List.ext_getElem ?_ fun p h1 h2 ↦ ?_
  · simp only [List.length_take, Vector.length_toList, length_flatMap_toList, List.length_ofFn]
    rw [Nat.min_eq_left hm]
    omega
  · have hp : p < R.len k := by
      simp only [List.length_take] at h1
      omega
    have hpr : p / r < (R.len k - 1) / r + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hblk : ((List.ofFn v).take ((R.len k - 1) / r + 1)).getD (p / r) (Vector.replicate r 0) =
        v ⟨p / r, lt_of_lt_of_le hpr hm⟩ := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_ofFn]; omega),
        List.getElem_take, List.getElem_ofFn]
    rw [List.getElem_take, List.getElem_take, Vector.getElem_toList, Vector.getElem_ofFn,
      ← List.getD_eq_getElem _ 0, getD_flatMap_toList hr, hblk,
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact Nat.mod_lt _ hr),
      Vector.getElem_toList]

theorem xofJoin_symm_getElem (R : XofReading W₂ K r nb n₂) (s : W₂)
    (t : Vector UInt8 (r * nb - n₂)) (i : Fin nb) (b : ℕ) (hb : b < r) :
    ((xofJoin R).symm (s, t) i)[b] =
      ((R.e₂.symm s).toList ++ t.toList).getD (r * i.val + b) 0 := by
  have h : ((xofJoin R).symm (s, t) i)[b] =
      Fin.append (fun q : Fin n₂ ↦ (R.e₂.symm s)[q.val]) (fun q : Fin (r * nb - n₂) ↦ t[q.val])
        (finCongr R.bytes_eq (finProdFinEquiv (i, ⟨b, hb⟩))) := by
    simp [xofJoin, arrayVectorEquivFin]
  have hlt : r * i.val + b < r * nb := by
    calc r * i.val + b < r * i.val + r := by omega
      _ = r * (i.val + 1) := by ring
      _ ≤ r * nb := Nat.mul_le_mul_left _ i.isLt
  rw [h]
  rcases Nat.lt_or_ge (r * i.val + b) n₂ with hp | hp
  · have he : finCongr R.bytes_eq (finProdFinEquiv (i, ⟨b, hb⟩)) =
        Fin.castAdd _ ⟨r * i.val + b, hp⟩ := by
      ext
      simp [Nat.add_comm]
    rw [he, Fin.append_left, List.getD_append _ _ _ _ (by simpa using hp),
      List.getD_eq_getElem _ _ (by simpa using hp), Vector.getElem_toList]
  · have hq : r * i.val + b - n₂ < r * nb - n₂ := by omega
    have he : finCongr R.bytes_eq (finProdFinEquiv (i, ⟨b, hb⟩)) =
        Fin.natAdd n₂ ⟨r * i.val + b - n₂, hq⟩ := by
      ext
      simp
      omega
    rw [he, Fin.append_right, List.getD_append_right _ _ _ _ (by simpa using hp),
      Vector.length_toList, List.getD_eq_getElem _ _ (by simpa using hq), Vector.getElem_toList]

/-! ### The game read in each model -/

variable (j : Vector UInt8 r ≃ A × B) (R : XofReading W₂ K r nb n₂)

/-- A game read in the block model: an honest call reads the `A` part or first bytes of blocks. -/
def mixedToWide : QueryImpl (MixedSpec X Y A W₂ K r) (OracleComp (unifSpec + WideSpec X Y r))
  | .inl n => liftM ((unifSpec + WideSpec X Y r).query (.inl n))
  | .inr (.inl (.inl x)) =>
      (fun w : Vector UInt8 r ↦ (j w).1) <$> hq (hs := WideSpec X Y r) (.inl x)
  | .inr (.inl (.inr (y, k))) =>
      (fun ws : List (Vector UInt8 r) ↦ R.rd k ((ws.flatMap Vector.toList).take (R.len k))) <$>
        (List.range ((R.len k - 1) / r + 1)).mapM fun i ↦ hq (hs := WideSpec X Y r) (.inr (y, i))
  | .inr (.inr t) => hq (hs := WideSpec X Y r) t

/-- The `nb` blocks of the input `y` that a query touches, asked in order; nothing otherwise. -/
def allBlocks (nb : ℕ) : (MixedSpec X Y A W₂ K r).Domain →
    OracleComp (unifSpec + WideSpec X Y r) (List (Vector UInt8 r))
  | .inr (.inl (.inr (y, _))) =>
      (List.range nb).mapM fun i ↦ hq (hs := WideSpec X Y r) (.inr (y, i))
  | .inr (.inr (.inr (y, i))) =>
      if i < nb then (List.range nb).mapM fun i' ↦ hq (hs := WideSpec X Y r) (.inr (y, i'))
      else pure []
  | _ => pure []

/-- `mixedToWide`, every query asking `allBlocks` first. -/
def mixedToWideAll : QueryImpl (MixedSpec X Y A W₂ K r) (OracleComp (unifSpec + WideSpec X Y r)) :=
  fun t ↦ allBlocks nb t >>= fun _ ↦ mixedToWide j R t

/-- A game read in the five-oracle model: a block is made of the first oracle and the `B` parts, or
of the second and the tails. With `dummy`, an honest call also asks its private oracle, unused. -/
noncomputable def mixedToFive (dummy : Bool) :
    QueryImpl (MixedSpec X Y A W₂ K r)
      (OracleComp (unifSpec + FiveSpec X Y A B W₂ r (r * nb - n₂)))
  | .inl n => liftM ((unifSpec + FiveSpec X Y A B W₂ r (r * nb - n₂)).query (.inl n))
  | .inr (.inl (.inl x)) =>
      hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inl (.inl x)) >>= fun a ↦
        if dummy then
          hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inr (.inl x)) >>= fun _ ↦ pure a
        else pure a
  | .inr (.inl (.inr (y, k))) =>
      hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inl (.inr y)) >>= fun s ↦
        if dummy then
          hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inr (.inr (.inl y))) >>= fun _ ↦
            pure (R.cut k s)
        else pure (R.cut k s)
  | .inr (.inr (.inl x)) =>
      hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inl (.inl x)) >>= fun a ↦
        hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inr (.inl x)) >>= fun b ↦
          pure (j.symm (a, b))
  | .inr (.inr (.inr (y, i))) =>
      if h : i < nb then
        hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inl (.inr y)) >>= fun s ↦
          hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inr (.inr (.inl y))) >>= fun t ↦
            pure ((xofJoin R).symm (s, t) ⟨i, h⟩)
      else hq (hs := FiveSpec X Y A B W₂ r (r * nb - n₂)) (.inr (.inr (.inr (y, i))))

/-- A private part at a point: the part in the table, or a fresh uniform one, recorded. -/
noncomputable def privStep {tl : ℕ} (t : (PrivSpec X Y B r tl).Domain)
    (c : (PrivSpec X Y B r tl).QueryCache) :
    OracleComp (unifSpec + NarrowSpec X Y A W₂)
      ((PrivSpec X Y B r tl).Range t × (PrivSpec X Y B r tl).QueryCache) :=
  liftM (roStep (hs := PrivSpec X Y B r tl) t c)

/-- A game read in the two-oracle model: an honest call asks its oracle; a block is the oracle's
answer completed by a `B` part or a tail from the table in the state, or a block of the table. -/
noncomputable def mixedToNarrow :
    QueryImpl (MixedSpec X Y A W₂ K r)
      (StateT (Priv X Y B r nb n₂) (OracleComp (unifSpec + NarrowSpec X Y A W₂)))
  | .inl n => StateT.mk fun c ↦
      (·, c) <$> liftM ((unifSpec + NarrowSpec X Y A W₂).query (.inl n))
  | .inr (.inl (.inl x)) => StateT.mk fun c ↦
      (·, c) <$> hq (hs := NarrowSpec X Y A W₂) (.inl x)
  | .inr (.inl (.inr (y, k))) => StateT.mk fun c ↦
      (fun s : W₂ ↦ (R.cut k s, c)) <$> hq (hs := NarrowSpec X Y A W₂) (.inr y)
  | .inr (.inr (.inl x)) => StateT.mk fun c ↦
      hq (hs := NarrowSpec X Y A W₂) (.inl x) >>= fun a ↦
        privStep (A := A) (W₂ := W₂) (.inl x) c >>= fun p ↦ pure (j.symm (a, p.1), p.2)
  | .inr (.inr (.inr (y, i))) => StateT.mk fun c ↦
      if h : i < nb then
        hq (hs := NarrowSpec X Y A W₂) (.inr y) >>= fun s ↦
          privStep (A := A) (W₂ := W₂) (.inr (.inl y)) c >>= fun p ↦
            pure ((xofJoin R).symm (s, p.1) ⟨i, h⟩, p.2)
      else privStep (A := A) (W₂ := W₂) (.inr (.inr (y, i))) c

/-! ### Hash calls of the two-oracle model -/

def narrowCalls {X Y : Type} : ℕ ⊕ (X ⊕ Y) → ℕ
  | .inl _ => 0
  | .inr _ => 1

def mixedCalls {X Y K : Type} : ℕ ⊕ ((X ⊕ (Y × K)) ⊕ (X ⊕ (Y × ℕ))) → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem isWeightBound_privStep {tl : ℕ} (t : (PrivSpec X Y B r tl).Domain)
    (c : (PrivSpec X Y B r tl).QueryCache) :
    QueryCostAtMost (privStep (A := A) (W₂ := W₂) t c) narrowCalls 0 :=
  isWeightBound_liftM_probComp narrowCalls (fun _ ↦ rfl) _

theorem isWeightBound_mixedToNarrow (t : (MixedSpec X Y A W₂ K r).Domain)
    (s : Priv X Y B r nb n₂) :
    QueryCostAtMost ((mixedToNarrow j R t).run s) narrowCalls (mixedCalls t) := by
  rcases t with n | (x | ⟨y, k⟩) | (x | ⟨y, i⟩)
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [narrowCalls, mixedCalls]))
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query narrowCalls (.inr (.inl x))).mono
      (by simp [narrowCalls, mixedCalls]))
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query narrowCalls (.inr (.inr y))).mono
      (by simp [narrowCalls, mixedCalls]))
  · simp only [mixedToNarrow, StateT.run_mk]
    refine ((isWeightBound_query narrowCalls (.inr (.inl x))).bind (b := 0) fun a ↦ ?_).mono
      (by simp [narrowCalls, mixedCalls])
    exact (isWeightBound_privStep _ _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [mixedToNarrow, StateT.run_mk]
    split
    · refine ((isWeightBound_query narrowCalls (.inr (.inr y))).bind (b := 0) fun a ↦ ?_).mono
        (by simp [narrowCalls, mixedCalls])
      exact (isWeightBound_privStep _ _).bind fun _ ↦ isWeightBound_pure _ _ 0
    · exact (isWeightBound_privStep _ _).mono (Nat.zero_le _)

def wideCalls {X Y : Type} : ℕ ⊕ (X ⊕ (Y × ℕ)) → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem cost_hq_bind_iff {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] {β : Type} (w : ℕ ⊕ ι → ℕ) (t : ι)
    (k : hs.Range t → OracleComp (unifSpec + hs) β) (Q : ℕ) :
    QueryCostAtMost (hq (hs := hs) t >>= k) w Q ↔
      w (.inr t) ≤ Q ∧ ∀ u, QueryCostAtMost (k u) w (Q - w (.inr t)) :=
  isWeightBound_query_bind_iff (spec := unifSpec + hs) w (.inr t) k Q

theorem cost_blocks_bind {β : Type} (y : Y) :
    ∀ (is : List ℕ) (F : List (Vector UInt8 r) → OracleComp (unifSpec + WideSpec X Y r) β)
      (Q : ℕ),
      QueryCostAtMost ((is.mapM fun i ↦ hq (hs := WideSpec X Y r) (.inr (y, i))) >>= F)
        wideCalls Q →
      is.length ≤ Q ∧ ∀ ws : List (Vector UInt8 r), ws.length = is.length →
        QueryCostAtMost (F ws) wideCalls (Q - is.length)
  | [], F, Q, h => by
    simp only [List.mapM_nil, pure_bind] at h
    refine ⟨Nat.zero_le _, fun ws hws ↦ ?_⟩
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero hws
    subst hnil
    exact h
  | i :: is, F, Q, h => by
    rw [List.mapM_cons] at h
    simp only [bind_assoc, pure_bind] at h
    obtain ⟨h1, h2⟩ := (cost_hq_bind_iff _ _ _ _).mp h
    have h1' : 1 ≤ Q := h1
    refine ⟨?_, fun ws hws ↦ ?_⟩
    · have h3 : is.length ≤ Q - 1 := (cost_blocks_bind y is _ _ (h2 (Vector.replicate r 0))).1
      simp only [List.length_cons]
      omega
    · match ws, hws with
      | b :: bs, hws =>
        have h3 : QueryCostAtMost (F (b :: bs)) wideCalls (Q - 1 - is.length) :=
          (cost_blocks_bind y is _ _ (h2 b)).2 bs (by simpa using hws)
        exact h3.mono (by simp only [List.length_cons]; omega)

/-- A game costs no more calls in the two-oracle model than in the block model, on every path. -/
theorem isWeightBound_narrow_of_wide {β : Type} {G : OracleComp (MixedSpec X Y A W₂ K r) β}
    {Q : ℕ} (h : QueryCostAtMost (simulateQ (mixedToWide j R) G) wideCalls Q)
    (s : Priv X Y B r nb n₂) :
    QueryCostAtMost ((simulateQ (mixedToNarrow j R) G).run s) narrowCalls Q := by
  induction G using OracleComp.inductionOn generalizing Q s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases t with n | (x | ⟨y, k'⟩) | (x | ⟨y, i⟩)
    · simp only [mixedToWide] at h
      obtain ⟨h1, h2⟩ := (isWeightBound_query_bind_iff _ _ _ _).mp h
      simp only [mixedToNarrow, StateT.run_mk, bind_map_left]
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨h1, fun u ↦ ih u (h2 u) s⟩
    · simp only [mixedToWide, bind_map_left] at h
      obtain ⟨h1, h2⟩ := (cost_hq_bind_iff _ _ _ _).mp h
      simp only [mixedToNarrow, StateT.run_mk, bind_map_left]
      refine (cost_hq_bind_iff _ _ _ _).mpr ⟨h1, fun a ↦ ?_⟩
      have h3 := h2 (j.symm (a, (j (Vector.replicate r 0)).2))
      rw [Equiv.apply_symm_apply] at h3
      exact ih a h3 s
    · simp only [mixedToWide, bind_map_left] at h
      obtain ⟨h1, h2⟩ := cost_blocks_bind y _ _ _ h
      simp only [List.length_range] at h1 h2
      simp only [mixedToNarrow, StateT.run_mk, bind_map_left]
      refine (cost_hq_bind_iff _ _ _ _).mpr ⟨le_trans (Nat.le_add_left 1 _) h1, fun s' ↦ ?_⟩
      have h3 := h2 ((List.ofFn ((xofJoin R).symm (s', Vector.replicate _ 0))).take
        ((R.len k' - 1) / r + 1)) (by
          rw [List.length_take, List.length_ofFn]
          exact Nat.min_eq_left (R.readBlocks_le k'))
      rw [← cut_xofJoin, Equiv.apply_symm_apply] at h3
      exact (ih _ h3 s).mono (Nat.sub_le_sub_left (Nat.le_add_left 1 _) Q)
    · simp only [mixedToWide] at h
      obtain ⟨h1, h2⟩ := (cost_hq_bind_iff _ _ _ _).mp h
      simp only [mixedToNarrow, StateT.run_mk, bind_assoc, pure_bind]
      refine (cost_hq_bind_iff _ _ _ _).mpr ⟨h1, fun a ↦ ?_⟩
      refine QueryCostAtMost.mono (QueryCostAtMost.bind (isWeightBound_privStep _ _) fun p ↦ ?_)
        (Nat.zero_add _).le
      exact ih _ (h2 _) p.2
    · simp only [mixedToWide] at h
      obtain ⟨h1, h2⟩ := (cost_hq_bind_iff _ _ _ _).mp h
      simp only [mixedToNarrow, StateT.run_mk]
      by_cases hi : i < nb
      · simp only [hi, ↓reduceDIte, bind_assoc, pure_bind]
        refine (cost_hq_bind_iff _ _ _ _).mpr ⟨h1, fun s' ↦ ?_⟩
        refine QueryCostAtMost.mono (QueryCostAtMost.bind (isWeightBound_privStep _ _) fun p ↦ ?_)
          (Nat.zero_add _).le
        exact ih _ (h2 _) p.2
      · simp only [hi, ↓reduceDIte]
        refine QueryCostAtMost.mono
          (QueryCostAtMost.bind (b := Q - 1) (isWeightBound_privStep _ _) fun p ↦ ?_) (by omega)
        exact ih _ (h2 _) p.2

/-! ## Asking all the blocks of an input first -/

theorem wide_evalDistEq_all {β : Type} (G : OracleComp (MixedSpec X Y A W₂ K r) β) :
    (simulateQ (WideSpec X Y r).romImpl (simulateQ (mixedToWideAll j R) G)).run' ∅ =ᵈ
      (simulateQ (WideSpec X Y r).romImpl (simulateQ (mixedToWide j R) G)).run' ∅ :=
  run'_simulateQ_pre (mixedToWide j R) (mixedToWideAll j R) (allBlocks nb) (fun _ ↦ rfl) G ∅

/-! ## Blocks asked in a row -/

/-- A cache of the block oracle with the blocks `is` of `y` set to `vs`, in order. -/
def cacheBlocks (y : Y) : (WideSpec X Y r).QueryCache → List ℕ → List (Vector UInt8 r) →
    (WideSpec X Y r).QueryCache
  | C, i :: is, v :: vs => cacheBlocks y (C.cacheQuery (.inr (y, i)) v) is vs
  | C, _, _ => C

theorem cacheBlocks_nil (y : Y) (C : (WideSpec X Y r).QueryCache) (vs : List (Vector UInt8 r)) :
    cacheBlocks y C [] vs = C := by
  cases vs <;> rfl

theorem cacheBlocks_of_ne (y : Y) (q : X ⊕ (Y × ℕ)) :
    ∀ (is : List ℕ) (vs : List (Vector UInt8 r)) (C : (WideSpec X Y r).QueryCache),
      (∀ i ∈ is, q ≠ .inr (y, i)) → cacheBlocks y C is vs q = C q
  | [], vs, C, _ => by cases vs <;> rfl
  | _ :: _, [], _, _ => rfl
  | i :: is, v :: vs, C, h => by
    rw [cacheBlocks, cacheBlocks_of_ne y q is vs _ fun i' hi' ↦ h i' (List.mem_cons_of_mem _ hi'),
      QueryCache.cacheQuery_of_ne _ _ (h i List.mem_cons_self)]

theorem cacheBlocks_getElem? (y : Y) :
    ∀ (is : List ℕ) (vs : List (Vector UInt8 r)) (C : (WideSpec X Y r).QueryCache),
      is.Nodup → ∀ (n i : ℕ), is[n]? = some i → n < vs.length →
        cacheBlocks y C is vs (.inr (y, i)) = vs[n]?
  | [], _, _, _, n, i, h, _ => by simp at h
  | _ :: _, [], _, _, n, i, _, h => by simp at h
  | i₀ :: is, v :: vs, C, hnd, 0, i, h, _ => by
    have hi : i₀ = i := by simpa using h
    subst hi
    have hnot : i₀ ∉ is := (List.nodup_cons.mp hnd).1
    rw [cacheBlocks, cacheBlocks_of_ne y _ is vs _ fun i' hi' heq ↦ by
      have : i₀ = i' := by simpa using heq
      exact hnot (this ▸ hi')]
    simp
  | i₀ :: is, v :: vs, C, hnd, n + 1, i, h, hn => by
    rw [cacheBlocks]
    simpa using cacheBlocks_getElem? y is vs _ (List.nodup_cons.mp hnd).2 n i (by simpa using h)
      (by simpa using hn)

theorem cacheBlocks_range (y : Y) (C : (WideSpec X Y r).QueryCache) (v : Fin nb → Vector UInt8 r)
    (i : ℕ) (h : i < nb) :
    cacheBlocks y C (List.range nb) (List.ofFn v) (.inr (y, i)) = some (v ⟨i, h⟩) := by
  rw [cacheBlocks_getElem? y (List.range nb) (List.ofFn v) C List.nodup_range i i
    (by simp [h]) (by simpa using h)]
  simp [h]

theorem run_blocks_cached (y : Y) (g : ℕ → Vector UInt8 r) :
    ∀ (is : List ℕ) (C : (WideSpec X Y r).QueryCache),
      (∀ i ∈ is, C (.inr (y, i)) = some (g i)) →
      (simulateQ (WideSpec X Y r).romImpl
        (is.mapM fun i ↦ hq (hs := WideSpec X Y r) (.inr (y, i)))).run C = pure (is.map g, C)
  | [], C, _ => by simp
  | i :: is, C, h => by
    rw [List.mapM_cons]
    simp only [simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure, StateT.run_pure]
    rw [roStep_of_some (h i List.mem_cons_self)]
    simp only [pure_bind]
    rw [run_blocks_cached y g is C fun i' hi' ↦ h i' (List.mem_cons_of_mem _ hi')]
    simp

theorem run_blocks_fresh (y : Y) :
    ∀ (is : List ℕ) (C : (WideSpec X Y r).QueryCache), is.Nodup →
      (∀ i ∈ is, C (.inr (y, i)) = none) →
      (simulateQ (WideSpec X Y r).romImpl
        (is.mapM fun i ↦ hq (hs := WideSpec X Y r) (.inr (y, i)))).run C =
        sampleList (Vector UInt8 r) is.length >>= fun vs ↦ pure (vs, cacheBlocks y C is vs)
  | [], C, _, _ => by simp [sampleList, cacheBlocks]
  | i :: is, C, hnd, h => by
    have hnot : i ∉ is := (List.nodup_cons.mp hnd).1
    have hrest : ∀ (a : Vector UInt8 r), ∀ i' ∈ is,
        (C.cacheQuery (.inr (y, i)) a : (WideSpec X Y r).QueryCache) (.inr (y, i')) = none := by
      intro a i' hi'
      rw [QueryCache.cacheQuery_of_ne _ _ (by
        intro heq
        have : i' = i := by simpa using heq
        exact hnot (this ▸ hi'))]
      exact h i' (List.mem_cons_of_mem _ hi')
    rw [List.mapM_cons]
    simp only [simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure, StateT.run_pure]
    rw [roStep_of_none (h i List.mem_cons_self)]
    simp only [bind_assoc, pure_bind, List.length_cons, sampleList]
    refine bind_congr fun a ↦ ?_
    rw [run_blocks_fresh y is _ (List.nodup_cons.mp hnd).2 (hrest a)]
    simp only [bind_assoc, pure_bind, cacheBlocks]

/-! ## The blocks are the two oracles and the private ones -/

/-- The block oracle's cache that a five-oracle cache stands for. -/
def fiveToWideCache (c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache) :
    (WideSpec X Y r).QueryCache :=
  QueryCache.ofFn fun t ↦
    match t with
    | .inl x =>
      match c (.inl (.inl x)), c (.inr (.inl x)) with
      | some a, some b => some (j.symm (a, b))
      | _, _ => none
    | .inr (y, i) =>
      if h : i < nb then
        match c (.inl (.inr y)), c (.inr (.inr (.inl y))) with
        | some s, some t => some ((xofJoin R).symm (s, t) ⟨i, h⟩)
        | _, _ => none
      else c (.inr (.inr (.inr (y, i))))

/-- The oracles of a pair (first and `B` parts, second and tails) are cached at the same points. -/
def PairedCache (c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache) : Prop :=
  (∀ x, c (.inl (.inl x)) = none ↔ c (.inr (.inl x)) = none) ∧
    ∀ y, c (.inl (.inr y)) = none ↔ c (.inr (.inr (.inl y))) = none

theorem fiveToWideCache_empty :
    fiveToWideCache j R (∅ : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache) = ∅ := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with x | ⟨y, i⟩
  · rfl
  · by_cases h : i < nb
    · simp only [fiveToWideCache, QueryCache.ofFn_apply, h, ↓reduceDIte]
      rfl
    · simp only [fiveToWideCache, QueryCache.ofFn_apply, h, ↓reduceDIte]
      rfl

theorem fiveToWideCache_cacheQuery_fst (c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache)
    (x : X) (a : A) (b : B) :
    fiveToWideCache j R ((c.cacheQuery (.inl (.inl x)) a).cacheQuery (.inr (.inl x)) b) =
      (fiveToWideCache j R c).cacheQuery (.inl x) (j.symm (a, b)) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with x' | ⟨y, i⟩
  · by_cases h : x' = x
    · subst h
      simp [fiveToWideCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
      simp [fiveToWideCache, QueryCache.cacheQuery_of_ne, h]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    simp [fiveToWideCache, QueryCache.cacheQuery_of_ne]

theorem fiveToWideCache_cacheQuery_snd (c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache)
    (y : Y) (s : W₂) (t : Vector UInt8 (r * nb - n₂)) :
    fiveToWideCache j R ((c.cacheQuery (.inl (.inr y)) s).cacheQuery (.inr (.inr (.inl y))) t) =
      cacheBlocks y (fiveToWideCache j R c) (List.range nb)
        (List.ofFn ((xofJoin R).symm (s, t))) := by
  refine QueryCache.ext fun q ↦ ?_
  rcases q with x | ⟨y', i⟩
  · rw [cacheBlocks_of_ne y _ _ _ _ (by simp)]
    simp [fiveToWideCache, QueryCache.cacheQuery_of_ne]
  · by_cases hi : i < nb
    · by_cases hy : y' = y
      · subst hy
        rw [cacheBlocks_range y' _ _ i hi]
        simp [fiveToWideCache, hi, QueryCache.cacheQuery_of_ne]
      · rw [cacheBlocks_of_ne y _ _ _ _ (by
          intro i' _ heq
          exact hy (by simpa using heq : y' = y ∧ i = i').1)]
        simp [fiveToWideCache, QueryCache.cacheQuery_of_ne, hy]
    · rw [cacheBlocks_of_ne y _ _ _ _ (by
        intro i' hi' heq
        have h1 : i = i' := (by simpa using heq : y' = y ∧ i = i').2
        exact hi (h1 ▸ List.mem_range.mp hi'))]
      simp [fiveToWideCache, QueryCache.cacheQuery_of_ne, hi]

theorem fiveToWideCache_cacheQuery_far (c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache)
    (y : Y) (i : ℕ) (hi : ¬ i < nb) (u : Vector UInt8 r) :
    fiveToWideCache j R (c.cacheQuery (.inr (.inr (.inr (y, i)))) u) =
      (fiveToWideCache j R c).cacheQuery (.inr (y, i)) u := by
  refine QueryCache.ext fun q ↦ ?_
  rcases q with x | ⟨y', i'⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    simp [fiveToWideCache, QueryCache.cacheQuery_of_ne]
  · by_cases h : (y', i') = (y, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [fiveToWideCache, hi]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
      have h' : ¬ (y' = y ∧ i' = i) := by simpa using h
      by_cases hi' : i' < nb
      · simp [fiveToWideCache, QueryCache.cacheQuery_of_ne, hi']
      · simp [fiveToWideCache, QueryCache.cacheQuery_of_ne, hi', h']

theorem pairedCache_cacheQuery_fst {c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache}
    (hc : PairedCache c) (x : X) (a : A) (b : B) :
    PairedCache ((c.cacheQuery (.inl (.inl x)) a).cacheQuery (.inr (.inl x)) b) := by
  refine ⟨fun x' ↦ ?_, fun y ↦ ?_⟩
  · by_cases h : x' = x
    · subst h
      simp [QueryCache.cacheQuery_of_ne]
    · simpa [QueryCache.cacheQuery_of_ne, h] using hc.1 x'
  · simpa [QueryCache.cacheQuery_of_ne] using hc.2 y

theorem pairedCache_cacheQuery_snd {c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache}
    (hc : PairedCache c) (y : Y) (s : W₂) (t : Vector UInt8 (r * nb - n₂)) :
    PairedCache ((c.cacheQuery (.inl (.inr y)) s).cacheQuery (.inr (.inr (.inl y))) t) := by
  refine ⟨fun x ↦ ?_, fun y' ↦ ?_⟩
  · simpa [QueryCache.cacheQuery_of_ne] using hc.1 x
  · by_cases h : y' = y
    · subst h
      simp [QueryCache.cacheQuery_of_ne]
    · simpa [QueryCache.cacheQuery_of_ne, h] using hc.2 y'

theorem pairedCache_cacheQuery_far {c : (FiveSpec X Y A B W₂ r (r * nb - n₂)).QueryCache}
    (hc : PairedCache c) (y : Y) (i : ℕ) (u : Vector UInt8 r) :
    PairedCache (c.cacheQuery (.inr (.inr (.inr (y, i)))) u) := by
  refine ⟨fun x ↦ ?_, fun y' ↦ ?_⟩
  · simpa [QueryCache.cacheQuery_of_ne] using hc.1 x
  · simpa [QueryCache.cacheQuery_of_ne] using hc.2 y'

/-! ### The steps of the five-oracle model -/

local notation "𝔽" => FiveSpec X Y A B W₂ r (r * nb - n₂)

local notation "𝕎" => WideSpec X Y r

theorem run_five_fst (x : X) (c : (𝔽).QueryCache) :
    (simulateQ (𝔽).romImpl (mixedToFive (B := B) j R true (.inr (.inl (.inl x))))).run c =
      (roStep (hs := 𝔽) (.inl (.inl x)) c >>= fun v ↦
        roStep (hs := 𝔽) (.inr (.inl x)) v.2 >>= fun w ↦ pure (v.1, w.2)) := by
  simp only [mixedToFive, ↓reduceIte, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
    StateT.run_pure]

theorem run_five_wideFst (dummy : Bool) (x : X) (c : (𝔽).QueryCache) :
    (simulateQ (𝔽).romImpl (mixedToFive (B := B) j R dummy (.inr (.inr (.inl x))))).run c =
      (roStep (hs := 𝔽) (.inl (.inl x)) c >>= fun v ↦
        roStep (hs := 𝔽) (.inr (.inl x)) v.2 >>= fun w ↦ pure (j.symm (v.1, w.1), w.2)) := by
  simp only [mixedToFive, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
    StateT.run_pure]

theorem run_five_snd (y : Y) (k : K) (c : (𝔽).QueryCache) :
    (simulateQ (𝔽).romImpl (mixedToFive (B := B) j R true (.inr (.inl (.inr (y, k)))))).run c =
      (roStep (hs := 𝔽) (.inl (.inr y)) c >>= fun v ↦
        roStep (hs := 𝔽) (.inr (.inr (.inl y))) v.2 >>= fun w ↦ pure (R.cut k v.1, w.2)) := by
  simp only [mixedToFive, ↓reduceIte, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
    StateT.run_pure]

theorem run_five_wideSnd (dummy : Bool) (y : Y) (i : ℕ) (h : i < nb) (c : (𝔽).QueryCache) :
    (simulateQ (𝔽).romImpl (mixedToFive (B := B) j R dummy (.inr (.inr (.inr (y, i)))))).run c =
      (roStep (hs := 𝔽) (.inl (.inr y)) c >>= fun v ↦
        roStep (hs := 𝔽) (.inr (.inr (.inl y))) v.2 >>= fun w ↦
          pure ((xofJoin R).symm (v.1, w.1) ⟨i, h⟩, w.2)) := by
  simp only [mixedToFive, h, ↓reduceDIte, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
    StateT.run_pure]

theorem run_five_far (dummy : Bool) (y : Y) (i : ℕ) (h : ¬ i < nb) (c : (𝔽).QueryCache) :
    (simulateQ (𝔽).romImpl (mixedToFive (B := B) j R dummy (.inr (.inr (.inr (y, i)))))).run c =
      roStep (hs := 𝔽) (.inr (.inr (.inr (y, i)))) c := by
  simp only [mixedToFive, h, ↓reduceDIte, run_hq]

/-! ### The steps of the block model, all the blocks of an input asked first -/

theorem run_all_fst (x : X) (C : (𝕎).QueryCache) :
    (simulateQ (𝕎).romImpl (mixedToWideAll j R (.inr (.inl (.inl x))))).run C =
      (fun p ↦ ((j p.1).1, p.2)) <$> roStep (hs := 𝕎) (.inl x) C := by
  simp only [mixedToWideAll, allBlocks, pure_bind, mixedToWide, simulateQ_map, StateT.run_map,
    run_hq]

theorem run_all_wideFst (x : X) (C : (𝕎).QueryCache) :
    (simulateQ (𝕎).romImpl (mixedToWideAll j R (.inr (.inr (.inl x))))).run C =
      roStep (hs := 𝕎) (.inl x) C := by
  simp only [mixedToWideAll, allBlocks, pure_bind, mixedToWide, run_hq]

theorem run_all_far (y : Y) (i : ℕ) (h : ¬ i < nb) (C : (𝕎).QueryCache) :
    (simulateQ (𝕎).romImpl (mixedToWideAll j R (.inr (.inr (.inr (y, i)))))).run C =
      roStep (hs := 𝕎) (.inr (y, i)) C := by
  simp only [mixedToWideAll, allBlocks, h, ↓reduceIte, pure_bind, mixedToWide, run_hq]

theorem run_all_snd (y : Y) (k : K) (C : (𝕎).QueryCache) :
    (simulateQ (𝕎).romImpl (mixedToWideAll j R (.inr (.inl (.inr (y, k)))))).run C =
      ((simulateQ (𝕎).romImpl
          ((List.range nb).mapM fun i ↦ hq (hs := 𝕎) (.inr (y, i)))).run C >>= fun p ↦
        (simulateQ (𝕎).romImpl (mixedToWide j R (.inr (.inl (.inr (y, k)))))).run p.2) := by
  simp only [mixedToWideAll, allBlocks, simulateQ_bind, StateT.run_bind]

theorem run_all_block (y : Y) (i : ℕ) (h : i < nb) (C : (𝕎).QueryCache) :
    (simulateQ (𝕎).romImpl (mixedToWideAll j R (.inr (.inr (.inr (y, i)))))).run C =
      ((simulateQ (𝕎).romImpl
          ((List.range nb).mapM fun i' ↦ hq (hs := 𝕎) (.inr (y, i')))).run C >>= fun p ↦
        (simulateQ (𝕎).romImpl (mixedToWide j R (.inr (.inr (.inr (y, i)))))).run p.2) := by
  simp only [mixedToWideAll, allBlocks, h, ↓reduceIte, simulateQ_bind, StateT.run_bind]

theorem map_range_eq_take_ofFn {α : Type} (v : Fin nb → α) (d : α) {m : ℕ} (hm : m ≤ nb) :
    (List.range m).map (fun i ↦ if h : i < nb then v ⟨i, h⟩ else d) = (List.ofFn v).take m := by
  refine List.ext_getElem (by simp [hm]) fun p h1 h2 ↦ ?_
  have hp : p < m := by simpa using h1
  simp [lt_of_lt_of_le hp hm]

theorem run_wide_snd_cached (y : Y) (k : K) (C : (𝕎).QueryCache) (v : Fin nb → Vector UInt8 r)
    (hC : ∀ i (h : i < nb), C (.inr (y, i)) = some (v ⟨i, h⟩)) :
    (simulateQ (𝕎).romImpl (mixedToWide j R (.inr (.inl (.inr (y, k)))))).run C =
      pure (R.cut k (xofJoin R v).1, C) := by
  simp only [mixedToWide, simulateQ_map, StateT.run_map]
  rw [run_blocks_cached y (fun i ↦ if h : i < nb then v ⟨i, h⟩ else Vector.replicate r 0) _ C
    (fun i hi ↦ by
      have hi' : i < nb := lt_of_lt_of_le (List.mem_range.mp hi) (R.readBlocks_le k)
      simp only [hC i hi', hi', ↓reduceDIte]),
    map_pure, cut_xofJoin, map_range_eq_take_ofFn v _ (R.readBlocks_le k)]

theorem run_wide_block_cached (y : Y) (i : ℕ) (h : i < nb) (C : (𝕎).QueryCache)
    (v : Fin nb → Vector UInt8 r) (hC : ∀ i (h : i < nb), C (.inr (y, i)) = some (v ⟨i, h⟩)) :
    (simulateQ (𝕎).romImpl (mixedToWide j R (.inr (.inr (.inr (y, i)))))).run C =
      pure (v ⟨i, h⟩, C) := by
  simp only [mixedToWide, run_hq]
  exact roStep_of_some (hC i h)

/-! ### The projection of the steps -/

theorem fstStep_proj {γ : Type} {c : (𝔽).QueryCache} (hc : PairedCache c) (x : X)
    (f : A → B → γ) (g : Vector UInt8 r → γ) (hfg : ∀ a b, f a b = g (j.symm (a, b))) :
    Prod.map id (fiveToWideCache j R) <$>
        (roStep (hs := 𝔽) (.inl (.inl x)) c >>= fun v ↦
          roStep (hs := 𝔽) (.inr (.inl x)) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2)) =ᵈ
      (fun p ↦ (g p.1, p.2)) <$> roStep (hs := 𝕎) (.inl x) (fiveToWideCache j R c) := by
  rw [pairStep_eq (by simp) (hc.1 x)]
  rcases hK : c (.inl (.inl x)) with _ | a
  · have hE : c (.inr (.inl x)) = none := (hc.1 x).mp hK
    have hW : fiveToWideCache j R c (.inl x) = none := by
      simp [fiveToWideCache, hK]
    rw [hE, roStep_of_none hW]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq, fiveToWideCache_cacheQuery_fst, hfg]
    exact uniform_pair_evalDistEq j fun w ↦
      pure (g w, (fiveToWideCache j R c).cacheQuery (.inl x) w)
  · rcases hE : c (.inr (.inl x)) with _ | b
    · exact absurd ((hc.1 x).mpr hE) (by simp [hK])
    · have hW : fiveToWideCache j R c (.inl x) = some (j.symm (a, b)) := by
        simp [fiveToWideCache, hK, hE]
      rw [roStep_of_some hW]
      simp only [map_pure, Prod.map_apply, id_eq, hfg]
      exact EvalDistEq.rfl

/-- The second oracle and the tails asked together are all the blocks of the input, in a row. -/
theorem sndStep_proj {γ : Type} {c : (𝔽).QueryCache} (hc : PairedCache c) (y : Y)
    (f : W₂ → Vector UInt8 (r * nb - n₂) → γ) (g : (Fin nb → Vector UInt8 r) → γ)
    (hfg : ∀ s t, f s t = g ((xofJoin R).symm (s, t)))
    (Wk : (𝕎).QueryCache → ProbComp (γ × (𝕎).QueryCache))
    (hW : ∀ (C' : (𝕎).QueryCache) (v : Fin nb → Vector UInt8 r),
      (∀ i (h : i < nb), C' (.inr (y, i)) = some (v ⟨i, h⟩)) → Wk C' = pure (g v, C')) :
    Prod.map id (fiveToWideCache j R) <$>
        (roStep (hs := 𝔽) (.inl (.inr y)) c >>= fun v ↦
          roStep (hs := 𝔽) (.inr (.inr (.inl y))) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2)) =ᵈ
      ((simulateQ (𝕎).romImpl
          ((List.range nb).mapM fun i ↦ hq (hs := 𝕎) (.inr (y, i)))).run
            (fiveToWideCache j R c) >>= fun p ↦ Wk p.2) := by
  rw [pairStep_eq (by simp) (hc.2 y)]
  rcases hS : c (.inl (.inr y)) with _ | s
  · have hT : c (.inr (.inr (.inl y))) = none := (hc.2 y).mp hS
    have hnone : ∀ i ∈ List.range nb, fiveToWideCache j R c (.inr (y, i)) = none := by
      intro i hi
      simp [fiveToWideCache, List.mem_range.mp hi, hS]
    rw [hT, run_blocks_fresh y _ _ List.nodup_range hnone]
    simp only [List.length_range, bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply,
      id_eq, fiveToWideCache_cacheQuery_snd, hfg]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (sampleList_evalDistEq _ nb).symm _)
    rw [bind_map_left]
    have key : ∀ v : Fin nb → Vector UInt8 r,
        Wk (cacheBlocks y (fiveToWideCache j R c) (List.range nb) (List.ofFn v)) =
          pure (g v, cacheBlocks y (fiveToWideCache j R c) (List.range nb) (List.ofFn v)) :=
      fun v ↦ hW _ v fun i h ↦ cacheBlocks_range y _ v i h
    simp only [key]
    exact uniform_pair_evalDistEq (xofJoin R) fun v ↦
      pure (g v, cacheBlocks y (fiveToWideCache j R c) (List.range nb) (List.ofFn v))
  · rcases hT : c (.inr (.inr (.inl y))) with _ | t
    · exact absurd ((hc.2 y).mpr hT) (by simp [hS])
    · have hsome : ∀ i (h : i < nb), fiveToWideCache j R c (.inr (y, i)) =
          some ((xofJoin R).symm (s, t) ⟨i, h⟩) := by
        intro i h
        simp [fiveToWideCache, h, hS, hT]
      rw [run_blocks_cached y
        (fun i ↦ if h : i < nb then (xofJoin R).symm (s, t) ⟨i, h⟩ else Vector.replicate r 0) _ _
        (fun i hi ↦ by
          have hi' : i < nb := List.mem_range.mp hi
          simp only [hsome i hi', hi', ↓reduceDIte])]
      simp only [map_pure, pure_bind, Prod.map_apply, id_eq]
      rw [hW _ ((xofJoin R).symm (s, t)) hsome, hfg]

theorem farStep_proj (c : (𝔽).QueryCache) (y : Y) (i : ℕ) (hi : ¬ i < nb) :
    Prod.map id (fiveToWideCache j R) <$> roStep (hs := 𝔽) (.inr (.inr (.inr (y, i)))) c =ᵈ
      roStep (hs := 𝕎) (.inr (y, i)) (fiveToWideCache j R c) := by
  rcases hS : c (.inr (.inr (.inr (y, i)))) with _ | u
  · have hW : fiveToWideCache j R c (.inr (y, i)) = none := by
      simp [fiveToWideCache, hi, hS]
    rw [roStep_of_none hS, roStep_of_none hW]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq,
      fiveToWideCache_cacheQuery_far j R c y i hi]
    exact EvalDistEq.rfl
  · have hW : fiveToWideCache j R c (.inr (y, i)) = some u := by
      simp [fiveToWideCache, hi, hS]
    rw [roStep_of_some hS, roStep_of_some hW]
    simp only [map_pure, Prod.map_apply, id_eq]
    exact EvalDistEq.rfl

theorem fstStep_paired {γ : Type} {c : (𝔽).QueryCache} (hc : PairedCache c) (x : X)
    (f : A → B → γ) {z : γ × (𝔽).QueryCache}
    (hz : z ∈ support (roStep (hs := 𝔽) (.inl (.inl x)) c >>= fun v ↦
      roStep (hs := 𝔽) (.inr (.inl x)) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2))) :
    PairedCache z.2 := by
  rcases pairStep_support (by simp) (hc.1 x) f hz with h | ⟨a, b, h⟩
  · rw [h]
    exact hc
  · rw [h]
    exact pairedCache_cacheQuery_fst hc x a b

theorem sndStep_paired {γ : Type} {c : (𝔽).QueryCache} (hc : PairedCache c) (y : Y)
    (f : W₂ → Vector UInt8 (r * nb - n₂) → γ) {z : γ × (𝔽).QueryCache}
    (hz : z ∈ support (roStep (hs := 𝔽) (.inl (.inr y)) c >>= fun v ↦
      roStep (hs := 𝔽) (.inr (.inr (.inl y))) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2))) :
    PairedCache z.2 := by
  rcases pairStep_support (by simp) (hc.2 y) f hz with h | ⟨s, t, h⟩
  · rw [h]
    exact hc
  · rw [h]
    exact pairedCache_cacheQuery_snd hc y s t

theorem farStep_paired {c : (𝔽).QueryCache} (hc : PairedCache c) (y : Y) (i : ℕ)
    {z : Vector UInt8 r × (𝔽).QueryCache}
    (hz : z ∈ support (roStep (hs := 𝔽) (.inr (.inr (.inr (y, i)))) c)) : PairedCache z.2 := by
  rcases hS : c (.inr (.inr (.inr (y, i)))) with _ | u
  · rw [roStep_of_none hS] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact pairedCache_cacheQuery_far hc y i u
  · rw [roStep_of_some hS] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hc

/-- The five-oracle model with discarded queries is the block model with all blocks asked first. -/
theorem five_evalDistEq_all {β : Type} (G : OracleComp (MixedSpec X Y A W₂ K r) β) :
    (simulateQ (𝔽).romImpl (simulateQ (mixedToFive (B := B) j R true) G)).run' ∅ =ᵈ
      (simulateQ (𝕎).romImpl (simulateQ (mixedToWideAll j R) G)).run' ∅ := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    ← fiveToWideCache_empty (B := B) j R]
  refine run'_simulateQ_evalDistEq_of_inv _ _ PairedCache (fiveToWideCache j R)
    (fun t s hs z hz ↦ ?_) (fun t s hs ↦ ?_) G ∅
    ⟨fun x ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun y ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · rcases t with n | (x | ⟨y, k⟩) | (x | ⟨y, i⟩)
    · rw [QueryImpl.apply_compose] at hz
      change z ∈ support ((simulateQ (𝔽).romImpl
        (liftM ((unifSpec + 𝔽).query (.inl n)))).run s) at hz
      rw [run_romImpl_coin, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact hs
    · rw [QueryImpl.apply_compose, run_five_fst] at hz
      exact fstStep_paired hs x (fun a _ ↦ a) hz
    · rw [QueryImpl.apply_compose, run_five_snd] at hz
      exact sndStep_paired hs y (fun s _ ↦ R.cut k s) hz
    · rw [QueryImpl.apply_compose, run_five_wideFst] at hz
      exact fstStep_paired hs x (fun a b ↦ j.symm (a, b)) hz
    · by_cases h : i < nb
      · rw [QueryImpl.apply_compose, run_five_wideSnd j R true y i h] at hz
        exact sndStep_paired hs y (fun s t ↦ (xofJoin R).symm (s, t) ⟨i, h⟩) hz
      · rw [QueryImpl.apply_compose, run_five_far j R true y i h] at hz
        exact farStep_paired hs y i hz
  · rcases t with n | (x | ⟨y, k⟩) | (x | ⟨y, i⟩)
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      change Prod.map id (fiveToWideCache j R) <$>
          (simulateQ (𝔽).romImpl (liftM ((unifSpec + 𝔽).query (.inl n)))).run s =ᵈ
        (simulateQ (𝕎).romImpl
          (pure [] >>= fun _ ↦ liftM ((unifSpec + 𝕎).query (.inl n)))).run
            (fiveToWideCache j R s)
      rw [pure_bind, run_romImpl_coin, run_romImpl_coin, Functor.map_map]
      exact EvalDistEq.rfl
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_five_fst, run_all_fst]
      exact fstStep_proj j R hs x (fun a _ ↦ a) (fun w ↦ (j w).1) (fun a b ↦ by simp)
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_five_snd, run_all_snd]
      exact sndStep_proj j R hs y (fun s _ ↦ R.cut k s) (fun v ↦ R.cut k (xofJoin R v).1)
        (fun s t ↦ by rw [Equiv.apply_symm_apply]) _
        (fun C' v hC ↦ run_wide_snd_cached j R y k C' v hC)
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_five_wideFst, run_all_wideFst]
      have h := fstStep_proj j R hs x (fun a b ↦ j.symm (a, b)) (fun w ↦ w) (fun a b ↦ rfl)
      simpa using h
    · by_cases h : i < nb
      · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_five_wideSnd j R true y i h,
          run_all_block j R y i h]
        exact sndStep_proj j R hs y (fun s t ↦ (xofJoin R).symm (s, t) ⟨i, h⟩)
          (fun v ↦ v ⟨i, h⟩) (fun _ _ ↦ rfl) _
          (fun C' v hC ↦ run_wide_block_cached j R y i h C' v hC)
      · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_five_far j R true y i h,
          run_all_far j R y i h]
        exact farStep_proj j R s y i h

/-! ## The honest calls may leave the private oracles alone -/

theorem five_dummy_evalDistEq {β : Type} (G : OracleComp (MixedSpec X Y A W₂ K r) β) :
    (simulateQ (𝔽).romImpl (simulateQ (mixedToFive (B := B) j R true) G)).run' ∅ =ᵈ
      (simulateQ (𝔽).romImpl (simulateQ (mixedToFive (B := B) j R false) G)).run' ∅ := by
  refine run'_simulateQ_dummy (mixedToFive j R false) (mixedToFive j R true)
    (fun t ↦ match t with
      | .inr (.inl (.inl x)) => some (.inr (.inl x))
      | .inr (.inl (.inr (y, _))) => some (.inr (.inr (.inl y)))
      | _ => none) (fun t ↦ ?_) G ∅
  rcases t with n | (x | ⟨y, k⟩) | (x | ⟨y, i⟩) <;> simp [mixedToFive]

/-! ## The private oracles are tables of the adversary's -/

local notation "ℕ𝕊" => NarrowSpec X Y A W₂

local notation "ℙ" => PrivSpec X Y B r (r * nb - n₂)

theorem narrow_evalDistEq_five {β : Type} (G : OracleComp (MixedSpec X Y A W₂ K r) β) :
    (simulateQ (ℕ𝕊).romImpl ((simulateQ (mixedToNarrow j R) G).run' ∅)).run' ∅ =ᵈ
      (simulateQ (𝔽).romImpl (simulateQ (mixedToFive (B := B) j R false) G)).run' ∅ := by
  have h0 : (fun p : (ℙ).QueryCache × (ℕ𝕊).QueryCache ↦
      QueryCache.addEquiv (ℕ𝕊) (ℙ) (p.2, p.1)) (∅, ∅) = ∅ :=
    QueryCache.addEquiv_empty
  rw [run'_simulateQ_foldRO, ← QueryImpl.simulateQ_compose, ← h0]
  refine run'_simulateQ_evalDistEq_of_inv (foldRO (mixedToNarrow j R))
    ((𝔽).romImpl ∘ₛ mixedToFive j R false) (fun _ ↦ True)
    (fun p : (ℙ).QueryCache × (ℕ𝕊).QueryCache ↦ QueryCache.addEquiv (ℕ𝕊) (ℙ) (p.2, p.1))
    (fun _ _ _ _ _ ↦ trivial) (fun t s _ ↦ ?_) G (∅, ∅) trivial
  obtain ⟨sP, sN⟩ := s
  rw [foldRO_run, QueryImpl.apply_compose]
  rcases t with n | (x | ⟨y, k⟩) | (x | ⟨y, i⟩)
  · change _ =ᵈ (simulateQ (𝔽).romImpl (liftM ((unifSpec + 𝔽).query (.inl n)))).run _
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_romImpl_coin,
      Functor.map_map]
    exact EvalDistEq.rfl
  · have hT : (simulateQ (𝔽).romImpl
        (mixedToFive (B := B) j R false (.inr (.inl (.inl x))))).run
          (QueryCache.addEquiv (ℕ𝕊) (ℙ) (sN, sP)) =
        roStep (hs := 𝔽) (.inl (.inl x)) (QueryCache.addEquiv (ℕ𝕊) (ℙ) (sN, sP)) := by
      simp only [mixedToFive, Bool.false_eq_true, ↓reduceIte, bind_pure, run_hq]
    rw [hT, roStep_addEquiv_inl]
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_hq,
      Functor.map_map]
    exact EvalDistEq.rfl
  · have hT : (simulateQ (𝔽).romImpl
        (mixedToFive (B := B) j R false (.inr (.inl (.inr (y, k)))))).run
          (QueryCache.addEquiv (ℕ𝕊) (ℙ) (sN, sP)) =
        (fun p ↦ (R.cut k p.1, p.2)) <$>
          roStep (hs := 𝔽) (.inl (.inr y)) (QueryCache.addEquiv (ℕ𝕊) (ℙ) (sN, sP)) := by
      simp only [mixedToFive, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        run_hq, simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]
    rw [hT, roStep_addEquiv_inl]
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_hq,
      Functor.map_map]
    exact EvalDistEq.rfl
  · rw [run_five_wideFst, roStep_addEquiv_inl]
    simp only [bind_map_left, roStep_addEquiv_inr]
    simp only [mixedToNarrow, privStep, StateT.run_mk, simulateQ_bind, StateT.run_bind, run_hq,
      simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure, map_bind, bind_map_left,
      map_pure]
    exact EvalDistEq.rfl
  · by_cases h : i < nb
    · rw [run_five_wideSnd j R false y i h, roStep_addEquiv_inl]
      simp only [bind_map_left, roStep_addEquiv_inr]
      simp only [mixedToNarrow, privStep, h, ↓reduceDIte, StateT.run_mk, simulateQ_bind,
        StateT.run_bind, run_hq, simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure,
        map_bind, bind_map_left, map_pure]
      exact EvalDistEq.rfl
    · rw [run_five_far j R false y i h, roStep_addEquiv_inr]
      simp only [mixedToNarrow, privStep, h, ↓reduceDIte, StateT.run_mk,
        simulateQ_romImpl_liftM_run, Functor.map_map]
      exact EvalDistEq.rfl

/-! ## The block oracle is the two oracles -/

/-- One random oracle on blocks is two independent random oracles: a game has one output
distribution in the block model (`mixedToWide`) and in the two-oracle model (`mixedToNarrow`). -/
theorem mixed_wide_evalDistEq_narrow {β : Type} (G : OracleComp (MixedSpec X Y A W₂ K r) β) :
    (simulateQ (WideSpec X Y r).romImpl (simulateQ (mixedToWide j R) G)).run' ∅ =ᵈ
      (simulateQ (NarrowSpec X Y A W₂).romImpl
        ((simulateQ (mixedToNarrow j R) G).run' ∅)).run' ∅ :=
  (((wide_evalDistEq_all j R G).symm.trans (five_evalDistEq_all j R G).symm).trans
    (five_dummy_evalDistEq j R G)).trans (narrow_evalDistEq_five j R G).symm

end Split

end Common.TwoHash
