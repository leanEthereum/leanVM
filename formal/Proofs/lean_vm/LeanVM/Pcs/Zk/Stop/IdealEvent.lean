module

public import LeanVM.Pcs.Zk.Step.LeafOpen

/-!
# Events of the ideal opening, one by one

What the bound of the ideal event of the stopped opening (`Stop/Tables.lean`) is made of.

* **Fold challenges to complete with.** `exists_alphas_completion`: six fold challenges whose
  first `j` are outside `K` are replaced from the `j`-th on by challenges outside `K` that are in
  no conjugate relation of `Bad`. There are some because `K` and the conjugates are few
  (`exists_notInK_not_conjugate`).
* **The events of the ideal opening.** A coordinate of the out-of-domain point in `K`
  (`idealOpening_oodInK_le`), the two conjugate clauses of `Bad` (`idealOpening_conjugate_le`),
  and the out-of-domain point a zero of a lane computed from the opened positions
  (`idealOpening_laneZero_le`, from `idealOpening_point_queries_le`). None of them reads whether
  a fold challenge is in `K`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## Fold challenges to complete with -/

/-- Two lists with the same first `k` entries have the same `i`-th entry, for `i < k`. -/
theorem getElem?_eq_of_take_eq {α : Type} {l l' : List α} {k i : Nat}
    (h : l.take k = l'.take k) (hi : i < k) : l[i]? = l'[i]? := by
  rw [← List.getElem?_take_of_lt hi, h, List.getElem?_take_of_lt hi]

open Classical in
/-- **Some element is outside `K`, is no conjugate of a given one, and a second given one is no
conjugate of it**: `K` and the conjugates are at most `2^64 + 6` of the `2^192` elements. -/
theorem exists_notInK_not_conjugate (y y' : E) :
    ∃ x : E, inK x = false ∧ ¬IsConjugate x y ∧ ¬IsConjugate y' x := by
  by_contra hcon
  have hsub : (Finset.univ : Finset E) ⊆
      (Finset.univ.filter fun x : E ↦ inK x = true) ∪
        ((Finset.univ.filter fun x : E ↦ IsConjugate x y) ∪
          Finset.univ.filter fun x : E ↦ IsConjugate y' x) := fun x _ ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    simp only [not_or] at h
    exact hcon ⟨x, by simpa using h.1, h.2.1, h.2.2⟩
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add card_inK_le ((Finset.card_union_le _ _).trans
      (add_le_add (card_isConjugate_left_le y) (card_isConjugate_right_le y')))))
  rw [Finset.card_univ, E.card] at hcard
  norm_num at hcard

/-- **Six fold challenges are replaced from the `j`-th on by ones outside `K` in no conjugate
relation**: if the first `j` are outside `K`, some six challenges outside `K` have the same first
`j`, and each of them is the old one, or is no conjugate of `y i` and `y' i` is no conjugate of
it. -/
theorem exists_alphas_completion (αs : List E) (j : Nat) (y y' : Nat → E) (hα : αs.length = 6)
    (hpre : ∀ x ∈ αs.take j, inK x = false) :
    ∃ βs : List E, βs.length = 6 ∧ (∀ x ∈ βs, inK x = false) ∧ βs.take j = αs.take j ∧
      ∀ i < 6, βs.getD i 0 = αs.getD i 0 ∨
        (¬IsConjugate (βs.getD i 0) (y i) ∧ ¬IsConjugate (y' i) (βs.getD i 0)) := by
  choose g hgK hgl hgr using fun i : Nat ↦ exists_notInK_not_conjugate (y i) (y' i)
  obtain ⟨f, hf⟩ : ∃ f : Fin 6 → E, ∀ i, f i = if (i : Nat) < j then αs.getD i 0 else g i :=
    ⟨_, fun _ ↦ rfl⟩
  have hget : ∀ i < 6, αs[i]? = some (αs.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨List.ofFn f, List.length_ofFn, fun x hx ↦ ?_, List.ext_getElem? fun i ↦ ?_,
    fun i hi ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    rw [hf]
    split
    · next hij =>
      exact hpre _ (List.mem_iff_getElem?.mpr
        ⟨i, by rw [List.getElem?_take_of_lt hij, hget i i.isLt]⟩)
    · exact hgK i
  · by_cases hij : i < j
    · simp only [List.getElem?_take, hij, ↓reduceIte]
      by_cases hi : i < 6
      · simp only [List.getElem?_ofFn, hi, ↓reduceDIte, hf, hij, ↓reduceIte, hget i hi]
      · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega),
          List.getElem?_eq_none (by omega)]
    · simp only [List.getElem?_take, hij, ↓reduceIte]
  · rw [getD_ofFn_eq f i hi, hf]
    split
    · exact .inl rfl
    · exact .inr ⟨hgl i, hgr i⟩

/-! ## Events of the ideal opening -/

/-- **What the ideal opening draws**: the point is the one chosen from the out-of-domain point,
which has `n + 2` coordinates, there are six fold challenges, and the positions are drawn by
`queries`. -/
theorem idealDraws_support {n : Nat} {choose : List E → Vector E n × E}
    {queries : ProbComp (List Nat)} {y : Vector E n × List E × Level0Coins}
    (hy : y ∈ support (idealDraws choose queries)) :
    y.1 = (choose y.2.1).1 ∧ y.2.1.length = n + 2 ∧ y.2.2.alphas.length = Whir.initialFold ∧
      y.2.2.queries ∈ support queries := by
  simp only [idealDraws, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨w, -, a, -, positions, hpos, rfl⟩ := hy
  exact ⟨rfl, List.length_ofFn, List.length_ofFn, hpos⟩

/-- **A coordinate of the out-of-domain point of the ideal opening is in `K`** with probability
at most the product over the two attempts, `(32 / 2^128)^2`. -/
theorem idealOpening_oodInK_le {n : Nat} (hn : n + 2 ≤ 32) (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ z _ ↦ ∃ x ∈ z, inK x = true) choose queries}[b] ≤
      ENNReal.ofReal ((32 / 2 ^ 128) ^ 2) := by
  rw [idealOpening_eq]
  refine (prEvent_bind_mono _ _ (fun w ↦ pure (∃ i, inK (w i) = true)) fun w ↦
    prEvent_bind_le _ _ fun a _ ↦ prEvent_bind_le _ _ fun positions _ ↦ le_of_eq ?_).trans ?_
  · refine congrArg (fun P : Prop ↦ prEvent (pure P : ProbComp Prop)) (propext
      ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun ⟨i, h⟩ ↦ ⟨w i, (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩, h⟩⟩)
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact ⟨i, h⟩
  · rw [bind_pure_comp]
    exact prEvent_idealPoint_exists_inK_le hn (zkAttempts - 1)

/-- **The fold challenges of the ideal opening are in a conjugate relation of `Bad`** with
probability at most `33 / |E|`: one of the last five a conjugate of the matching coordinate of
the point (`15 / |E|`), or a coordinate of the out-of-domain point a conjugate of the matching
one of the six (`18 / |E|`). -/
theorem idealOpening_conjugate_le {n : Nat} (e : Nat) (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun p z coins ↦
        (∃ i : Fin 5, IsConjugate (coins.alphas.getD (i + 1) 0) (p.toList.getD (e + i) 0)) ∨
          ∃ i : Fin 6, IsConjugate (z.getD (e + 1 + i) 0) (coins.alphas.getD i 0)) choose
        queries}[b] ≤ ENNReal.ofReal (33 / 2 ^ 192) := by
  rw [idealOpening_eq]
  refine prEvent_bind_le _ _ fun w _ ↦ ?_
  refine (prEvent_bind_mono _ _ (fun a ↦ pure
    ((∃ i : Fin 5, IsConjugate ((List.ofFn a).getD (i + 1) 0)
        ((choose (List.ofFn w)).1.toList.getD (e + i) 0)) ∨
      ∃ i : Fin 6, IsConjugate ((List.ofFn w).getD (e + 1 + i) 0) ((List.ofFn a).getD i 0)))
    fun a ↦ prEvent_bind_le _ _ fun positions _ ↦ le_rfl).trans ?_
  rw [bind_pure_comp]
  refine (prEvent_or_le _ _ _).trans ((add_le_add (prEvent_uniform_conjugate_left_le _)
    (prEvent_uniform_conjugate_right_le fun i ↦ (List.ofFn w).getD (e + 1 + i) 0)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **An event of the out-of-domain point and the opened positions of the ideal opening** is at
most twice as likely as it is at a uniform point, for each list of positions: once for each of
the two attempts. -/
theorem idealOpening_point_queries_le {n : Nat} (T : List E → List Nat → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) {δ : ℝ≥0∞}
    (h : ∀ positions ∈ support queries,
      Pr{let w ← $ᵗ (Fin (n + 2) → E)}[T (List.ofFn w) positions] ≤ δ) :
    Pr{let b ← idealOpening (fun _ z coins ↦ T z coins.queries) choose queries}[b] ≤ 2 * δ := by
  rw [idealOpening_eq]
  refine (prEvent_bind_mono _ _ (fun w ↦ queries >>= fun positions ↦
      pure (T (List.ofFn w) positions)) fun w ↦ prEvent_bind_le _ _ fun a _ ↦ le_rfl).trans ?_
  refine (prEvent_idealPoint_le _ _ _).trans ?_
  have hswap : prEvent (($ᵗ (Fin (n + 2) → E)) >>= fun w ↦ queries >>= fun positions ↦
        (pure (T (List.ofFn w) positions) : ProbComp Prop)) =
      prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
        (pure (T (List.ofFn w) positions) : ProbComp Prop)) :=
    prEvent_bind_bind_swap _ _ _
  rw [hswap, show zkAttempts - 1 + 1 = 2 from rfl, Nat.cast_ofNat]
  refine mul_le_mul' le_rfl (prEvent_bind_le _ _ fun positions hpos ↦ ?_)
  rw [bind_pure_comp]
  exact h positions hpos

/-- **The out-of-domain point of the ideal opening is a zero of the lane of positions computed
from the opened ones** with probability at most `18 / |E|`, if they are fewer than `2^lowBits`:
`9 / |E|` for each of the two attempts. -/
theorem idealOpening_laneZero_le {n : Nat} (hn : lowBits ≤ n + 2) (Q : List Nat → List Nat)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat))
    (hQ : ∀ positions ∈ support queries, (Q positions).length < 2 ^ lowBits) :
    Pr{let b ← idealOpening (fun _ z coins ↦ LaneZero z (Q coins.queries)) choose queries}[b] ≤
      ENNReal.ofReal (18 / 2 ^ 192) := by
  refine (idealOpening_point_queries_le (fun z positions ↦ LaneZero z (Q positions)) choose
    queries fun positions hpos ↦ prEvent_uniform_mleK_eq_zero_le hn _
      (vanishingLane_ne_zero_of_length (Q positions) (hQ positions hpos))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact congrArg _ (by norm_num)

end LeanPcs.Zk

end
