module

public import LeanVM.Pcs.Zk.Step.IdealOpening

/-!
# The events of the ideal opening

What the bound of the run against the ideal opening is made of, for the opening that stops at the
first fold challenge of level `0` in `K`. A history that stops has the challenges of the opening up
to that challenge, and no position (`StopView`): the challenges the ideal opening draws, read
through the stop.

* **The set that leaves a leaf not hidden.** `LaneZero`, `LeafLane`, `LeafOpen`, and the ideal
  opening meets `LeafOpen` with probability at most `goodError + leafError`
  (`idealOpening_leafOpen_le`), a union over the leaves.
* **Fold challenges to complete with.** `exists_alphas_completion`: six fold challenges whose
  first `j` are outside `K` are replaced from the `j`-th on by challenges outside `K` that are in
  no conjugate relation of `Bad`. There are some because `K` and the conjugates are few
  (`exists_notInK_not_conjugate`), and so `exists_good_completion`.
* **The events of the ideal opening.** A coordinate of the out-of-domain point in `K`
  (`idealOpening_oodInK_le`), the two conjugate clauses of `Bad` (`idealOpening_conjugate_le`),
  and the out-of-domain point a zero of a lane computed from the opened positions
  (`idealOpening_laneZero_le`, from `idealOpening_point_queries_le`). None of them reads whether
  a fold challenge is in `K`.
* **The bound.** `idealOpening_not_goodStop_le`: no good challenges complete a view of the
  challenges, with probability at most `goodError`, which has no term for a fold challenge in `K`;
  `idealOpening_view_foldInK_le`: a view has a fold challenge in `K` with probability at most
  `foldError`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The set -/

/-- **The challenges `c` of a history that stops, whose fresh challenges are `coins`**: `coins`
itself if none of its fold challenges is in `K`; otherwise the batching challenge and the fold
challenges of `coins` up to the first in `K`, any after it, and no position. -/
def StopView (coins c : Level0Coins) : Prop :=
  match coins.alphas.findIdx? (fun x ↦ inK x) with
  | none => c = coins
  | some j => c.epsilon = coins.epsilon ∧ c.alphas.take (j + 1) = coins.alphas.take (j + 1) ∧
      c.queries = []

/-- **The third clause of `Bad`** at the out-of-domain point `z` and the positions `Q`: the
extension of the lane that vanishes on the points of `Q` is zero at the first coordinates of
`z`. -/
def LaneZero (z : List E) (Q : List Nat) : Prop :=
  mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) = 0

/-- The positions of `Q` that are leaves of a tree of a height, other than `leaf`. -/
def otherRows (height leaf : Nat) (Q : List Nat) : List Nat :=
  Q.filter fun q ↦ decide (q < 2 ^ height ∧ q ≠ leaf)

/-- **Some leaf makes the out-of-domain point a zero of its lane**: the positions `Q` are more
than `2^lowBits - 3`, or for some leaf of the tree of level `0` the point `z` is a zero of the
lane of the leaf alone or of the lane of the leaf with the other leaves of `Q`. -/
def LeafLane (n logInvRate : Nat) (z : List E) (Q : List Nat) : Prop :=
  ¬(Q.length + 3 ≤ 2 ^ lowBits) ∨
    ∃ leaf < 2 ^ (n - 4 + logInvRate), LaneZero z [leaf] ∨
      LaneZero z (leaf :: otherRows (n - 4 + logInvRate) leaf Q)

/-- **Good challenges stay good at other positions**, if there are at most `2^lowBits - 2` and
the out-of-domain point is not a zero of their lane. -/
theorem good_queries {n logInvRate : Nat} {p : Vector E n} {z : List E} {coins : Level0Coins}
    (h : good n logInvRate p z coins) (Q : List Nat) (hQ : Q.length + 2 ≤ 2 ^ lowBits)
    (hz : ¬LaneZero z Q) : good n logInvRate p z { coins with queries := Q } := by
  obtain ⟨hp, hα, hlen, hαK, hzK, -, hbad⟩ := h
  refine ⟨hp, hα, hlen, hαK, hzK, hQ, fun e he hB ↦ ?_⟩
  rcases hB with hB | hB | hB
  · exact hbad e he (.inl hB)
  · exact hbad e he (.inr (.inl hB))
  · exact hz hB

/-- **The leaves' term**: for each of the at most `2^30` leaves and each of the two attempts, the
out-of-domain point a zero of one of two lanes, `9 / 2^192` each. -/
noncomputable def leafError : ℝ := 2 ^ 36 / 2 ^ 192

/-- **Some leaf makes the out-of-domain point of the ideal opening a zero of its lane** with
probability at most `leafError`, on an admitted layout, for positions of which there are at most
`2^9 - 3`. -/
theorem idealOpening_leafLane_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening (fun _ z coins ↦ LeafLane n logInvRate z coins.queries) choose
        queries}[b] ≤ ENNReal.ofReal leafError := by
  classical
  have hn : lowBits ≤ n + 2 := by
    have := hvalid.2
    simp only [Zk.minVariables] at this
    simp only [lowBits]
    omega
  have hheight : n - 4 + logInvRate ≤ 30 := by
    have h2 := hvalid.1.2.1
    have h4 : logInvRate ≤ 4 := hvalid.1.2.2.2
    simp only [maxVariables] at h2
    omega
  rw [idealOpening_eq]
  refine (prEvent_bind_mono _ _ (fun w ↦ queries >>= fun positions ↦
      pure (LeafLane n logInvRate (List.ofFn w) positions)) fun w ↦
    prEvent_bind_le _ _ fun a _ ↦ le_rfl).trans ?_
  refine (prEvent_idealPoint_le _ _ _).trans ?_
  have hswap : prEvent (($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
        queries >>= fun positions ↦
          (pure (LeafLane n logInvRate (List.ofFn w) positions) : ProbComp Prop)) =
      prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
        (pure (LeafLane n logInvRate (List.ofFn w) positions) : ProbComp Prop)) :=
    prEvent_bind_bind_swap _ _ _
  have hone : prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
      (pure (LeafLane n logInvRate (List.ofFn w) positions) : ProbComp Prop)) ≤
        ((2 ^ (n - 4 + logInvRate) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (18 / 2 ^ 192) := by
    refine prEvent_bind_le _ _ fun positions hpos ↦ ?_
    have hlen : positions.length + 3 ≤ 2 ^ lowBits := hqueries positions hpos
    rw [bind_pure_comp]
    have hleaf : ∀ leaf ∈ Finset.range (2 ^ (n - 4 + logInvRate)),
        Pr{let w ← $ᵗ (Fin (n + 2) → E)}[LaneZero (List.ofFn w) [leaf] ∨
          LaneZero (List.ofFn w) (leaf :: otherRows (n - 4 + logInvRate) leaf positions)] ≤
          ENNReal.ofReal (18 / 2 ^ 192) := fun leaf _ ↦ by
      refine (prEvent_or_le _ _ _).trans ((add_le_add
        (prEvent_uniform_mleK_eq_zero_le hn _
          (vanishingLane_ne_zero_of_length [leaf] (by simp [lowBits])))
        (prEvent_uniform_mleK_eq_zero_le hn _
          (vanishingLane_ne_zero_of_length _ ?_))).trans ?_)
      · have := List.length_filter_le
          (fun q ↦ decide (q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)) positions
        simp only [List.length_cons, otherRows]
        omega
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine (le_of_eq (prEvent_congr _ _ _ fun w ↦ ?_)).trans
      ((prEvent_exists_finset_le_card_mul (Finset.range (2 ^ (n - 4 + logInvRate))) _ _
        hleaf).trans (le_of_eq (by rw [Finset.card_range])))
    rw [LeafLane, or_iff_right (not_not.mpr hlen)]
    simp only [Finset.mem_range]
  rw [hswap, show zkAttempts - 1 + 1 = 2 from rfl]
  refine (mul_le_mul' le_rfl hone).trans ?_
  rw [← ENNReal.ofReal_natCast 2, ← ENNReal.ofReal_natCast (2 ^ (n - 4 + logInvRate)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h30 : ((2 ^ (n - 4 + logInvRate) : ℕ) : ℝ) ≤ 2 ^ 30 := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hheight
  unfold leafError
  calc ((2 : ℕ) : ℝ) * (((2 ^ (n - 4 + logInvRate) : ℕ) : ℝ) * (18 / 2 ^ 192))
      ≤ ((2 : ℕ) : ℝ) * (2 ^ 30 * (18 / 2 ^ 192)) := by gcongr
    _ ≤ 2 ^ 36 / 2 ^ 192 := by norm_num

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

/-- **Challenges whose first `j` fold challenges are outside `K` are completed to good ones**, if
they are not `Bad`: at a point that hides the data and an out-of-domain point of `n + 2`
coordinates, none in `K`, for at most `2^lowBits - 2` positions, some good challenges have the
batching challenge, the positions and the first `j` fold challenges. -/
theorem exists_good_completion {n logInvRate : Nat} (p : Vector E n) (z : List E)
    (c : Level0Coins) (j : Nat) (hp : Zk.hides p = true) (hz : z.length = n + 2)
    (hzK : ∀ x ∈ z, inK x = false) (hα : c.alphas.length = 6)
    (hpre : ∀ x ∈ c.alphas.take j, inK x = false) (hQ : c.queries.length + 2 ≤ 2 ^ lowBits)
    (hbad : ∀ (e : Nat) (h : n = e + 5), ¬Bad (h ▸ p) c.alphas z c.queries) :
    ∃ coins : Level0Coins, good n logInvRate p z coins ∧ coins.epsilon = c.epsilon ∧
      coins.queries = c.queries ∧ coins.alphas.take j = c.alphas.take j := by
  obtain ⟨βs, hlen, hK, htake, hβ⟩ := exists_alphas_completion c.alphas j
    (fun i ↦ p.toList.getD (n - 5 + (i - 1)) 0) (fun i ↦ z.getD (n - 5 + 1 + i) 0) hα hpre
  refine ⟨⟨c.epsilon, βs, c.queries⟩, ⟨hp, hlen, hz, hK, hzK, hQ, fun e he hB ↦ ?_⟩, rfl, rfl,
    htake⟩
  subst he
  simp only [Nat.add_sub_cancel] at hβ
  rcases hB with ⟨b, hb⟩ | ⟨b, hb⟩ | hB
  · rcases hβ (b + 1) (by omega) with heq | ⟨h1, -⟩
    · exact hbad e rfl (.inl ⟨b, by rw [← heq]; exact hb⟩)
    · exact h1 hb
  · rcases hβ b b.isLt with heq | ⟨-, h2⟩
    · exact hbad e rfl (.inr (.inl ⟨b, by rw [← heq]; exact hb⟩))
    · exact h2 hb
  · exact hbad e rfl (.inr (.inr hB))

/-- **The challenges of the ideal opening that no good challenges complete.** It pays: a
coordinate of the out-of-domain point in `K` (`(32 / 2^128)^2 = 1024 / 2^256`, the product over
the two attempts: the point of the last attempt has one only if both are refused); the two
conjugate clauses of `Bad` (`15 / 2^192` and `18 / 2^192`); and its third clause, for each of the
two attempts, at the opened positions and at none (`4 · 9 / 2^192`). -/
noncomputable def goodError : ℝ := 69 / 2 ^ 192 + 1024 / 2 ^ 256

/-- **A view of challenges has a fold challenge in `K` exactly when they have one.** -/
theorem StopView.exists_inK_iff {coins c : Level0Coins} (hv : StopView coins c) :
    (∃ x ∈ c.alphas, inK x = true) ↔ ∃ x ∈ coins.alphas, inK x = true := by
  unfold StopView at hv
  split at hv
  · rw [hv]
  · next j hsome =>
    obtain ⟨hj, hjK, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
    have hcj : c.alphas[j]? = some coins.alphas[j] := by
      rw [getElem?_eq_of_take_eq hv.2.1 (Nat.lt_add_one j), List.getElem?_eq_getElem hj]
    exact ⟨fun _ ↦ ⟨_, List.getElem_mem hj, hjK⟩, fun _ ↦ ⟨_, List.mem_of_getElem? hcj, hjK⟩⟩

/-- **Every view of challenges is completed by good ones**, if the challenges are not `Bad`, at
their positions and at none: at a point that hides the data and an out-of-domain point of `n + 2`
coordinates, none in `K`, for six fold challenges and at most `2^lowBits - 2` positions. -/
theorem goodStop_of_stopView {n logInvRate : Nat} {p : Vector E n} {z : List E}
    {coins c : Level0Coins} (hv : StopView coins c) (hp : Zk.hides p = true)
    (hz : z.length = n + 2) (hzK : ∀ x ∈ z, inK x = false) (hα : coins.alphas.length = 6)
    (hQ : coins.queries.length + 2 ≤ 2 ^ lowBits)
    (hbad : ∀ (e : Nat) (h : n = e + 5), ¬Bad (h ▸ p) coins.alphas z coins.queries)
    (hnil : ∀ (e : Nat) (h : n = e + 5), ¬Bad (h ▸ p) coins.alphas z []) :
    goodStop n logInvRate p z c := by
  unfold StopView at hv
  split at hv
  · next hnone =>
    subst hv
    exact good.goodStop ⟨hp, hα, hz, fun x hx ↦ List.findIdx?_eq_none_iff.mp hnone x hx, hzK,
      hQ, hbad⟩
  · next j hsome =>
    obtain ⟨hε, htake, hq⟩ := hv
    obtain ⟨hj, hjK, hjpre⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
    have hpre : ∀ x ∈ coins.alphas.take j, inK x = false := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hx
      simpa using hjpre i (by omega)
    obtain ⟨coins', hgood, hε', hq', htake'⟩ := exists_good_completion (logInvRate := logInvRate)
      p z ⟨c.epsilon, coins.alphas, []⟩ j hp hz hzK hα hpre (by simp [lowBits]) hnil
    have hcj : c.alphas[j]? = some coins.alphas[j] := by
      rw [getElem?_eq_of_take_eq htake (Nat.lt_add_one j), List.getElem?_eq_getElem hj]
    refine ⟨coins', ⟨hε', hq'.trans hq.symm, fun i x hi hguard ↦ ?_⟩, hgood⟩
    by_cases hij : i < j
    · rw [getElem?_eq_of_take_eq htake' hij, ← getElem?_eq_of_take_eq htake (by omega : i < j + 1)]
      exact hi
    · exact absurd hjK (Bool.eq_false_iff.mp (hguard j (by omega) _ hcj))

/-- **A view of the challenges of the ideal opening has a fold challenge in `K`** with
probability at most `foldError`: it has one exactly when the challenges have one. -/
theorem idealOpening_view_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening
        (fun _ _ coins ↦ ∃ c, StopView coins c ∧ ∃ x ∈ c.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  refine (prEvent_mono (idealDraws choose queries) _ _ fun y h ↦ ?_).trans
    (idealOpening_foldInK_le choose queries)
  obtain ⟨c, hv, hc⟩ := h
  exact hv.exists_inK_iff.mp hc

/-- **No good challenges complete a view of the challenges of the ideal opening** with
probability at most `goodError`. -/
theorem idealOpening_not_goodStop_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ ¬goodStop n logInvRate p z c) choose
        queries}[b] ≤
      ENNReal.ofReal goodError := by
  obtain ⟨⟨-, hmax, -, -⟩, hmin⟩ := hvalid
  dsimp only at hmax
  unfold LeanPcs.maxVariables at hmax
  unfold Zk.minVariables at hmin
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by omega⟩
  have hlow : lowBits ≤ e + 5 + 2 := by simp only [lowBits]; omega
  -- a view that no good challenges complete: one of four events of the draws
  have hsub : Pr{let y ← idealDraws choose queries}[∃ c, StopView y.2.2 c ∧
        ¬goodStop (e + 5) logInvRate y.1 y.2.1 c] ≤
      Pr{let y ← idealDraws choose queries}[(∃ x ∈ y.2.1, inK x = true) ∨
        ((∃ i : Fin 5, IsConjugate (y.2.2.alphas.getD (i + 1) 0) (y.1.toList.getD (e + i) 0)) ∨
          ∃ i : Fin 6, IsConjugate (y.2.1.getD (e + 1 + i) 0) (y.2.2.alphas.getD i 0)) ∨
        LaneZero y.2.1 y.2.2.queries ∨ LaneZero y.2.1 []] := by
    refine prEvent_mono_of_support _ _ _ fun y hy ⟨c, hv, hng⟩ ↦ ?_
    obtain ⟨hp, hz, hα, hq⟩ := idealDraws_support hy
    by_contra hcon
    have hA : ∀ x ∈ y.2.1, inK x = false := fun x hx ↦
      Bool.eq_false_iff.mpr fun h ↦ hcon (.inl ⟨x, hx, h⟩)
    have hbad : ∀ Q : List Nat, ¬LaneZero y.2.1 Q → ∀ (e' : Nat) (h : e + 5 = e' + 5),
        ¬Bad (h ▸ y.1) y.2.2.alphas y.2.1 Q := fun Q hlane e' h hB ↦ by
      obtain rfl : e = e' := by omega
      rcases hB with hB | hB | hB
      · exact hcon (.inr (.inl (.inl hB)))
      · exact hcon (.inr (.inl (.inr hB)))
      · exact hlane hB
    have hlen := hqueries _ hq
    exact hng (goodStop_of_stopView hv (hp ▸ hchoose _) hz hA hα
      (by simp only [lowBits]; omega) (hbad y.2.2.queries fun h ↦ hcon (.inr (.inr (.inl h))))
      (hbad [] fun h ↦ hcon (.inr (.inr (.inr h)))))
  refine hsub.trans ((prEvent_or_le _ _ _).trans ((add_le_add
    (idealOpening_oodInK_le (by omega) choose queries) ((prEvent_or_le _ _ _).trans (add_le_add
      (idealOpening_conjugate_le e choose queries) ((prEvent_or_le _ _ _).trans (add_le_add
        (idealOpening_laneZero_le hlow (fun Q ↦ Q) choose queries fun positions hpos ↦ by
          have := hqueries positions hpos
          simp only [lowBits]
          omega)
        (idealOpening_laneZero_le hlow (fun _ ↦ []) choose queries fun _ _ ↦ by
          simp [lowBits])))))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold goodError
  norm_num

/-- **The challenges of a history that stops, that leave a leaf not hidden**: those that no good
challenges complete, and those of `LeafLane`. -/
def LeafOpen (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins) : Prop :=
  ¬goodStop n logInvRate p z c ∨ LeafLane n logInvRate z c.queries

/-- **A view of the challenges of the ideal opening that has a lane of the leaves** has it itself:
its positions are those of the challenges, or none, and the lane of no position is inside that of
any. -/
theorem leafLane_of_stopView {n logInvRate : Nat} {z : List E} {coins c : Level0Coins}
    (hv : StopView coins c) (h : LeafLane n logInvRate z c.queries) :
    LeafLane n logInvRate z coins.queries := by
  unfold StopView at hv
  split at hv
  · rwa [← hv]
  · rw [hv.2.2] at h
    rcases h with h | ⟨leaf, hleaf, h⟩
    · exact (h (by simp [lowBits])).elim
    · refine .inr ⟨leaf, hleaf, ?_⟩
      simp only [otherRows, List.filter_nil] at h
      rcases h with h | h
      · exact .inl h
      · exact .inl (by simpa [otherRows] using h)

/-- **A view of the challenges of the ideal opening leaves a leaf not hidden** with probability
at most the bound of `idealOpening_not_goodStop_le` and `leafError`. -/
theorem idealOpening_leafOpen_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ LeafOpen n logInvRate p z c) choose
        queries}[b] ≤
      ENNReal.ofReal (goodError + leafError) := by
  have h := prEvent_or_le (idealDraws choose queries)
    (fun y ↦ ∃ c, StopView y.2.2 c ∧ ¬goodStop n logInvRate y.1 y.2.1 c)
    (fun y ↦ LeafLane n logInvRate y.2.1 y.2.2.queries)
  have h0 : (0 : ℝ) ≤ goodError := by unfold goodError; positivity
  have h1 : (0 : ℝ) ≤ leafError := by unfold leafError; positivity
  rw [ENNReal.ofReal_add h0 h1]
  refine (prEvent_mono_of_support _ _ _ fun y _ ⟨c, hv, hl⟩ ↦ ?_).trans
    (h.trans (add_le_add (idealOpening_not_goodStop_le hvalid choose hchoose queries hqueries)
      (idealOpening_leafLane_le hvalid choose queries hqueries)))
  rcases hl with hl | hl
  · exact .inl ⟨c, hv, hl⟩
  · exact .inr (leafLane_of_stopView hv hl)

end LeanPcs.Zk

end
