module

public import LeanVM.Pcs.Zk.Step.BadSplit
public import LeanVM.Pcs.Zk.Alg.BadCount
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Common.FieldLaws

/-!
# The ideal opening

The challenges of an opening whose every draw is fresh, as an experiment with no oracle
(`idealOpening`): the out-of-domain point is the first of `zkAttempts` uniform points with no
coordinate in `K`; the point and the batching challenge are chosen from it, by any rule; the six
fold challenges of level `0` are uniform; the opened positions follow any law.

* `idealOpening_foldInK_le`: a fold challenge is in `K` with probability at most `foldError`.
* `idealOpening_not_good_le`: the challenges are not `good` with probability at most `goodError`,
  for any law of at most `2^9 - 3` positions.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The experiment -/

/-- **The out-of-domain point of the ideal commitment** after `k + 1` attempts, as its
coordinates: the first of `k + 1` uniform points with no coordinate in `K`, the last if each has
one. -/
noncomputable def idealPoint (m : Nat) : Nat → ProbComp (Fin m → E)
  | 0 => $ᵗ (Fin m → E)
  | k + 1 => ($ᵗ (Fin m → E)) >>= fun w ↦
      if ((List.ofFn w).all fun x ↦ !inK x) = true then pure w else idealPoint m k

/-- **The ideal opening** of data of `2^n` words, with the challenges it draws: the
out-of-domain point `z` of the ideal commitment, the point and the batching challenge that
`choose` gives from `z`, six uniform fold challenges of level `0`, and opened positions drawn by
`queries`. -/
noncomputable def idealDraws {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) : ProbComp (Vector E n × List E × Level0Coins) :=
  idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦
    ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
      queries >>= fun positions ↦
        pure ((choose (List.ofFn w)).1, List.ofFn w,
          ⟨(choose (List.ofFn w)).2, List.ofFn a, positions⟩)

/-- **Whether the challenges of the ideal opening are in `B`.** -/
noncomputable def idealOpening {n : Nat} (B : Vector E n → List E → Level0Coins → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) : ProbComp Prop :=
  (fun y ↦ B y.1 y.2.1 y.2.2) <$> idealDraws choose queries

/-! ## The error terms -/

/-- **A fold challenge of level `0` in `K`**: six uniform challenges, each in `K` with
probability `2^-128`. -/
noncomputable def foldError : ℝ := 6 / 2 ^ 128

/-- **The challenges of the ideal opening are not good.** It pays: a coordinate of the
out-of-domain point in `K` (`(32 / 2^128)^2 = 1024 / 2^256`, the product over the two attempts: the
point of the last attempt has one only if both are refused); a fold challenge in `K`
(`6 / 2^128`); the two conjugate clauses of `Bad` (`15 / 2^192` and `18 / 2^192`); and its third
clause, for each of the two attempts (`2 · 9 / 2^192`). -/
noncomputable def goodError : ℝ := 6 / 2 ^ 128 + 51 / 2 ^ 192 + 1024 / 2 ^ 256

/-! ## Events after draws -/

/-- A pointwise comparison of events that are computed after a common draw survives the draw. -/
theorem prEvent_bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] := by
  have h' := prEvent_bind_mono_of_forall_le mx f g (fun b ↦ b) (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- A bound on an event computed after each possible value of a draw bounds it after the draw. -/
theorem prEvent_bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ ε) : Pr{let b ← mx >>= f}[b] ≤ ε := by
  have h' := prEvent_bind_le_of_forall_le_of_support mx f (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- An event computed after a draw, at most another one plus an event that does not read the
draw, for each value of it, is so after the draw. -/
theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (my : ProbComp Prop)
    (h : ∀ a, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b] + Pr{let b ← my}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] + Pr{let b ← my}[b] := by
  have h' := prEvent_bind_le_add_of_forall_le mx f g (fun _ ↦ my) (fun b ↦ b) (fun b ↦ b)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simp only [id_map'] at h'
  exact h'.trans (add_le_add le_rfl (prEvent_bind_le mx (fun _ ↦ my) fun _ _ ↦ le_rfl))

/-- An event that does not read a draw is at most as likely after it. -/
theorem prEvent_bind_const_le {α : Type} (mx : ProbComp α) (my : ProbComp Prop) :
    Pr{let b ← mx >>= fun _ ↦ my}[b] ≤ Pr{let b ← my}[b] :=
  prEvent_bind_le mx (fun _ ↦ my) fun _ _ ↦ le_rfl

/-- **The out-of-domain point of the ideal commitment against a uniform point**: an event
computed after it is at most as likely as after a uniform point, times the attempts. -/
theorem prEvent_idealPoint_le (m : Nat) (g : (Fin m → E) → ProbComp Prop) :
    ∀ k : Nat, Pr{let b ← idealPoint m k >>= g}[b] ≤
      (k + 1 : Nat) * Pr{let b ← ($ᵗ (Fin m → E)) >>= g}[b]
  | 0 => by rw [idealPoint, Nat.zero_add, Nat.cast_one, one_mul]
  | k + 1 => by
    have hstep : Pr{let b ← idealPoint m (k + 1) >>= g}[b] ≤
        Pr{let b ← ($ᵗ (Fin m → E)) >>= g}[b] + Pr{let b ← idealPoint m k >>= g}[b] := by
      rw [idealPoint, bind_assoc]
      refine prEvent_bind_le_add _ _ _ _ fun w ↦ ?_
      split_ifs
      · rw [pure_bind]
        exact le_self_add
      · exact le_add_self
    refine hstep.trans ((add_le_add le_rfl (prEvent_idealPoint_le m g k)).trans (le_of_eq ?_))
    push_cast
    ring

/-! ## Uniform draws, by counting -/

/-- **A uniform draw is in a set** with probability at most `b / w`, if the set has at most
`b / w` of the points. -/
theorem prEvent_uniformSample_le {α : Type} [SampleableType α] [Fintype α] (p : α → Prop)
    [DecidablePred p] {b w : Nat} (hw : 0 < w)
    (h : (Finset.univ.filter p).card * w ≤ b * Fintype.card α) :
    Pr{let x ← $ᵗ α}[p x] ≤ ENNReal.ofReal ((b : ℝ) / w) := by
  have hα : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have hw' : (w : ℝ≥0∞) ≠ 0 := by exact_mod_cast hw.ne'
  rw [SampleableType.prEvent_uniformSample, ENNReal.ofReal_div_of_pos (by exact_mod_cast hw),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.div_le_iff hα (ENNReal.natCast_ne_top _), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl hw') (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

open Classical in
/-- **One coordinate of a uniform point in few values**: an event that, the other coordinates
fixed, holds for at most `a` values of one coordinate has probability at most `a / |E|`. -/
theorem prEvent_uniform_coord_le {m : Nat} (i : Fin m) (S : (Fin m → E) → Prop) (a : Nat)
    (h : ∀ f, (Finset.univ.filter fun x : E ↦ S (Function.update f i x)).card ≤ a) :
    Pr{let w ← $ᵗ (Fin m → E)}[S w] ≤ ENNReal.ofReal ((a : ℝ) / 2 ^ 192) := by
  have hc := card_filter_update (F := E) (R := Unit) i (fun x : (Fin m → E) × Unit ↦ S x.1) a
    (fun f _ ↦ h f)
  have h2 : (Finset.univ.filter fun x : (Fin m → E) × Unit ↦ S x.1).card =
      (Finset.univ.filter S).card :=
    Finset.card_equiv (Equiv.prodPUnit _) (fun x ↦ by simp)
  rw [h2, Fintype.card_prod, Fintype.card_unit, mul_one, E.card] at hc
  have h3 := prEvent_uniformSample_le S (b := a) (w := 2 ^ 192) (by positivity) hc
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h3

open Classical in
/-- The elements of `E` in `K` are `2^64`. -/
theorem card_inK_le : (Finset.univ.filter fun x : E ↦ inK x = true).card ≤ 2 ^ 64 := by
  have hsub : (Finset.univ.filter fun x : E ↦ inK x = true) ⊆
      Finset.univ.image (algebraMap K E) := by
    intro x hx
    obtain ⟨a, rfl⟩ := (inK_iff x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_univ, K.card]

open Classical in
/-- An element has at most three conjugates. -/
theorem card_isConjugate_left_le (y : E) :
    (Finset.univ.filter fun x : E ↦ IsConjugate x y).card ≤ 3 := by
  have hsub : (Finset.univ.filter fun x : E ↦ IsConjugate x y) ⊆
      (Finset.univ : Finset (Fin 3)).image fun t : Fin 3 ↦ frob^[(t : Nat)] y := by
    intro x hx
    obtain ⟨t, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin]

open Classical in
/-- An element is a conjugate of at most three. -/
theorem card_isConjugate_right_le (x : E) :
    (Finset.univ.filter fun y : E ↦ IsConjugate x y).card ≤ 3 := by
  refine (Finset.card_le_card fun y hy ↦ ?_).trans (card_isConjugate_left_le x)
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, isConjugate_comm hy.2⟩

/-- An entry of the list of a function's values. -/
theorem getD_ofFn_eq {m : Nat} (f : Fin m → E) (i : Nat) (h : i < m) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **A coordinate of a uniform point is in `K`** with probability at most `m / 2^128`. -/
theorem prEvent_uniform_exists_inK_le (m : Nat) :
    Pr{let w ← $ᵗ (Fin m → E)}[∃ i, inK (w i) = true] ≤
      ENNReal.ofReal ((m : ℝ) / 2 ^ 128) := by
  classical
  have h1 : ∀ i : Fin m, Pr{let w ← $ᵗ (Fin m → E)}[inK (w i) = true] ≤
      ENNReal.ofReal (1 / 2 ^ 128) := fun i ↦ by
    refine (prEvent_uniform_coord_le i (fun w ↦ inK (w i) = true) (2 ^ 64) fun f ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal (by norm_num))
    simpa only [Function.update_self] using card_inK_le
  calc Pr{let w ← $ᵗ (Fin m → E)}[∃ i, inK (w i) = true]
      = Pr{let w ← $ᵗ (Fin m → E)}[∃ i ∈ (Finset.univ : Finset (Fin m)), inK (w i) = true] :=
        prEvent_congr _ _ _ fun w ↦ by simp
    _ ≤ (Finset.univ : Finset (Fin m)).card * ENNReal.ofReal (1 / 2 ^ 128) :=
        prEvent_exists_finset_le_card_mul _ _ _ fun i _ ↦ h1 i
    _ = ENNReal.ofReal ((m : ℝ) / 2 ^ 128) := by
        rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast m,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        exact congrArg _ (by ring)

/-- An event computed after a draw, zero where the draw is outside a set and at most `c` inside it,
is at most the probability of the set times `c`. -/
theorem prEvent_bind_le_mul {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    {c : ℝ≥0∞} (h0 : ∀ a, ¬p a → Pr{let b ← f a}[b] = 0)
    (h1 : ∀ a, p a → Pr{let b ← f a}[b] ≤ c) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] * c := by
  classical
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_eq_tsum_ite mx p, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : p a
  · simp only [ha, ↓reduceIte]
    exact mul_le_mul' le_rfl (h1 a ha)
  · simp only [ha, ↓reduceIte, zero_mul, h0 a ha, mul_zero, le_refl]

/-- **The out-of-domain point of the ideal commitment has a coordinate in `K`** after `k + 1`
attempts with probability at most the product over the attempts: it does only if every attempt's
uniform point does. -/
theorem prEvent_idealPoint_exists_inK_le {m : Nat} (hm : m ≤ 32) :
    ∀ k : Nat, Pr{let w ← idealPoint m k}[∃ i, inK (w i) = true] ≤
      ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1))
  | 0 => by
    rw [idealPoint, zero_add, pow_one]
    refine (prEvent_uniform_exists_inK_le m).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  | k + 1 => by
    have hc : (0 : ℝ) ≤ 32 / 2 ^ 128 := by positivity
    have hu : Pr{let w ← $ᵗ (Fin m → E)}[∃ i, inK (w i) = true] ≤
        ENNReal.ofReal (32 / 2 ^ 128) :=
      (prEvent_uniform_exists_inK_le m).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)))
    rw [idealPoint, ← bind_pure_comp, bind_assoc]
    refine (prEvent_bind_le_mul _ _ (fun w ↦ ∃ i, inK (w i) = true)
      (c := ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1))) ?_ ?_).trans ?_
    · intro w hw
      have hall : ∀ i, inK (w i) = false := fun i ↦ by simpa using fun h ↦ hw ⟨i, h⟩
      simp [hall]
    · intro w hw
      have hall : ¬((List.ofFn w).all fun x ↦ !inK x) = true := by
        simpa [List.all_eq_true, List.mem_ofFn'] using hw
      simp only [hall, Bool.false_eq_true, ↓reduceIte]
      simpa only [bind_pure_comp] using prEvent_idealPoint_exists_inK_le hm k
    · calc _ ≤ ENNReal.ofReal (32 / 2 ^ 128) * ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1)) :=
            mul_le_mul' hu le_rfl
        _ = ENNReal.ofReal ((32 / 2 ^ 128) ^ (k + 1 + 1)) := by
            rw [← ENNReal.ofReal_mul hc, pow_succ' _ (k + 1)]

/-- **A fold challenge is a conjugate of a given element**, for one of the last five, with
probability at most `15 / |E|`. -/
theorem prEvent_uniform_conjugate_left_le (y : Fin 5 → E) :
    Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b : Fin 5,
        IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)] ≤ ENNReal.ofReal (15 / 2 ^ 192) := by
  classical
  have h1 : ∀ b : Fin 5, Pr{let a ← $ᵗ (Fin 6 → E)}[
      IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)] ≤ ENNReal.ofReal (3 / 2 ^ 192) :=
    fun b ↦ by
      have hb : (b : Nat) + 1 < 6 := by omega
      refine (prEvent_uniform_coord_le ⟨b + 1, hb⟩ _ 3 fun f ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal (by norm_num))
      simp only [getD_ofFn_eq _ _ hb, Function.update_self]
      exact card_isConjugate_left_le (y b)
  calc Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b : Fin 5, IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)]
      = Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b ∈ (Finset.univ : Finset (Fin 5)),
          IsConjugate ((List.ofFn a).getD (b + 1) 0) (y b)] :=
        prEvent_congr _ _ _ fun w ↦ by simp
    _ ≤ (Finset.univ : Finset (Fin 5)).card * ENNReal.ofReal (3 / 2 ^ 192) :=
        prEvent_exists_finset_le_card_mul _ _ _ fun b _ ↦ h1 b
    _ = ENNReal.ofReal (15 / 2 ^ 192) := by
        rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast 5,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg 5)]
        exact congrArg _ (by norm_num)

/-- **A given element is a conjugate of a fold challenge**, for one of the six, with probability
at most `18 / |E|`. -/
theorem prEvent_uniform_conjugate_right_le (x : Fin 6 → E) :
    Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b : Fin 6,
        IsConjugate (x b) ((List.ofFn a).getD b 0)] ≤ ENNReal.ofReal (18 / 2 ^ 192) := by
  classical
  have h1 : ∀ b : Fin 6, Pr{let a ← $ᵗ (Fin 6 → E)}[
      IsConjugate (x b) ((List.ofFn a).getD b 0)] ≤ ENNReal.ofReal (3 / 2 ^ 192) :=
    fun b ↦ by
      refine (prEvent_uniform_coord_le b _ 3 fun f ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal (by norm_num))
      simp only [getD_ofFn_eq _ _ b.isLt, Fin.eta, Function.update_self]
      exact card_isConjugate_right_le (x b)
  calc Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b : Fin 6, IsConjugate (x b) ((List.ofFn a).getD b 0)]
      = Pr{let a ← $ᵗ (Fin 6 → E)}[∃ b ∈ (Finset.univ : Finset (Fin 6)),
          IsConjugate (x b) ((List.ofFn a).getD b 0)] :=
        prEvent_congr _ _ _ fun w ↦ by simp
    _ ≤ (Finset.univ : Finset (Fin 6)).card * ENNReal.ofReal (3 / 2 ^ 192) :=
        prEvent_exists_finset_le_card_mul _ _ _ fun b _ ↦ h1 b
    _ = ENNReal.ofReal (18 / 2 ^ 192) := by
        rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast 6,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg 6)]
        exact congrArg _ (by norm_num)

/-- A lane of `2^lowBits` cells that vanishes on the points of fewer than `2^lowBits` rows is
not zero: otherwise every challenge would be bad. -/
theorem vanishingLane_ne_zero_of_length (Q : List Nat) (hQ : Q.length < 2 ^ lowBits) :
    vanishingLane (rowPoints Q) ≠ 0 := by
  classical
  intro h0
  have hc := card_bad_le (e := lowBits) le_rfl (Vector.replicate _ 0) Q hQ
  have hall : (Finset.univ.filter fun c : (Fin 6 → E) × (Fin (lowBits + 7) → E) ↦
      Bad (Vector.replicate (lowBits + 5) 0) (List.ofFn c.1) (List.ofFn c.2) Q) =
        Finset.univ := by
    refine Finset.filter_true_of_mem fun c _ ↦ .inr (.inr ?_)
    rw [h0]
    simp [mleK, mle]
  rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hc
  have hX : 42 < Fintype.card E := by rw [E.card]; norm_num
  have h' : Fintype.card E ^ 21 * Fintype.card E ≤ Fintype.card E ^ 21 * 42 := by
    simp only [lowBits] at hc
    calc Fintype.card E ^ 21 * Fintype.card E = Fintype.card E ^ 6 * Fintype.card E ^ (9 + 7) := by
          ring
      _ ≤ 42 * Fintype.card E ^ (9 + 12) := hc
      _ = Fintype.card E ^ 21 * 42 := by ring
  exact absurd (Nat.le_of_mul_le_mul_left h' (pow_pos (by omega) 21)) (by omega)

open Classical in
/-- **The extension of a nonzero lane of `2^lowBits` cells is zero at the first coordinates of a
uniform point** with probability at most `9 / |E|`. -/
theorem prEvent_uniform_mleK_eq_zero_le {m : Nat} (hm : lowBits ≤ m)
    (U : (Fin lowBits → Bool) → K) (hU : U ≠ 0) :
    Pr{let w ← $ᵗ (Fin m → E)}[mleK U (fun b : Fin lowBits ↦ (List.ofFn w).getD b 0) = 0] ≤
      ENNReal.ofReal (9 / 2 ^ 192) := by
  let lo : Fin lowBits ↪ Fin m :=
    ⟨fun b ↦ ⟨b, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
  have hne : (fun x ↦ algebraMap K E (U x)) ≠ 0 := fun h ↦
    hU (funext fun x ↦ (algebraMap K E).injective (by simpa using congrFun h x))
  have hS : ∀ w : Fin m → E, (fun b : Fin lowBits ↦ (List.ofFn w).getD b 0) =
      fun b ↦ w (lo b) := fun w ↦ funext fun b ↦ getD_ofFn_eq w b (by omega)
  have hblock := card_filter_block (F := E) (R := Unit) lo
    (fun x : (Fin m → E) × Unit ↦ mleK U (fun b ↦ x.1 (lo b)) = 0) (Fintype.card E) 9
    fun f q ↦ by
      have hfib : (Finset.univ.filter fun x : Fin lowBits → E ↦
          mleK U (fun b ↦ fill lo f x (lo b)) = 0) =
            Finset.univ.filter fun x : Fin lowBits → E ↦
              mle (fun y ↦ algebraMap K E (U y)) x = 0 := by
        refine Finset.filter_congr fun x _ ↦ ?_
        rw [show (fun b ↦ fill lo f x (lo b)) = x from funext fun b ↦ fill_lo lo f x b]
        rfl
      rw [hfib]
      exact (card_mle_eq_zero _ hne).trans (Nat.mul_le_mul_right _ (by decide))
  have h2 : (Finset.univ.filter fun x : (Fin m → E) × Unit ↦
      mleK U (fun b ↦ x.1 (lo b)) = 0).card =
        (Finset.univ.filter fun w : Fin m → E ↦ mleK U (fun b ↦ w (lo b)) = 0).card :=
    Finset.card_equiv (Equiv.prodPUnit _) (fun x ↦ by simp)
  rw [h2, Fintype.card_prod, Fintype.card_unit, mul_one, E.card] at hblock
  have h3 := prEvent_uniformSample_le (fun w : Fin m → E ↦ mleK U (fun b ↦ w (lo b)) = 0)
    (b := 9) (w := 2 ^ 192) (by positivity) hblock
  simp only [hS]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h3

/-! ## The ideal opening -/

/-- An event of the challenges of the ideal opening, as a computation after its draws. -/
theorem idealOpening_eq {n : Nat} (B : Vector E n → List E → Level0Coins → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) :
    idealOpening B choose queries =
      idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦
        ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
          queries >>= fun positions ↦
            pure (B (choose (List.ofFn w)).1 (List.ofFn w)
              ⟨(choose (List.ofFn w)).2, List.ofFn a, positions⟩) := by
  simp only [idealOpening, idealDraws, map_bind, map_pure]

/-- **A fold challenge of the ideal opening is in `K`** with probability at most `foldError`. -/
theorem idealOpening_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  rw [idealOpening_eq]
  refine prEvent_bind_le _ _ fun w _ ↦ ?_
  refine (prEvent_bind_mono _ _ (fun a ↦ pure (∃ i, inK (a i) = true)) fun a ↦ ?_).trans ?_
  · refine prEvent_bind_le _ _ fun positions _ ↦ le_of_eq ?_
    exact congrArg (fun P : Prop ↦ prEvent (pure P : ProbComp Prop))
      (propext (by simp [List.mem_ofFn]))
  · rw [bind_pure_comp]
    refine (prEvent_uniform_exists_inK_le Whir.initialFold).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp [foldError, Whir.initialFold]

/-- **The challenges of the ideal opening are good** but with probability at most `goodError`,
on an admitted layout, at a point that hides the data, for positions of which there are at most
`2^9 - 3`. -/
theorem idealOpening_not_good_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening (fun p z coins ↦ ¬good n logInvRate p z coins) choose queries}[b] ≤
      ENNReal.ofReal goodError := by
  classical
  obtain ⟨⟨-, hmax, -, -⟩, hmin⟩ := hvalid
  dsimp only at hmax
  unfold LeanPcs.maxVariables at hmax
  unfold Zk.minVariables at hmin
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by omega⟩
  -- the three events
  let A : (Fin (e + 5 + 2) → E) → Prop := fun w ↦ ∃ i, inK (w i) = true
  let C : (Fin (e + 5 + 2) → E) → (Fin Whir.initialFold → E) → Prop := fun w a ↦
    (∃ i, inK (a i) = true) ∨
      (∃ b : Fin 5, IsConjugate ((List.ofFn a).getD (b + 1) 0)
        ((choose (List.ofFn w)).1.toList.getD (e + b) 0)) ∨
      ∃ b : Fin 6, IsConjugate ((List.ofFn w).getD (e + 1 + b) 0) ((List.ofFn a).getD b 0)
  let T : (Fin (e + 5 + 2) → E) → List Nat → Prop := fun w positions ↦
    ¬(positions.length + 2 ≤ 2 ^ lowBits) ∨
      mleK (vanishingLane (rowPoints positions))
        (fun b : Fin lowBits ↦ (List.ofFn w).getD b 0) = 0
  let J : ProbComp ((Fin (e + 5 + 2) → E) × (Fin Whir.initialFold → E) × List Nat) :=
    idealPoint (e + 5 + 2) (zkAttempts - 1) >>= fun w ↦
      ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
        queries >>= fun positions ↦ pure (w, a, positions)
  have hJ : ∀ P : (Fin (e + 5 + 2) → E) × (Fin Whir.initialFold → E) × List Nat → Prop,
      Pr{let y ← J}[P y] =
        prEvent (idealPoint (e + 5 + 2) (zkAttempts - 1) >>= fun w ↦
          ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
            queries >>= fun positions ↦ (pure (P (w, a, positions)) : ProbComp Prop)) :=
    fun P ↦ by simp only [J, map_bind, map_pure]
  -- not good: one of the three
  have himp : ∀ y : (Fin (e + 5 + 2) → E) × (Fin Whir.initialFold → E) × List Nat,
      ¬good (e + 5) logInvRate (choose (List.ofFn y.1)).1 (List.ofFn y.1)
        ⟨(choose (List.ofFn y.1)).2, List.ofFn y.2.1, y.2.2⟩ →
          A y.1 ∨ C y.1 y.2.1 ∨ T y.1 y.2.2 := by
    rintro ⟨w, a, positions⟩ hbad
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hA, hC, hT⟩ := hcon
    refine hbad ⟨hchoose _, List.length_ofFn, List.length_ofFn, fun x hx ↦ ?_, fun x hx ↦ ?_,
      not_not.mp fun h ↦ hT (.inl h), fun e' h hB ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact Bool.not_eq_true _ ▸ fun h ↦ hC (.inl ⟨i, h⟩)
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact Bool.not_eq_true _ ▸ fun h ↦ hA ⟨i, h⟩
    · obtain rfl : e' = e := by omega
      rcases hB with hB | hB | hB
      · exact hC (.inr (.inl hB))
      · exact hC (.inr (.inr hB))
      · exact hT (.inr hB)
  -- the first event: a coordinate of the out-of-domain point in `K`
  have hPA : Pr{let y ← J}[A y.1] ≤ ENNReal.ofReal ((32 / 2 ^ 128) ^ 2) := by
    rw [hJ]
    refine (prEvent_bind_mono _ _ (fun w ↦ pure (A w)) fun w ↦
      prEvent_bind_le _ _ fun a _ ↦ prEvent_bind_le _ _ fun positions _ ↦ le_rfl).trans ?_
    rw [bind_pure_comp]
    exact prEvent_idealPoint_exists_inK_le (by omega) (zkAttempts - 1)
  -- the second: the fold challenges, whatever the out-of-domain point
  have hPC : Pr{let y ← J}[C y.1 y.2.1] ≤
      ENNReal.ofReal (6 / 2 ^ 128) + (ENNReal.ofReal (15 / 2 ^ 192) +
        ENNReal.ofReal (18 / 2 ^ 192)) := by
    rw [hJ]
    refine prEvent_bind_le _ _ fun w _ ↦ ?_
    refine (prEvent_bind_mono _ _ (fun a ↦ pure (C w a)) fun a ↦
      prEvent_bind_le _ _ fun positions _ ↦ le_rfl).trans ?_
    rw [bind_pure_comp]
    refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ((prEvent_or_le _ _ _).trans
      (add_le_add (prEvent_uniform_conjugate_left_le _)
        (prEvent_uniform_conjugate_right_le fun b ↦ (List.ofFn w).getD (e + 1 + b) 0))))
    refine (prEvent_uniform_exists_inK_le Whir.initialFold).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp [Whir.initialFold]
  -- the third: the opened positions against the out-of-domain point
  have hPT : Pr{let y ← J}[T y.1 y.2.2] ≤ ENNReal.ofReal (18 / 2 ^ 192) := by
    rw [hJ]
    refine (prEvent_bind_mono _ _ (fun w ↦ queries >>= fun positions ↦ pure (T w positions))
      fun w ↦ prEvent_bind_le _ _ fun a _ ↦ le_rfl).trans ?_
    refine (prEvent_idealPoint_le _ _ _).trans ?_
    have hswap : prEvent (($ᵗ (Fin (e + 5 + 2) → E)) >>= fun w ↦
          queries >>= fun positions ↦ (pure (T w positions) : ProbComp Prop)) =
        prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (e + 5 + 2) → E)) >>= fun w ↦
          (pure (T w positions) : ProbComp Prop)) :=
      prEvent_bind_bind_swap _ _ _
    have hone : prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (e + 5 + 2) → E)) >>= fun w ↦
        (pure (T w positions) : ProbComp Prop)) ≤ ENNReal.ofReal (9 / 2 ^ 192) := by
      refine prEvent_bind_le _ _ fun positions hpos ↦ ?_
      have hlen := hqueries positions hpos
      rw [bind_pure_comp]
      refine (le_of_eq (prEvent_congr _ _ _ fun w ↦ ?_)).trans
        (prEvent_uniform_mleK_eq_zero_le (m := e + 5 + 2) (by simp only [lowBits]; omega)
          (vanishingLane (rowPoints positions))
          (vanishingLane_ne_zero_of_length positions (by simp only [lowBits]; omega)))
      exact or_iff_right (not_not.mpr (by simp only [lowBits]; omega))
    rw [hswap, show zkAttempts - 1 + 1 = 2 from rfl, ← ENNReal.ofReal_natCast 2]
    refine (mul_le_mul' le_rfl hone).trans ?_
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg 2)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  -- the union
  have hE : prEvent (idealOpening (fun p z coins ↦ ¬good (e + 5) logInvRate p z coins) choose
      queries) ≤ Pr{let y ← J}[A y.1 ∨ C y.1 y.2.1 ∨ T y.1 y.2.2] := by
    rw [idealOpening_eq, ← hJ fun y ↦
      ¬good (e + 5) logInvRate (choose (List.ofFn y.1)).1 (List.ofFn y.1)
        ⟨(choose (List.ofFn y.1)).2, List.ofFn y.2.1, y.2.2⟩]
    exact prEvent_mono _ _ _ himp
  refine hE.trans ((prEvent_or_le _ _ _).trans ((add_le_add hPA ((prEvent_or_le _ _ _).trans
    (add_le_add hPC hPT))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold goodError
  norm_num

end LeanPcs.Zk

end
