/-
  LeanVM.Guest.B1.Whir.Level0Tab

  `level0_weights`, inline in `level_queries` at level 0: the weights it writes, and its statements at their
  honest values.
-/

module

public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Opening.Level0
import LeanVM.Core.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The weights of a level-0 row's cells, as `level_queries` writes them

`l0TabA` reads the level's six challenges at value `1` and writes the `24` weights `l0Weights` at value `7`:

* `l0HalfVals`: the values one half (`l0HalfW`) takes, at a factor `s` and five points, and `l0Half_vals`: the
  twelve it stores are `l0Half`'s;
* `l0Tab_sound`: where the statements hold, the buffer holds the weights;
* `l0TabVals`, `l0TabA_complete`: the statements hold at their honest values, from `8`, the buffer holding the
  weights.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## A half -/

/-- The values `l0HalfW` takes at the factor `s` and the points `a, b, c, d, e`. -/
def l0HalfVals (s a b c d e : E) : List E :=
  let k0 := s * a
  let k1 := s + k0
  let k2 := k1 * b
  let k3 := k0 * b
  let k4 := k1 + k2
  let k5 := k0 + k3
  let k15 := word 1 0 + d
  let k16 := k15 * e
  let k17 := d * e
  [k0, k1, k2, k3, k4, k5, k4 * c, k5 * c, k2 * c, k3 * c, k4 + k4 * c, k5 + k5 * c, k2 + k2 * c, k3 + k3 * c,
    word 1 0, k15, k16, k17, k15 + k16, d + k17]

/-- **The twelve values a half stores** are `l0Half`'s, in its order. -/
theorem l0Half_vals (s x a b c d e : E) :
    l0Half s [x, a, b, c, d, e] =
      [10, 11, 12, 13, 6, 7, 8, 9, 18, 19, 16, 17].map fun i ↦ (l0HalfVals s a b c d e).getD i 0 := by
  simp only [l0Half, l0HalfVals, eqKernel, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, word_one, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **A half**: at the factor and the points its values name, it stores `l0Half`. -/
theorem l0HalfW_sound {S k o : ℕ} {p : ℕ → ℕ} {s x a b c d e : E} (hA : AllOk C rd σ (l0HalfW S p k o))
    (hS : σ (.n S) = s) (h0 : σ (.n (p 0)) = a) (h1 : σ (.n (p 1)) = b) (h2 : σ (.n (p 2)) = c)
    (h3 : σ (.n (p 3)) = d) (h4 : σ (.n (p 4)) = e) :
    ∀ i < 12, LoadHolds rd (σ (.n 7)) (o + i) ((l0Half s [x, a, b, c, d, e]).getD i 0) := by
  simp only [l0HalfW, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, holds_mul,
    osLd, osCst, osAdd, osMul] at hA
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, s0, s1, s2, s3,
    s4, s5, s6, s7, s8, s9, s10, s11⟩ := hA
  rw [hS, h0] at e0
  rw [hS, e0] at e1
  rw [e1, h1] at e2
  rw [e0, h1] at e3
  rw [e1, e2] at e4
  rw [e0, e3] at e5
  rw [e4, h2] at e6
  rw [e5, h2] at e7
  rw [e2, h2] at e8
  rw [e3, h2] at e9
  rw [e4, e6] at e10
  rw [e5, e7] at e11
  rw [e2, e8] at e12
  rw [e3, e9] at e13
  rw [e14, h3] at e15
  rw [e15, h4] at e16
  rw [h3, h4] at e17
  rw [e15, e16] at e18
  rw [h3, e17] at e19
  rw [e10] at s0; rw [e11] at s1; rw [e12] at s2; rw [e13] at s3; rw [e6] at s4; rw [e7] at s5
  rw [e8] at s6; rw [e9] at s7; rw [e18] at s8; rw [e19] at s9; rw [e16] at s10; rw [e17] at s11
  rw [l0Half_vals]
  intro i hi
  interval_cases i
  exacts [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- **A half, honestly**: at its values, the factor and the points at theirs, the buffer holding `l0Half`. -/
theorem l0HalfW_complete {S k o : ℕ} {p : ℕ → ℕ} {s x a b c d e : E}
    (hS : σ (.n S) = s) (h0 : σ (.n (p 0)) = a) (h1 : σ (.n (p 1)) = b) (h2 : σ (.n (p 2)) = c)
    (h3 : σ (.n (p 3)) = d) (h4 : σ (.n (p 4)) = e)
    (hv : ∀ j < 20, σ (.n (k + j)) = (l0HalfVals s a b c d e).getD j 0)
    (hT : ∀ i < 12, LoadHolds rd (σ (.n 7)) (o + i) ((l0Half s [x, a, b, c, d, e]).getD i 0)) :
    AllOk C rd σ (l0HalfW S p k o) := by
  rw [l0Half_vals] at hT
  have v0 := hv 0 (by omega)
  have v1 := hv 1 (by omega)
  have v2 := hv 2 (by omega)
  have v3 := hv 3 (by omega)
  have v4 := hv 4 (by omega)
  have v5 := hv 5 (by omega)
  have v6 := hv 6 (by omega)
  have v7 := hv 7 (by omega)
  have v8 := hv 8 (by omega)
  have v9 := hv 9 (by omega)
  have v10 := hv 10 (by omega)
  have v11 := hv 11 (by omega)
  have v12 := hv 12 (by omega)
  have v13 := hv 13 (by omega)
  have v14 := hv 14 (by omega)
  have v15 := hv 15 (by omega)
  have v16 := hv 16 (by omega)
  have v17 := hv 17 (by omega)
  have v18 := hv 18 (by omega)
  have v19 := hv 19 (by omega)
  simp only [l0HalfVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  have t0 := hT 0 (by omega)
  have t1 := hT 1 (by omega)
  have t2 := hT 2 (by omega)
  have t3 := hT 3 (by omega)
  have t4 := hT 4 (by omega)
  have t5 := hT 5 (by omega)
  have t6 := hT 6 (by omega)
  have t7 := hT 7 (by omega)
  have t8 := hT 8 (by omega)
  have t9 := hT 9 (by omega)
  have t10 := hT 10 (by omega)
  have t11 := hT 11 (by omega)
  simp only [l0HalfVals, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  simp only [l0HalfW, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, holds_mul,
    osLd, osCst, osAdd, osMul, hS, h0, h1, h2, h3, h4, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, true_and]
  exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩

/-! ## The weights -/

/-- `l0TabA` is atoms. -/
theorem l0TabA_atoms : AllAtoms l0TabA := by
  unfold l0TabA l0HalfW
  refine allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append ?_
    (allAtoms_map_flatten fun _ _ ↦ conjT_atoms _ _ _)) ?_) ?_) ?_
  · exact fun s hs ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩
  all_goals ((repeat' apply allAtoms_cons); exact allAtoms_nil)

/-- Six challenges, one by one. -/
theorem six_eq {alphas : List E} (h : alphas.length = 6) :
    alphas = [alphas.getD 0 0, alphas.getD 1 0, alphas.getD 2 0, alphas.getD 3 0, alphas.getD 4 0,
      alphas.getD 5 0] := by
  match alphas, h with
  | [_, _, _, _, _, _], _ => rfl

/-- `l0Weights` of six challenges, its two halves at their points. -/
theorem l0Weights_six {alphas : List E} (h : alphas.length = 6) :
    l0Weights alphas = l0Half (cellWeight (alphas.getD 0 0)) [alphas.getD 0 0, alphas.getD 1 0, alphas.getD 2 0,
        alphas.getD 3 0, alphas.getD 4 0, alphas.getD 5 0] ++
      l0Half (cellConjWeight (unconjK (alphas.getD 0 0))) [unconjK (alphas.getD 0 0), unconjK (alphas.getD 1 0),
        unconjK (alphas.getD 2 0), unconjK (alphas.getD 3 0), unconjK (alphas.getD 4 0),
        unconjK (alphas.getD 5 0)] := by
  conv_lhs => rw [six_eq h]
  rfl

/-- The weights from their halves. -/
theorem weightsAt_of_halves {T : E} {alphas : List E} (h : alphas.length = 6)
    (h0 : ∀ i < 12, LoadHolds rd T (0 + i) ((l0Half (cellWeight (alphas.getD 0 0)) [alphas.getD 0 0,
      alphas.getD 1 0, alphas.getD 2 0, alphas.getD 3 0, alphas.getD 4 0, alphas.getD 5 0]).getD i 0))
    (h1 : ∀ i < 12, LoadHolds rd T (12 + i) ((l0Half (cellConjWeight (unconjK (alphas.getD 0 0)))
      [unconjK (alphas.getD 0 0), unconjK (alphas.getD 1 0), unconjK (alphas.getD 2 0), unconjK (alphas.getD 3 0),
        unconjK (alphas.getD 4 0), unconjK (alphas.getD 5 0)]).getD i 0)) :
    WordsAt rd T (l0Weights alphas) := by
  intro i hi
  rw [length_l0Weights h] at hi
  rw [l0Weights_six h]
  by_cases hl : i < 12
  · rw [List.getD_append _ _ _ _ (by rw [length_l0Half _ rfl]; exact hl)]
    simpa using h0 i hl
  · rw [List.getD_append_right _ _ _ _ (by rw [length_l0Half _ rfl]; omega), length_l0Half _ rfl]
    have := h1 (i - 12) (by omega)
    rwa [show 12 + (i - 12) = i by omega] at this

/-- The atoms of a block that holds. -/
theorem allOk_atom {ss : List Stmt} (hA : AllOk C rd σ ss) (a : Atom) (h : Stmt.atom a ∈ ss) : a.Holds rd σ :=
  (stmtOk_atom (C := C) a).mp (hA _ h)

/-- **`level0_weights`**: at the six challenges at value `1`, the buffer at value `7` holds the weights of a level-0
row's cells. -/
theorem l0Tab_sound {alphas : List E} (hal : alphas.length = 6) (hR : ReadsAt rd (σ (.n 1)) alphas)
    (hA : AllOk C rd σ l0TabA) : WordsAt rd (σ (.n 7)) (l0Weights alphas) := by
  unfold l0TabA at hA
  rw [allOk_append, allOk_append, allOk_append, allOk_append] at hA
  obtain ⟨⟨⟨⟨hL, hJ⟩, hS⟩, hU⟩, hV⟩ := hA
  have hα : ∀ i < 6, σ (.n (8 + i)) = alphas.getD i 0 := fun i hi ↦ by
    have h := allOk_atom hL (.load (.n (8 + i)) (.n 1) i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique h (hR i (by omega))
  have hβ : ∀ i < 6, σ (.n (14 + 14 * i + 13)) = unconjK (alphas.getD i 0) := fun i hi ↦ by
    have h := conj_value (rd := rd) (σ := σ) (v := 8 + i) (k := 14 + 14 * i) (c := word 0 1 1) fun a ha ↦
      allOk_atom hJ a (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ha⟩)
    rw [h, hα i hi]
    exact unconjK_eq _
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, holds_add, holds_mul, osCst, osAdd,
    osMul] at hS
  obtain ⟨c0, c1, m0, a0, c2, c3, m1, a1⟩ := hS
  have b0 := hβ 0 (by omega)
  have α0 := hα 0 (by omega)
  refine weightsAt_of_halves hal (l0HalfW_sound hU ?_ (hα 1 (by omega)) (hα 2 (by omega)) (hα 3 (by omega))
    (hα 4 (by omega)) (hα 5 (by omega))) (l0HalfW_sound hV ?_ (hβ 1 (by omega)) (hβ 2 (by omega))
    (hβ 3 (by omega)) (hβ 4 (by omega)) (hβ 5 (by omega)))
  · rw [a0, m0, c0, c1, α0]; rfl
  · rw [a1, m1, c2, c3, b0]; rfl

/-! ## The honest values -/

/-- The values `conjugate(x, c)` takes (`conjT`). -/
def conjVals (x c : E) : List E :=
  let a := ofK (x.limb 0)
  let b := ofK (x.limb 1)
  let i := word 1 0 1
  let t := ((x + a) * i + b) * i
  [a, b, x + a, i, (x + a) * i, (x + a) * i + b, i, t, c, c, c * t, b + c * t, c * (b + c * t),
    a + c * (b + c * t)]

/-- `conjugate`'s last value. -/
theorem conjVals_last (x : E) : (conjVals x (word 0 1 1)).getD 13 0 = unconjK x := by
  have h : ((x + ofK (x.limb 0)) * word 1 0 1 + ofK (x.limb 1)) * word 1 0 1 = ofK (x.limb 2) := by
    rw [word_y_inv]; exact limbs_top x
  show ofK (x.limb 0) + word 0 1 1 * (ofK (x.limb 1) + word 0 1 1 *
    (((x + ofK (x.limb 0)) * word 1 0 1 + ofK (x.limb 1)) * word 1 0 1)) = _
  rw [h]
  exact unconjK_eq x

/-- **`conjugate`, honestly.** -/
theorem conjT_complete {v k : ℕ} {c x : E} (hx : σ (.n v) = x)
    (hv : ∀ j < 14, σ (.n (k + j)) = (conjVals x c).getD j 0) : AllOk C rd σ (conjT v k c) := by
  have v0 := hv 0 (by omega)
  rw [Nat.add_zero] at v0
  have ht : ((x + ofK (x.limb 0)) * word 1 0 1 + ofK (x.limb 1)) * word 1 0 1 = ofK (x.limb 2) := by
    rw [word_y_inv]; exact limbs_top x
  have h7 : IsInK (σ (.n (k + 7))) := by
    rw [hv 7 (by omega)]
    show IsInK (((x + ofK (x.limb 0)) * word 1 0 1 + ofK (x.limb 1)) * word 1 0 1)
    rw [ht]; exact ofK_isInK _
  have h0 : IsInK (σ (.n k)) := by rw [v0]; exact ofK_isInK _
  have h1 : IsInK (σ (.n (k + 1))) := by rw [hv 1 (by omega)]; exact ofK_isInK _
  have hk : ∀ a b : V, IsInK (σ a) → IsInK (σ b) → StmtOk C rd σ (.atom (.assertInK a b)) := fun _ _ h h' ↦ ⟨h, h'⟩
  have hh : ∀ h : Hint, StmtOk C rd σ (.atom (.hint h)) := fun _ ↦ trivial
  simp only [conjT, allOk_cons, allOk_nil, and_true]
  refine ⟨hh _, ?_, ?_, ?_, ?_, ?_, ?_, hk _ _ h0 h1, hk _ _ h7 h7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [stmtOk_atom, holds_const, holds_add, holds_mul]
  · rw [hx, v0, hv 2 (by omega)]; rfl
  · rw [hv 3 (by omega)]; rfl
  · rw [hv 4 (by omega), hv 2 (by omega), hv 3 (by omega)]; rfl
  · rw [hv 5 (by omega), hv 4 (by omega), hv 1 (by omega)]; rfl
  · rw [hv 6 (by omega)]; rfl
  · rw [hv 7 (by omega), hv 5 (by omega), hv 6 (by omega)]; rfl
  · rw [hv 8 (by omega)]; rfl
  · rw [hv 9 (by omega)]; rfl
  · rw [hv 10 (by omega), hv 9 (by omega), hv 7 (by omega)]; rfl
  · rw [hv 11 (by omega), hv 1 (by omega), hv 10 (by omega)]; rfl
  · rw [hv 12 (by omega), hv 8 (by omega), hv 11 (by omega)]; rfl
  · rw [hv 13 (by omega), v0, hv 12 (by omega)]; rfl

/-- The values of the two halves' factors, from `98`, at the first challenge `α` and its conjugate `β`. -/
def l0SeedVals (α β : E) : List E :=
  [word 1 1, word 0 0 1, word 0 0 1 * α, word 1 1 + word 0 0 1 * α, word 1 1 1, word 1 1, word 1 1 * β,
    word 1 1 1 + word 1 1 * β]

/-- The values `l0TabA` takes, from `8`, at the honest challenges `al`. -/
def l0TabVals (al : List E) : List E :=
  let a := fun i ↦ al.getD i 0
  let b := fun i ↦ unconjK (al.getD i 0)
  (List.range 6).map a ++ ((List.range 6).flatMap (fun i ↦ conjVals (a i) (word 0 1 1)) ++
    (l0SeedVals (a 0) (b 0) ++ (l0HalfVals (cellWeight (a 0)) (a 1) (a 2) (a 3) (a 4) (a 5) ++
      l0HalfVals (cellConjWeight (b 0)) (b 1) (b 2) (b 3) (b 4) (b 5))))

/-- Entry `j` of block `i` of `n` blocks of `m` entries. -/
theorem getD_flatMap_blocks {f : ℕ → List E} {m : ℕ} (hf : ∀ i, (f i).length = m) :
    ∀ (n i j : ℕ), i < n → j < m → ((List.range n).flatMap f).getD (m * i + j) 0 = (f i).getD j 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, j, hi, hj => by
    have hl : ∀ k, ((List.range k).flatMap f).length = m * k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hf]; ring
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have : m * i + j < m * n := by
        have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at this; omega
      rw [List.getD_append _ _ _ _ (by rw [hl]; exact this), getD_flatMap_blocks hf n i j hi hj]
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

theorem conjVals_length (x c : E) : (conjVals x c).length = 14 := by simp [conjVals]

theorem l0HalfVals_length (s a b c d e : E) : (l0HalfVals s a b c d e).length = 20 := by simp [l0HalfVals]

theorem l0SeedVals_length (α β : E) : (l0SeedVals α β).length = 8 := by simp [l0SeedVals]

theorem l0ConjVals_length (al : List E) :
    ((List.range 6).flatMap fun i ↦ conjVals (al.getD i 0) (word 0 1 1)).length = 84 := by
  simp [List.range_succ, conjVals_length]

theorem l0TabVals_length (al : List E) : (l0TabVals al).length = 138 := by
  simp only [l0TabVals, List.length_append, l0ConjVals_length, l0SeedVals_length, l0HalfVals_length,
    List.length_map, List.length_range]

/-- **`level0_weights`, honestly**: at its values, the challenges at value `1` and the weights at value `7`. -/
theorem l0TabA_complete {al : List E} (hal : al.length = 6) (hR : ReadsAt rd (σ (.n 1)) al)
    (hT : WordsAt rd (σ (.n 7)) (l0Weights al))
    (hv : ∀ j < 138, σ (.n (8 + j)) = (l0TabVals al).getD j 0) : AllOk C rd σ l0TabA := by
  have hJl := l0ConjVals_length al
  -- the values from `14`, past the challenges
  have hv' : ∀ j < 132, σ (.n (14 + j)) = ((List.range 6).flatMap (fun i ↦ conjVals (al.getD i 0) (word 0 1 1)) ++
      (l0SeedVals (al.getD 0 0) (unconjK (al.getD 0 0)) ++
        (l0HalfVals (cellWeight (al.getD 0 0)) (al.getD 1 0) (al.getD 2 0) (al.getD 3 0) (al.getD 4 0)
            (al.getD 5 0) ++
          l0HalfVals (cellConjWeight (unconjK (al.getD 0 0))) (unconjK (al.getD 1 0)) (unconjK (al.getD 2 0))
            (unconjK (al.getD 3 0)) (unconjK (al.getD 4 0)) (unconjK (al.getD 5 0))))).getD j 0 := fun j hj ↦ by
    rw [show 14 + j = 8 + (6 + j) by ring, hv _ (by omega), l0TabVals,
      List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
  have hα : ∀ i < 6, σ (.n (8 + i)) = al.getD i 0 := fun i hi ↦ by
    rw [hv i (by omega), l0TabVals, List.getD_append _ _ _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hJ : ∀ i < 6, ∀ j < 14, σ (.n (14 + 14 * i + j)) = (conjVals (al.getD i 0) (word 0 1 1)).getD j 0 :=
    fun i hi j hj ↦ by
      rw [show 14 + 14 * i + j = 14 + (14 * i + j) by ring, hv' _ (by omega),
        List.getD_append _ _ _ _ (by rw [hJl]; omega)]
      exact getD_flatMap_blocks (fun i ↦ conjVals_length _ _) 6 i j hi hj
  have hβ : ∀ i < 6, σ (.n (14 + 14 * i + 13)) = unconjK (al.getD i 0) := fun i hi ↦
    (hJ i hi 13 (by omega)).trans (conjVals_last _)
  have hSd : ∀ j < 8, σ (.n (98 + j)) = (l0SeedVals (al.getD 0 0) (unconjK (al.getD 0 0))).getD j 0 := fun j hj ↦ by
    rw [show 98 + j = 14 + (84 + j) by ring, hv' _ (by omega), List.getD_append_right _ _ _ _ (by rw [hJl]; omega),
      hJl, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by rw [l0SeedVals_length]; exact hj)]
  have hU : ∀ j < 20, σ (.n (106 + j)) = (l0HalfVals (cellWeight (al.getD 0 0)) (al.getD 1 0) (al.getD 2 0)
      (al.getD 3 0) (al.getD 4 0) (al.getD 5 0)).getD j 0 := fun j hj ↦ by
    rw [show 106 + j = 14 + (84 + (8 + j)) by ring, hv' _ (by omega),
      List.getD_append_right _ _ _ _ (by rw [hJl]; omega), hJl, Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by rw [l0SeedVals_length]; omega), l0SeedVals_length, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [l0HalfVals_length]; exact hj)]
  have hV : ∀ j < 20, σ (.n (126 + j)) = (l0HalfVals (cellConjWeight (unconjK (al.getD 0 0)))
      (unconjK (al.getD 1 0)) (unconjK (al.getD 2 0)) (unconjK (al.getD 3 0)) (unconjK (al.getD 4 0))
      (unconjK (al.getD 5 0))).getD j 0 := fun j hj ↦ by
    rw [show 126 + j = 14 + (84 + (8 + (20 + j))) by ring, hv' _ (by omega),
      List.getD_append_right _ _ _ _ (by rw [hJl]; omega), hJl, Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by rw [l0SeedVals_length]; omega), l0SeedVals_length, Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by rw [l0HalfVals_length]; omega), l0HalfVals_length, Nat.add_sub_cancel_left]
  have hw := l0Weights_six hal
  have hl := length_l0Weights hal
  unfold l0TabA
  rw [allOk_append, allOk_append, allOk_append, allOk_append]
  refine ⟨⟨⟨⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi := List.mem_range.mp hi
    rw [osLd, stmtOk_atom, holds_load, hα i hi, List.getD_eq_getElem _ _ (by omega)]
    exact hR i (by omega)
  · obtain ⟨l, hl, hs⟩ := List.mem_flatten.mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi := List.mem_range.mp hi
    exact conjT_complete (hα i hi) (hJ i hi) s hs
  · have b0 := hβ 0 (by omega)
    have a0 := hα 0 (by omega)
    have s0 := hSd 0 (by omega)
    have s1 := hSd 1 (by omega)
    have s2 := hSd 2 (by omega)
    have s3 := hSd 3 (by omega)
    have s4 := hSd 4 (by omega)
    have s5 := hSd 5 (by omega)
    have s6 := hSd 6 (by omega)
    have s7 := hSd 7 (by omega)
    simp only [l0SeedVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.mul_zero, Nat.reduceAdd]
      at s0 s1 s2 s3 s4 s5 s6 s7 b0 a0
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, holds_add, holds_mul, osCst, osAdd, osMul,
      s0, s1, s2, s3, s4, s5, s6, s7, b0, a0]
  · refine l0HalfW_complete (x := al.getD 0 0) (hSd 3 (by omega)) (hα 1 (by omega)) (hα 2 (by omega)) (hα 3 (by omega))
      (hα 4 (by omega)) (hα 5 (by omega)) hU fun i hi ↦ ?_
    have h := hT i (by omega)
    rw [hw, List.getD_append _ _ _ _ (by rw [length_l0Half _ rfl]; exact hi)] at h
    rwa [Nat.zero_add]
  · refine l0HalfW_complete (x := unconjK (al.getD 0 0)) (hSd 7 (by omega)) (hβ 1 (by omega)) (hβ 2 (by omega))
      (hβ 3 (by omega)) (hβ 4 (by omega)) (hβ 5 (by omega)) hV fun i hi ↦ ?_
    have h := hT (12 + i) (by omega)
    rwa [hw, List.getD_append_right _ _ _ _ (by rw [length_l0Half _ rfl]; omega), length_l0Half _ rfl,
      Nat.add_sub_cancel_left] at h

end
end LeanVM.Guest.B1.Whir
