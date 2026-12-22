module

public import Spec.Prover.Mle
public import Common.FieldLaws
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The factored equality table

`build_eq_split_ext(point)` (`crates/prover/pcs/src/ring_switch.rs`) builds the equality table of a
point as two factors, `eq(point, y) = eq_lo[y mod 2^n_lo]·eq_hi[y / 2^n_lo]`, the low factor on the
first `n_lo = split_n_lo(|point|)` coordinates. `eqTable_getD_append` proves the factorization for
the specification's `eqTable` (`eq_table_serial`), at any split.
-/

@[expose] public section

namespace ProverAsm.Model.RingSwitch

open LeanVM.Parameters LeanVM.Prover

/-- `n.clamp(lo, hi)`: `lo` below it, `hi` above it. -/
def clampNat (n lo hi : Nat) : Nat := if n < lo then lo else if hi < n then hi else n

/-- `split_n_lo(n)`: about half the coordinates, at least `min(4, n)`. -/
def splitNLo (n : Nat) : Nat := clampNat (n / 2) (min 4 n) n

theorem splitNLo_le (n : Nat) : splitNLo n ≤ n := by
  unfold splitNLo clampNat
  split
  · omega
  · split <;> omega

/-- `build_eq_split_ext(point)`: the equality tables of the first `split_n_lo(|point|)` coordinates
and of the rest. -/
def buildEqSplitExt (point : List E) : Array E × Array E :=
  let nLo := splitNLo point.length
  (eqTable (point.take nLo), eqTable (point.drop nLo))

/-- One coordinate's step of `eqTable`. -/
def eqStep (out : Array E) (r : E) : Array E := out.map (· * (1 + r)) ++ out.map (· * r)

theorem eqTable_eq_foldl (point : List E) : eqTable point = point.foldl eqStep #[1] := rfl

theorem size_foldl_eqStep : ∀ (point : List E) (t : Array E),
    (point.foldl eqStep t).size = t.size * 2 ^ point.length
  | [], t => by simp
  | r :: p, t => by
    rw [List.foldl_cons, size_foldl_eqStep p, List.length_cons, eqStep, Array.size_append,
      Array.size_map, Array.size_map, pow_succ]
    ring

theorem size_eqTable (point : List E) : (eqTable point).size = 2 ^ point.length := by
  rw [eqTable_eq_foldl, size_foldl_eqStep, List.size_toArray, List.length_singleton, one_mul]

/-- Entry `x` of a step: entry `x mod n` times `1 + r` in the low half, `r` in the high. -/
theorem getD_eqStep (t : Array E) (r : E) {x : Nat} (hx : x < 2 * t.size) :
    (eqStep t r).getD x 0 = t.getD (x % t.size) 0 * (eqStep #[1] r).getD (x / t.size) 0 := by
  have ht : 0 < t.size := by omega
  unfold eqStep
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hlo : x < t.size
  · rw [Array.getElem?_append_left (by simpa using hlo), Nat.mod_eq_of_lt hlo,
      Nat.div_eq_of_lt hlo]
    simp [Array.getElem?_map, Array.getElem?_eq_getElem hlo, one_mul]
  · have hx' : x - t.size < t.size := by omega
    have hmod : x % t.size = x - t.size := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hx']
    have hdiv : x / t.size = 1 := by
      rw [Nat.div_eq_iff ht]; constructor <;> omega
    rw [Array.getElem?_append_right (by simpa using hlo), hmod, hdiv]
    simp [Array.getElem?_map, Array.getElem?_eq_getElem hx', one_mul]

/-- The fold of a point from a table `t`: entry `y` is entry `y mod |t|` of `t` times entry
`y / |t|` of the point's own table. -/
theorem getD_foldl_eqStep : ∀ (point : List E) (t : Array E), 0 < t.size →
    ∀ y < t.size * 2 ^ point.length,
      (point.foldl eqStep t).getD y 0 = t.getD (y % t.size) 0 * (eqTable point).getD (y / t.size) 0
  | [], t, ht, y, hy => by
    have : y / t.size = 0 := Nat.div_eq_of_lt (by simpa using hy)
    rw [List.foldl_nil, this, Nat.mod_eq_of_lt (by simpa using hy)]
    simp [eqTable]
  | r :: p, t, ht, y, hy => by
    have hs : (eqStep t r).size = 2 * t.size := by
      simp [eqStep, Array.size_append]; ring
    have h1 : (eqStep #[1] r).size = 2 := by simp [eqStep]
    rw [List.length_cons, pow_succ] at hy
    have hy2 : y < (eqStep t r).size * 2 ^ p.length := by rw [hs]; nlinarith
    have hq : y / t.size < (eqStep #[1] r).size * 2 ^ p.length := by
      rw [h1, Nat.div_lt_iff_lt_mul ht]
      calc y < t.size * (2 ^ p.length * 2) := hy
        _ = 2 * 2 ^ p.length * t.size := by ring
    have hr : (eqTable (r :: p)).getD (y / t.size) 0 =
        (eqStep #[1] r).getD (y / t.size % 2) 0 * (eqTable p).getD (y / t.size / 2) 0 := by
      show (p.foldl eqStep (eqStep #[1] r)).getD _ 0 = _
      rw [getD_foldl_eqStep p _ (by rw [h1]; omega) _ hq, h1]
    rw [List.foldl_cons, getD_foldl_eqStep p _ (by omega) y hy2, hr, hs,
      getD_eqStep t r (by have := Nat.mod_lt y (show 0 < 2 * t.size by omega); omega),
      Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), show 2 * t.size = t.size * 2 from mul_comm _ _,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
    ring

/-- **The equality table factors**: entry `y` of `eq(a ++ b)` is entry `y mod 2^|a|` of `eq(a)` times
entry `y / 2^|a|` of `eq(b)`. -/
theorem eqTable_getD_append (a b : List E) {y : Nat} (hy : y < 2 ^ (a.length + b.length)) :
    (eqTable (a ++ b)).getD y 0 =
      (eqTable a).getD (y % 2 ^ a.length) 0 * (eqTable b).getD (y / 2 ^ a.length) 0 := by
  rw [eqTable_eq_foldl, List.foldl_append, ← eqTable_eq_foldl, getD_foldl_eqStep b _ (by
    rw [size_eqTable]; exact Nat.two_pow_pos _) y (by rw [size_eqTable, ← pow_add]; exact hy),
    size_eqTable]

/-- **`build_eq_split_ext`'s factors** give the point's equality table. -/
theorem buildEqSplitExt_getD (point : List E) {y : Nat} (hy : y < 2 ^ point.length) :
    (eqTable point).getD y 0 =
      (buildEqSplitExt point).1.getD (y % (buildEqSplitExt point).1.size) 0 *
        (buildEqSplitExt point).2.getD (y / (buildEqSplitExt point).1.size) 0 := by
  have hle := splitNLo_le point.length
  have hlen : (point.take (splitNLo point.length)).length = splitNLo point.length := by
    rw [List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop (splitNLo point.length) point]
  rw [eqTable_getD_append _ _ (by rw [List.length_take, List.length_drop]; simpa [hle] using hy)]
  simp only [buildEqSplitExt, size_eqTable, hlen]

end ProverAsm.Model.RingSwitch

end
