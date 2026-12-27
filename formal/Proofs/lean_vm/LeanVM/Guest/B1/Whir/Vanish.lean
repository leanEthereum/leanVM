/-
  LeanVM.Guest.B1.Whir.Vanish

  The vanishing tables `VANISH_BY_COLS`, `VANISH_INVS_BY_COLS` are the subspace roots and their
  inverses, at every level of every candidate, and the final polynomial's normalizers are
  `hsNorm`'s.
-/

module

public import LeanVM.Guest.B1.Whir.VanishCert
import LeanVM.ToMathlib.List
import Common.FieldLaws
public import LeanVM.Guest.B1.Whir.Config
public import LeanVM.Guest.B1.Whir.Template
public import LeanVM.Guest.B1.Opening.NovelEval
public import Spec.Verifier.Whir

/-!
# The vanishing tables

A level of message log `μ` reads `μ + 1` entries of each table from its offset `vanish`
(`open_stacked`, `residual_query`, `opening_query`): `VANISH_BY_COLS[vanish + i]` is root `i` of
`subspaceRoots μ` (the normalizers `W_i(β_i)`, `whir.rs`) and `VANISH_INVS_BY_COLS` its
inverse.

* `subspaceRoots_cert`: `subspaceRoots μ` is `1` then the first `μ` certified roots
  (`subspaceRootsAux_prefix`: the roots of fewer coordinates are a prefix);
* `vanishOk vo n`: the `n` entries from `vo` of both tables are the certified roots and inverses;
* `vanish_val`, `vanish_inv`: what `vanishOk vo (μ + 1)` gives about `subspaceRoots μ`;
* `vanish_all`: `vanishOk` at every level of every candidate, decided by the kernel;
* `vanish_cols`: `vanishOk` at every count of columns up to `26`, decided by the kernel;
* `ofBits_hsScale_norm`: where the tables hold the roots, `hsScale v bits c init` (`Template.lean`,
  `init` times `VANISH_INVS_BY_COLS[v + i]` over the set bits `i < bits` of `c`) is
  `init · hsNorm μ bits c`;
* `hsScale_final` (`osHsFinal`): the final polynomial's normalizer is `hsNorm yrLog yrLog c`, the
  final level's tables decided by the kernel (`hsFin_all`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The roots of fewer coordinates are a prefix. -/
theorem subspaceRootsAux_prefix : ∀ (n N : ℕ) (last : K) (layer : List K), n ≤ N →
    N ≤ layer.length → subspaceRootsAux n last (layer.take n) = (subspaceRootsAux N last layer).take n
  | 0, _, _, _, _, _ => by simp [subspaceRootsAux]
  | n + 1, N + 1, last, a :: layer, h1, h2 => by
    simp only [List.take_succ_cons, subspaceRootsAux, List.map_cons]
    congr 1
    rw [List.map_take]
    exact subspaceRootsAux_prefix n N _ _ (by omega) (by simp at h2 ⊢; omega)
  | n + 1, 0, _, _, h1, _ => absurd h1 (by omega)
  | n + 1, N + 1, _, [], _, h2 => absurd h2 (by simp)

/-- The certified layers compute the certified roots. -/
theorem subspaceRootsAux_cert : ∀ (n k : ℕ), k + n ≤ 26 →
    subspaceRootsAux n (lastOf k) (layerK k) = (rootK.drop k).take n
  | 0, _, _ => by simp [subspaceRootsAux]
  | n + 1, k, h => by
    have hs : stepOk k = true := step_all k (by omega)
    simp only [stepOk, beq_iff_eq] at hs
    rw [subspaceRootsAux, hs]
    simp only
    have hl : lastOf (k + 1) = rootK.getD k 0 := by simp [lastOf]
    rw [← hl, subspaceRootsAux_cert n (k + 1) (by omega)]
    have hlt : k < rootK.length := by rw [rootK_length]; omega
    rw [hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.drop_eq_getElem_cons hlt, List.take_succ_cons]

/-- **The subspace roots of `μ ≤ 26` coordinates are the certified ones.** -/
theorem subspaceRoots_cert {μ : ℕ} (h : μ ≤ 26) : subspaceRoots μ = (1 :: rootK).take (μ + 1) := by
  have e : (List.range μ).map (fun i ↦ K.ofBits (2 ^ (i + 1))) = (layerK 0).take μ := by
    rw [layerK_zero, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rw [subspaceRoots, e, subspaceRootsAux_prefix μ 26 _ _ h (by rw [layerK_zero]; simp),
    show (1 : K) = lastOf 0 from rfl, subspaceRootsAux_cert 26 0 (by omega), List.drop_zero,
    List.take_take, Nat.min_eq_left h, List.take_succ_cons]

/-- A level's vanishing tables: the `n` entries from `vo` of each are the certified roots (`1`
first) and their inverses. -/
def vanishOk (vo n : ℕ) : Bool :=
  decide (n ≤ 27) && decide (vo + n ≤ Data.arr_VANISH_BY_COLS.length) &&
  decide (vo + n ≤ Data.arr_VANISH_INVS_BY_COLS.length) &&
  ((Data.arr_VANISH_BY_COLS.drop vo).take n).map (fun e ↦ K.ofBits e.1) == (1 :: rootK).take n &&
  ((Data.arr_VANISH_INVS_BY_COLS.drop vo).take n).map (fun e ↦ K.ofBits e.1) == (1 :: invK).take n

/-- A run of a table, read entry by entry (`lig`) or at once. -/
theorem lig_run (a : List (ℕ × ℕ × ℕ)) {vo n : ℕ} (h : vo + n ≤ a.length) :
    ((List.range n).map fun t ↦ K.ofBits (lig a (vo + t))) =
      ((a.drop vo).take n).map (fun e ↦ K.ofBits e.1) := by
  apply List.ext_getElem (by simp; omega)
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, lig_eq,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show vo + t < a.length by simp at h1; omega),
    Option.getD_some]

theorem getD_take_lt {l : List K} {n t : ℕ} (h : t < n) : (l.take n).getD t 0 = l.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The values are the roots**: entry `vo + t`, `t ≤ μ`, is root `t` of `subspaceRoots μ`. -/
theorem vanish_val {vo μ : ℕ} (h : vanishOk vo (μ + 1) = true) :
    ∀ t ≤ μ, K.ofBits (vanishVal (vo + t)) = (subspaceRoots μ).getD t 0 := by
  intro t ht
  simp only [vanishOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hv⟩, -⟩, h1⟩, -⟩ := h
  rw [← lig_run _ hv] at h1
  have e1 := congrArg (fun l ↦ List.getD l t 0) h1
  simp only [List.getD_map_range _ (show t < μ + 1 by omega), getD_take_lt (show t < μ + 1 by omega)] at e1
  rw [vanishVal, e1, subspaceRoots_cert (by omega), getD_take_lt (by omega)]

/-- **The inverses are the roots' inverses.** -/
theorem vanish_inv {vo μ : ℕ} (h : vanishOk vo (μ + 1) = true) :
    ∀ t ≤ μ, K.ofBits (vanishInv (vo + t)) = ((subspaceRoots μ).getD t 0)⁻¹ := by
  intro t ht
  simp only [vanishOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, -⟩, hi⟩, -⟩, h2⟩ := h
  rw [← lig_run _ hi] at h2
  have e2 := congrArg (fun l ↦ List.getD l t 0) h2
  simp only [List.getD_map_range _ (show t < μ + 1 by omega), getD_take_lt (show t < μ + 1 by omega)] at e2
  rw [vanishInv, e2, subspaceRoots_cert (by omega), getD_take_lt (by omega)]
  rcases t with _ | s
  · simp
  · simp only [List.getD_cons_succ]
    have hs : invK.getD s 0 * rootK.getD s 0 = 1 := by
      have := inv_all s (by omega)
      simpa [invOk] using this
    exact eq_inv_of_mul_eq_one_left hs

/-- **Every level's vanishing tables**, `μ + 1` entries from its offset. -/
theorem vanish_all : ∀ m < ligNSizes, ∀ l < osNLevels m,
    vanishOk (osLvR m 0 l).vanish ((osLvR m 0 l).logCols + 1) = true := by
  decide +kernel

/-- **Every level's vanishing tables at every rate**: the rate does not change them. -/
theorem vanish_allR {m ri l : ℕ} (hm : m < ligNSizes) (hl : l < osNLevels m) :
    vanishOk (osLvR m ri l).vanish ((osLvR m ri l).logCols + 1) = true :=
  vanish_all m hm l hl

/-- **The vanishing tables of every count of columns**: the `μ + 1` entries from `μ(μ + 1)/2` are
the roots of `μ ≤ 26` coordinates and their inverses, whatever level reads them. -/
theorem vanish_cols : ∀ mu ≤ 26, vanishOk (mu * (mu + 1) / 2) (mu + 1) = true := by
  decide +kernel

/-! ## The final polynomial's normalizers -/

theorem ofBits_hsScale (v c init : ℕ) : ∀ bits : ℕ,
    K.ofBits (hsScale v bits c init) = K.ofBits init *
      ∏ i ∈ Finset.range bits, if c.testBit i then K.ofBits (vanishInv (v + i)) else 1
  | 0 => by simp [hsScale]
  | b + 1 => by
    have ih := ofBits_hsScale v c init b
    unfold hsScale at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.prod_range_succ]
    split
    · rw [ofBits_mulN, ih]; ring
    · rw [ih, mul_one]

/-- **A normalizer's value**, where the tables hold the roots. -/
theorem ofBits_hsScale_norm {v mu bits c init : ℕ} (hv : vanishOk v (mu + 1) = true)
    (hb : bits ≤ mu + 1) : K.ofBits (hsScale v bits c init) = K.ofBits init * hsNorm mu bits c := by
  rw [ofBits_hsScale, hsNorm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [vanish_inv hv i (by have := Finset.mem_range.1 hi; omega)]

/-- The final level's row. -/
abbrev osLvFin (m : ℕ) : OsLv := osLv m (osCfg m).yrLevel

/-- **The final level's tables hold `yrLog + 1` roots**, at every candidate. -/
theorem hsFin_all : ∀ m < ligNSizes, vanishOk (osLvFin m).vanish ((osCfg m).yrLog + 1) = true := by
  decide +kernel

/-- **The final polynomial's normalizer** (`osHsFinal`): `hsNorm yrLog yrLog c`. -/
theorem hsScale_final {m : ℕ} (hm : m < ligNSizes) (c : ℕ) :
    K.ofBits (hsScale (osLvFin m).vanish (osCfg m).yrLog c 1) = hsNorm (osCfg m).yrLog (osCfg m).yrLog c := by
  rw [ofBits_hsScale_norm (hsFin_all m hm) (Nat.le_succ _), show K.ofBits 1 = 1 from rfl, one_mul]

end
end LeanVM.Guest.B1.Whir
