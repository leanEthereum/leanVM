module

public import LeanCircuitFormal.Protocol.Arith
public import LeanVM.Protocol.EndToEnd.Front.LayoutStack
public import LeanVM.Protocol.Keccak.Candidate

/-!
# Circuit stack layout, witness extraction, and honest stack construction

Connects `CircuitLayout` (`Spec/VerifierLayout.lean`) and a committed stack `q : Column layout.stackLog`
to the circuit relation `Satisfied` (`Spec/Circuit.lean`):

* `stackOffsets_facts`, `stackOffsets_sum_le`: alignment, bounds, and disjointness of `stackOffsets`;
* `stackClaim_placement_iff`: a `StackClaim` at `p.stackPoint pt μ` holds of `q` iff the hypercube
  MLE of `readSlice p q` at `pt` equals `v`;
* `tableCol`: every column of every table of a `Verifier.Circuit` read from a stack `q` (committed
  and `keccakIn` from `q`, `structure` from `vStructureEval`, `keccakOut` from the second 12 rounds
  of the committed middle state in `q_keccak`);
* `CircuitStackGood`: constraints hold, `KeccakGkr.RegionValid` holds on `q_keccak`, and active bus
  multisets balance;
* `witnessOfStack` and `satisfied_of_stackGood`: any good stack yields a witness satisfying
  `Satisfied c publicInput w`.
-/

@[expose] public section

namespace LeanCircuitFormal.Protocol

open LeanCircuitFormal LeanCircuitFormal.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Finset

/-! ## `stackOffsets` alignment, bounds, and disjointness -/

private theorem two_pow_dvd_sum_of_ge : ∀ (w : ℕ → ℕ) (l : List ℕ) (s : ℕ),
    (∀ i ∈ l, s ≤ w i) → 2 ^ s ∣ (l.map fun i ↦ 2 ^ w i).sum
  | _, [], _, _ => dvd_zero _
  | w, a :: l, s, h => by
    rw [List.map_cons, List.sum_cons]
    exact dvd_add (Nat.pow_dvd_pow 2 (h a List.mem_cons_self))
      (two_pow_dvd_sum_of_ge w l s fun i hi ↦ h i (List.mem_cons_of_mem _ hi))

private theorem sum_take_add_le_sum : ∀ (f : ℕ → ℕ) (l : List ℕ) (k : ℕ) (hk : k < l.length),
    ((l.take k).map f).sum + f l[k] ≤ (l.map f).sum
  | _, [], _, hk => by simp at hk
  | f, a :: l, 0, _ => by simp
  | f, a :: l, k + 1, hk => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    have ih := sum_take_add_le_sum f l k (by simpa using hk)
    omega

private theorem sum_take_lt_of_lt : ∀ (f : ℕ → ℕ) (l : List ℕ) (k₁ k₂ : ℕ)
    (h12 : k₁ < k₂) (h2 : k₂ < l.length),
    ((l.take k₁).map f).sum + f l[k₁] ≤ ((l.take k₂).map f).sum
  | _, [], _, _, _, h2 => by simp at h2
  | f, a :: l, 0, k₂ + 1, _, _ => by simp
  | f, a :: l, k₁ + 1, k₂ + 1, h12, h2 => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    have ih := sum_take_lt_of_lt f l k₁ k₂ (by omega) (by simpa using h2)
    omega

theorem stackOffsets_length (sizes : List ℕ) : (stackOffsets sizes).1.length = sizes.length := by
  rw [stackOffsets_eq]
  simp [placeFold_length]

theorem stackOffsets_facts (sizes : List ℕ) :
    (∀ i (hi : i < sizes.length),
      2 ^ sizes[i] ∣ (stackOffsets sizes).1.getD i 0 ∧
      (stackOffsets sizes).1.getD i 0 + 2 ^ sizes[i] ≤ 2 ^ (stackOffsets sizes).2) ∧
    (∀ i j (hi : i < sizes.length) (hj : j < sizes.length), i ≠ j →
      (stackOffsets sizes).1.getD i 0 + 2 ^ sizes[i] ≤ (stackOffsets sizes).1.getD j 0 ∨
      (stackOffsets sizes).1.getD j 0 + 2 ^ sizes[j] ≤ (stackOffsets sizes).1.getD i 0) := by
  rw [stackOffsets_eq]
  dsimp only
  set order := (List.range sizes.length).mergeSort
    fun i j ↦ decide (sizes.getD j 0 ≤ sizes.getD i 0)
  set w : ℕ → ℕ := fun i ↦ 2 ^ sizes.getD i 0
  set placed := order.foldl (placeStep w) (List.replicate sizes.length 0, 0)
  have hperm : order.Perm (List.range sizes.length) := List.mergeSort_perm _ _
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlen : order.length = sizes.length := by rw [hperm.length_eq, List.length_range]
  have hlt_ord : ∀ i ∈ order, i < (List.replicate sizes.length 0).length := fun i hi ↦ by
    rw [List.length_replicate]
    exact List.mem_range.mp (hperm.mem_iff.mp hi)
  have hpw : order.Pairwise fun i j ↦ decide (sizes.getD j 0 ≤ sizes.getD i 0) = true := by
    refine List.pairwise_mergeSort (fun a b c h1 h2 ↦ ?_) (fun a b ↦ ?_) _
    · simp only [decide_eq_true_eq] at h1 h2 ⊢; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hidx : ∀ i < sizes.length, ∃ k, ∃ (_ : k < order.length), order[k] = i := fun i hi ↦
    List.mem_iff_getElem.mp (hperm.mem_iff.mpr (List.mem_range.mpr hi))
  have hoff_at : ∀ k (hk : k < order.length),
      placed.1.getD order[k] 0 = ((order.take k).map w).sum := fun k hk ↦ by
    have hget := placeFold_getElem? w order hnd (List.replicate sizes.length 0, 0) hlt_ord k hk
    simp only [zero_add] at hget
    rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  have htot : placed.2 = (order.map w).sum := by
    have := placeFold_snd w order (List.replicate sizes.length 0, 0)
    simpa [placed] using this
  have hclog : placed.2 ≤ 2 ^ log2Ceil placed.2 := by
    rw [log2Ceil_eq_clog]
    exact Nat.le_pow_clog (by decide) placed.2
  constructor
  · intro i hi
    obtain ⟨k, hk, hok⟩ := hidx i hi
    have hsi : sizes.getD i 0 = sizes[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hoff : placed.1.getD i 0 = ((order.take k).map w).sum := hok ▸ hoff_at k hk
    rw [hoff]
    constructor
    · refine two_pow_dvd_sum_of_ge (fun j ↦ sizes.getD j 0) (order.take k) sizes[i] fun j hj ↦ ?_
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hj
      have hk'lt : k' < k := by rw [List.length_take, min_eq_left (by omega)] at hk'; exact hk'
      rw [List.getElem_take]
      have hrel := List.pairwise_iff_getElem.mp hpw k' k (by omega) hk hk'lt
      simp only [decide_eq_true_eq, hok, hsi] at hrel
      exact hrel
    · have hle := sum_take_add_le_sum w order k hk
      have hwi : w order[k] = 2 ^ sizes[i] := by simp only [w, hok, hsi]
      rw [hwi] at hle
      omega
  · intro i j hi hj hne
    obtain ⟨ki, hki, hoki⟩ := hidx i hi
    obtain ⟨kj, hkj, hokj⟩ := hidx j hj
    have hsi : sizes.getD i 0 = sizes[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hsj : sizes.getD j 0 = sizes[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hoffi : placed.1.getD i 0 = ((order.take ki).map w).sum := hoki ▸ hoff_at ki hki
    have hoffj : placed.1.getD j 0 = ((order.take kj).map w).sum := hokj ▸ hoff_at kj hkj
    rcases lt_trichotomy ki kj with hlt | heq | hgt
    · left
      have h1 := sum_take_lt_of_lt w order ki kj hlt hkj
      have hwi : w order[ki] = 2 ^ sizes[i] := by simp only [w, hoki, hsi]
      rw [hoffi, hoffj]
      omega
    · subst heq; exact absurd (hoki.symm.trans hokj) hne
    · right
      have h1 := sum_take_lt_of_lt w order kj ki hgt hki
      have hwj : w order[kj] = 2 ^ sizes[j] := by simp only [w, hokj, hsj]
      rw [hoffi, hoffj]
      omega

theorem stackOffsets_sum_le (sizes : List ℕ) :
    (sizes.map (2 ^ ·)).sum ≤ 2 ^ (stackOffsets sizes).2 := by
  rw [stackOffsets_eq]
  dsimp only
  set order := (List.range sizes.length).mergeSort
    fun i j ↦ decide (sizes.getD j 0 ≤ sizes.getD i 0)
  have hperm : order.Perm (List.range sizes.length) := List.mergeSort_perm _ _
  have htot := placeFold_snd (fun i ↦ 2 ^ sizes.getD i 0) order (List.replicate sizes.length 0, 0)
  simp only [zero_add] at htot
  rw [htot, log2Ceil_eq_clog]
  have hsum : (order.map fun i ↦ 2 ^ sizes.getD i 0).sum = (sizes.map (2 ^ ·)).sum := by
    rw [(hperm.map _).sum_eq]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.length_map] at hi2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hsum]
  exact Nat.le_pow_clog (by decide) _

/-! ## `eqEval`, `Placement.eqAbove`, and reading a `Placement` off a stack -/

theorem eqEval_eq_prod (a b : List E) :
    eqEval a b = (List.zipWith (fun x z ↦ 1 + x + z) a b).prod := by
  suffices ∀ (acc : E) (xs : List E), xs.foldl (· * ·) acc = acc * xs.prod by
    simpa [eqEval] using this 1 (List.zipWith (fun x z ↦ 1 + x + z) a b)
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

theorem eqEval_append {a b c d : List E} (hab : a.length = c.length) :
    eqEval (a ++ b) (c ++ d) = eqEval a c * eqEval b d := by
  rw [eqEval_eq_prod, eqEval_eq_prod, eqEval_eq_prod, List.zipWith_append hab, List.prod_append]

theorem eqEval_boolPoint_left (pt : List E) (x : ℕ) :
    eqEval pt (boolPoint pt.length x) = eqAt pt x := by
  rw [eqEval_eq_prod, eqAt_prod, ← list_prod_range_eq_finset]
  apply congrArg List.prod
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.length_map, List.length_range] at hk2
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, getElem_boolPoint,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
  cases x.testBit k
  · simp [add_zero]
  · simp only [↓reduceIte]
    have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    calc 1 + pt[k] + 1 = (1 + 1) + pt[k] := by ring
      _ = pt[k] := by rw [h11, zero_add]

theorem eqEval_boolPoint_boolPoint (n a b : ℕ) :
    eqEval (boolPoint n a) (boolPoint n b) = if a % 2 ^ n = b % 2 ^ n then 1 else 0 := by
  rw [eqEval_eq_prod]
  have h1 : List.zipWith (fun x z ↦ 1 + x + z) (boolPoint n a) (boolPoint n b) =
      (List.range n).map fun k ↦ if a.testBit k = b.testBit k then (1 : E) else 0 := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk2
    simp only [List.getElem_zipWith, getElem_boolPoint, List.getElem_map, List.getElem_range]
    cases ha : a.testBit k <;> cases hb : b.testBit k
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · simp [CharTwo.add_self_eq_zero]
    · simp [CharTwo.add_self_eq_zero]
  rw [h1]
  have hprod : ∀ l : List ℕ,
      (l.map fun k ↦ if a.testBit k = b.testBit k then (1 : E) else 0).prod =
        if ∀ k ∈ l, a.testBit k = b.testBit k then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k rest ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases hk : a.testBit k = b.testBit k
      · simp [hk]
      · simp only [hk, ↓reduceIte, zero_mul, List.mem_cons, forall_eq_or_imp, false_and]
  rw [hprod]
  congr 1
  apply propext
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · rw [decide_eq_true hk, Bool.true_and, Bool.true_and, hall k (List.mem_range.mpr hk)]
    · rw [decide_eq_false hk, Bool.false_and, Bool.false_and]
  · intro heq k hk
    have hk' := List.mem_range.mp hk
    have h := congrArg (fun x ↦ x.testBit k) heq
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hk',
      Bool.true_and, Bool.true_and] at h
    exact h

theorem eqEval_comm (a b : List E) : eqEval a b = eqEval b a := by
  rw [eqEval_eq_prod, eqEval_eq_prod]
  apply congrArg List.prod
  apply List.ext_getElem (by simp [min_comm])
  intro k hk1 hk2
  simp only [List.getElem_zipWith]
  ring

/-- Reading a slice of `2 ^ p.variableCount` cells from stack `q` starting at `p.index`. -/
def readSlice {μ : ℕ} (p : Placement) (q : Column μ) (z : ℕ) : K :=
  q.values.getD (p.index + z) 0

/-- A `Placement` is valid inside a stack of log-height `μ`: aligned to `2 ^ v` and fitting inside
`2 ^ μ`. -/
structure ValidPlacement (p : Placement) (μ : ℕ) : Prop where
  v_le : p.variableCount ≤ μ
  aligned : 2 ^ p.variableCount ∣ p.index
  fits : p.index + 2 ^ p.variableCount ≤ 2 ^ μ

theorem eqEval_stackPoint_boolPoint {μ : ℕ} {p : Placement} (hp : ValidPlacement p μ)
    {pt : List E} (hpt : pt.length = p.variableCount) (x : Fin (2 ^ μ)) :
    eqEval (p.stackPoint pt μ) (boolPoint μ x.val) =
      if x.val / 2 ^ p.variableCount = p.index / 2 ^ p.variableCount then
        eqAt pt (x.val % 2 ^ p.variableCount)
      else 0 := by
  have hv := hp.v_le
  have hbp : boolPoint μ x.val = boolPoint p.variableCount (x.val % 2 ^ p.variableCount) ++
      boolPoint (μ - p.variableCount) (x.val / 2 ^ p.variableCount) := by
    have h1 := boolPoint_add_two_pow_mul p.variableCount (μ - p.variableCount)
      (x.val % 2 ^ p.variableCount) (x.val / 2 ^ p.variableCount) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [show p.variableCount + (μ - p.variableCount) = μ by omega,
      show x.val % 2 ^ p.variableCount + 2 ^ p.variableCount * (x.val / 2 ^ p.variableCount) = x.val by
        rw [add_comm]; exact Nat.div_add_mod x.val (2 ^ p.variableCount)] at h1
    exact h1
  have heq_left : eqEval pt (boolPoint p.variableCount (x.val % 2 ^ p.variableCount)) =
      eqAt pt (x.val % 2 ^ p.variableCount) := by
    rw [← hpt]; exact eqEval_boolPoint_left pt _
  rw [stackPoint_aligned, hbp, eqEval_append (by simp [hpt]), heq_left, eqEval_boolPoint_boolPoint]
  have hdiv_lt : p.index / 2 ^ p.variableCount < 2 ^ (μ - p.variableCount) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show μ - p.variableCount + p.variableCount = μ by omega]
    have := hp.fits; have := Nat.two_pow_pos p.variableCount; omega
  have hxdiv_lt : x.val / 2 ^ p.variableCount < 2 ^ (μ - p.variableCount) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show μ - p.variableCount + p.variableCount = μ by omega]
    exact x.isLt
  rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hxdiv_lt]
  by_cases h : x.val / 2 ^ p.variableCount = p.index / 2 ^ p.variableCount
  · simp [h]
  · simp [h, Ne.symm h]

theorem stackClaim_placement_iff {μ : ℕ} {p : Placement} (hp : ValidPlacement p μ)
    {pt : List E} (hpt : pt.length = p.variableCount) (v : E) (q : Column μ) :
    StackClaim.Holds μ (fun x ↦ eqEval (p.stackPoint pt μ) x, v) q ↔
      ∑ z ∈ Finset.range (2 ^ p.variableCount), eqAt pt z * ofK (readSlice p q z) = v := by
  unfold StackClaim.Holds
  dsimp only
  suffices hsum : ∑ x : Fin (2 ^ μ), eqEval (p.stackPoint pt μ) (boolPoint μ x.val) * ofK (q.values.getD x.val 0) =
      ∑ z ∈ Finset.range (2 ^ p.variableCount), eqAt pt z * ofK (readSlice p q z) by
    rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqEval (p.stackPoint pt μ) (boolPoint μ x) * ofK (q.values.getD x 0))]
  have h1 : ∑ x ∈ Finset.range (2 ^ μ),
        eqEval (p.stackPoint pt μ) (boolPoint μ x) * ofK (q.values.getD x 0) =
      ∑ x ∈ Finset.range (2 ^ μ),
        if x / 2 ^ p.variableCount = p.index / 2 ^ p.variableCount then
          eqAt pt (x % 2 ^ p.variableCount) * ofK (q.values.getD x 0)
        else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [eqEval_stackPoint_boolPoint hp hpt ⟨x, Finset.mem_range.mp hx⟩]
    split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  obtain ⟨m, hm⟩ := hp.aligned
  have hdiv_m : p.index / 2 ^ p.variableCount = m := by
    rw [hm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hset : (Finset.range (2 ^ μ)).filter (fun x ↦ x / 2 ^ p.variableCount = p.index / 2 ^ p.variableCount) =
      (Finset.range (2 ^ p.variableCount)).image (fun z ↦ p.index + z) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hdiv_m]
    constructor
    · rintro ⟨_, hdiv⟩
      refine ⟨x % 2 ^ p.variableCount, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
      rw [hm, ← hdiv, Nat.div_add_mod]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨by have := hp.fits; omega, ?_⟩
      rw [hm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, add_zero]
  rw [hset, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.mp hz
  have hmod : (p.index + z) % 2 ^ p.variableCount = z := by
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz']
  rw [hmod, readSlice]

/-- `Placement.eqAbove` times `eqAt` on the low bits is `eqAt` on the full point at `p.index + z`. -/
theorem eqAbove_mul_eqAt {p : Placement} {depth : ℕ} (hp : ValidPlacement p depth)
    {zeta : List E} (hzeta : zeta.length = depth) {z : ℕ} (hz : z < 2 ^ p.variableCount) :
    p.eqAbove zeta * eqAt (zeta.take p.variableCount) z = eqAt zeta (p.index + z) := by
  have hv := hp.v_le
  obtain ⟨m, hm⟩ := hp.aligned
  have hdiv : (p.index + z) / 2 ^ p.variableCount = m := by
    rw [hm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, add_zero]
  have hmod : (p.index + z) % 2 ^ p.variableCount = z := by
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have hsplit : zeta = zeta.take p.variableCount ++ zeta.drop p.variableCount :=
    (List.take_append_drop _ _).symm
  conv_rhs =>
    rw [hsplit, eqAt_append, List.length_take_of_le (by omega), eqAt_mod,
      List.length_take_of_le (by omega), hmod, hdiv]
  rw [mul_comm]
  congr 1
  unfold Placement.eqAbove
  have hdrop : (zeta.drop p.variableCount).length = depth - p.variableCount := by simp [hzeta]
  rw [selectorPoint_eq_boolPoint, Nat.shiftRight_eq_div_pow, hm,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), eqEval_comm, hzeta, ← hdrop]
  exact eqEval_boolPoint_left (zeta.drop p.variableCount) m

/-! ## `CircuitLayout` validity and reading circuit tables off a stack -/

/-- `q_keccak` read as `ℕ → K` from stack `q`. -/
def qkCol (layout : CircuitLayout) (q : Column layout.stackLog) (n : ℕ) : K :=
  readSlice layout.keccak q n

/-- All placements in `CircuitLayout.new c'` are valid inside `layout.stackLog`, and every
committed column and `keccakIn` lane gets a `some` placement. -/
theorem circuitLayout_valid {c' : Verifier.Circuit} {layout : CircuitLayout}
    (hval : c'.validate = true) (hnew : CircuitLayout.new c' = some layout) :
    ValidPlacement layout.keccak layout.stackLog ∧
    layout.keccak.variableCount = layout.keccakLogSteps + 6 ∧
    layout.keccakLogSteps = (c'.tables.getD c'.keccakTable default).logHeight ∧
    Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack ∧
    layout.placements.length = c'.tables.length ∧
    (∀ t (ht : t < c'.tables.length),
      (layout.placements.getD t []).length = c'.tables[t].columns.length ∧
      ∀ j (hj : j < c'.tables[t].columns.length),
        match c'.tables[t].columns[j] with
        | .committed =>
          ∃ p, (layout.placements.getD t []).getD j none = some p ∧
            ValidPlacement p layout.stackLog ∧ p.variableCount = c'.tables[t].logHeight
        | .keccakIn l =>
          t = c'.keccakTable ∧ l < 25 ∧
          (layout.placements.getD t []).getD j none =
            some ⟨layout.keccakLogSteps, layout.keccak.index + l * 2 ^ layout.keccakLogSteps⟩ ∧
          ValidPlacement ⟨layout.keccakLogSteps, layout.keccak.index + l * 2 ^ layout.keccakLogSteps⟩ layout.stackLog
        | .structure _ => (layout.placements.getD t []).getD j none = none
        | .keccakOut _ => (layout.placements.getD t []).getD j none = none) := by
  unfold CircuitLayout.new at hnew
  dsimp only at hnew
  split_ifs at hnew with hk hcap
  · obtain rfl := Option.some.inj hnew
    set k := c'.keccakTable
    set logSteps := (c'.tables.getD k default).logHeight
    set committed := committedColumns c'
    set spare := ((committed.filter (·.1 = k)).take qkeccakSpare).map (·.2)
    set owners := committed.filter fun (t, j) ↦ !(t = k ∧ spare.contains j)
    set sizes := (logSteps + qkeccakSlotBits) ::
      owners.map fun (t, _) ↦ (c'.tables.getD t default).logHeight
    set totalLog := (stackOffsets sizes).2
    set stackLog := max totalLog Whir.minLogStack
    have hsf := (stackOffsets_facts sizes).1
    have hq0 := hsf 0 (by simp [sizes])
    simp only [sizes, List.getElem_cons_zero] at hq0
    have htotal_le : totalLog ≤ stackLog := le_max_left _ _
    have hq_valid : ValidPlacement
        ⟨logSteps + qkeccakSlotBits, (stackOffsets sizes).1.getD 0 0⟩ stackLog := by
      refine ⟨?_, hq0.1, le_trans hq0.2 (Nat.pow_le_pow_right (by decide) htotal_le)⟩
      have hpos : 2 ^ (logSteps + qkeccakSlotBits) ≤ 2 ^ stackLog :=
        le_trans (by omega) (le_trans hq0.2 (Nat.pow_le_pow_right (by decide) htotal_le))
      exact (Nat.pow_le_pow_iff_right (by decide)).mp hpos
    have hslot_valid : ∀ s < 64,
        ValidPlacement ⟨logSteps, (stackOffsets sizes).1.getD 0 0 + s * 2 ^ logSteps⟩ stackLog := by
      intro s hs
      have hq6 : qkeccakSlotBits = 6 := rfl
      refine ⟨by have hv := hq_valid.v_le; dsimp only at hv ⊢; omega, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hq_valid.aligned
        dsimp only at hm ⊢
        refine ⟨m * 64 + s, ?_⟩
        rw [hm, hq6, pow_add]; ring
      · have hle : s * 2 ^ logSteps + 2 ^ logSteps ≤ 2 ^ (logSteps + qkeccakSlotBits) := by
          rw [hq6, pow_add]; show s * 2 ^ logSteps + 2 ^ logSteps ≤ 2 ^ logSteps * 64
          have : (s + 1) * 2 ^ logSteps ≤ 64 * 2 ^ logSteps := Nat.mul_le_mul_right _ (by omega)
          linarith
        have hfit := hq_valid.fits
        dsimp only at hfit ⊢
        omega
    have hval_wf : ∀ t (ht : t < c'.tables.length), c'.tables[t].wellFormed (t == k) = true := by
      simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval
      intro t ht
      have hmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
        List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
      exact List.all_eq_true.mp hval.1.1 _ hmem
    refine ⟨hq_valid, rfl, rfl, le_max_right _ _, hcap, by simp, fun t ht ↦ ?_⟩
    refine ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht], fun j hj ↦ ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hj, Option.map_some,
      Option.getD_some, zero_add]
    have hmem_comm : (t, j) ∈ committed ↔ c'.tables[t].columns[j] = .committed := by
      simp only [committed, committedColumns, List.mem_flatMap, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨⟨tbl, t'⟩, ht', ⟨col, j'⟩, ⟨hj', hcol⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨i1, hi1, hi1e⟩ := List.mem_iff_getElem.mp ht'
        simp only [List.getElem_zipIdx, zero_add] at hi1e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi1e
        obtain ⟨i2, hi2, hi2e⟩ := List.mem_iff_getElem.mp hj'
        simp only [List.getElem_zipIdx, zero_add] at hi2e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi2e
        simpa using hcol
      · intro hcol
        refine ⟨(c'.tables[t], t), List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩,
          (c'.tables[t].columns[j], j),
          ⟨List.mem_iff_getElem.mpr ⟨j, by simp [hj], by simp⟩, by simpa using hcol⟩, rfl⟩
    have hnot_owners : c'.tables[t].columns[j] ≠ .committed → owners.idxOf? (t, j) = none := by
      intro hne
      rw [List.idxOf?_eq_none_iff]
      intro hmem
      exact hne (hmem_comm.mp (List.mem_filter.mp hmem).1)
    cases hcol : c'.tables[t].columns[j] with
    | committed =>
      have hct : (t, j) ∈ committed := hmem_comm.mpr hcol
      have htget : (c'.tables.getD t default).logHeight = c'.tables[t].logHeight := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      cases hidx : owners.idxOf? (t, j) with
      | some i =>
        have hi_lt : i < owners.length := (List.idxOf?_eq_some_iff.mp hidx).1
        have hi_eq : owners[i] = (t, j) := (List.idxOf?_eq_some_iff.mp hidx).2.1
        have hsi := hsf (i + 1) (by simp [sizes, hi_lt])
        have hsize_i : sizes[i + 1]'(by simp [sizes, hi_lt]) = c'.tables[t].logHeight := by
          simp [sizes, hi_eq]
          exact htget
        rw [hsize_i] at hsi
        refine ⟨_, rfl, ⟨?_, hsi.1, le_trans hsi.2 (Nat.pow_le_pow_right (by decide) htotal_le)⟩, rfl⟩
        have hpos : 2 ^ c'.tables[t].logHeight ≤ 2 ^ stackLog :=
          le_trans (by omega) (le_trans hsi.2 (Nat.pow_le_pow_right (by decide) htotal_le))
        exact (Nat.pow_le_pow_iff_right (by decide)).mp hpos
      | none =>
        have hnot : (t, j) ∉ owners := List.idxOf?_eq_none_iff.mp hidx
        have htk_sp : t = k ∧ j ∈ spare := by
          simp only [owners, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not, List.contains_eq_mem, decide_eq_true_eq] at hnot
          by_contra hcon
          exact hnot ⟨hct, hcon⟩
        rcases htk_sp with ⟨rfl, hjsp⟩
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (fun h ↦ List.idxOf?_eq_none_iff.mp h hjsp)
        have hs_lt : s < spare.length := (List.idxOf?_eq_some_iff.mp hs).1
        have hs_len : spare.length ≤ qkeccakSpare := by
          simp only [spare, List.length_map, List.length_take]; exact Nat.min_le_left _ _
        have hslot_lt : qkeccakSlots + s < 64 := by
          show 50 + s < 64
          have : qkeccakSpare = 14 := rfl
          omega
        simp only [↓reduceIte, hs, Option.map_some]
        exact ⟨_, rfl, hslot_valid (qkeccakSlots + s) hslot_lt, htget⟩
    | keccakIn l =>
      rw [hnot_owners (by rw [hcol]; intro h; cases h)]
      have hwf_t := hval_wf t ht
      simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf_t
      have hkl := hwf_t.1.1.2
      simp only [Verifier.Table.keccakLanesOk, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hkl
      have hlin : l ∈ c'.tables[t].keccakLanes false := by
        unfold Verifier.Table.keccakLanes
        exact List.mem_filterMap.mpr ⟨.keccakIn l, hcol ▸ List.getElem_mem hj, rfl⟩
      have htk : t = k := by
        by_contra hne
        have hbf : (t == k) = false := beq_false_of_ne hne
        have hem := hkl.1
        rw [hbf] at hem
        simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff] at hem
        rw [hem] at hlin; cases hlin
      subst htk
      have hbt : (k == k) = true := beq_self_eq_true k
      have hkl' := hkl.1
      rw [hbt] at hkl'
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hkl'
      have hl25 : l < 25 := decide_eq_true_eq.mp (List.all_eq_true.mp hkl'.1.1 l hlin)
      simp only [↓reduceIte, true_and]
      exact ⟨hl25, hslot_valid l (by omega)⟩
    | «structure» s =>
      rw [hnot_owners (by rw [hcol]; intro h; cases h)]
      split_ifs <;> rfl
    | keccakOut l =>
      rw [hnot_owners (by rw [hcol]; intro h; cases h)]
      split_ifs <;> rfl

/-- Read cell `(t, j, z)` of a `Verifier.Circuit` from stack `q`:
* committed columns and `keccakIn` lanes from their `layout.placements` slice in `q`;
* structure columns from `vStructureEval`;
* `keccakOut l` from the second 12 rounds of the committed middle state in `q_keccak`. -/
def tableCol (c' : Verifier.Circuit) (layout : CircuitLayout) (q : Column layout.stackLog)
    (t j z : ℕ) : K :=
  match (c'.tables.getD t default).column? j with
  | some .committed =>
    match (layout.placements.getD t []).getD j none with
    | some p => readSlice p q z
    | none => 0
  | some (.structure s) => vStructureEval s z
  | some (.keccakIn l) => qkCol layout q (z + 2 ^ layout.keccakLogSteps * l)
  | some (.keccakOut l) =>
    laneWord (roundsFrom 12 12 (inState layout.keccakLogSteps (qkCol layout q) 1 z)) l
  | none => 0

theorem tableCol_keccakIn {c' : Verifier.Circuit} {layout : CircuitLayout}
    (hval : c'.validate = true) (hnew : CircuitLayout.new c' = some layout)
    (q : Column layout.stackLog) {t j l z : ℕ}
    (ht : t < c'.tables.length) (hj : j < c'.tables[t].columns.length)
    (hcol : c'.tables[t].columns[j] = .keccakIn l) :
    match (layout.placements.getD t []).getD j none with
    | some p => readSlice p q z = tableCol c' layout q t j z
    | none => False := by
  have hv := ((circuitLayout_valid hval hnew).2.2.2.2.2.2 t ht).2 j hj
  rw [hcol] at hv
  obtain ⟨htk, _, hp, _⟩ := hv
  rw [hp]
  have hcol? : (c'.tables.getD t default).column? j = some (.keccakIn l) := by
    simp only [Verifier.Table.column?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
      Option.getD_some, List.getElem?_eq_getElem hj, hcol]
  simp only [tableCol, hcol?, qkCol, readSlice]
  congr 1; ring

/-! ## Active bus tuples and `CircuitStackGood` -/

/-- A bus tuple of a flush on row `z` of table `t`, padded to 16 coordinates. -/
def vFlushTuple (f : Verifier.Flush) (row : ℕ → K) : Vector K 16 :=
  Vector.ofFn fun i : Fin 16 ↦
    match f.coords[i.val]? with
    | some e =>
      (e.terms.map fun (m, c) ↦
        word c * match m with
          | .one => 1
          | .linear a => row a
          | .quadratic a b => row a * row b).sum
    | none => 0

theorem ofK_vFlushTuple (f : Verifier.Flush) (row : ℕ → K) (i : Fin 16) :
    ofK (vFlushTuple f row)[i] = (f.coords.map (·.eval (fun j ↦ ofK (row j)))).getD i.val 0 := by
  simp only [vFlushTuple, Fin.getElem_fin, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases hc : f.coords[i.val]? with
  | none => exact ofK_zero
  | some e =>
    simp only [Option.map_some, Option.getD_some, Verifier.Expr.eval, sumE_eq_sum, ofK_list_sum,
      List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun p _ ↦ ?_
    rcases p with ⟨m, c⟩
    cases m <;> simp [Verifier.Monomial.eval, ew, ofK_mul, mul_comm, mul_assoc]

theorem vFlushTuple_ofIr (f : LeanCircuit.Ir.Flush) (row : ℕ → K) (i : Fin 16) :
    (vFlushTuple ⟨f.direction, f.coords.toList.map exprOfIr, f.gate, f.label⟩ row)[i] =
      tupleOf (f.coords.toList.map fun e ↦ exprEval e row) i := by
  apply ofK_inj
  rw [ofK_vFlushTuple]
  simp only [tupleOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hc : f.coords.toList[i.val]? with
  | none => exact ofK_zero.symm
  | some e => simp [exprOfIr_eval]

/-- The public tuple as a `Vector K 16`. -/
def vPublicTuple (c' : Verifier.Circuit) (publicInput : Digest256) : Vector K 16 :=
  Vector.ofFn fun i : Fin 16 ↦ word ((publicTupleWords c' publicInput).getD i.val 0)

theorem ofK_vPublicTuple (c' : Verifier.Circuit) (publicInput : Digest256) (i : Fin 16) :
    ofK (vPublicTuple c' publicInput)[i] =
      ((publicTupleWords c' publicInput).map ew).getD i.val 0 := by
  simp only [vPublicTuple, Fin.getElem_fin, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases h : (publicTupleWords c' publicInput)[i.val]? with
  | none => exact ofK_zero
  | some w => rfl

/-- The active tuples flushed on one side of a `Verifier.Circuit` by stack `q`. -/
def activeSideTuples (c' : Verifier.Circuit) (publicInput : Digest256) (layout : CircuitLayout)
    (q : Column layout.stackLog) (dir : LeanCircuit.Ir.Direction) : List (Vector K 16) :=
  (if dir = .push then [vPublicTuple c' publicInput] else []) ++
  (c'.tables.zipIdx.flatMap fun (table, t) ↦
    (table.flushes.filter (·.direction = dir)).flatMap fun f ↦
      (List.range table.rows).filterMap fun z ↦
        if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
          some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
        else none)

/-- **A stack satisfies the verifier's circuit**: every constraint vanishes on every row,
`KeccakGkr.RegionValid` holds on `q_keccak`, and the active bus tuples balance as multisets. -/
structure CircuitStackGood (c' : Verifier.Circuit) (publicInput : Digest256)
    (layout : CircuitLayout) (q : Column layout.stackLog) : Prop where
  constraintsHold : ∀ t (ht : t < c'.tables.length), ∀ z < 2 ^ c'.tables[t].logHeight,
    ∀ e ∈ c'.tables[t].constraints, e.eval (fun j ↦ ofK (tableCol c' layout q t j z)) = 0
  regionValid : KeccakGkr.RegionValid layout.keccakLogSteps (qkCol layout q)
  busBalanced : (activeSideTuples c' publicInput layout q .push : Multiset (Vector K 16)) =
    (activeSideTuples c' publicInput layout q .pull : Multiset (Vector K 16))

/-! ## Extracting a `Witness` satisfying `Satisfied` from a good stack -/

/-- Extract a `LeanCircuitFormal.Witness` from a stack `q`. -/
def witnessOfStack (c : LeanCircuit.Ir.Circuit) (layout : CircuitLayout)
    (q : Column layout.stackLog) : Witness where
  cell t z j := tableCol (Circuit.ofIr c) layout q t j z
  keccak z :=
    let c' := Circuit.ofIr c
    let kt := c'.keccakTable
    { req := tableCol c' layout q kt keccakReq z
      input := inState layout.keccakLogSteps (qkCol layout q) 0 z
      wide := tableCol c' layout q kt keccakWide z
      full := tableCol c' layout q kt keccakFull z }

def vecToTuple (v : Vector K 16) : Tuple := fun i ↦ v[i]

private theorem vecToTuple_vPublicTuple (c : LeanCircuit.Ir.Circuit) (pi : Digest256) :
    vecToTuple (vPublicTuple (Circuit.ofIr c) pi) = publicTuple c pi := by
  funext i
  simp only [vecToTuple, vPublicTuple, publicTuple, tupleOf, publicTupleWords, Circuit.ofIr,
    Fin.getElem_fin, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  cases i.val with
  | zero => rfl
  | succ m =>
    simp only [List.getElem?_cons_succ, List.getElem?_map]
    cases hpi : pi.toList[m]? with
    | none => exact word_zero
    | some w => rfl

private theorem roundsFrom_twelve_twelve (a : KeccakState) :
    roundsFrom 12 12 (roundsFrom 0 12 a) = keccakF1600 a := by
  unfold roundsFrom
  rw [← List.foldl_append]
  have hrc : (keccakRC.drop 0).take 12 ++ (keccakRC.drop 12).take 12 = keccakRC := by
    have hlen : keccakRC.length = 24 := rfl
    rw [List.drop_zero, show (keccakRC.drop 12).take 12 = keccakRC.drop 12 from
      List.take_of_length_le (by simp [hlen]), List.take_append_drop]
  rw [hrc]
  rfl

private theorem keccakComponent_rowFlushes {c : LeanCircuit.Ir.Circuit}
    {layout : CircuitLayout}
    (hval : (Circuit.ofIr c).validate = true) (hnew : CircuitLayout.new (Circuit.ofIr c) = some layout)
    {q : Column layout.stackLog} (hreg : KeccakGkr.RegionValid layout.keccakLogSteps (qkCol layout q))
    {z : ℕ} (hz : z < c.keccakRows.toNat) :
    let c' := Circuit.ofIr c
    let kt := c'.keccakTable
    let table := keccakComponent c.keccakChannels c.keccakRows.toNat
    ((table.flushes.filter (·.direction = .push)).filterMap fun f ↦
      if f.gate.all (fun g ↦ tableCol c' layout q kt g z = 1) then
        some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q kt j z)))
      else none) =
    keccakRowFlushes c.keccakChannels ((witnessOfStack c layout q).keccak z) := by
  intro c' kt table
  have hkt_lt : kt < c'.tables.length := by simp [kt, c', Circuit.ofIr]
  have hkt_eq : c'.tables[kt] = table := by
    simp [kt, c', Circuit.ofIr, table]
  have hlog : layout.keccakLogSteps = table.logHeight := by
    have := (circuitLayout_valid hval hnew).2.2.1
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt_lt, Option.getD_some, hkt_eq]
  have hz_lt : z < 2 ^ layout.keccakLogSteps := by
    rw [hlog]
    have hwf : table.wellFormed true = true := by
      simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval
      have hmem : (table, kt) ∈ c'.tables.zipIdx :=
        List.mem_iff_getElem.mpr ⟨kt, by simp [hkt_lt], by simp [hkt_eq]⟩
      have := List.all_eq_true.mp hval.1.1 _ hmem
      simp only [kt, c', beq_self_eq_true] at this
      exact this
    simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have : table.rows = c.keccakRows.toNat := rfl
    omega
  have hcol_in : ∀ l < 25, tableCol c' layout q kt l z =
      word (Keccak.lane (inState layout.keccakLogSteps (qkCol layout q) 0 z) l) := by
    intro l hl
    have hc : (c'.tables.getD kt default).column? l = some (.keccakIn l) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt_lt, Option.getD_some, hkt_eq]
      simp [Verifier.Table.column?, table, keccakComponent, List.getElem?_append_left, hl]
    simp only [tableCol, hc, lane_inState _ _ 0 z hl, word_lane, Nat.mul_zero, Nat.zero_add]
  have hcol_out : ∀ l < 25, tableCol c' layout q kt (25 + l) z =
      word (Keccak.lane (keccakF1600 (inState layout.keccakLogSteps (qkCol layout q) 0 z)) l) := by
    intro l hl
    have hc : (c'.tables.getD kt default).column? (25 + l) = some (.keccakOut l) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt_lt, Option.getD_some, hkt_eq]
      simp [Verifier.Table.column?, table, keccakComponent, List.getElem?_append_right,
        List.getElem?_append_left, hl]
    have hregz := hreg z hz_lt
    simp only [tableCol, hc, hregz, roundsFrom_twelve_twelve]
    rfl
  have htuple_eq : ∀ (g : Option ℕ) (lbl : String) (ch : UInt64) (cols : List ℕ) (vals : List K)
      (hlen : cols.length = vals.length),
      (∀ i (hi : i < cols.length), tableCol c' layout q kt cols[i] z = vals[i]'(hlen ▸ hi)) →
      vecToTuple (vFlushTuple
        ⟨.push, Verifier.Expr.const ch :: Verifier.Expr.col keccakReq :: cols.map Verifier.Expr.col,
         g, lbl⟩ (fun j ↦ tableCol c' layout q kt j z)) =
      tupleOf (word ch :: tableCol c' layout q kt keccakReq z :: vals) := by
    intro g lbl ch cols vals hlen hvals
    funext i
    apply ofK_inj
    simp only [vecToTuple, ofK_vFlushTuple, tupleOf]
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => simp [expr_const_eval, ew]
    | succ iv' =>
      cases iv' with
      | zero => simp [expr_col_eval]
      | succ m =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_cons_succ]
        by_cases hm : m < cols.length
        · have hm' : m < vals.length := by omega
          simp [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hm',
            expr_col_eval, hvals m hm]
        · have hm' : vals.length ≤ m := by omega
          simp [List.getElem?_eq_none (by omega : cols.length ≤ m),
            List.getElem?_eq_none hm']
  have h1 := htuple_eq none "keccak in 0" c.keccakChannels.in0 (List.range' 0 14)
    (lanes (inState layout.keccakLogSteps (qkCol layout q) 0 z) 0 14) (by simp [lanes])
    (fun i hi ↦ by simp only [List.length_range'] at hi; simp [lanes, hcol_in i (by omega)])
  have h2 := htuple_eq none "keccak in 1" c.keccakChannels.in1 (List.range' 14 11)
    (lanes (inState layout.keccakLogSteps (qkCol layout q) 0 z) 14 25) (by simp [lanes])
    (fun i hi ↦ by simp only [List.length_range'] at hi; simp [lanes, hcol_in (14 + i) (by omega)])
  have h3 := htuple_eq none "keccak out 0" c.keccakChannels.out0 (List.range' 25 2)
    (lanes (keccakF1600 (inState layout.keccakLogSteps (qkCol layout q) 0 z)) 0 2) (by simp [lanes])
    (fun i hi ↦ by simp only [List.length_range'] at hi; simp [lanes, hcol_out i (by omega)])
  have h4 := htuple_eq (some keccakWide) "keccak out 1" c.keccakChannels.out1 (List.range' 27 14)
    (lanes (keccakF1600 (inState layout.keccakLogSteps (qkCol layout q) 0 z)) 2 16) (by simp [lanes])
    (fun i hi ↦ by
      simp only [List.length_range'] at hi
      simp only [lanes, List.getElem_map, List.getElem_range', Nat.one_mul]
      rw [show 27 + i = 25 + (2 + i) by omega, hcol_out (2 + i) (by omega)])
  have h5 := htuple_eq (some keccakFull) "keccak out 2" c.keccakChannels.out2 (List.range' 41 9)
    (lanes (keccakF1600 (inState layout.keccakLogSteps (qkCol layout q) 0 z)) 16 25) (by simp [lanes])
    (fun i hi ↦ by
      simp only [List.length_range'] at hi
      simp only [lanes, List.getElem_map, List.getElem_range', Nat.one_mul]
      rw [show 41 + i = 25 + (16 + i) by omega, hcol_out (16 + i) (by omega)])
  unfold keccakRowFlushes
  simp only [table, keccakComponent, List.filter_cons, List.filter_nil, decide_true,
    List.filterMap_cons, List.filterMap_nil, Option.all_none, Option.all_some, ↓reduceIte]
  rw [h1, h2, h3]
  have hreq : ((witnessOfStack c layout q).keccak z).req = tableCol c' layout q kt keccakReq z := rfl
  have hwide : ((witnessOfStack c layout q).keccak z).wide = tableCol c' layout q kt keccakWide z := rfl
  have hfull : ((witnessOfStack c layout q).keccak z).full = tableCol c' layout q kt keccakFull z := rfl
  have hst : ((witnessOfStack c layout q).keccak z).input =
      inState layout.keccakLogSteps (qkCol layout q) 0 z := rfl
  rw [hreq, hwide, hfull, hst]
  by_cases hw : tableCol c' layout q kt keccakWide z = 1 <;>
    by_cases hf : tableCol c' layout q kt keccakFull z = 1
  · simp only [hw, hf, decide_true, ↓reduceIte, h4, h5, List.cons_append, List.nil_append]
  · simp only [hw, hf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, h4,
      List.cons_append, List.nil_append, List.append_nil]
  · simp only [hw, hf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, h5,
      List.cons_append, List.nil_append, List.append_nil]
  · simp only [hw, hf, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- On any stack satisfying `RegionValid`, mapping `activeSideTuples` to `Tuple` gives `pushes` and
`pulls` of `witnessOfStack`. -/
theorem activeSideTuples_map_eq_pushes_pulls {c : LeanCircuit.Ir.Circuit} {publicInput : Digest256}
    {layout : CircuitLayout} {q : Column layout.stackLog}
    (hval : (Circuit.ofIr c).validate = true)
    (hnew : CircuitLayout.new (Circuit.ofIr c) = some layout)
    (hreg : KeccakGkr.RegionValid layout.keccakLogSteps (qkCol layout q)) :
    ((activeSideTuples (Circuit.ofIr c) publicInput layout q .push).map vecToTuple : Multiset Tuple) =
      pushes c publicInput (witnessOfStack c layout q) ∧
    ((activeSideTuples (Circuit.ofIr c) publicInput layout q .pull).map vecToTuple : Multiset Tuple) =
      pulls c (witnessOfStack c layout q) := by
  set c' := Circuit.ofIr c
  have hswap : ∀ (fs : List Verifier.Flush) (rows : ℕ) (rowFn : ℕ → ℕ → K),
      (((fs.flatMap fun f ↦ (List.range rows).filterMap fun z ↦
          if f.gate.all (fun g ↦ rowFn z g = 1) then some (vecToTuple (vFlushTuple f (rowFn z)))
          else none) : List Tuple) : Multiset Tuple) =
      ((((List.range rows).flatMap fun z ↦ fs.filterMap fun f ↦
          if f.gate.all (fun g ↦ rowFn z g = 1) then some (vecToTuple (vFlushTuple f (rowFn z)))
          else none) : List Tuple) : Multiset Tuple) := by
    intro fs rows rowFn
    induction fs with
    | nil =>
      have hnil : ((List.range rows).flatMap fun _ ↦ ([] : List Tuple)) = [] := by
        induction (List.range rows) with
        | nil => rfl
        | cons _ _ ih => exact ih
      simp [hnil]
    | cons f rest ih =>
      rw [List.flatMap_cons, ← Multiset.coe_add, ih]
      clear ih
      generalize List.range rows = zs
      induction zs with
      | nil => simp
      | cons z zs ihz =>
        rw [List.filterMap_cons, List.flatMap_cons, List.flatMap_cons, List.filterMap_cons]
        split_ifs
        · simp only [List.cons_append, ← Multiset.cons_coe, ← Multiset.coe_add]
          rw [← ihz]
          simp only [Multiset.cons_add]
          ac_rfl
        · simp only [← Multiset.coe_add]
          rw [← ihz]
          ac_rfl
  have htable_dir : ∀ (dir : LeanCircuit.Ir.Direction),
      (((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = dir)).flatMap fun f ↦
          (List.range table.rows).filterMap fun z ↦
            if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
              some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q t j z)))
            else none) : Multiset Tuple) =
      (tableFlushes dir c (witnessOfStack c layout q) : Multiset Tuple) := by
    intro dir
    have hzip : (c.tables.toList.map tableOfIr).zipIdx =
        (List.range c.tables.size).map fun t ↦ (tableOfIr c.tables[t]!, t) := by
      apply List.ext_getElem (by simp)
      intro t ht1 ht2
      simp only [List.length_map, List.length_range] at ht2
      simp [ht2]
    rw [hzip, List.flatMap_map, tableFlushes]
    suffices ∀ (ts : List ℕ),
        ((ts.flatMap fun t ↦
          ((tableOfIr c.tables[t]!).flushes.filter (·.direction = dir)).flatMap fun f ↦
            (List.range (tableOfIr c.tables[t]!).rows).filterMap fun z ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
                some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q t j z)))
              else none) : Multiset Tuple) =
        (ts.flatMap fun t ↦ (List.range (c.tables[t]!).rows.toNat).flatMap fun z ↦
          rowFlushes dir c.tables[t]! ((witnessOfStack c layout q).cell t z) : Multiset Tuple) from
      this (List.range c.tables.size)
    intro ts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ← Multiset.coe_add, ← Multiset.coe_add, ih]
      congr 1
      rw [hswap]
      congr 1
      refine List.flatMap_congr fun z _ ↦ ?_
      unfold tableOfIr rowFlushes
      dsimp only
      rw [List.filter_map, List.filterMap_map]
      refine List.filterMap_congr fun f _ ↦ ?_
      simp only [Function.comp_apply, witnessOfStack, show Circuit.ofIr c = c' from rfl]
      split_ifs
      · congr 1
        funext i
        exact vFlushTuple_ofIr f _ i
      · rfl
  have hkeccak_push : (((((keccakComponent c.keccakChannels c.keccakRows.toNat).flushes.filter
      (·.direction = .push)).flatMap fun f ↦
        (List.range c.keccakRows.toNat).filterMap fun z ↦
          if f.gate.all (fun g ↦ tableCol c' layout q c.tables.size g z = 1) then
            some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q c.tables.size j z)))
          else none) : List Tuple) : Multiset Tuple) =
      (keccakFlushes c (witnessOfStack c layout q) : Multiset Tuple) := by
    rw [hswap]
    congr 1
    unfold keccakFlushes
    refine List.flatMap_congr fun z hz ↦ ?_
    exact keccakComponent_rowFlushes hval hnew hreg (List.mem_range.mp hz)
  have hkeccak_pull : ((keccakComponent c.keccakChannels c.keccakRows.toNat).flushes.filter
      (·.direction = .pull)) = [] := by
    simp [keccakComponent]
  have hfm : ∀ (dir : LeanCircuit.Ir.Direction) (tbl : Verifier.Table) (t : ℕ),
      (tbl.flushes.filter (·.direction = dir)).flatMap (fun f ↦
        ((List.range tbl.rows).filterMap fun z ↦
          if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
            some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
          else none).map vecToTuple) =
      (tbl.flushes.filter (·.direction = dir)).flatMap (fun f ↦
        (List.range tbl.rows).filterMap fun z ↦
          if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
            some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q t j z)))
          else none) := fun dir tbl t ↦ by
    refine List.flatMap_congr fun f _ ↦ ?_
    rw [List.map_filterMap]
    refine List.filterMap_congr fun z _ ↦ ?_
    split_ifs <;> rfl
  have hzip : c'.tables.zipIdx = (c.tables.toList.map tableOfIr).zipIdx ++
      [(keccakComponent c.keccakChannels c.keccakRows.toNat, c.tables.size)] := by
    simp [c', Circuit.ofIr, List.zipIdx_append]
  have hpush_eq : ((activeSideTuples c' publicInput layout q .push).map vecToTuple : Multiset Tuple) =
      pushes c publicInput (witnessOfStack c layout q) := by
    unfold activeSideTuples pushes
    simp only [↓reduceIte, List.map_cons, List.cons_append, List.nil_append, List.map_flatMap]
    rw [vecToTuple_vPublicTuple, hzip, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have h1 : ((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .push)).flatMap fun f ↦
          ((List.range table.rows).filterMap fun z ↦
            if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
              some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
            else none).map vecToTuple) =
        ((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
          (table.flushes.filter (·.direction = .push)).flatMap fun f ↦
            (List.range table.rows).filterMap fun z ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
                some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q t j z)))
              else none) :=
      List.flatMap_congr fun p _ ↦ hfm .push p.1 p.2
    rw [h1, hfm .push _ c.tables.size]
    dsimp only
    rw [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.coe_add]
    rw [htable_dir .push]
    rw [show (keccakComponent c.keccakChannels c.keccakRows.toNat).rows = c.keccakRows.toNat from rfl]
    rw [hkeccak_push]
  have hpull_eq : ((activeSideTuples c' publicInput layout q .pull).map vecToTuple : Multiset Tuple) =
      pulls c (witnessOfStack c layout q) := by
    unfold activeSideTuples pulls
    simp only [reduceCtorEq, ↓reduceIte, List.nil_append, List.map_flatMap]
    rw [hzip, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hkeccak_pull,
      List.flatMap_nil, List.append_nil, List.append_nil]
    have h1 : ((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .pull)).flatMap fun f ↦
          ((List.range table.rows).filterMap fun z ↦
            if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
              some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
            else none).map vecToTuple) =
        ((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
          (table.flushes.filter (·.direction = .pull)).flatMap fun f ↦
            (List.range table.rows).filterMap fun z ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
                some (vecToTuple (vFlushTuple f (fun j ↦ tableCol c' layout q t j z)))
              else none) :=
      List.flatMap_congr fun p _ ↦ hfm .pull p.1 p.2
    rw [h1]
    exact htable_dir .pull
  exact ⟨hpush_eq, hpull_eq⟩

/-- **Any good stack gives a witness satisfying `Satisfied c publicInput w`.** -/
theorem satisfied_of_stackGood {c : LeanCircuit.Ir.Circuit} {publicInput : Digest256}
    {layout : CircuitLayout} {q : Column layout.stackLog}
    (hval : (Circuit.ofIr c).validate = true)
    (hnew : CircuitLayout.new (Circuit.ofIr c) = some layout)
    (hgood : CircuitStackGood (Circuit.ofIr c) publicInput layout q) :
    Satisfied c publicInput (witnessOfStack c layout q) := by
  set c' := Circuit.ofIr c
  have htlen : c'.tables.length = c.tables.size + 1 := by simp [c', Circuit.ofIr]
  have ht_get : ∀ t (ht : t < c.tables.size), c'.tables[t]'(by omega) = tableOfIr c.tables[t] := by
    intro t ht
    simp [c', Circuit.ofIr, List.getElem_append_left, ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `structureCols`
    intro t ht z _ col hc s hs
    cases s with
    | separable terms =>
      have hcol? : (c'.tables.getD t default).column? col =
          some (.structure ⟨terms.toList.map fun u ↦ ⟨u.coeff, u.factors.toList⟩, none⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < c'.tables.length),
          Option.getD_some, ht_get t ht]
        simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hc, hs, columnOfIr]
      show tableCol c' layout q t col z = _
      simp only [tableCol, hcol?]
      exact vStructureEval_ofIr_separable terms z
    | registered values =>
      have hcol? : (c'.tables.getD t default).column? col =
          some (.structure ⟨[], some values.toList⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < c'.tables.length),
          Option.getD_some, ht_get t ht]
        simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hc, hs, columnOfIr]
      show tableCol c' layout q t col z = _
      simp only [tableCol, hcol?]
      exact vStructureEval_ofIr_registered values z
  · -- `constraints`
    intro t ht z hz e he
    have he' : exprOfIr e ∈ (c'.tables[t]'(by omega)).constraints := by
      rw [ht_get t ht]
      exact List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr he, rfl⟩
    have hz' : z < 2 ^ (c'.tables[t]'(by omega)).logHeight := by
      rw [ht_get t ht]; exact hz
    have hcons := hgood.constraintsHold t (by omega) z hz' (exprOfIr e) he'
    rw [exprOfIr_eval] at hcons
    exact ofK_inj (hcons.trans ofK_zero.symm)
  · -- `keccakGates`
    intro z hz
    have hkt_lt : c'.keccakTable < c'.tables.length := by simp [c', Circuit.ofIr]
    have hkt_eq : c'.tables[c'.keccakTable] = keccakComponent c.keccakChannels c.keccakRows.toNat := by
      simp [c', Circuit.ofIr]
    have hwf : c'.tables[c'.keccakTable].wellFormed true = true := by
      simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval
      have hmem : (c'.tables[c'.keccakTable], c'.keccakTable) ∈ c'.tables.zipIdx :=
        List.mem_iff_getElem.mpr ⟨c'.keccakTable, by simp [hkt_lt], by simp⟩
      simpa using List.all_eq_true.mp hval.1.1 _ hmem
    have hz' : z < 2 ^ c'.tables[c'.keccakTable].logHeight := by
      simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have : c'.tables[c'.keccakTable].rows = c.keccakRows.toNat := by rw [hkt_eq]; rfl
      omega
    have hbw : Verifier.Expr.boolean keccakWide ∈ c'.tables[c'.keccakTable].constraints := by
      rw [hkt_eq]; simp [keccakComponent]
    have hbf : Verifier.Expr.boolean keccakFull ∈ c'.tables[c'.keccakTable].constraints := by
      rw [hkt_eq]; simp [keccakComponent]
    have hw0 := hgood.constraintsHold c'.keccakTable hkt_lt z hz' _ hbw
    have hf0 := hgood.constraintsHold c'.keccakTable hkt_lt z hz' _ hbf
    rw [expr_boolean_eval, ← ofK_mul, ← ofK_add] at hw0 hf0
    have hwsq := ofK_inj (hw0.trans ofK_zero.symm)
    have hfsq := ofK_inj (hf0.trans ofK_zero.symm)
    have h01 : ∀ x : K, x * x + x = 0 → x = 0 ∨ x = 1 := fun x hx ↦ by
      have h1 : x * (x + 1) = 0 := by rw [mul_add, mul_one]; exact hx
      rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact Or.inl h0
      · right
        have h2 : x + 1 + 1 = 0 + 1 := congrArg (· + 1) h1'
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h2
        exact h2
    exact ⟨h01 _ hwsq, h01 _ hfsq⟩
  · -- `balanced`
    obtain ⟨hpush_eq, hpull_eq⟩ := activeSideTuples_map_eq_pushes_pulls hval hnew hgood.regionValid
    rw [← hpush_eq, ← hpull_eq]
    simpa using congrArg (Multiset.map vecToTuple) hgood.busBalanced

end LeanCircuitFormal.Protocol

end
