module

public import LeanCircuitFormal.Protocol.BusPhase
public import LeanVM.Protocol.TableSumcheck
public import LeanVM.Protocol.ToCompPoly.PowerBatching
public import LeanVM.Protocol.Spine.Seams

/-!
# The table sumcheck phase on doom

Specifies `Verifier.tablePhase c' bus` (`Spec/Verifier.lean`) on `Spec`, from `BusPhasePost`
(doom on `RegionValid ∧ ConstraintsAtZeta ∧ FormsAtZeta`) to `TablePhasePost` (doom on
`columnClaims ∧ outClaimsTrueMid ∧ midAgree`).

We instantiate `Sumcheck.Virtual` and `Sumcheck.familyInv` over the trivial 0-table
`stubInstance layout.stackLog` whose oracle is the single committed stack `Column layout.stackLog`,
carrying the Keccak middle-state zero test `circuitMidInv` (from `RegionValid` at round `0` to
`KeccakGkr.midAgree` at round `tauMax c'`).
-/

@[expose] public section

namespace LeanCircuitFormal.Protocol

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

/-! ## Dimensions and indexing -/

/-- The maximum table log-height in a verifier circuit. -/
def tauMax (c' : Verifier.Circuit) : ℕ :=
  (c'.tables.map (·.logHeight)).foldl max 0

theorem foldl_max_facts : ∀ (l : List ℕ) (acc : ℕ),
    acc ≤ l.foldl max acc ∧ (∀ x ∈ l, x ≤ l.foldl max acc) ∧
    (∀ M, acc ≤ M → (∀ x ∈ l, x ≤ M) → l.foldl max acc ≤ M) := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ absurd h List.not_mem_nil, fun _ h _ ↦ h⟩
  | cons a rest ih =>
    intro acc
    obtain ⟨h1, h2, h3⟩ := ih (max acc a)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_, fun M ha hrest ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'
    · exact h3 M (max_le ha (hrest a List.mem_cons_self))
        fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx)

theorem tauMax_ge_tableLog (c' : Verifier.Circuit) {t : ℕ} (ht : t < c'.tables.length) :
    c'.tables[t].logHeight ≤ tauMax c' :=
  (foldl_max_facts _ 0).2.1 _ (List.mem_map.mpr ⟨c'.tables[t], List.getElem_mem ht, rfl⟩)

theorem tauMax_le_busDepth {c' : Verifier.Circuit} (hval : c'.validate = true) :
    tauMax c' ≤ Verifier.busDepth c' := by
  refine (foldl_max_facts _ 0).2.2 _ (Nat.zero_le _) fun x hx ↦ ?_
  obtain ⟨tbl, hmem, rfl⟩ := List.mem_map.mp hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact (busDepth_ge_tableLog hval).1 t ht

theorem keccakLogSteps_le_tauMax {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout) :
    layout.keccakLogSteps ≤ tauMax c' ∧ 4 ≤ layout.keccakLogSteps := by
  have hcl := circuitLayout_valid hval hlay
  have hval' := hval
  simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
  rcases hk : c'.tables[c'.keccakTable]? with _ | kt
  · simp [hk] at hval'
  · have hkt_lt : c'.keccakTable < c'.tables.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hk
      cases hk
    have hkt_eq : c'.tables[c'.keccakTable] = kt := by
      rw [List.getElem?_eq_getElem hkt_lt] at hk
      exact Option.some.inj hk
    have hget : c'.tables.getD c'.keccakTable default = kt := by
      rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    have hlog : layout.keccakLogSteps = kt.logHeight := by
      rw [hcl.2.2.1, hget]
    simp only [hk, beq_iff_eq] at hval'
    have h4 : 4 ≤ kt.logHeight := by
      rw [hval'.2]; simp [Verifier.keccakComponent, keccakMinStepsLog]
    exact ⟨hlog ▸ hkt_eq ▸ tauMax_ge_tableLog c' hkt_lt, hlog ▸ h4⟩

/-- Total number of columns across all tables. -/
def totalWidth (c' : Verifier.Circuit) : ℕ :=
  (c'.tables.map (·.width)).sum

/-- Total number of constraints across all tables. -/
def nConstraints (c' : Verifier.Circuit) : ℕ :=
  (c'.tables.map (·.constraints.length)).sum

/-- Total number of powers of `xi` (`nConstraints + 3`). -/
abbrev nPowers (c' : Verifier.Circuit) : ℕ :=
  nConstraints c' + 3

theorem list_sum_map_eq_finset {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun i : Fin (rest.length + 1) ↦ f (a :: rest)[i])

/-- Bijection between `(t, j)` column pairs and `Fin (totalWidth c')`. -/
def colPos (c' : Verifier.Circuit) :
    (Σ t : Fin c'.tables.length, Fin c'.tables[t].width) ≃ Fin (totalWidth c') :=
  finSigmaFinEquiv.trans (finCongr (list_sum_map_eq_finset c'.tables (·.width)).symm)

/-- Bijection between `(t, i)` constraint pairs and `Fin (nConstraints c')`. -/
def consPos (c' : Verifier.Circuit) :
    (Σ t : Fin c'.tables.length, Fin c'.tables[t].constraints.length) ≃ Fin (nConstraints c') :=
  finSigmaFinEquiv.trans (finCongr (list_sum_map_eq_finset c'.tables (·.constraints.length)).symm)

theorem consPos_val (c' : Verifier.Circuit) (t : Fin c'.tables.length)
    (i : Fin c'.tables[t].constraints.length) :
    (consPos c' ⟨t, i⟩ : ℕ) =
      ((c'.tables.take t.val).map (·.constraints.length)).sum + i.val := by
  have h1 : (consPos c' ⟨t, i⟩ : ℕ) =
      (finSigmaFinEquiv (⟨t, i⟩ : Σ t : Fin c'.tables.length, Fin c'.tables[t].constraints.length) : ℕ) := rfl
  rw [h1, finSigmaFinEquiv_apply]
  congr 1
  have htake : (c'.tables.take t.val).length = t.val := List.length_take_of_le (Nat.le_of_lt t.isLt)
  rw [list_sum_map_eq_finset]
  have hL : (∑ k : Fin t.val, c'.tables[Fin.castLE t.isLt.le k].constraints.length) =
      ∑ k ∈ Finset.range t.val, (c'.tables.getD k default).constraints.length := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_trans k.isLt t.isLt)]
  have hR : (∑ k : Fin (c'.tables.take t.val).length, (c'.tables.take t.val)[k].constraints.length) =
      ∑ k ∈ Finset.range t.val, (c'.tables.getD k default).constraints.length := by
    calc (∑ k : Fin (c'.tables.take t.val).length, (c'.tables.take t.val)[k].constraints.length)
        = ∑ k : Fin (c'.tables.take t.val).length, (c'.tables.getD k.val default).constraints.length := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : k.val < c'.tables.length := by have := k.isLt; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem_take]
      _ = ∑ k ∈ Finset.range (c'.tables.take t.val).length,
            (c'.tables.getD k default).constraints.length :=
          Fin.sum_univ_eq_sum_range (fun k ↦ (c'.tables.getD k default).constraints.length) _
      _ = ∑ k ∈ Finset.range t.val, (c'.tables.getD k default).constraints.length := by rw [htake]
  rw [hL, hR]

/-- Flatten per-table evaluations into a vector of length `totalWidth c'`. -/
def flattenEvals (c' : Verifier.Circuit) (evs : List (List E)) : Vector E (totalWidth c') :=
  Vector.ofFn fun k ↦
    let ⟨t, j⟩ := (colPos c').symm k
    (evs.getD t.val []).getD j.val 0

theorem flattenEvals_colPos (c' : Verifier.Circuit) (evs : List (List E))
    (t : Fin c'.tables.length) (j : Fin c'.tables[t].width) :
    (flattenEvals c' evs)[colPos c' ⟨t, j⟩] = (evs.getD t.val []).getD j.val 0 := by
  rw [flattenEvals, Fin.getElem_fin, Vector.getElem_ofFn, Equiv.symm_apply_apply]

/-! ## Table weights match `prodWeight` -/

/-- Per-coordinate weights for table `t` in the table sumcheck. -/
def tableCoordWeights (c' : Verifier.Circuit) (zeta : List E) (t : Fin c'.tables.length) :
    Fin (tauMax c') → E × E :=
  fun b ↦ if b.val < c'.tables[t].logHeight then (1 - zeta.getD b.val 0, zeta.getD b.val 0)
    else (0, 1)

/-- `Verifier.tableWeights` matches `prodWeight (tableCoordWeights ...)`. -/
theorem tableWeights_getD_eq_prodWeight (c' : Verifier.Circuit) (zeta point : List E)
    (hpt : point.length = tauMax c') (t : Fin c'.tables.length) :
    (tableWeights (c'.tables.map (·.logHeight)) zeta point).getD t.val 0 =
      prodWeight (tableCoordWeights c' zeta t) (vecOf (tauMax c') point) := by
  have hfold : ∀ (pt : List E) (base : ℕ) (acc : List E),
      acc.length = c'.tables.length →
      ((pt.zipIdx base).foldl (fun weights (challenge, coord) ↦
        let equality := 1 + zeta.getD coord 0 + challenge
        List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
          weights (c'.tables.map (·.logHeight))) acc).length = c'.tables.length ∧
      (((pt.zipIdx base).foldl (fun weights (challenge, coord) ↦
        let equality := 1 + zeta.getD coord 0 + challenge
        List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
          weights (c'.tables.map (·.logHeight))) acc).getD t.val 0) =
      acc.getD t.val 0 *
        ∏ k ∈ Finset.range pt.length,
          if base + k < c'.tables[t].logHeight then
            1 + zeta.getD (base + k) 0 + pt.getD k 0
          else pt.getD k 0 := by
    intro pt
    induction pt with
    | nil =>
      intro base acc hlen
      exact ⟨hlen, by simp⟩
    | cons r rs ih =>
      intro base acc hlen
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hlen' : (List.zipWith (fun weight height ↦
          weight * if base < height then 1 + zeta.getD base 0 + r else r)
          acc (c'.tables.map (·.logHeight))).length = c'.tables.length := by
        simp [hlen]
      obtain ⟨h1, h2⟩ := ih (base + 1) _ hlen'
      refine ⟨h1, ?_⟩
      rw [h2]
      have hget : (List.zipWith (fun weight height ↦
            weight * if base < height then 1 + zeta.getD base 0 + r else r)
            acc (c'.tables.map (·.logHeight))).getD t.val 0 =
          acc.getD t.val 0 *
            (if base < c'.tables[t].logHeight then 1 + zeta.getD base 0 + r else r) := by
        have ht1 : t.val < acc.length := by omega
        have ht2 : t.val < (c'.tables.map (·.logHeight)).length := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1]
      rw [hget, List.length_cons, Finset.prod_range_succ', mul_assoc]
      simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
      refine congrArg (acc.getD t.val 0 * ·) ?_
      conv_rhs => rw [mul_comm]
      refine congrArg ((if base < c'.tables[t].logHeight then 1 + zeta.getD base 0 + r else r) * ·) ?_
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [show base + 1 + k = base + (k + 1) by omega]
  unfold tableWeights
  have h1 := (hfold point 0 ((c'.tables.map (·.logHeight)).map fun _ ↦ (1 : E)) (by simp)).2
  rw [h1]
  have hinit : ((c'.tables.map (·.logHeight)).map fun _ ↦ (1 : E)).getD t.val 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem t.isLt, Option.map_some, Option.map_some, Option.getD_some]
  rw [hinit, one_mul, hpt, ← Fin.prod_univ_eq_prod_range]
  unfold prodWeight tableCoordWeights
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [Nat.zero_add, vecOf, Fin.getElem_fin, Vector.getElem_ofFn]
  split_ifs with hb
  · simp only [CharTwo.sub_eq_add]
    linear_combination -point.getD b.val 0 * CharTwo.add_self_eq_zero (zeta.getD b.val 0)
  · ring

/-! ## Virtual polynomial for the circuit table sumcheck -/

/-- Column `k` lifted to `E` and repeated over the `tauMax c'` coordinates. -/
def colTable (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (q : Column layout.stackLog) (k : Fin (totalWidth c')) : CMlPolynomialEval E (tauMax c') :=
  let p := (colPos c').symm k
  repeatHigh
    (CMlPolynomialEval.map (algebraMap K E)
      (Vector.ofFn fun z : Fin (2 ^ c'.tables[p.1].logHeight) ↦
        tableCol c' layout q p.1.val p.2.val z.val))
    (tauMax_ge_tableLog c' p.1.isLt)

theorem evalMle_colTable (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (q : Column layout.stackLog) (t : Fin c'.tables.length) (j : Fin c'.tables[t].width)
    (z : Vector E (tauMax c')) :
    evalMle (colTable c' layout q (colPos c' ⟨t, j⟩)) z =
      evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
        ofK (tableCol c' layout q t.val j.val x.val))
        (lowCoords (tauMax_ge_tableLog c' t.isLt) z) := by
  unfold colTable
  rw [evalMle_repeatHigh]
  have h1 : ∀ (p : Σ t : Fin c'.tables.length, Fin c'.tables[t].width), p = ⟨t, j⟩ →
      evalMle (CMlPolynomialEval.map (algebraMap K E)
        (Vector.ofFn fun z : Fin (2 ^ c'.tables[p.1].logHeight) ↦
          tableCol c' layout q p.1.val p.2.val z.val))
        (lowCoords (tauMax_ge_tableLog c' p.1.isLt) z) =
      evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
        ofK (tableCol c' layout q t.val j.val x.val))
        (lowCoords (tauMax_ge_tableLog c' t.isLt) z) := by
    rintro _ rfl
    congr 1
    apply Vector.ext
    intro i hi
    simp [CMlPolynomialEval.map, ofK]
  exact h1 _ (Equiv.symm_apply_apply _ _)

/-- Per-table row contribution in the circuit table sumcheck. -/
def tableRowValue (c' : Verifier.Circuit) (bus : Verifier.BusResult) (xi : E)
    (t : Fin c'.tables.length) (col : ℕ → E) : E :=
  let xiPowers := powers xi (nPowers c')
  let constraintPowers := xiPowers.take (nConstraints c')
  let formPowers := xiPowers.drop (nConstraints c')
  let cursor := ((c'.tables.take t.val).map (·.constraints.length)).sum
  let cons := dot ((constraintPowers.drop cursor).take c'.tables[t].constraints.length)
    (c'.tables[t].constraints.map (·.eval col))
  let forms := sumE ((List.range 2).map fun side ↦
    formPowers.getD side 0 * sumE (((bus.blocks.getD side []).filter (·.table = t.val)).map
      fun block ↦ block.selector * Verifier.leaf block.flush bus.weights bus.beta col))
  cons + forms

/-- Formula of the circuit table sumcheck virtual polynomial. -/
def tableFormula (c' : Verifier.Circuit) (bus : Verifier.BusResult) (xi : E)
    (z : Vector E (tauMax c')) (v : Vector E (totalWidth c')) : E :=
  ∑ t : Fin c'.tables.length,
    prodWeight (tableCoordWeights c' bus.zeta t) z *
      tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then v[colPos c' ⟨t, ⟨j, hj⟩⟩] else 0)

/-- The circuit table sumcheck virtual polynomial over `stubInstance layout.stackLog`. -/
def circuitTableVirtual (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (bus : Verifier.BusResult) :
    Sumcheck.Virtual E E (TheOracle (stubInstance layout.stackLog)) Unit (tauMax c') (totalWidth c') where
  tables := fun ctx ↦ colTable c' layout (stubStack ctx.1.2)
  formula := tableFormula c' bus

/-! ## Degree bound (≤ 3 in each variable) -/

private theorem degreeLEAt_list_sum {n k d : ℕ} {α : Type} (l : List α)
    (f : α → Vector E n → E) (hf : ∀ a ∈ l, DegreeLEAt (f a) k d) :
    DegreeLEAt (fun z ↦ (l.map fun a ↦ f a z).sum) k d := by
  induction l with
  | nil => simpa using (DegreeLEAt.const (0 : E)).mono (Nat.zero_le d)
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))

private theorem degreeLEAt_monomial {n k : ℕ} (m : Verifier.Monomial)
    (col : ℕ → Vector E n → E) (hcol : ∀ j, DegreeLEAt (col j) k 1) :
    DegreeLEAt (fun z ↦ m.eval (fun j ↦ col j z)) k m.degree := by
  cases m with
  | one => exact DegreeLEAt.const 1
  | linear a => exact hcol a
  | quadratic a b => exact (hcol a).mul (hcol b)

private theorem degreeLEAt_expr {n k d : ℕ} (e : Verifier.Expr) (hd : e.degree ≤ d)
    (col : ℕ → Vector E n → E) (hcol : ∀ j, DegreeLEAt (col j) k 1) :
    DegreeLEAt (fun z ↦ e.eval (fun j ↦ col j z)) k d := by
  have hm_le : ∀ p ∈ e.terms, p.1.degree ≤ d := fun p hp ↦
    le_trans ((foldl_max_facts _ 0).2.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hd
  have hsum : (fun z ↦ e.eval (fun j ↦ col j z)) =
      fun z ↦ (e.terms.map fun p ↦ p.1.eval (fun j ↦ col j z) * Verifier.ew p.2).sum := by
    funext z; simp [Verifier.Expr.eval, sumE_eq_sum]
  rw [hsum]
  refine degreeLEAt_list_sum e.terms (fun p z ↦ p.1.eval (fun j ↦ col j z) * Verifier.ew p.2) ?_
  intro p hp
  have h1 := ((degreeLEAt_monomial p.1 col hcol).mono (hm_le p hp)).mul (DegreeLEAt.const (Verifier.ew p.2))
  simpa using h1

private theorem degreeLEAt_dot_const_left {n k d : ℕ} (ws : List E) {α : Type} (l : List α)
    (f : α → Vector E n → E) (hf : ∀ a ∈ l, DegreeLEAt (f a) k d) :
    DegreeLEAt (fun z ↦ dot ws (l.map fun a ↦ f a z)) k d := by
  induction ws generalizing l with
  | nil =>
    have : (fun z ↦ dot [] (l.map fun a ↦ f a z)) = fun _ ↦ 0 := by
      funext z; simp [dot]
    rw [this]; exact (DegreeLEAt.const (0 : E)).mono (Nat.zero_le d)
  | cons w ws' ih =>
    cases l with
    | nil =>
      have : (fun _ : Vector E n ↦ dot (w :: ws') ([] : List E)) = fun _ ↦ 0 := by
        funext z; simp [dot]
      simpa [this] using (DegreeLEAt.const (0 : E)).mono (Nat.zero_le d)
    | cons a rest =>
      have hdot : ∀ z, dot (w :: ws') ((a :: rest).map fun x ↦ f x z) =
          w * f a z + dot ws' (rest.map fun x ↦ f x z) := fun z ↦ by
        simp only [List.map_cons, dot_eq_sum, List.zipWith_cons_cons, List.sum_cons]
      simp_rw [hdot]
      exact (((DegreeLEAt.const w).mul (hf a List.mem_cons_self)).mono (by omega)).add
        (ih rest fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))

private theorem degreeLEAt_leaf {n k : ℕ} (tbl : Verifier.Table) (f : Verifier.Flush)
    (hfok : tbl.flushOk f = true) (weights : List E) (beta : E)
    (col : ℕ → Vector E n → E) (hcol : ∀ j, DegreeLEAt (col j) k 1) :
    DegreeLEAt (fun z ↦ Verifier.leaf f weights beta (fun j ↦ col j z)) k 2 := by
  unfold Verifier.leaf
  cases hg : f.gate with
  | none =>
    have hfp : DegreeLEAt (fun z ↦ beta + dot weights (f.coords.map fun e ↦ e.eval (fun j ↦ col j z))) k 2 := by
      refine ((DegreeLEAt.const beta).mono (Nat.zero_le 2)).add ?_
      refine degreeLEAt_dot_const_left weights f.coords (fun e z ↦ e.eval (fun j ↦ col j z)) ?_
      intro e _
      have hd2 : e.degree ≤ 2 := by
        refine (foldl_max_facts _ 0).2.2 2 (Nat.zero_le 2) fun x hx ↦ ?_
        obtain ⟨⟨m, _⟩, _, rfl⟩ := List.mem_map.mp hx
        cases m <;> simp [Verifier.Monomial.degree]
      exact degreeLEAt_expr e hd2 col hcol
    simpa [List.map_map] using hfp
  | some gate =>
    simp only [Verifier.Table.flushOk, hg, Bool.and_eq_true, Option.all_some] at hfok
    have hfp : DegreeLEAt (fun z ↦ beta + dot weights (f.coords.map fun e ↦ e.eval (fun j ↦ col j z))) k 1 := by
      refine ((DegreeLEAt.const beta).mono (Nat.zero_le 1)).add ?_
      refine degreeLEAt_dot_const_left weights f.coords (fun e z ↦ e.eval (fun j ↦ col j z)) ?_
      intro e he
      have hd1 : e.degree ≤ 1 := decide_eq_true_eq.mp (List.all_eq_true.mp hfok.2.2 e he)
      exact degreeLEAt_expr e hd1 col hcol
    have h1 : DegreeLEAt (fun z ↦ (1 : E) + col gate z *
        ((1 : E) + (beta + dot weights (f.coords.map fun e ↦ e.eval (fun j ↦ col j z))))) k 2 :=
      ((DegreeLEAt.const 1).mono (Nat.zero_le 2)).add
        ((hcol gate).mul (((DegreeLEAt.const 1).mono (Nat.zero_le 1)).add hfp))
    simpa [List.map_map] using h1

/-- The circuit table sumcheck virtual polynomial has individual degree at most `3`. -/
theorem circuitTableVirtual_degree {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (ctx : SumcheckRound.Ctx E (TheOracle (stubInstance layout.stackLog)) Unit) :
    IndividualDegreeLE ((circuitTableVirtual c' layout bus).summand ctx) 3 := by
  intro k
  have hwf_all : ∀ t : Fin c'.tables.length, c'.tables[t].wellFormed (t.val == c'.keccakTable) = true := by
    intro t
    have hval' := hval
    simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : (c'.tables[t], t.val) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t.val, by simp, by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  show DegreeLEAt (fun z ↦ ∑ t : Fin c'.tables.length,
      prodWeight (tableCoordWeights c' bus.zeta t) z *
        tableRowValue c' bus ctx.1.1 t
          (fun j ↦ if hj : j < c'.tables[t].width then
            ((circuitTableVirtual c' layout bus).values ctx z)[colPos c' ⟨t, ⟨j, hj⟩⟩] else 0)) k (1 + 2)
  refine DegreeLEAt.sum _ fun t _ ↦ (DegreeLEAt.prodWeight _).mul ?_
  let col (j : ℕ) (z : Vector E (tauMax c')) : E :=
    if hj : j < c'.tables[t].width then
      ((circuitTableVirtual c' layout bus).values ctx z)[colPos c' ⟨t, ⟨j, hj⟩⟩]
    else 0
  have hcol : ∀ j, DegreeLEAt (col j) k 1 := fun j ↦ by
    by_cases hj : j < c'.tables[t].width
    · have heq : col j = fun z ↦ evalMle ((circuitTableVirtual c' layout bus).tables ctx
          (colPos c' ⟨t, ⟨j, hj⟩⟩)) z := by
        funext z; dsimp only [col]; rw [dite_eq_left hj]; simp [Sumcheck.Virtual.values]
      rw [heq]; exact DegreeLEAt.evalMle _
    · have heq : col j = fun _ ↦ 0 := by
        funext z; dsimp only [col]; rw [dite_eq_right hj]
      rw [heq]; exact (DegreeLEAt.const 0).mono (Nat.zero_le 1)
  have hwf := hwf_all t
  simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
  unfold tableRowValue
  refine (degreeLEAt_dot_const_left _ c'.tables[t].constraints (fun e z ↦ e.eval (fun j ↦ col j z))
      fun e he ↦ ?_).add ?_
  · have he2 := List.all_eq_true.mp hwf.1.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he2
    exact degreeLEAt_expr e he2.1 col hcol
  · have hsum_sides : (fun z ↦ sumE ((List.range 2).map fun side ↦
        ((powers ctx.1.1 (nPowers c')).drop (nConstraints c')).getD side 0 *
        sumE (((bus.blocks.getD side []).filter (·.table = t.val)).map fun block ↦
          block.selector * Verifier.leaf block.flush bus.weights bus.beta (fun j ↦ col j z)))) =
      fun z ↦ ((List.range 2).map fun side ↦
        ((powers ctx.1.1 (nPowers c')).drop (nConstraints c')).getD side 0 *
        (((bus.blocks.getD side []).filter (·.table = t.val)).map fun block ↦
          block.selector * Verifier.leaf block.flush bus.weights bus.beta (fun j ↦ col j z)).sum).sum := by
      funext z; simp only [sumE_eq_sum]
    rw [hsum_sides]
    refine degreeLEAt_list_sum (List.range 2) _ fun side hside ↦ ?_
    have hs : side < 2 := List.mem_range.mp hside
    refine ((DegreeLEAt.const _).mul ?_).mono (by decide : 0 + 2 ≤ 2)
    refine degreeLEAt_list_sum ((bus.blocks.getD side []).filter (·.table = t.val)) _ fun blk hblk ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hblk
    obtain ⟨ht_lt, hfl_mem⟩ := hblks side hs blk hblk.1
    have hfl_t : blk.flush ∈ c'.tables[t].flushes := by
      have : (⟨blk.table, ht_lt⟩ : Fin c'.tables.length) = t := Fin.ext hblk.2
      rw [← this]; exact hfl_mem
    have hfok : c'.tables[t].flushOk blk.flush = true := List.all_eq_true.mp hwf.2 blk.flush hfl_t
    exact ((DegreeLEAt.const blk.selector).mul
      (degreeLEAt_leaf c'.tables[t] blk.flush hfok bus.weights bus.beta col hcol)).mono (by decide : 0 + 2 ≤ 2)

/-! ## Weighted sum over the Boolean cube = power batch of true values -/

/-- `powers xi n` at index `k < n` is `xi ^ k`. -/
theorem powers_getD (xi : E) : ∀ (n k : ℕ), k < n → (powers xi n).getD k 0 = xi ^ k := by
  have haux : ∀ (acc : E) (n k : ℕ), k < n → (powersFrom acc xi n).getD k 0 = acc * xi ^ k := by
    intro acc n
    induction n generalizing acc with
    | zero => intro _ hk; omega
    | succ n ih =>
      intro k hk
      cases k with
      | zero => simp [powersFrom]
      | succ k' =>
        simp only [powersFrom, List.getD_cons_succ]
        rw [ih (acc * xi) k' (by omega), pow_succ']
        ring
  intro n k hk
  have h := haux 1 n k hk
  simpa [powers] using h

theorem powers_length (xi : E) : ∀ n : ℕ, (powers xi n).length = n := by
  have haux : ∀ (acc : E) (n : ℕ), (powersFrom acc xi n).length = n := by
    intro acc n
    induction n generalizing acc with
    | zero => rfl
    | succ n ih => simp [powersFrom, ih]
  exact haux 1

/-- The true values of the `nConstraints + 3` batched claims on stack `q`: each constraint's
`eq(bus.zeta.take h, ·)`-weighted sum, followed by the two sides' form sums and `0` for the
count tree. -/
def circuitTrueValues (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (bus : Verifier.BusResult) (q : Column layout.stackLog) : Fin (nPowers c') → E :=
  Fin.append
    (fun k : Fin (nConstraints c') ↦
      let p := (consPos c').symm k
      ∑ z ∈ Finset.range (2 ^ c'.tables[p.1].logHeight),
        eqAt (bus.zeta.take c'.tables[p.1].logHeight) z *
          c'.tables[p.1].constraints[p.2].eval (fun j ↦ ofK (tableCol c' layout q p.1.val j z)))
    (fun s : Fin 3 ↦
      if s.val < 2 then
        ((bus.blocks.getD s.val []).map fun block ↦
          let table := c'.tables.getD block.table default
          block.selector *
            ∑ z ∈ Finset.range (2 ^ table.logHeight),
              eqAt (bus.zeta.take table.logHeight) z *
                Verifier.leaf block.flush bus.weights bus.beta
                  (fun j ↦ ofK (tableCol c' layout q block.table j z))).sum
      else 0)

/-- The claimed values of the `nConstraints + 3` batched claims: `0` for each constraint, then
`bus.totals[0..2]`. -/
def circuitClaimedValues (c' : Verifier.Circuit) (bus : Verifier.BusResult) : Fin (nPowers c') → E :=
  Fin.append (fun _ : Fin (nConstraints c') ↦ 0) (fun s : Fin 3 ↦ bus.totals.getD s.val 0)

private theorem list_sum_zipWith_eq_finset {α β : Type} (f : α → β → E) (a : List α) (b : List β)
    (da : α) (db : β) :
    (List.zipWith f a b).sum =
      ∑ i ∈ Finset.range (min a.length b.length), f (a.getD i da) (b.getD i db) := by
  rw [← list_sum_range_eq_finset_E]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi2
  have ha : i < a.length := lt_of_lt_of_le hi2 (min_le_left _ _)
  have hb : i < b.length := lt_of_lt_of_le hi2 (min_le_right _ _)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

theorem powerBatch_claimed_eq_dot (c' : Verifier.Circuit) (bus : Verifier.BusResult)
    (htot : bus.totals.length = 3) (xi : E) :
    powerBatch (circuitClaimedValues c' bus) xi =
      dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals := by
  unfold powerBatch circuitClaimedValues
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, zero_add]
  have hlen_drop : ((powers xi (nPowers c')).drop (nConstraints c')).length = 3 := by
    rw [List.length_drop, powers_length]; dsimp only [nPowers]; omega
  rw [dot_eq_sum, list_sum_zipWith_eq_finset (da := (0 : E)) (db := (0 : E)), hlen_drop, htot,
    min_self, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hget : ((powers xi (nPowers c')).drop (nConstraints c')).getD s.val 0 =
      xi ^ (nConstraints c' + s.val) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    exact powers_getD xi (nPowers c') (nConstraints c' + s.val) (by dsimp only [nPowers]; omega)
  rw [hget, mul_comm]
  rfl

theorem trueValues_eq_claimed_iff {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (q : Column layout.stackLog) :
    circuitTrueValues c' layout bus q = circuitClaimedValues c' bus ↔
      ConstraintsAtZeta c' layout bus.zeta q ∧ FormsAtZeta c' layout bus q := by
  constructor
  · intro h
    refine ⟨fun t ht e he ↦ ?_, ⟨fun side hs ↦ ?_, ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hk := congrFun h (Fin.castAdd 3 (consPos c' ⟨⟨t, ht⟩, ⟨i, hi⟩⟩))
      simp only [circuitTrueValues, circuitClaimedValues, Fin.append_left] at hk
      have heq : ∀ p : Σ t : Fin c'.tables.length, Fin c'.tables[t].constraints.length,
          p = ⟨⟨t, ht⟩, ⟨i, hi⟩⟩ →
          (∑ z ∈ Finset.range (2 ^ c'.tables[p.1].logHeight),
            eqAt (bus.zeta.take c'.tables[p.1].logHeight) z *
              c'.tables[p.1].constraints[p.2].eval (fun j ↦ ofK (tableCol c' layout q p.1.val j z))) = 0 →
          (∑ z ∈ Finset.range (2 ^ c'.tables[t].logHeight),
            eqAt (bus.zeta.take c'.tables[t].logHeight) z *
              c'.tables[t].constraints[i].eval (fun j ↦ ofK (tableCol c' layout q t j z))) = 0 := by
        rintro _ rfl h0; exact h0
      exact heq _ (Equiv.symm_apply_apply _ _) hk
    · have hk := congrFun h (Fin.natAdd (nConstraints c') ⟨side, by omega⟩)
      simp only [circuitTrueValues, circuitClaimedValues, Fin.append_right, hs, ↓reduceIte] at hk
      exact hk
    · have hk := congrFun h (Fin.natAdd (nConstraints c') ⟨2, by decide⟩)
      simp only [circuitTrueValues, circuitClaimedValues, Fin.append_right,
        show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte] at hk
      exact hk.symm
  · rintro ⟨hc, hf⟩
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [circuitTrueValues, circuitClaimedValues, Fin.append_left]
      exact hc _ _ _ (List.getElem_mem _)
    | right s =>
      simp only [circuitTrueValues, circuitClaimedValues, Fin.append_right]
      split_ifs with hs
      · exact hf.1 s.val hs
      · have hs2 : s.val = 2 := by omega
        rw [hs2, hf.2]

private theorem lagrangeBasis_eq_eqAt {n : ℕ} (zeta : List E) (hn : n ≤ zeta.length)
    (y : Fin (2 ^ n)) :
    (lagrangeBasis (vecOf n (zeta.take n)))[y] = eqAt (zeta.take n) y.val := by
  have h1 := lagrangeBasis_getElem_nat (vecOf n (zeta.take n)) y.isLt
  rw [Fin.getElem_fin, h1]
  have hlen : (zeta.take n).length = n := List.length_take_of_le hn
  rw [eqAt_prod _ y.val, hlen, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [vecOf, Fin.getElem_fin, Vector.getElem_ofFn]
  by_cases hbit : y.val.testBit b.val
  · simp [hbit]
  · simp [hbit, CharTwo.sub_eq_add]

/-- For a valid circuit, every column referenced by a constraint or flush is `< table.width`, so
`tableRowValue` at the boolean row agrees whether out-of-range columns return `0` or `tableCol`. -/
theorem expr_eval_eq_of_inRange {tbl : Verifier.Table} {e : Verifier.Expr}
    (hin : tbl.inRange e = true) {f g : ℕ → E} (hfg : ∀ j < tbl.width, f j = g j) :
    e.eval f = e.eval g := by
  have hin' : ∀ c ∈ e.columns, c < tbl.width := fun c hc ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp hin c hc)
  unfold Verifier.Expr.eval
  refine congrArg sumE (List.map_congr_left fun ⟨m, c⟩ hm ↦ congrArg (· * Verifier.ew c) ?_)
  cases m with
  | one => rfl
  | linear a =>
    exact hfg a (hin' a (List.mem_flatMap.mpr ⟨(.linear a, c), hm, List.mem_singleton_self a⟩))
  | quadratic a b =>
    have ha := hfg a (hin' a (List.mem_flatMap.mpr ⟨(.quadratic a b, c), hm,
      by simp [Verifier.Monomial.columns]⟩))
    have hb := hfg b (hin' b (List.mem_flatMap.mpr ⟨(.quadratic a b, c), hm,
      by simp [Verifier.Monomial.columns]⟩))
    simp [Verifier.Monomial.eval, ha, hb]

theorem leaf_eq_of_flushOk {tbl : Verifier.Table} {fl : Verifier.Flush}
    (hfok : tbl.flushOk fl = true) (weights : List E) (beta : E)
    {f g : ℕ → E} (hfg : ∀ j < tbl.width, f j = g j) :
    Verifier.leaf fl weights beta f = Verifier.leaf fl weights beta g := by
  simp only [Verifier.Table.flushOk, Bool.and_eq_true] at hfok
  have hcoords : fl.coords.map (·.eval f) = fl.coords.map (·.eval g) :=
    List.map_congr_left fun e he ↦
      expr_eval_eq_of_inRange (List.all_eq_true.mp hfok.1.2 e he) hfg
  unfold Verifier.leaf
  rw [hcoords]
  cases hg : fl.gate with
  | none => rfl
  | some gate =>
    simp only [hg, Option.all_some, Bool.and_eq_true] at hfok
    have hgb := hfok.2.1
    unfold Verifier.Table.gateBoolean Verifier.Table.column? at hgb
    have hlt : gate < tbl.width := by
      by_contra hge
      rw [List.getElem?_eq_none (by unfold Verifier.Table.width at hge; omega)] at hgb
      simp at hgb
    dsimp only
    rw [hfg gate hlt]

private theorem list_pull_sum {n : ℕ} (w : ℕ → E) (c : E) (l : List Verifier.Block)
    (g : Verifier.Block → ℕ → E) :
    (∑ y : Fin n, w y.val * (c * (l.map fun blk ↦ blk.selector * g blk y.val).sum)) =
      c * (l.map fun blk ↦ blk.selector * ∑ y ∈ Finset.range n, w y * g blk y).sum := by
  induction l with
  | nil => simp
  | cons blk rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih]
    refine congrArg (· + _) ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun y _ ↦ by ring

private theorem tableRowValue_at_boolVec {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (xi : E) (q : Column layout.stackLog) (t : Fin c'.tables.length)
    (y : Fin (2 ^ c'.tables[t].logHeight)) :
    tableRowValue c' bus xi t (fun j ↦ if _hj : j < c'.tables[t].width then
      evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
        ofK (tableCol c' layout q t.val j x.val)) (boolVec y) else 0) =
    (∑ i : Fin c'.tables[t].constraints.length,
      xi ^ (consPos c' ⟨t, i⟩ : ℕ) *
        c'.tables[t].constraints[i].eval (fun j ↦ ofK (tableCol c' layout q t.val j y.val))) +
    ∑ side ∈ Finset.range 2,
      xi ^ (nConstraints c' + side) *
        (((bus.blocks.getD side []).filter (·.table = t.val)).map fun block ↦
          block.selector *
            Verifier.leaf block.flush bus.weights bus.beta
              (fun j ↦ ofK (tableCol c' layout q t.val j y.val))).sum := by
  have hwf : c'.tables[t].wellFormed (t.val == c'.keccakTable) = true := by
    have hval' := hval
    simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : (c'.tables[t], t.val) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t.val, by simp, by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
  have hcol_y : ∀ j < c'.tables[t].width,
      (if hj : j < c'.tables[t].width then
        evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
          ofK (tableCol c' layout q t.val j x.val)) (boolVec y) else 0) =
      ofK (tableCol c' layout q t.val j y.val) := fun j hj ↦ by
    rw [dite_eq_left hj, evalMle_boolVec, Fin.getElem_fin, Vector.getElem_ofFn]
  unfold tableRowValue
  refine congrArg₂ (· + ·) ?_ ?_
  · set cur := ((c'.tables.take t.val).map (·.constraints.length)).sum
    have hcur_le : cur + c'.tables[t].constraints.length ≤ nConstraints c' := by
      unfold nConstraints
      have hsplit : c'.tables = c'.tables.take t.val ++ c'.tables[t.val] :: c'.tables.drop (t.val + 1) := by
        conv_lhs => rw [← List.take_append_drop t.val c'.tables]
        rw [List.drop_eq_getElem_cons t.isLt]
      have hsum_eq := congrArg (fun l : List Verifier.Table ↦ (l.map (·.constraints.length)).sum) hsplit
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum_eq
      change cur + c'.tables[t.val].constraints.length ≤ (c'.tables.map (·.constraints.length)).sum
      rw [hsum_eq]
      omega
    have hlen1 : ((((powers xi (nPowers c')).take (nConstraints c')).drop cur).take
        c'.tables[t].constraints.length).length = c'.tables[t].constraints.length := by
      rw [List.length_take, List.length_drop, List.length_take, powers_length]
      dsimp only [nPowers]; omega
    rw [dot_eq_sum, list_sum_zipWith_eq_finset (· * ·) _ _ (0 : E) (0 : E), hlen1,
      List.length_map, min_self, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : ((((powers xi (nPowers c')).take (nConstraints c')).drop cur).take
        c'.tables[t].constraints.length).getD i.val 0 = xi ^ (consPos c' ⟨t, i⟩ : ℕ) := by
      rw [consPos_val, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt,
        List.getElem?_drop, List.getElem?_take_of_lt (by omega : cur + i.val < nConstraints c'),
        ← List.getD_eq_getElem?_getD]
      exact powers_getD xi (nPowers c') (cur + i.val) (by dsimp only [nPowers]; omega)
    have heval : (c'.tables[t].constraints.map (·.eval fun j ↦
        if hj : j < c'.tables[t].width then
          evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
            ofK (tableCol c' layout q t.val j x.val)) (boolVec y)
        else 0)).getD i.val 0 =
        c'.tables[t].constraints[i].eval (fun j ↦ ofK (tableCol c' layout q t.val j y.val)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        Option.map_some, Option.getD_some]
      have hin := List.all_eq_true.mp hwf.1.2 c'.tables[t].constraints[i] (List.getElem_mem i.isLt)
      simp only [Bool.and_eq_true] at hin
      exact expr_eval_eq_of_inRange hin.2 hcol_y
    rw [hpow, heval]
  · rw [sumE_eq_sum, list_sum_range_eq_finset_E]
    refine Finset.sum_congr rfl fun side hside ↦ ?_
    have hs := Finset.mem_range.mp hside
    have hpow : ((powers xi (nPowers c')).drop (nConstraints c')).getD side 0 =
        xi ^ (nConstraints c' + side) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      exact powers_getD xi (nPowers c') (nConstraints c' + side) (by dsimp only [nPowers]; omega)
    rw [hpow, sumE_eq_sum]
    refine congrArg (xi ^ (nConstraints c' + side) * ·)
      (congrArg List.sum (List.map_congr_left fun blk hblk ↦ ?_))
    simp only [List.mem_filter, decide_eq_true_eq] at hblk
    obtain ⟨ht_lt, hfl_mem⟩ := hblks side hs blk hblk.1
    have hfl_t : blk.flush ∈ c'.tables[t].flushes := by
      have : (⟨blk.table, ht_lt⟩ : Fin c'.tables.length) = t := Fin.ext hblk.2
      rw [← this]; exact hfl_mem
    have hfok : c'.tables[t].flushOk blk.flush = true := List.all_eq_true.mp hwf.2 blk.flush hfl_t
    exact congrArg (blk.selector * ·) (leaf_eq_of_flushOk hfok bus.weights bus.beta hcol_y)

private theorem weightedSum_table_cube {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hzeta : bus.zeta.length = Verifier.busDepth c')
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (xi : E) (q : Column layout.stackLog) (t : Fin c'.tables.length) :
    weightedCubeSum (fun _ ↦ ((1 : E), (1 : E))) (fun z ↦
      prodWeight (tableCoordWeights c' bus.zeta t) z *
        tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then
          ((circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ()) z)[colPos c' ⟨t, ⟨j, hj⟩⟩] else 0)) =
    (∑ i : Fin c'.tables[t].constraints.length,
      xi ^ (consPos c' ⟨t, i⟩ : ℕ) *
        ∑ y ∈ Finset.range (2 ^ c'.tables[t].logHeight),
          eqAt (bus.zeta.take c'.tables[t].logHeight) y *
            c'.tables[t].constraints[i].eval (fun j ↦ ofK (tableCol c' layout q t.val j y))) +
    ∑ side ∈ Finset.range 2,
      xi ^ (nConstraints c' + side) *
        (((bus.blocks.getD side []).filter (·.table = t.val)).map fun block ↦
          block.selector *
            ∑ y ∈ Finset.range (2 ^ c'.tables[t].logHeight),
              eqAt (bus.zeta.take c'.tables[t].logHeight) y *
                Verifier.leaf block.flush bus.weights bus.beta
                  (fun j ↦ ofK (tableCol c' layout q t.val j y))).sum := by
  rw [weightedCubeSum_one_prodWeight]
  have hlow_fun : (fun z ↦ tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then
        ((circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ()) z)[colPos c' ⟨t, ⟨j, hj⟩⟩] else 0)) =
      fun z ↦ (fun y ↦ tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then
        evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
          ofK (tableCol c' layout q t.val j x.val)) y else 0))
        (lowCoords (tauMax_ge_tableLog c' t.isLt) z) := by
    funext z; congr 1; funext j
    split_ifs with hj
    · simp only [Sumcheck.Virtual.values, circuitTableVirtual, Fin.getElem_fin, Vector.getElem_ofFn]
      exact evalMle_colTable c' layout q t ⟨j, hj⟩ z
    · rfl
  rw [hlow_fun, weightedCubeSum_lowCoords (tauMax_ge_tableLog c' t.isLt)
    (tableCoordWeights c' bus.zeta t)
    (fun b hb ↦ by simp [tableCoordWeights, not_lt.mpr hb])
    (fun y ↦ tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then
      evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
        ofK (tableCol c' layout q t.val j x.val)) y else 0))]
  have htle : c'.tables[t].logHeight ≤ bus.zeta.length := by
    rw [hzeta]; exact (busDepth_ge_tableLog hval).1 t.val t.isLt
  have hw_eq : (fun a : Fin c'.tables[t.val].logHeight ↦
        tableCoordWeights c' bus.zeta t (Fin.castLE (tauMax_ge_tableLog c' t.isLt) a)) =
      fun a : Fin c'.tables[t.val].logHeight ↦
        (1 - (vecOf c'.tables[t.val].logHeight (bus.zeta.take c'.tables[t.val].logHeight))[a],
          (vecOf c'.tables[t.val].logHeight (bus.zeta.take c'.tables[t.val].logHeight))[a]) := by
    funext a
    simp only [tableCoordWeights, Fin.val_castLE, Fin.getElem_fin, a.isLt, ↓reduceIte, vecOf,
      Vector.getElem_ofFn]
    have ha1 : a.val < (bus.zeta.take c'.tables[t.val].logHeight).length := by
      rw [List.length_take_of_le (by exact htle)]; exact a.isLt
    have ha2 : a.val < bus.zeta.length := lt_of_lt_of_le a.isLt htle
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
  rw [hw_eq, weightedCubeSum_eq]
  have hlag : ∀ y : Fin (2 ^ c'.tables[t.val].logHeight),
      (lagrangeBasis (vecOf c'.tables[t.val].logHeight (bus.zeta.take c'.tables[t.val].logHeight)))[y] =
        eqAt (bus.zeta.take c'.tables[t.val].logHeight) y.val :=
    lagrangeBasis_eq_eqAt bus.zeta htle
  have hrow_pt : ∀ y : Fin (2 ^ c'.tables[t.val].logHeight),
      tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then
        evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
          ofK (tableCol c' layout q t.val j x.val)) (boolVec y) else 0) = _ :=
    fun y ↦ tableRowValue_at_boolVec hval hblks xi q t y
  simp_rw [hrow_pt, hlag, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun y _ ↦ by simp only [Fin.getElem_fin]; ring
  · conv_lhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun side _ ↦ ?_
    simp only [Fin.getElem_fin]
    exact list_pull_sum (n := 2 ^ c'.tables[t.val].logHeight)
      (fun y ↦ eqAt (bus.zeta.take c'.tables[t.val].logHeight) y)
      (xi ^ (nConstraints c' + side))
      ((bus.blocks.getD side []).filter (·.table = t.val))
      (fun blk y ↦ Verifier.leaf blk.flush bus.weights bus.beta
        (fun j ↦ ofK (tableCol c' layout q t.val j y)))

/-- **The sum of `circuitTableVirtual` over the Boolean cube** equals the power batch of
`circuitTrueValues` at `xi`. -/
theorem weightedSum_circuitTableVirtual {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hzeta : bus.zeta.length = Verifier.busDepth c')
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (xi : E) (q : Column layout.stackLog) :
    Sumcheck.weightedSum (circuitTableVirtual c' layout bus) Sumcheck.unitWeights
        ((xi, mkStubOracle q), ()) =
      powerBatch (circuitTrueValues c' layout bus q) xi := by
  have hfold : (circuitTableVirtual c' layout bus).summand ((xi, mkStubOracle q), ()) =
      fun z ↦ ∑ t : Fin c'.tables.length,
        prodWeight (tableCoordWeights c' bus.zeta t) z *
          tableRowValue c' bus xi t (fun j ↦ if hj : j < c'.tables[t].width then
            ((circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ()) z)[colPos c' ⟨t, ⟨j, hj⟩⟩] else 0) :=
    rfl
  unfold Sumcheck.weightedSum Sumcheck.unitWeights
  rw [hfold, weightedCubeSum_finsetSum,
    Finset.sum_congr rfl fun t _ ↦ weightedSum_table_cube hval hzeta hblks xi q t,
    Finset.sum_add_distrib]
  unfold powerBatch circuitTrueValues
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← (consPos c').sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : ∀ p : Σ t : Fin c'.tables.length, Fin c'.tables[t].constraints.length, p = ⟨t, i⟩ →
        xi ^ (consPos c' ⟨t, i⟩ : ℕ) *
          (∑ y ∈ Finset.range (2 ^ c'.tables[t].logHeight),
            eqAt (bus.zeta.take c'.tables[t].logHeight) y *
              c'.tables[t].constraints[i].eval (fun j ↦ ofK (tableCol c' layout q t.val j y))) =
        (∑ z ∈ Finset.range (2 ^ c'.tables[p.1].logHeight),
          eqAt (bus.zeta.take c'.tables[p.1].logHeight) z *
            c'.tables[p.1].constraints[p.2].eval (fun j ↦ ofK (tableCol c' layout q p.1.val j z))) *
          xi ^ ((Fin.castAdd 3 (consPos c' ⟨t, i⟩)) : ℕ) := by
      rintro _ rfl; rw [Fin.val_castAdd, mul_comm]
    exact heq _ (Equiv.symm_apply_apply _ _)
  · rw [Finset.sum_comm]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) < 2 by decide,
      show (1 : ℕ) < 2 by decide, show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hside_part : ∀ side (hs : side < 2),
        (∑ t : Fin c'.tables.length,
          xi ^ (nConstraints c' + side) *
            (((bus.blocks.getD side []).filter (·.table = t.val)).map fun block ↦
              block.selector *
                ∑ y ∈ Finset.range (2 ^ c'.tables[t].logHeight),
                  eqAt (bus.zeta.take c'.tables[t].logHeight) y *
                    Verifier.leaf block.flush bus.weights bus.beta
                      (fun j ↦ ofK (tableCol c' layout q t.val j y))).sum) =
        ((bus.blocks.getD side []).map fun block ↦
          let table := c'.tables.getD block.table default
          block.selector *
            ∑ y ∈ Finset.range (2 ^ table.logHeight),
              eqAt (bus.zeta.take table.logHeight) y *
                Verifier.leaf block.flush bus.weights bus.beta
                  (fun j ↦ ofK (tableCol c' layout q block.table j y))).sum *
          xi ^ (nConstraints c' + side) := by
      intro side hs
      rw [← Finset.mul_sum, mul_comm]
      refine congrArg (· * xi ^ (nConstraints c' + side)) ?_
      have hpart : ∀ (f : Verifier.Block → E) (l : List Verifier.Block),
          (∀ blk ∈ l, blk.table < c'.tables.length) →
          (∑ t : Fin c'.tables.length, ((l.filter (·.table = t.val)).map f).sum) =
          (l.map f).sum := by
        intro f l hl
        induction l with
        | nil => simp
        | cons blk rest ih =>
          have hbt : blk.table < c'.tables.length := hl blk List.mem_cons_self
          rw [List.map_cons, List.sum_cons, ← ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]
          have hstep : ∀ t : Fin c'.tables.length,
              (((blk :: rest).filter (·.table = t.val)).map f).sum =
              (if t = ⟨blk.table, hbt⟩ then f blk else 0) +
              ((rest.filter (·.table = t.val)).map f).sum := by
            intro t
            by_cases htb : t = ⟨blk.table, hbt⟩
            · subst htb; simp
            · have hne : blk.table ≠ t.val := fun heq ↦ htb (Fin.ext heq.symm)
              simp [htb, hne]
          simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
      let f : Verifier.Block → E := fun block ↦
        let table := c'.tables.getD block.table default
        block.selector *
          ∑ y ∈ Finset.range (2 ^ table.logHeight),
            eqAt (bus.zeta.take table.logHeight) y *
              Verifier.leaf block.flush bus.weights bus.beta
                (fun j ↦ ofK (tableCol c' layout q block.table j y))
      rw [← hpart f (bus.blocks.getD side []) fun blk hblk ↦ (hblks side hs blk hblk).1]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg List.sum (List.map_congr_left fun blk hblk ↦ ?_)
      have hbt : blk.table = t.val := by
        simp only [List.mem_filter, decide_eq_true_eq] at hblk; exact hblk.2
      dsimp only [f]
      rw [hbt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
      rfl
    rw [hside_part 0 (by decide), hside_part 1 (by decide)]
    rfl

/-! ## The Keccak middle-state zero-test invariant -/

/-- Lane `l` of the difference between the first 12 rounds of segment 0 and committed segment 1. -/
def midDelta (layout : Verifier.CircuitLayout) (q : Column layout.stackLog)
    (l : Fin 25) (x : ℕ) : E :=
  if x < 2 ^ layout.keccakLogSteps then
    ofK (laneWord (roundsFrom 0 12 (inState layout.keccakLogSteps (qkCol layout q) 0 x)) l.val) -
    ofK (qkCol layout q (x + 2 ^ layout.keccakLogSteps * (25 + l.val)))
  else 0

/-- The sumcheck invariant carrying `RegionValid` into `KeccakGkr.midAgree`. -/
def circuitMidInv (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (ctx : SumcheckRound.Ctx E (TheOracle (stubInstance layout.stackLog)) Unit)
    (j : ℕ) (cv : Vector E j) : Prop :=
  ∀ l : Fin 25, KeccakZero.ZeroOnHi (midDelta layout (stubStack ctx.1.2) l)
    ((cv.toList.drop (tauMax c' - layout.keccakLogSteps)).reverse) layout.keccakLogSteps

theorem circuitMidInv_zero_iff (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (ctx : SumcheckRound.Ctx E (TheOracle (stubInstance layout.stackLog)) Unit) :
    circuitMidInv c' layout ctx 0 #v[] ↔
      RegionValid layout.keccakLogSteps (qkCol layout (stubStack ctx.1.2)) := by
  unfold circuitMidInv RegionValid
  simp only [Vector.toList_mk, List.drop_nil, List.reverse_nil, KeccakZero.zeroOnHi_nil, midDelta]
  constructor
  · intro h x hx
    apply Vector.ext
    intro l hl
    have h1 := h ⟨l, hl⟩ x hx
    rw [ite_eq_left hx, sub_eq_zero] at h1
    have hk := ofK_inj h1
    have hlane : Keccak.lane (roundsFrom 0 12 (inState layout.keccakLogSteps
        (qkCol layout (stubStack ctx.1.2)) 0 x)) l =
        K.lane (qkCol layout (stubStack ctx.1.2) (x + 2 ^ layout.keccakLogSteps * (25 + l))) := by
      have hkl := congrArg K.lane hk
      simpa [laneWord] using hkl
    rw [← lane_eq _ hl, ← lane_eq _ hl, lane_inState _ _ 1 x hl, Nat.mul_one, hlane]
  · intro h l x hx
    rw [ite_eq_left hx, sub_eq_zero]
    refine congrArg ofK ?_
    have hx' := congrArg (fun st ↦ Keccak.lane st l.val) (h x hx)
    rw [lane_inState _ _ 1 x l.isLt] at hx'
    simp only [laneWord, Nat.mul_one] at hx' ⊢
    rw [← hx', K.ofLane_lane]

private theorem keccakZero_eqAt_eq : ∀ (pt : List E) (w : ℕ), KeccakZero.eqAt pt w = eqAt pt w
  | [], _ => rfl
  | a :: pt, w => by
    simp only [KeccakZero.eqAt, eqAt_cons, keccakZero_eqAt_eq pt, CharTwo.sub_eq_add]

theorem circuitMidInv_full_iff {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (ctx : SumcheckRound.Ctx E (TheOracle (stubInstance layout.stackLog)) Unit)
    (cv : Vector E (tauMax c')) :
    circuitMidInv c' layout ctx (tauMax c') cv ↔
      midAgree layout.keccakLogSteps (qkCol layout (stubStack ctx.1.2))
        (cv.toList.reverse.take layout.keccakLogSteps) := by
  have hle := (keccakLogSteps_le_tauMax hval hlay).1
  have hdrop_rev : (cv.toList.drop (tauMax c' - layout.keccakLogSteps)).reverse =
      cv.toList.reverse.take layout.keccakLogSteps := by
    have hl : cv.toList.length = tauMax c' := by simp
    have h1 : cv.toList.reverse.take layout.keccakLogSteps =
        (cv.toList.drop (cv.toList.length - layout.keccakLogSteps)).reverse := by
      have hsplit := List.take_append_drop (cv.toList.length - layout.keccakLogSteps) cv.toList
      have hrev : cv.toList.reverse =
          (cv.toList.drop (cv.toList.length - layout.keccakLogSteps)).reverse ++
          (cv.toList.take (cv.toList.length - layout.keccakLogSteps)).reverse := by
        conv_lhs => rw [← hsplit, List.reverse_append]
      rw [hrev, List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp; omega)]
    rw [h1, hl]
  have hlen : (cv.toList.reverse.take layout.keccakLogSteps).length = layout.keccakLogSteps := by
    rw [List.length_take_of_le (by simp; omega)]
  unfold circuitMidInv midAgree
  rw [hdrop_rev]
  simp only [KeccakZero.zeroOnHi_full _ hlen, keccakZero_eqAt_eq]
  constructor
  · intro h l hl
    have h0 := h ⟨l, hl⟩
    unfold stepMle
    have hsub : (∑ x ∈ Finset.range (2 ^ layout.keccakLogSteps),
        eqAt (cv.toList.reverse.take layout.keccakLogSteps) x *
          midDelta layout (stubStack ctx.1.2) ⟨l, hl⟩ x) =
      (∑ x ∈ Finset.range (2 ^ layout.keccakLogSteps),
        eqAt (cv.toList.reverse.take layout.keccakLogSteps) x *
          ofK (laneWord (roundsFrom 0 12 (inState layout.keccakLogSteps
            (qkCol layout (stubStack ctx.1.2)) 0 x)) l)) -
      (∑ x ∈ Finset.range (2 ^ layout.keccakLogSteps),
        eqAt (cv.toList.reverse.take layout.keccakLogSteps) x *
          ofK (qkCol layout (stubStack ctx.1.2) (x + 2 ^ layout.keccakLogSteps * (25 + l)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [midDelta, ite_eq_left (Finset.mem_range.mp hx), mul_sub]
    rw [hsub, sub_eq_zero] at h0
    exact h0
  · intro h l
    have h0 := h l.val l.isLt
    unfold stepMle at h0
    have hsub : (∑ x ∈ Finset.range (2 ^ layout.keccakLogSteps),
        eqAt (cv.toList.reverse.take layout.keccakLogSteps) x *
          midDelta layout (stubStack ctx.1.2) l x) =
      (∑ x ∈ Finset.range (2 ^ layout.keccakLogSteps),
        eqAt (cv.toList.reverse.take layout.keccakLogSteps) x *
          ofK (laneWord (roundsFrom 0 12 (inState layout.keccakLogSteps
            (qkCol layout (stubStack ctx.1.2)) 0 x)) l.val)) -
      (∑ x ∈ Finset.range (2 ^ layout.keccakLogSteps),
        eqAt (cv.toList.reverse.take layout.keccakLogSteps) x *
          ofK (qkCol layout (stubStack ctx.1.2) (x + 2 ^ layout.keccakLogSteps * (25 + l.val)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [midDelta, ite_eq_left (Finset.mem_range.mp hx), mul_sub]
    rw [hsub, sub_eq_zero]
    exact h0

theorem circuitMidInv_sound {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (ctx : SumcheckRound.Ctx E (TheOracle (stubInstance layout.stackLog)) Unit)
    (j : ℕ) (cv : Vector E j) (hj : j < tauMax c')
    (hne : ¬ circuitMidInv c' layout ctx j cv) :
    Nat.card {ch : E // circuitMidInv c' layout ctx (j + 1) (cv.push ch)} ≤ 3 := by
  have hle := (keccakLogSteps_le_tauMax hval hlay).1
  set d := tauMax c' - layout.keccakLogSteps
  by_cases hjd : j < d
  · have hdrop1 : cv.toList.drop d = [] := List.drop_eq_nil_of_le (by simp; omega)
    have hdrop2 : ∀ ch : E, (cv.push ch).toList.drop d = [] := fun ch ↦
      List.drop_eq_nil_of_le (by simp; omega)
    have hempty : IsEmpty {ch : E // circuitMidInv c' layout ctx (j + 1) (cv.push ch)} := by
      refine ⟨fun ⟨ch, hch⟩ ↦ hne ?_⟩
      unfold circuitMidInv at hch ⊢
      rw [hdrop1]; rw [hdrop2 ch] at hch; exact hch
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le 3
  · have hdrop_push : ∀ ch : E,
        ((cv.push ch).toList.drop d).reverse = ch :: (cv.toList.drop d).reverse := fun ch ↦ by
      rw [Vector.toList_push, List.drop_append_of_le_length (by simp; omega), List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    have hacc_lt : (cv.toList.drop d).reverse.length < layout.keccakLogSteps := by
      simp; omega
    have hcard := KeccakZero.card_forall_zeroOnHi_cons_le
      (midDelta layout (stubStack ctx.1.2)) hacc_lt hne
    refine le_trans ?_ (le_trans hcard (by decide))
    have := Fintype.ofFinite E
    refine Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, ?_⟩)
      fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :)
    intro l
    have hx := x.2 l
    rwa [hdrop_push x.1] at hx

/-- The sumcheck family for `tablePhase`. -/
noncomputable abbrev circuitTableFamily (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (bus : Verifier.BusResult) :
    SumcheckRound.Family E E (TheOracle (stubInstance layout.stackLog)) Unit 3 :=
  Sumcheck.familyInv (circuitTableVirtual c' layout bus) Sumcheck.unitWeights
    TableSumcheck.nodes (circuitMidInv c' layout)

theorem circuitTableFamily_consistent {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes) :
    (circuitTableFamily c' layout bus).Consistent (tauMax c') :=
  Sumcheck.familyInv_consistent (circuitTableVirtual c' layout bus) Sumcheck.unitWeights
    TableSumcheck.nodes (circuitTableVirtual_degree hval hblks)
    TableSumcheck.nodes_injective (circuitMidInv c' layout)

theorem circuitTableFamily_sound {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hlay : Verifier.CircuitLayout.new c' = some layout) :
    (circuitTableFamily c' layout bus).Sound (tauMax c') :=
  fun ctx j cv hj hne ↦ circuitMidInv_sound hval hlay ctx j cv hj hne

/-! ## Escape probability of `xi` -/

/-- Escape probability of `xi` per candidate: `(nPowers c' - 1) / |E|`. -/
noncomputable def xiError (c' : Verifier.Circuit) : ℝ≥0∞ :=
  ((nPowers c' - 1 : ℕ) : ℝ≥0∞) / Fintype.card E

/-- Lead exposed by `tablePhase` to the preceding bus phase: `0` whenever `grindingBits` is
nonzero, and `xiError c'` otherwise. -/
noncomputable def tableLead (c' : Verifier.Circuit) : ℝ≥0∞ :=
  if grindingBits (nPowers c' - 1) = 0 then xiError c' else 0

open Classical in
theorem xi_escape_le {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hzeta : bus.zeta.length = Verifier.busDepth c')
    (htot : bus.totals.length = 3)
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (q : Column layout.stackLog)
    (hbad : ¬ (RegionValid layout.keccakLogSteps (qkCol layout q) ∧
      ConstraintsAtZeta c' layout bus.zeta q ∧ FormsAtZeta c' layout bus q)) :
    (Fintype.card E : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun xi : E ↦
        (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
          mkStubOracle q), ()) ∈
        SumcheckRound.rel (circuitTableFamily c' layout bus) 0).card : ℝ≥0∞) ≤
      xiError c' := by
  have hrel0 : ∀ xi : E,
      (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
          mkStubOracle q), ()) ∈
        SumcheckRound.rel (circuitTableFamily c' layout bus) 0 ↔
      powerBatch (circuitClaimedValues c' bus) xi =
        powerBatch (circuitTrueValues c' layout bus q) xi ∧
      RegionValid layout.keccakLogSteps (qkCol layout q) := fun xi ↦ by
    rw [Sumcheck.rel_zero_inv, Sumcheck.relIn, Set.mem_ofPred_eq]
    dsimp only [SumcheckRound.ctxOf]
    rw [← powerBatch_claimed_eq_dot c' bus htot xi,
      weightedSum_circuitTableVirtual hval hzeta hblks xi q,
      circuitMidInv_zero_iff]
  by_cases hreg : RegionValid layout.keccakLogSteps (qkCol layout q)
  · have hne : circuitClaimedValues c' bus ≠ circuitTrueValues c' layout bus q := fun heq ↦
      hbad ⟨hreg, (trueValues_eq_claimed_iff q).mp heq.symm⟩
    have hsub : (Finset.univ.filter fun xi : E ↦
        (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
          mkStubOracle q), ()) ∈
        SumcheckRound.rel (circuitTableFamily c' layout bus) 0) ⊆
      Finset.univ.filter fun xi : E ↦
        powerBatch (circuitClaimedValues c' bus) xi =
          powerBatch (circuitTrueValues c' layout bus q) xi := by
      intro xi hxi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi ⊢
      exact ((hrel0 xi).mp hxi).1
    have hcard : (Finset.univ.filter fun xi : E ↦
        (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
          mkStubOracle q), ()) ∈
        SumcheckRound.rel (circuitTableFamily c' layout bus) 0).card ≤ nPowers c' - 1 :=
      le_trans (Finset.card_le_card hsub)
        (card_false_batch_le _ _ (Function.ne_iff.mp hne))
    calc (Fintype.card E : ℝ≥0∞)⁻¹ * _
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ((nPowers c' - 1 : ℕ) : ℝ≥0∞) := by gcongr
      _ = xiError c' := by rw [xiError, ENNReal.div_eq_inv_mul]
  · have hempty : (Finset.univ.filter fun xi : E ↦
        (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
          mkStubOracle q), ()) ∈
        SumcheckRound.rel (circuitTableFamily c' layout bus) 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro xi _ hxi
      exact hreg ((hrel0 xi).mp hxi).2
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact zero_le

/-! ## Reading per-table evaluations -/

/-- Lead of `tables.mapM (fun table ↦ readScalars table.width)`: `0` if any table has positive
width, else `T`. -/
def readTablesLead (tables : List Verifier.Table) (T : ℝ≥0∞) : ℝ≥0∞ :=
  if tables.any (fun t ↦ decide (0 < t.width)) then 0 else T

theorem readTablesLead_le (tables : List Verifier.Table) (T : ℝ≥0∞) :
    readTablesLead tables T ≤ T := by
  unfold readTablesLead; split_ifs <;> simp

theorem readTablesLead_valid {c' : Verifier.Circuit} (hval : c'.validate = true) (T : ℝ≥0∞) :
    readTablesLead c'.tables T = 0 := by
  unfold readTablesLead
  have hval' := hval
  simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
  rcases hk : c'.tables[c'.keccakTable]? with _ | kt
  · simp [hk] at hval'
  · simp only [hk, beq_iff_eq] at hval'
    have hkt_mem : kt ∈ c'.tables := List.mem_of_getElem? hk
    have hw : 0 < kt.width := by
      rw [hval'.2]; simp [Verifier.keccakComponent, Verifier.Table.width]
    have hany : c'.tables.any (fun t ↦ decide (0 < t.width)) = true :=
      List.any_eq_true.mpr ⟨kt, hkt_mem, decide_eq_true hw⟩
    simp [hany]

private theorem mapM_cons_vp {α β : Type} (f : α → VerifierProgram β) (a : α) (rest : List α) :
    (a :: rest).mapM f =
      (f a).bind fun x ↦ (rest.mapM f).bind fun xs ↦ VerifierProgram.ret (x :: xs) := by
  have hloop : ∀ (l : List α) (acc : List β),
      List.mapM.loop f l acc =
        (List.mapM.loop f l []).bind fun xs ↦ VerifierProgram.ret (acc.reverse ++ xs) := by
    intro l
    induction l with
    | nil =>
      intro acc
      show VerifierProgram.ret acc.reverse =
        (VerifierProgram.ret ([] : List β)).bind fun xs ↦ VerifierProgram.ret (acc.reverse ++ xs)
      simp [VerifierProgram.bind]
    | cons x xs ih =>
      intro acc
      show (f x).bind (fun b ↦ List.mapM.loop f xs (b :: acc)) =
        ((f x).bind (fun b ↦ List.mapM.loop f xs [b])).bind fun ys ↦
          VerifierProgram.ret (acc.reverse ++ ys)
      rw [VerifierProgram.bind_assoc]
      congr 1; funext b
      rw [ih (b :: acc), ih [b], VerifierProgram.bind_assoc]
      congr 1; funext ys
      show VerifierProgram.ret ((b :: acc).reverse ++ ys) =
        VerifierProgram.ret (acc.reverse ++ ([b].reverse ++ ys))
      simp [List.append_assoc]
  show (f a).bind (fun x ↦ List.mapM.loop f rest [x]) =
    (f a).bind (fun x ↦ (List.mapM.loop f rest []).bind fun xs ↦ VerifierProgram.ret (x :: xs))
  congr 1; funext x
  simpa using hloop rest [x]

/-- Spec for reading every table's row evaluations (`c'.tables.mapM (readScalars ·.width)`). -/
noncomputable def readTablesSpec {ε T : ℝ≥0∞} (hT : T ≤ ε) (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) :
    (tables : List Verifier.Table) →
      Spec (tables.mapM fun (table : Verifier.Table) ↦ VerifierProgram.readScalars table.width) P
        (fun evs h ↦ List.Forall₂ (fun table ev ↦ ev.length = table.width) tables evs ∧ P h)
        ε (readTablesLead tables T) T
  | [] =>
    (Spec.ret (Post := fun evs h ↦
        List.Forall₂ (fun (table : Verifier.Table) ev ↦ ev.length = table.width) [] evs ∧ P h)
      []).mono (fun _ hp ↦ ⟨List.Forall₂.nil, hp⟩) (fun _ _ h ↦ h) le_rfl (by simp [readTablesLead]) le_rfl
  | table :: rest =>
    if hw : 0 < table.width then
      have hlead : readTablesLead (table :: rest) T = 0 := by
        simp [readTablesLead, hw]
      Spec.congr (show ((VerifierProgram.readScalars (table.width - 1 + 1)).bind fun ev ↦
          (rest.mapM fun (t : Verifier.Table) ↦ VerifierProgram.readScalars t.width).bind fun evs ↦
          VerifierProgram.ret (ev :: evs)) =
          (table :: rest).mapM (fun (t : Verifier.Table) ↦ VerifierProgram.readScalars t.width) by
        rw [Nat.sub_add_cancel hw, mapM_cons_vp])
        (((readNSuccSpec P hP (le_trans (readTablesLead_le rest T) hT) (table.width - 1)).bind'
          fun ev ↦
          (readTablesSpec hT (fun h ↦ ev.length = table.width - 1 + 1 ∧ P h)
            (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) rest).bind' fun evs ↦
          (Spec.ret (ev :: evs)).mono
            (fun _ ⟨hf, hl, hp⟩ ↦ ⟨List.Forall₂.cons (by omega) hf, hp⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
          (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by rw [hlead]) le_rfl)
    else
      have hw0 : table.width = 0 := by omega
      have hlead : readTablesLead (table :: rest) T = readTablesLead rest T := by
        simp [readTablesLead, hw]
      Spec.congr (show ((VerifierProgram.ret ([] : List E)).bind fun ev ↦
          (rest.mapM fun (t : Verifier.Table) ↦ VerifierProgram.readScalars t.width).bind fun evs ↦
          VerifierProgram.ret (ev :: evs)) =
          (table :: rest).mapM (fun (t : Verifier.Table) ↦ VerifierProgram.readScalars t.width) by
        rw [mapM_cons_vp, hw0]; rfl)
        ((((Spec.ret (Post := fun ev h ↦ ev = [] ∧ P h) []).mono
            (fun _ hp ↦ ⟨rfl, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ev ↦
          (readTablesSpec hT (fun h ↦ ev = [] ∧ P h) (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) rest).bind'
            fun evs ↦
          (Spec.ret (ev :: evs)).mono
            (fun _ ⟨hf, hev, hp⟩ ↦ ⟨List.Forall₂.cons (by rw [hev, hw0]; rfl) hf, hp⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
          (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by rw [hlead]) le_rfl)

/-! ## Connecting the final check, `structuresMatch`, `columnClaims`, and `outClaimsTrueMid` -/

theorem tableTerminal_eq_tableFormula {c' : Verifier.Circuit} {bus : Verifier.BusResult}
    (hval : c'.validate = true)
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (xi : E) (point : List E) (hpt : point.length = tauMax c')
    (evs : List (List E)) :
    Verifier.tableTerminal c' bus
        ((powers xi (nPowers c')).take (nConstraints c'))
        ((powers xi (nPowers c')).drop (nConstraints c'))
        (tableWeights (c'.tables.map (·.logHeight)) bus.zeta point) evs =
      tableFormula c' bus xi (vecOf (tauMax c') point) (flattenEvals c' evs) := by
  have hwf_all : ∀ t : Fin c'.tables.length, c'.tables[t].wellFormed (t.val == c'.keccakTable) = true := by
    intro t
    have hval' := hval
    simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : (c'.tables[t], t.val) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t.val, by simp, by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  unfold Verifier.tableTerminal tableFormula
  rw [sumE_eq_sum, list_sum_map_eq_finset]
  have hlen : c'.tables.zipIdx.length = c'.tables.length := List.length_zipIdx
  rw [← (finCongr hlen.symm).sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hget : c'.tables.zipIdx[(finCongr hlen.symm) t] = (c'.tables[t], t.val) := by
    simp
  rw [hget]
  dsimp only
  rw [tableWeights_getD_eq_prodWeight c' bus.zeta point hpt t]
  refine congrArg (prodWeight (tableCoordWeights c' bus.zeta t) (vecOf (tauMax c') point) * ·) ?_
  unfold tableRowValue
  have hwf := hwf_all t
  simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
  have hcol_eq : ∀ j < c'.tables[t].width,
      (evs.getD t.val []).getD j 0 =
        if hj : j < c'.tables[t].width then
          (flattenEvals c' evs)[colPos c' ⟨t, ⟨j, hj⟩⟩]
        else 0 := fun j hj ↦ by
    rw [dite_eq_left hj, flattenEvals_colPos]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (dot _) (List.map_congr_left fun e he ↦ ?_)
    have hin := List.all_eq_true.mp hwf.1.2 e he
    simp only [Bool.and_eq_true] at hin
    exact expr_eval_eq_of_inRange hin.2 hcol_eq
  · refine congrArg sumE (List.map_congr_left fun side hside ↦ ?_)
    have hs := List.mem_range.mp hside
    refine congrArg (_ * ·) (congrArg sumE (List.map_congr_left fun blk hblk ↦ ?_))
    simp only [List.mem_filter, decide_eq_true_eq] at hblk
    obtain ⟨ht_lt, hfl_mem⟩ := hblks side hs blk hblk.1
    have hfl_t : blk.flush ∈ c'.tables[t].flushes := by
      have : (⟨blk.table, ht_lt⟩ : Fin c'.tables.length) = t := Fin.ext hblk.2
      rw [← this]; exact hfl_mem
    have hfok : c'.tables[t].flushOk blk.flush = true := List.all_eq_true.mp hwf.2 blk.flush hfl_t
    exact congrArg (blk.selector * ·) (leaf_eq_of_flushOk hfok bus.weights bus.beta hcol_eq)

/-- If `structuresMatch`, `columnClaims`, and `outClaimsTrueMid` all hold for `q`, then every
virtual column evaluates at `point` to the corresponding entry of `evaluations`. -/
theorem values_eq_flatten_of_good {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hlay : Verifier.CircuitLayout.new c' = some layout)
    (xi : E) (point : List E) (hpt : point.length = tauMax c')
    (evaluations : List (List E))
    (hstruct : Verifier.structuresMatch c' point evaluations = true)
    (q : Column layout.stackLog)
    (hcols : ∀ cl ∈ Verifier.columnClaims c' layout point evaluations,
      StackClaim.Holds layout.stackLog cl q)
    (hout : outClaimsTrueMid layout.keccakLogSteps (qkCol layout q)
      (point.take layout.keccakLogSteps)
      (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
        (evaluations.getD c'.keccakTable []))) :
    (circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ()) (vecOf (tauMax c') point) =
      flattenEvals c' evaluations := by
  have hcl := circuitLayout_valid hval hlay
  have hwf_all : ∀ t : Fin c'.tables.length, c'.tables[t].wellFormed (t.val == c'.keccakTable) = true := by
    intro t
    have hval' := hval
    simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : (c'.tables[t], t.val) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t.val, by simp, by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  apply Vector.ext
  intro k hk
  obtain ⟨⟨⟨t, ht⟩, j⟩, htj⟩ := (colPos c').surjective ⟨k, hk⟩
  have hk_eq : k = (colPos c' ⟨⟨t, ht⟩, j⟩).val := (congrArg Fin.val htj).symm
  subst hk_eq
  show ((circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ())
      (vecOf (tauMax c') point))[colPos c' ⟨⟨t, ht⟩, j⟩] =
    (flattenEvals c' evaluations)[colPos c' ⟨⟨t, ht⟩, j⟩]
  rw [flattenEvals_colPos]
  simp only [Sumcheck.Virtual.values, circuitTableVirtual, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [evalMle_colTable]
  have hle_t : c'.tables[t].logHeight ≤ tauMax c' := tauMax_ge_tableLog c' ht
  have hlow_eq : lowCoords (tauMax_ge_tableLog c' ht) (vecOf (tauMax c') point) =
      vecOf c'.tables[t].logHeight (point.take c'.tables[t].logHeight) := by
    apply Vector.ext
    intro i hi
    rw [getElem_lowCoords _ _ hi]
    simp [vecOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < point.length)]
  change evalMle (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
      ofK (tableCol c' layout q t j.val x.val))
      (lowCoords (tauMax_ge_tableLog c' ht) (vecOf (tauMax c') point)) = _
  rw [hlow_eq, evalMle_vecOf_eq_sum _ (List.length_take_of_le (by omega))]
  have hsum_eq : (∑ x ∈ Finset.range (2 ^ c'.tables[t].logHeight),
      eqAt (point.take c'.tables[t].logHeight) x *
        (Vector.ofFn fun x : Fin (2 ^ c'.tables[t].logHeight) ↦
          ofK (tableCol c' layout q t j.val x.val)).toList.getD x 0) =
      ∑ x ∈ Finset.range (2 ^ c'.tables[t].logHeight),
        eqAt (point.take c'.tables[t].logHeight) x * ofK (tableCol c' layout q t j.val x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.mp hx
    simp [List.getD_eq_getElem?_getD, hx']
  rw [hsum_eq]
  have hj_col : j.val < c'.tables[t].columns.length := j.isLt
  have hpl_t := (hcl.2.2.2.2.2.2 t ht).2 j.val hj_col
  have hpl_len := (hcl.2.2.2.2.2.2 t ht).1
  have hcol_getD : (c'.tables.getD t default).column? j.val = some c'.tables[t].columns[j.val] := by
    simp only [Verifier.Table.column?, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht, Option.getD_some, List.getElem?_eq_getElem hj_col]
  have hmem_claim : ∀ p, (layout.placements.getD t []).getD j.val none = some p →
      ((fun x ↦ eqEval (p.stackPoint (point.take c'.tables[t].logHeight) layout.stackLog) x),
        (evaluations.getD t []).getD j.val 0) ∈
      Verifier.columnClaims c' layout point evaluations := by
    intro p hp
    unfold Verifier.columnClaims
    rw [List.mem_flatMap]
    refine ⟨(c'.tables[t], t), List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨(some p, j.val), ?_, by simp⟩
    have hj_pl : j.val < (layout.placements.getD t []).length := by rw [hpl_len]; exact hj_col
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_pl, Option.getD_some] at hp
    exact List.mem_iff_getElem.mpr ⟨j.val, by rw [List.length_zipIdx]; exact hj_pl,
      by simp only [List.getElem_zipIdx, zero_add]; exact Prod.ext hp rfl⟩
  cases hcol : c'.tables[t].columns[j.val] with
  | committed =>
    rw [hcol] at hpl_t hcol_getD
    obtain ⟨p, hp, hvp, hpv⟩ := hpl_t
    have hhold := hcols _ (hmem_claim p hp)
    have htake : (point.take c'.tables[t].logHeight).length = p.variableCount := by
      rw [hpv, List.length_take_of_le (by omega)]
    rw [stackClaim_placement_iff hvp htake, hpv] at hhold
    rw [← hhold]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have htc : tableCol c' layout q t j.val x = readSlice p q x := by
      unfold tableCol; rw [hcol_getD, hp]
    rw [htc]
  | keccakIn l =>
    rw [hcol] at hpl_t hcol_getD
    obtain ⟨htk, hl25, hp, hvp⟩ := hpl_t
    have hhold := hcols _ (hmem_claim _ hp)
    have hlog_eq : c'.tables[t].logHeight = layout.keccakLogSteps := by
      rw [hcl.2.2.1, ← htk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
        Option.getD_some]
    have htake : (point.take c'.tables[t].logHeight).length = layout.keccakLogSteps := by
      rw [List.length_take_of_le (by omega), hlog_eq]
    rw [stackClaim_placement_iff hvp htake] at hhold
    rw [← hhold, hlog_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have htc := tableCol_keccakIn hval hlay q (z := x) ht hj_col hcol
    rw [hp] at htc
    rw [htc]
  | «structure» s =>
    rw [hcol] at hcol_getD
    have hsm := hstruct
    unfold Verifier.structuresMatch at hsm
    have ht_mem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    have hsm_t := List.all_eq_true.mp hsm _ ht_mem
    have hj_mem : (c'.tables[t].columns[j.val], j.val) ∈ c'.tables[t].columns.zipIdx :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hj_col], by simp⟩
    have hsm_j := List.all_eq_true.mp hsm_t _ hj_mem
    rw [hcol] at hsm_j
    have hmle := decide_eq_true_eq.mp hsm_j
    have hwf : c'.tables[t].wellFormed (t == c'.keccakTable) = true := hwf_all ⟨t, ht⟩
    simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
    have hsok := List.all_eq_true.mp hwf.1.1.1.2 _ hj_mem
    rw [hcol] at hsok
    have hlen_pt : (point.take c'.tables[t].logHeight).length = c'.tables[t].logHeight :=
      List.length_take_of_le (by omega)
    have hsmle := structure_mleWithKernel_eq hsok (decide_eq_true_eq.mp hwf.1.1.1.1.2)
      (by rw [List.getElem?_eq_getElem hj_col, hcol]) (point.take c'.tables[t].logHeight) hlen_pt
    rw [← hmle, hsmle]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have htc : tableCol c' layout q t j.val x = vStructureEval s x := by
      unfold tableCol; rw [hcol_getD]
    rw [htc]
  | keccakOut l =>
    rw [hcol] at hcol_getD
    have hval' := hval
    simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    rcases hk : c'.tables[c'.keccakTable]? with _ | kt
    · simp [hk] at hval'
    · simp only [hk, beq_iff_eq] at hval'
      have hkt_lt : c'.keccakTable < c'.tables.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
      have hwf : c'.tables[t].wellFormed (t == c'.keccakTable) = true := hwf_all ⟨t, ht⟩
      simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
      have hkl := hwf.1.1.2
      have htk : t = c'.keccakTable := by
        by_contra hne
        have hfalse : (t == c'.keccakTable) = false := beq_false_of_ne hne
        rw [hfalse] at hkl
        have hkl_out := List.all_eq_true.mp hkl true (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff] at hkl_out
        have hmem_l : l ∈ c'.tables[t].keccakLanes true := by
          unfold Verifier.Table.keccakLanes
          rw [List.mem_filterMap]
          exact ⟨.keccakOut l, hcol ▸ List.getElem_mem hj_col, rfl⟩
        rw [hkl_out] at hmem_l
        cases hmem_l
      have hkt_eq : c'.tables[t] = Verifier.keccakComponent c'.keccakChannels kt.rows := by
        rw [← hval'.2]
        have h1 : c'.tables[c'.keccakTable] = kt := by
          rw [List.getElem?_eq_getElem hkt_lt] at hk; exact Option.some.inj hk
        simpa [htk] using h1
      have hlog_eq : c'.tables[t].logHeight = layout.keccakLogSteps := by
        rw [hcl.2.2.1, ← htk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
          Option.getD_some]
      have hcol_kc : (Verifier.keccakComponent c'.keccakChannels kt.rows).columns[j.val]? =
          some (.keccakOut l) := by
        rw [← hkt_eq, List.getElem?_eq_getElem hj_col, hcol]
      have hj_eq : j.val = 25 + l ∧ l < 25 := by
        simp only [Verifier.keccakComponent] at hcol_kc
        by_cases hj25 : j.val < 25
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_map,
            List.getElem?_range hj25] at hcol_kc
          simp at hcol_kc
        · by_cases hj50 : j.val < 50
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega)] at hcol_kc
            simp only [List.length_map, List.length_range] at hcol_kc
            rw [List.getElem?_map, List.getElem?_range (by omega)] at hcol_kc
            simp only [Option.map_some, Option.some.injEq, Verifier.Column.keccakOut.injEq] at hcol_kc
            omega
          · by_cases hj53 : j.val < 53
            · rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp; omega)] at hcol_kc
              have hidx : j.val - 50 < 3 := by omega
              simp only [List.length_append, List.length_map, List.length_range] at hcol_kc
              interval_cases (j.val - 50) <;> simp at hcol_kc
            · rw [List.getElem?_append_right (by simp; omega)] at hcol_kc
              split_ifs at hcol_kc
              · simp only [List.length_append, List.length_map, List.length_range,
                  List.length_cons, List.length_nil] at hcol_kc
                rcases hsub : j.val - 53 with _ | n
                · rw [hsub] at hcol_kc; simp at hcol_kc
                · rw [hsub] at hcol_kc; simp at hcol_kc
              · simp at hcol_kc
      have hidxOf : c'.tables[t].columns.idxOf (.keccakOut l) = 25 + l := by
        rw [hkt_eq]
        have hnodup : ((List.range 25).map Verifier.Column.keccakIn ++
            (List.range 25).map Verifier.Column.keccakOut ++
            [Verifier.Column.committed, Verifier.Column.committed, Verifier.Column.committed] ++
            if decide (kt.rows < 2 ^ max (log2Ceil kt.rows) keccakMinStepsLog) then
              [Verifier.Column.structure (Verifier.paddingIndicator kt.rows
                (max (log2Ceil kt.rows) keccakMinStepsLog))]
            else []).idxOf (.keccakOut l) = 25 + l := by
          have hnot1 : Verifier.Column.keccakOut l ∉ (List.range 25).map Verifier.Column.keccakIn := by
            simp
          rw [List.append_assoc, List.append_assoc, List.idxOf_append_of_notMem hnot1,
            List.length_map, List.length_range]
          have hmem2 : Verifier.Column.keccakOut l ∈ (List.range 25).map Verifier.Column.keccakOut :=
            List.mem_map.mpr ⟨l, List.mem_range.mpr hj_eq.2, rfl⟩
          rw [List.idxOf_append_of_mem hmem2]
          have hidx_range : ((List.range 25).map Verifier.Column.keccakOut).idxOf (.keccakOut l) = l := by
            have hl25 := hj_eq.2
            interval_cases l <;> decide
          rw [hidx_range]
        exact hnodup
      have hout_l := hout l hj_eq.2
      unfold stepMle at hout_l
      have hout_rhs : (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
            (evaluations.getD c'.keccakTable [])).getD l 0 =
          (evaluations.getD t []).getD j.val 0 := by
        unfold Verifier.outputLanes
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_eq.2,
          Option.map_some, Option.getD_some, ← htk]
        have htbl_d : c'.tables.getD t default = c'.tables[t] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        rw [htbl_d, hidxOf, ← hj_eq.1]
      rw [hout_rhs] at hout_l
      rw [← hout_l, hlog_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have htc_eq : tableCol c' layout q t j.val x =
          laneWord (roundsFrom 12 12 (inState layout.keccakLogSteps (qkCol layout q) 1 x)) l := by
        unfold tableCol
        rw [hcol_getD]
      rw [htc_eq]

/-! ## Table phase postcondition and specification -/

/-- What `tablePhaseSpec` leaves: point length, evaluation widths, `structuresMatch`, and doom on
`columnClaims ∧ outClaimsTrueMid ∧ midAgree`. -/
def TablePhasePost (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (S : Set (Column layout.stackLog)) (r : List E × List (List E)) (_ : List Ev) : Prop :=
  r.1.length = tauMax c' ∧
  List.Forall₂ (fun table ev ↦ ev.length = table.width) c'.tables r.2 ∧
  Verifier.structuresMatch c' r.1 r.2 = true ∧
  ∀ q ∈ S, ¬ ((∀ cl ∈ Verifier.columnClaims c' layout r.1 r.2,
      StackClaim.Holds layout.stackLog cl q) ∧
    outClaimsTrueMid layout.keccakLogSteps (qkCol layout q)
      (r.1.take layout.keccakLogSteps)
      (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
        (r.2.getD c'.keccakTable [])) ∧
    midAgree layout.keccakLogSteps (qkCol layout q) (r.1.take layout.keccakLogSteps))

private theorem roundError_one_three_le : roundError 1 3 ≤ εmsg := by
  unfold roundError εmsg
  rw [Nat.cast_one, one_mul, ENNReal.coe_div (by simp)]
  simp only [ENNReal.coe_natCast, Nat.card_eq_fintype_card]
  rw [LeanVM.Protocol.card_E, securityBits, ENNReal.div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 128 = 2 ^ 3 * 2 ^ 125 by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp)]
  calc ((2 : ℝ≥0∞) ^ 3)⁻¹ * ((2 : ℝ≥0∞) ^ 125)⁻¹ * 3
      = 3 * ((2 : ℝ≥0∞) ^ 3)⁻¹ * ((2 : ℝ≥0∞) ^ 125)⁻¹ := by ring
    _ ≤ (2 ^ 3 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 3)⁻¹ * ((2 : ℝ≥0∞) ^ 125)⁻¹ := by gcongr; norm_num
    _ = ((2 : ℝ≥0∞) ^ 125)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ = (2⁻¹ : ℝ≥0∞) ^ 125 := by rw [ENNReal.inv_pow]

theorem tablePhase_eq (c' : Verifier.Circuit) (bus : Verifier.BusResult) :
    Verifier.tablePhase c' bus =
      (VerifierProgram.grindProofOfWork (grindingBits (nPowers c' - 1))).bind fun _ ↦
      VerifierProgram.sampleChallenge.bind fun xi ↦
      let xiPowers := powers xi (nPowers c')
      let constraintPowers := xiPowers.take (nConstraints c')
      let formPowers := xiPowers.drop (nConstraints c')
      let heights := c'.tables.map (·.logHeight)
      (sumcheck (dot formPowers bus.totals) 4 (List.replicate (tauMax c') none)).bind fun sc ↦
      let point := sc.1.reverse
      let weights := tableWeights heights bus.zeta point
      (c'.tables.mapM fun table ↦ VerifierProgram.readScalars table.width).bind fun evaluations ↦
      (VerifierProgram.require (Verifier.structuresMatch c' point evaluations)).bind fun _ ↦
      (VerifierProgram.require
        (Verifier.tableTerminal c' bus constraintPowers formPowers weights evaluations = sc.2)).bind
        fun _ ↦
      VerifierProgram.ret (point, evaluations) := rfl

open Classical in
/-- **The table sumcheck phase on doom**: from `BusPhasePost` (plus the history having its first
commitment) to `TablePhasePost`, at per-group error `ε` (for any `ε ≥ εmsg`) and any follower
lead `T ≤ ε`. -/
noncomputable def tablePhaseSpec {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (bus : Verifier.BusResult)
    (S : Set (Column layout.stackLog)) (hS : S.Finite) (hcard : S.ncard ≤ 1)
    {ε T : ℝ≥0∞} (hε : εmsg ≤ ε) (hT : T ≤ ε) :
    Spec (Verifier.tablePhase c' bus)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ BusPhasePost c' layout S bus h)
      (TablePhasePost c' layout S) ε (tableLead c') T :=
  let cands := liftCands S
  have hfin : ∀ W, (cands W).Finite := liftCands_finite hS
  have hnc : ∀ W, (cands W).ncard ≤ 1 := fun W ↦ by rw [liftCands_ncard W]; exact hcard
  have hxi_disc : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (nPowers c' - 1) * (xiError c' + 0) ≤ ε := by
    rw [add_zero]
    exact le_trans (grindingBits_discount (nPowers c' - 1)) hε
  have hτpos : 0 < tauMax c' := by
    have := keccakLogSteps_le_tauMax hval hlay; omega
  have hscLead : sumcheckLead (List.replicate (tauMax c') none) 0 = 0 := by
    cases hτ : tauMax c' with
    | zero => omega
    | succ k => rfl
  Spec.congr (tablePhase_eq c' bus).symm <|
  if hbus : bus.zeta.length = Verifier.busDepth c' ∧ bus.weights.length = 16 ∧
      bus.totals.length = 3 ∧ bus.blocks.length = 2 ∧
      (∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
        ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes) then
    have hcons := circuitTableFamily_consistent (bus := bus) hval hbus.2.2.2.2
    have hsnd := circuitTableFamily_sound (bus := bus) hval hlay
    ((Spec.grindP
      (Post := fun _ h ↦ (∃ W, firstWord h = some W) ∧ BusPhasePost c' layout S bus h)
      (grindingBits (nPowers c' - 1))
      (fun _ ⟨⟨W, hW⟩, hbp⟩ ↦ ⟨⟨W, firstWord_append hW _⟩, hbp⟩)
      hxi_disc).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by simp only [tableLead, add_zero]; exact le_rfl) le_rfl).bind' fun _ ↦
    (Spec.sampleE (T := 0) (xiError c')
      (Post := fun xi h ↦ HDoom cands (SumcheckRound.rel (circuitTableFamily c' layout bus) 0)
        (xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)) h)
      fun h₀ ⟨⟨W, hW⟩, hbp⟩ ↦ by
        have hbad := hbp.2.2.2.2.2
        have hce : (Fintype.card E : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun xi ↦ ∃ o ∈ cands W,
              (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
                o), ()) ∈ SumcheckRound.rel (circuitTableFamily c' layout bus) 0).card : ℝ≥0∞) ≤
            (1 : ℕ) * xiError c' :=
          card_exists_le (e := xiError c') (hfin W) (hnc W)
            (fun o xi ↦ (((xi, (#v[], dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)),
              o), ()) ∈ SumcheckRound.rel (circuitTableFamily c' layout bus) 0)
            fun o ho ↦ by
              have hq : stubStack o ∈ S := mem_liftCands_iff.mp ho
              have ho_eq : o = mkStubOracle (stubStack o) := by funext i; fin_cases i; rfl
              rw [ho_eq]
              refine le_trans (le_of_eq ?_)
                (xi_escape_le hval hbus.1 hbus.2.2.1 hbus.2.2.2.2 (stubStack o) (hbad _ hq))
              congr 2
              apply congrArg Finset.card
              ext xi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.cast_one, one_mul] at hce
        refine le_trans ?_ hce
        gcongr with xi _
        intro hbad_xi
        by_contra hnot
        exact hbad_xi ⟨W, firstWord_append hW _, fun o ho hin ↦ hnot ⟨o, ho, hin⟩⟩).bind' fun xi ↦
    ((wireSumcheckSpec (T := 0) (circuitTableFamily c' layout bus) cands
        hcons hsnd hfin hnc (by decide : 1 ≤ 3)
        (by rw [add_zero]; exact le_trans roundError_one_three_le hε)
        xi (List.replicate (tauMax c') none) 0 #v[]
        (dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals)
        (by simp) (fun k hk ↦ by
          have hk' : k < tauMax c' := by simpa using hk
          simp [circuitTableFamily, Sumcheck.familyInv, Sumcheck.domain,
            Sumcheck.unitWeights, wireDomain, hk'])).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by rw [hscLead]) le_rfl).bind' fun sc ↦
    ((readTablesSpec hT
        (fun h ↦ sc.1.length = tauMax c' ∧
          HDoom cands (SumcheckRound.rel (circuitTableFamily c' layout bus) (tauMax c'))
            (xi, (vecOf (tauMax c') sc.1, sc.2)) h)
        (fun _ _ ⟨hl, hD⟩ ↦ ⟨hl, hD.append _⟩) c'.tables).mono
        (fun _ ⟨hl, hD⟩ ↦ ⟨by simpa using hl, by simpa using hD⟩)
        (fun _ _ h ↦ h) le_rfl (by rw [readTablesLead_valid hval]) le_rfl).bind' fun evaluations ↦
    (Spec.require (T := T)
        (Post := fun _ h ↦ Verifier.structuresMatch c' sc.1.reverse evaluations = true ∧
          List.Forall₂ (fun table ev ↦ ev.length = table.width) c'.tables evaluations ∧
          sc.1.length = tauMax c' ∧
          HDoom cands (SumcheckRound.rel (circuitTableFamily c' layout bus) (tauMax c'))
            (xi, (vecOf (tauMax c') sc.1, sc.2)) h)
        (fun _ ⟨hf, hl, hD⟩ hsm ↦ ⟨hsm, hf, hl, hD⟩)).bind' fun _ ↦
    (Spec.require (T := T)
        (Post := fun _ h ↦
          Verifier.tableTerminal c' bus
            ((powers xi (nPowers c')).take (nConstraints c'))
            ((powers xi (nPowers c')).drop (nConstraints c'))
            (tableWeights (c'.tables.map (·.logHeight)) bus.zeta sc.1.reverse) evaluations = sc.2 ∧
          Verifier.structuresMatch c' sc.1.reverse evaluations = true ∧
          List.Forall₂ (fun table ev ↦ ev.length = table.width) c'.tables evaluations ∧
          sc.1.length = tauMax c' ∧
          HDoom cands (SumcheckRound.rel (circuitTableFamily c' layout bus) (tauMax c'))
            (xi, (vecOf (tauMax c') sc.1, sc.2)) h)
        (fun _ hp hterm ↦ ⟨hterm, hp⟩)).bind' fun _ ↦
    (Spec.ret (sc.1.reverse, evaluations)).mono
      (fun _ ⟨hterm, hsm, hf, hl, W, _, hR⟩ ↦ by
        have hpt_len : sc.1.reverse.length = tauMax c' := by simp [hl]
        refine ⟨hpt_len, hf, hsm, fun q hq ⟨hcols, hout, hmid⟩ ↦ ?_⟩
        refine hR (mkStubOracle q) (mem_liftCands_iff.mpr hq) ?_
        have hrev : (vecOf (tauMax c') sc.1).reverse = vecOf (tauMax c') sc.1.reverse := by
          apply Vector.ext
          intro i hi
          simp only [Vector.getElem_reverse, vecOf, Vector.getElem_ofFn,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : tauMax c' - 1 - i < sc.1.length),
            List.getElem?_eq_getElem (by omega : i < sc.1.reverse.length),
            Option.getD_some, List.getElem_reverse]
          congr 1; omega
        have hvals := values_eq_flatten_of_good (bus := bus) hval hlay xi sc.1.reverse hpt_len
          evaluations hsm q hcols hout
        have hform_eq : tableFormula c' bus xi (vecOf (tauMax c') sc.1.reverse)
            (flattenEvals c' evaluations) = sc.2 := by
          rw [← tableTerminal_eq_tableFormula hval hbus.2.2.2.2 xi sc.1.reverse hpt_len evaluations]
          exact hterm
        have hclaim : (circuitTableFamily c' layout bus).claim ((xi, mkStubOracle q), ())
            (tauMax c') (vecOf (tauMax c') sc.1) = sc.2 := by
          show Sumcheck.claim (circuitTableVirtual c' layout bus) Sumcheck.unitWeights
            ((xi, mkStubOracle q), ()) (tauMax c') (vecOf (tauMax c') sc.1) = sc.2
          rw [Sumcheck.claim_self, hrev, Sumcheck.Virtual.summand, hvals]
          exact hform_eq
        have hinv : circuitMidInv c' layout ((xi, mkStubOracle q), ()) (tauMax c')
            (vecOf (tauMax c') sc.1) := by
          rw [circuitMidInv_full_iff hval hlay]
          have htl : (vecOf (tauMax c') sc.1).toList = sc.1 := toList_vecOf _ hl
          rw [htl]
          exact hmid
        exact ⟨hinv, hclaim.symm⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else
    specOfFalse fun _ ⟨_, hbp⟩ ↦ hbus ⟨hbp.1, hbp.2.1, hbp.2.2.1, hbp.2.2.2.1, hbp.2.2.2.2.1⟩

end LeanCircuitFormal.Protocol

end
