module

public import Statement.LeanDa
public import LeanCircuitFormal.Structure
public import LeanCircuit.Circuits.FixedDa

/-!
# LeanDA's extension arithmetic and dual codeword on `FixedDa`'s structure columns

1. `E = K[y]/(y^2 + x·y + 1)` limb arithmetic (`ofLimbs_add`, `ofLimbs_mul`, `ofLimbs_sq`,
   `ofLimbs_factor`), matching `FixedDa`'s `eMulExpr`, `eSquareExpr`, and factor constraints.
2. `AdditiveNtt.standard 14` computes `Ŵ_j(e_k)` directly in `UInt64` words via `mulKWord` and
   `invKWord`, so `vhatStructure j` evaluates at every `b < 2^14` to
   `(LeanDa.normalizedSubspacePolynomial ⟨j, hj⟩).eval (LeanDa.point b)` (`structureEval_vhatStructure`).
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open Polynomial CompPoly.Extension
open LeanVM.Parameters LeanCircuit.Ir LeanCircuit.Circuits.FixedDa

/-! ## `E` limb arithmetic -/

instance instCharPE : CharP E 2 := charP_of_injective_algebraMap' (R := K) (A := E) 2

/-- The adjoined root `y` of `y^2 + x·y + 1`. -/
def yE : E := Ext.gen

theorem yE_sq : yE ^ 2 = ofK g * yE + 1 := by
  have h : Polynomial.aeval yE ePoly = 0 := by rw [← eParams_poly]; exact Ext.aeval_gen_poly
  simp only [ePoly, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    Ext.algebraMap_eq_ofBase] at h
  rw [← sub_eq_zero, CharTwo.sub_eq_add, ← add_assoc]
  exact h

@[simp] theorem limb_ofLimbs (c0 c1 : K) (i : Fin 2) :
    (E.ofLimbs c0 c1).limb i = ![c0, c1] i := by
  fin_cases i <;> rfl

theorem ofK_zero : ofK 0 = 0 := map_zero (algebraMap K E)
theorem ofK_one : ofK 1 = 1 := map_one (algebraMap K E)
theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add (algebraMap K E) a b
theorem ofK_mul (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul (algebraMap K E) a b

theorem E_eq_sum_limbs (x : E) : x = ofK (x.limb 0) + ofK (x.limb 1) * yE := by
  apply Ext.toQuot_injective
  have hx : Ext.toQuot x = ∑ i : Fin 2,
      algebraMap K (AdjoinRoot eParams.poly) (x.limb i) * Ext.rt eParams ^ (i : ℕ) := rfl
  rw [hx, Fin.sum_univ_two]
  simp [yE]

theorem ofLimbs_eq (c0 c1 : K) : E.ofLimbs c0 c1 = ofK c0 + ofK c1 * yE := by
  conv_lhs => rw [E_eq_sum_limbs (E.ofLimbs c0 c1)]
  simp

theorem ofLimbs_zero : E.ofLimbs 0 0 = 0 := by
  rw [ofLimbs_eq, ofK_zero, zero_mul, add_zero]

theorem ofLimbs_one : E.ofLimbs 1 0 = 1 := by
  rw [ofLimbs_eq, ofK_one, ofK_zero, zero_mul, add_zero]

theorem ofLimbs_add (a0 a1 b0 b1 : K) :
    E.ofLimbs a0 a1 + E.ofLimbs b0 b1 = E.ofLimbs (a0 + b0) (a1 + b1) := by
  rw [ofLimbs_eq, ofLimbs_eq, ofLimbs_eq, ofK_add, ofK_add]
  ring

theorem ofLimbs_mul (a0 a1 b0 b1 : K) :
    E.ofLimbs a0 a1 * E.ofLimbs b0 b1 =
      E.ofLimbs (a0 * b0 + a1 * b1) (a0 * b1 + a1 * b0 + a1 * b1 * word 2) := by
  rw [ofLimbs_eq, ofLimbs_eq, ofLimbs_eq, word_two]
  have h : (ofK a0 + ofK a1 * yE) * (ofK b0 + ofK b1 * yE) =
      ofK a0 * ofK b0 + (ofK a0 * ofK b1 + ofK a1 * ofK b0) * yE + ofK a1 * ofK b1 * yE ^ 2 := by
    ring
  rw [h, yE_sq, ofK_add, ofK_add, ofK_add, ofK_mul, ofK_mul, ofK_mul, ofK_mul, ofK_mul, ofK_mul]
  ring

theorem ofLimbs_sq (a0 a1 : K) :
    E.ofLimbs a0 a1 ^ 2 = E.ofLimbs (a0 * a0 + a1 * a1) (a1 * a1 * word 2) := by
  rw [sq, ofLimbs_mul, mul_comm a1 a0, CharTwo.add_self_eq_zero, zero_add]

theorem ofLimbs_factor (z0 z1 v : K) :
    1 + E.ofLimbs z0 z1 * LeanDa.ι v = E.ofLimbs (z0 * v + 1) (z1 * v) := by
  rw [ofLimbs_eq, ofLimbs_eq]
  change 1 + (ofK z0 + ofK z1 * yE) * ofK v = ofK (z0 * v + 1) + ofK (z1 * v) * yE
  rw [ofK_add, ofK_mul, ofK_mul, ofK_one]
  ring

/-! ## Normalized subspace polynomials `Ŵ_j` on `FixedDa`'s domain -/

local instance instPrimeRingCharZMod2 : Fact (Nat.Prime (ringChar (ZMod 2))) :=
  ⟨by rw [ZMod.ringChar_zmod_n]; exact Nat.prime_two⟩

private theorem ofBits_add (a b : ℕ) : K.ofBits a + K.ofBits b = K.ofBits (a ^^^ b) := by
  apply BF64.ext
  simp [K.ofBits, BF64.add_def, BitVec.ofNat_xor]

private theorem ofBits_zero : K.ofBits 0 = 0 := rfl

private theorem point_add (a b : ℕ) : LeanDa.point a + LeanDa.point b = LeanDa.point (a ^^^ b) :=
  ofBits_add a b

private theorem point_zero : LeanDa.point 0 = 0 := ofBits_zero

private theorem zero_toBitVec : (0 : K).toBitVec = 0 := rfl

private theorem linearIndependent_basis : LinearIndependent (ZMod 2) LeanDa.basis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsmul : ∀ (a : ZMod 2) (x : K), a • x = if a = 0 then 0 else x := by
    intro a x
    fin_cases a
    · change (0 : ZMod 2) • x = if (0 : ZMod 2) = 0 then 0 else x; simp
    · change (1 : ZMod 2) • x = if (1 : ZMod 2) = 0 then 0 else x; simp
  have hbit : ∀ (S : Finset (Fin 16)) (i : Fin 16),
      ((∑ j ∈ S, c j • LeanDa.basis j).toBitVec.getLsbD i.val) =
        if i ∈ S then decide (c i ≠ 0) else false := by
    intro S
    induction S using Finset.induction with
    | empty => intro i; simp
    | @insert a S ha ih =>
      intro i
      rw [Finset.sum_insert ha, BF64.add_def, BF64.toBitVec_ofBitVec, BitVec.getLsbD_xor, ih i,
        hsmul]
      have hbas : (LeanDa.basis a).toBitVec.getLsbD i.val = decide (a = i) := by
        simp only [LeanDa.basis, K.ofBits, BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat,
          show i.val < 64 by omega, decide_true, Nat.testBit_two_pow]
        by_cases h : a = i
        · subst h; simp
        · have hv : a.val ≠ i.val := fun hv ↦ h (Fin.ext hv)
          simp [h, hv]
      by_cases hca : c a = 0
      · simp only [hca, ↓reduceIte, zero_toBitVec]
        have hz : BitVec.getLsbD (0 : BitVec 64) i.val = false := by simp
        rw [hz, Bool.false_xor]
        by_cases hia : i = a
        · subst hia; simp [ha, hca]
        · simp [Finset.mem_insert, hia]
      · simp only [hca, ↓reduceIte, hbas]
        by_cases hia : a = i
        · subst hia; simp [ha, hca]
        · simp [Finset.mem_insert, Ne.symm hia, hia]
  have hi := congrArg (fun x : K ↦ x.toBitVec.getLsbD i.val) hc
  rw [hbit Finset.univ i] at hi
  simp only [Finset.mem_univ, ↓reduceIte, zero_toBitVec] at hi
  have hz : BitVec.getLsbD (0 : BitVec 64) i.val = false := by simp
  rw [hz, decide_eq_false_iff_not, not_not] at hi
  exact hi

local instance instLinearIndependentBasis : Fact (LinearIndependent (ZMod 2) LeanDa.basis) :=
  ⟨linearIndependent_basis⟩

private noncomputable def wHat (s : ℕ) (x : K) : K :=
  (AdditiveNTT.normalizedW (ZMod 2) LeanDa.basis (Fin.ofNat 16 s)).eval x

private noncomputable def wSub (s : ℕ) (x : K) : K :=
  (AdditiveNTT.W (ZMod 2) LeanDa.basis (Fin.ofNat 16 s)).eval x

private theorem basis_ofNat {c : ℕ} (hc : c < 16) :
    LeanDa.basis (Fin.ofNat 16 c) = LeanDa.point (2 ^ c) := by
  simp [LeanDa.basis, LeanDa.point, Nat.mod_eq_of_lt hc]

private theorem normW_eval (j : Fin 13) (x : K) :
    (LeanDa.normalizedSubspacePolynomial j).eval x = wHat j x := by
  have h : Fin.castLE (by omega) j = Fin.ofNat 16 j :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : (j : ℕ) < 16)])
  rw [LeanDa.normalizedSubspacePolynomial, wHat, h]

private noncomputable def wHatHom (s : ℕ) : K →+ K :=
  ((AdditiveNTT.normalizedW_is_additive (ZMod 2) LeanDa.basis (Fin.ofNat 16 s)).mk' _).toAddMonoidHom

private theorem wHat_eq (s : ℕ) (hs : s < 16) (x : K) :
    wHat s x = wSub s x * (wSub s (LeanDa.point (2 ^ s)))⁻¹ := by
  rw [wHat, AdditiveNTT.normalizedW, Polynomial.eval_mul, Polynomial.eval_C, wSub, wSub,
    basis_ofNat hs, one_div, mul_comm]

private theorem wHat_two_pow_of_lt {s k : ℕ} (hs : s < 16) (hk : k < s) :
    wHat s (LeanDa.point (2 ^ k)) = 0 :=
  AdditiveNTT.normalizedWᵢ_vanishing (ZMod 2) LeanDa.basis _ _
    (AdditiveNTT.β_lt_mem_U (ZMod 2) LeanDa.basis (Fin.ofNat 16 s)
      ⟨k, by simp [Nat.mod_eq_of_lt hs, hk]⟩)

private theorem wHat_self {s : ℕ} (hs : s < 16) : wHat s (LeanDa.point (2 ^ s)) = 1 := by
  rw [← basis_ofNat hs, wHat]
  exact AdditiveNTT.normalizedWᵢ_eval_βᵢ_eq_1 (ZMod 2) LeanDa.basis

private theorem point_mul_add {q n r : ℕ} (hr : r < 2 ^ n) :
    LeanDa.point (q * 2 ^ n + r) = LeanDa.point (q * 2 ^ n) + LeanDa.point r := by
  rw [point_add]
  congr 1
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hj : j < n
  · simp [hj, Nat.not_le.mpr hj]
  · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [hj, Nat.le_of_not_lt hj, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr hle)]

private theorem map_point_mul {M : Type*} [AddCommMonoid M] (f : K →+ M) (o : ℕ) :
    ∀ n a, a < 2 ^ n → f (LeanDa.point (a * 2 ^ o)) =
      (((List.range n).filter a.testBit).map fun k ↦ f (LeanDa.point (2 ^ (o + k)))).sum
  | 0, a, ha => by simp [show a = 0 by omega, point_zero]
  | n + 1, a, ha => by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ^ n ∧ a = q * 2 ^ n + r :=
      ⟨a / 2 ^ n, a % 2 ^ n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod' a (2 ^ n)).symm⟩
    have hq : q < 2 := by
      by_contra h
      have : 2 * 2 ^ n ≤ q * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ] at ha
      omega
    have hro : r * 2 ^ o < 2 ^ (o + n) := by
      rw [pow_add, mul_comm (2 ^ o)]
      exact Nat.mul_lt_mul_of_pos_right hr (by positivity)
    have hbit : ∀ k, (q * 2 ^ n + r).testBit k = if k < n then r.testBit k else q.testBit (k - n) :=
      fun k ↦ by rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr]
    have hfilt : (List.range n).filter (q * 2 ^ n + r).testBit = (List.range n).filter r.testBit :=
      List.filter_congr fun k hk ↦ by simp [hbit, List.mem_range.mp hk]
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, hfilt,
      ← map_point_mul f o n r hr,
      show (q * 2 ^ n + r) * 2 ^ o = q * 2 ^ (o + n) + r * 2 ^ o by ring, point_mul_add hro,
      map_add, add_comm]
    congr 1
    interval_cases q
    · simp [point_zero, Nat.testBit_eq_false_of_lt hr]
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]

private theorem wSub_zero (x : K) : wSub 0 x = x := by
  rw [wSub, show Fin.ofNat 16 0 = 0 from rfl, AdditiveNTT.W₀_eq_X, eval_X]

private theorem wSub_succ {i : ℕ} (hi : i < 15) (x : K) :
    wSub (i + 1) x = wSub i x * (wSub i x + wSub i (LeanDa.point (2 ^ i))) := by
  have h := AdditiveNTT.W_linear_comp_decomposition (ZMod 2) LeanDa.basis (Fin.ofNat 16 i)
    (by simp [Nat.mod_eq_of_lt (by omega : i < 16)]; omega) X
  have hi1 : Fin.ofNat 16 i + 1 = Fin.ofNat 16 (i + 1) :=
    Fin.ext (by simp [Fin.val_add])
  rw [comp_X, comp_X, ZMod.card, hi1] at h
  rw [← basis_ofNat (by omega)]
  simp only [wSub, h, CharTwo.sub_eq_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.reduceSub, pow_one]
  ring

private theorem wHatHom_apply (s : ℕ) (x : K) : wHatHom s x = wHat s x := rfl

private theorem wHat_point_eq_sum (s : ℕ) {n b : ℕ} (hb : b < 2 ^ n) :
    wHat s (LeanDa.point b) =
      (((List.range n).filter b.testBit).map fun c ↦ wHat s (LeanDa.point (2 ^ c))).sum := by
  have h := map_point_mul (wHatHom s) 0 n b hb
  simpa only [pow_zero, mul_one, zero_add, wHatHom_apply] using h

/-! ## Symbolic equivalence of `AdditiveNtt.standard 14` with `wHat` -/

/-- One step of `AdditiveNtt.standard`'s outer loop. -/
private def nttStep (st : Array UInt64 × Array UInt64) : Array UInt64 × Array UInt64 :=
  let (rows, s) := st
  let first := s[0]!
  let rest := s.extract 1 s.size
  let inv := LeanCircuit.invKWord first
  let rows' := rest.foldl (fun acc v ↦ acc.push (LeanCircuit.mulKWord v inv)) rows
  let next := rest.foldl (fun acc v ↦ acc.push (LeanCircuit.mulKWord v (v ^^^ first))) (Array.mkEmpty rest.size)
  (rows', next)

private theorem range'_zero_eq (n : ℕ) : List.range' 0 n = List.range n := by
  simp [List.range'_eq_map_range]

private theorem foldl_push_map {α β : Type} (f : α → β) (xs : List α) (init : Array β) :
    (xs.foldl (fun acc v ↦ acc.push (f v)) init).toList = init.toList ++ xs.map f := by
  induction xs generalizing init with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]

private theorem nttStandard_eq (dim : ℕ) :
    (AdditiveNtt.standard dim).rows =
      ((List.range dim).foldl (fun st _ ↦ nttStep st)
        (#[], (Array.range dim).map fun j ↦ (1 : UInt64) <<< j.toUInt64)).1 := by
  unfold AdditiveNtt.standard
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, range'_zero_eq, Array.forIn_pure_yield_eq_foldl,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  rfl

private def rowOffset (dim i : ℕ) : ℕ := i * dim - i * (i + 1) / 2

private theorem rowOffset_succ (dim i : ℕ) (hi : i < dim) :
    rowOffset dim (i + 1) = rowOffset dim i + (dim - i - 1) := by
  unfold rowOffset
  have h1 : (i + 1) * (i + 2) / 2 = i * (i + 1) / 2 + (i + 1) := by
    have hmul : (i + 1) * (i + 2) = i * (i + 1) + (i + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by omega)]
  have hle : i * (i + 1) / 2 ≤ i * dim := by
    have : i * (i + 1) ≤ 2 * (i * dim) := by nlinarith
    omega
  have hle2 : (i + 1) * (i + 2) / 2 ≤ (i + 1) * dim := by
    have : (i + 1) * (i + 2) ≤ 2 * ((i + 1) * dim) := by nlinarith
    omega
  have hmul2 : (i + 1) * dim = i * dim + dim := by ring
  rw [h1, hmul2]
  omega

private theorem getElem!_eq_toList {α : Type} [Inhabited α] (a : Array α) (i : ℕ) (h : i < a.size) :
    a[i]! = a.toList[i]'(by simpa using h) := by
  rw [getElem!_pos a i h, Array.getElem_toList]

private theorem word_shl_one {k : ℕ} (hk : k < 14) :
    word ((1 : UInt64) <<< k.toUInt64) = LeanDa.point (2 ^ k) := by
  interval_cases k <;> rfl

private theorem nttLoop_inv : ∀ i ≤ 14,
    let st := (List.range i).foldl (fun st _ ↦ nttStep st)
      (#[], (Array.range 14).map fun j ↦ (1 : UInt64) <<< j.toUInt64)
    st.2.toList.map word =
      (List.range (14 - i)).map (fun k ↦ wSub i (LeanDa.point (2 ^ (i + k)))) ∧
    st.1.size = rowOffset 14 i ∧
    ∀ j < i, ∀ m < 13 - j,
      word (st.1[rowOffset 14 j + m]!) = wHat j (LeanDa.point (2 ^ (j + 1 + m)))
  | 0, _ => by
    refine ⟨?_, rfl, fun j hj ↦ by omega⟩
    simp only [List.range_zero, List.foldl_nil, Array.toList_map, Array.toList_range, List.map_map,
      Nat.sub_zero, Nat.zero_add]
    refine List.map_congr_left fun k hk ↦ ?_
    simp only [Function.comp_def, wSub_zero]
    exact word_shl_one (List.mem_range.mp hk)
  | i + 1, hi => by
    obtain ⟨hs, hsz, hrows⟩ := nttLoop_inv i (by omega)
    set st := (List.range i).foldl (fun st _ ↦ nttStep st)
      (#[], (Array.range 14).map fun j ↦ (1 : UInt64) <<< j.toUInt64)
    have hfold : (List.range (i + 1)).foldl (fun st _ ↦ nttStep st)
        (#[], (Array.range 14).map fun j ↦ (1 : UInt64) <<< j.toUInt64) = nttStep st := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    dsimp only [nttStep]
    have hslen : st.2.size = 14 - i := by
      have := congrArg List.length hs
      simpa using this
    have hs_get : ∀ k < 14 - i, word (st.2[k]!) = wSub i (LeanDa.point (2 ^ (i + k))) := by
      intro k hk
      have h1 : (st.2.toList.map word)[k]? = some (word (st.2[k]!)) := by
        rw [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega),
          getElem!_pos _ _ (by omega)]
        rfl
      have h2 : ((List.range (14 - i)).map fun k ↦ wSub i (LeanDa.point (2 ^ (i + k))))[k]? =
          some (wSub i (LeanDa.point (2 ^ (i + k)))) := by
        rw [List.getElem?_map, List.getElem?_range hk]; rfl
      rw [hs] at h1
      exact Option.some_injective _ (h1.symm.trans h2)
    have hfirst : word (st.2[0]!) = wSub i (LeanDa.point (2 ^ i)) := by
      simpa using hs_get 0 (by omega)
    have hrest_len : (st.2.extract 1 st.2.size).toList.length = 13 - i := by
      simp [hslen]; omega
    have hrest_get : ∀ m (hm : m < 13 - i),
        word ((st.2.extract 1 st.2.size).toList[m]'(by rw [hrest_len]; exact hm)) =
          wSub i (LeanDa.point (2 ^ (i + 1 + m))) := by
      intro m hm
      rw [Array.getElem_toList, Array.getElem_extract]
      have hlt : 1 + m < st.2.size := by omega
      have := hs_get (1 + m) (by omega)
      rw [getElem!_pos st.2 (1 + m) hlt] at this
      simpa [show i + (1 + m) = i + 1 + m by omega] using this
    set rows' := (st.2.extract 1 st.2.size).foldl
      (fun acc v ↦ acc.push (LeanCircuit.mulKWord v (LeanCircuit.invKWord st.2[0]!))) st.1
    have hrows_list :
        rows'.toList =
        st.1.toList ++ (st.2.extract 1 st.2.size).toList.map
          (fun v ↦ LeanCircuit.mulKWord v (LeanCircuit.invKWord st.2[0]!)) := by
      change ((st.2.extract 1 st.2.size).foldl
        (fun acc v ↦ acc.push (LeanCircuit.mulKWord v (LeanCircuit.invKWord st.2[0]!))) st.1).toList = _
      rw [← Array.foldl_toList]
      exact foldl_push_map _ _ _
    have hnext_list :
        ((st.2.extract 1 st.2.size).foldl
          (fun acc v ↦ acc.push (LeanCircuit.mulKWord v (v ^^^ st.2[0]!)))
          (Array.mkEmpty (st.2.extract 1 st.2.size).size)).toList =
        (st.2.extract 1 st.2.size).toList.map (fun v ↦ LeanCircuit.mulKWord v (v ^^^ st.2[0]!)) := by
      rw [← Array.foldl_toList, foldl_push_map]
      simp
    have hsz' : rows'.size = rowOffset 14 (i + 1) := by
      rw [← Array.length_toList, hrows_list, List.length_append, List.length_map,
        Array.length_toList, hsz, hrest_len, rowOffset_succ 14 i (by omega)]
      omega
    refine ⟨?_, hsz', ?_⟩
    · rw [hnext_list, List.map_map]
      apply List.ext_getElem (by simp [hslen]; omega)
      intro m hm1 hm2
      simp only [List.getElem_map, Function.comp_def, List.getElem_range]
      have hm13 : m < 13 - i := by rw [List.length_map, hrest_len] at hm1; exact hm1
      rw [word_mulKWord, word_xor, hrest_get m hm13, hfirst, ← wSub_succ (by omega)]
    · intro j hj m hm
      by_cases hji : j < i
      · have hlt : rowOffset 14 j + m < st.1.size := by
          rw [hsz]
          have hstep := rowOffset_succ 14 j (by omega)
          have hmono : ∀ a b, a ≤ b → b ≤ 14 → rowOffset 14 a ≤ rowOffset 14 b := by
            intro a b hab hb
            induction b with
            | zero => simp [show a = 0 by omega]
            | succ b ih =>
              by_cases h : a ≤ b
              · exact le_trans (ih h (by omega)) (by rw [rowOffset_succ 14 b (by omega)]; omega)
              · rw [show a = b + 1 by omega]
          have := hmono (j + 1) i (by omega) (by omega)
          omega
        have hlt' : rowOffset 14 j + m < rows'.size := by
          rw [hsz', rowOffset_succ 14 i (by omega)]; omega
        have hget : rows'[rowOffset 14 j + m]! = st.1[rowOffset 14 j + m]! := by
          rw [getElem!_eq_toList _ _ hlt', getElem!_eq_toList _ _ hlt]
          have h1 : rows'.toList[rowOffset 14 j + m]? =
              st.1.toList[rowOffset 14 j + m]? := by
            rw [hrows_list, List.getElem?_append_left (by simpa using hlt)]
          rw [List.getElem?_eq_getElem (by simpa using hlt'),
            List.getElem?_eq_getElem (by simpa using hlt)] at h1
          exact Option.some_injective _ h1
        rw [hget]
        exact hrows j hji m hm
      · have hjeq : j = i := by omega
        subst hjeq
        have hlt' : rowOffset 14 j + m < rows'.size := by
          rw [hsz', rowOffset_succ 14 j (by omega)]; omega
        have hget : rows'[rowOffset 14 j + m]! =
            LeanCircuit.mulKWord ((st.2.extract 1 st.2.size).toList[m]'(by rw [hrest_len]; exact hm))
              (LeanCircuit.invKWord st.2[0]!) := by
          rw [getElem!_eq_toList _ _ hlt']
          have h1 : rows'.toList[rowOffset 14 j + m]? =
              some (LeanCircuit.mulKWord ((st.2.extract 1 st.2.size).toList[m]'(by rw [hrest_len]; exact hm))
                (LeanCircuit.invKWord st.2[0]!)) := by
            rw [hrows_list, List.getElem?_append_right (by simp [hsz]), Array.length_toList, hsz,
              Nat.add_sub_cancel_left, List.getElem?_map,
              List.getElem?_eq_getElem (by rw [hrest_len]; exact hm)]
            rfl
          rw [List.getElem?_eq_getElem (by simpa using hlt')] at h1
          exact Option.some_injective _ h1
        rw [hget, word_mulKWord, word_invKWord, hrest_get m hm, hfirst, wHat_eq j (by omega)]

private theorem forIn_id_foldl {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = ForInStep.yield (g b a)) :
    forIn l init f = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons, h, List.foldl_cons, ← ih]; rfl

private theorem twiddle_bit_eq (ntt : AdditiveNtt) {layer idx : ℕ} (hidx : idx < layer) :
    ntt.twiddle layer (1 <<< idx) = ntt.rows[rowOffset ntt.dim (ntt.dim - layer - 1) + idx]! := by
  unfold AdditiveNtt.twiddle
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, range'_zero_eq, Id.run, pure, bind]
  set start := (ntt.dim - layer - 1) * ntt.dim - (ntt.dim - layer - 1) * (ntt.dim - layer - 1 + 1) / 2
  have hstart : start = rowOffset ntt.dim (ntt.dim - layer - 1) := rfl
  rw [forIn_id_foldl _ _ _
    (fun acc j ↦ if (((1 <<< idx) >>> j) &&& 1 == 1) then acc ^^^ ntt.rows[start + j]! else acc)
    (fun a b ↦ by split_ifs <;> rfl)]
  have hstep : ∀ (l : List ℕ) (acc : UInt64),
      l.foldl
        (fun acc j ↦ if (((1 <<< idx) >>> j) &&& 1 == 1) then acc ^^^ ntt.rows[start + j]! else acc)
        acc =
      if idx ∈ l ∧ l.Nodup then acc ^^^ ntt.rows[start + idx]!
      else if idx ∉ l then acc
      else l.foldl
        (fun acc j ↦ if (((1 <<< idx) >>> j) &&& 1 == 1) then acc ^^^ ntt.rows[start + j]! else acc)
        acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      have hcond : (((1 <<< idx) >>> a) &&& 1 == 1) = decide (a = idx) := by
        have htb : (((1 <<< idx) >>> a) &&& 1 = 1) ↔ a = idx := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          constructor
          · intro h
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 2 ^ idx = 2 ^ a * 2 ^ (idx - a) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
              rw [this, Nat.mul_div_cancel_left _ (by positivity)] at h
              have h2 : 2 ∣ 2 ^ (idx - a) := dvd_pow_self 2 (by omega)
              omega
            · have : 2 ^ idx < 2 ^ a := Nat.pow_lt_pow_right (by omega) hgt
              rw [Nat.div_eq_of_lt this] at h
              omega
          · rintro rfl
            rw [Nat.div_self (by positivity)]
        by_cases h : a = idx
        · rw [decide_eq_true h, beq_iff_eq]; exact htb.mpr h
        · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun hc ↦ h (htb.mp hc)
      rw [List.foldl_cons, hcond]
      by_cases ha : a = idx
      · subst ha
        simp only [decide_true, ↓reduceIte, List.mem_cons, true_or, List.nodup_cons, true_and]
        by_cases hl : a ∈ l
        · simp [hl]
        · have := ih (acc ^^^ ntt.rows[start + a]!)
          simp only [hl, false_and, ↓reduceIte, not_false_eq_true] at this
          simp only [not_true_eq_false, ↓reduceIte]
          split_ifs
          · exact this
          · rfl
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          Ne.symm ha, false_or, List.nodup_cons]
        by_cases hl : idx ∈ l
        · by_cases hnd : l.Nodup
          · by_cases hal : a ∈ l
            · simp [hl, hnd, hal]
            · simp only [hl, hnd, hal, not_false_eq_true, and_self, ↓reduceIte]
              have := ih acc
              simp only [hl, hnd, and_self, ↓reduceIte] at this
              exact this
          · simp [hl, hnd]
        · simp only [hl, false_and, ↓reduceIte, not_false_eq_true]
          have := ih acc
          simp only [hl, false_and, ↓reduceIte, not_false_eq_true] at this
          exact this
  have hmain := hstep (List.range layer) 0
  have hmem : idx ∈ List.range layer := List.mem_range.mpr hidx
  have hnd : (List.range layer).Nodup := List.nodup_range
  simp only [hmem, hnd, and_self, ↓reduceIte, UInt64.zero_xor] at hmain
  exact hmain.trans (by rw [hstart])

/-- The `Structure` that `daWeightsBody` constructs for `vhat j`. -/
def vhatStructure (ntt : AdditiveNtt) (j : ℕ) : Structure :=
  (vhatBasis ntt j).foldl
    (fun acc (bit, v) ↦ Structure.add acc (Structure.scaled (Structure.bitIndicator bit) v))
    Structure.empty

private theorem structureEval_foldl_vhat (terms : List (ℕ × UInt64)) (z : ℕ) :
    ∀ acc : Structure, IsSeparableStructure acc →
      structureEval
        (terms.foldl
          (fun a (bit, v) ↦ Structure.add a (Structure.scaled (Structure.bitIndicator bit) v))
          acc) z =
      structureEval acc z +
        (terms.map fun p ↦ if z.testBit p.1 then word p.2 else 0).sum := by
  induction terms with
  | nil => intro acc _; simp
  | cons p rest ih =>
    intro acc hacc
    rw [List.foldl_cons,
      ih _ (isSeparable_add _ _),
      List.map_cons, List.sum_cons,
      structureEval_add hacc (isSeparable_scaled _ _),
      structureEval_scaled (isSeparable_bitIndicator _), structureEval_bitIndicator, add_assoc]
    congr 1
    by_cases h : z.testBit p.1 <;> simp [h]

private theorem sum_map_filter {M : Type*} [AddCommMonoid M] (p : ℕ → Bool) (f : ℕ → M) :
    ∀ l : List ℕ, ((l.filter p).map f).sum = (l.map fun c ↦ if p c then f c else 0).sum
  | [] => rfl
  | c :: l => by
    by_cases h : p c <;> simp [h, sum_map_filter p f l]

private theorem vhatBasis_toList (ntt : AdditiveNtt) {j : ℕ} (hj : j < 13) :
    (vhatBasis ntt j).toList =
      (j, 1) :: (List.range' (j + 1) (13 - j)).map fun k ↦
        (k, ntt.twiddle (FACTORS - j) (1 <<< (k - j - 1))) := by
  unfold vhatBasis
  simp only [POSITION_BITS, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_one_sub_one, Nat.div_one, show 14 - (j + 1) = 13 - j by omega,
    Id.run, pure, bind]
  have hfor : forIn (m := Id) (List.range' (j + 1) (13 - j)) #[(j, 1)]
      (fun k __s ↦ ForInStep.yield (__s.push (k, ntt.twiddle (FACTORS - j) (1 <<< (k - j - 1))))) =
      (List.range' (j + 1) (13 - j)).foldl
        (fun acc k ↦ acc.push (k, ntt.twiddle (FACTORS - j) (1 <<< (k - j - 1)))) #[(j, 1)] :=
    forIn_id_foldl _ _ _ _ (fun _ _ ↦ rfl)
  change (forIn (m := Id) (List.range' (j + 1) (13 - j)) #[(j, 1)]
    (fun k __s ↦ ForInStep.yield (__s.push (k, ntt.twiddle (FACTORS - j) (1 <<< (k - j - 1)))))).toList = _
  rw [hfor, foldl_push_map]
  rfl

/-- **`vhatStructure` evaluates to `LeanDa.normalizedSubspacePolynomial`** on every domain point. -/
theorem structureEval_vhatStructure {j b : ℕ} (hj : j < 13) (hb : b < 2 ^ 14) :
    structureEval (vhatStructure (AdditiveNtt.standard POSITION_BITS) j) b =
      (LeanDa.normalizedSubspacePolynomial ⟨j, hj⟩).eval (LeanDa.point b) := by
  have hsep0 : IsSeparableStructure Structure.empty := trivial
  have hEval0 : structureEval Structure.empty b = 0 := rfl
  rw [vhatStructure, ← Array.foldl_toList, vhatBasis_toList _ hj,
    structureEval_foldl_vhat _ _ _ hsep0, hEval0, zero_add, normW_eval, wHat_point_eq_sum j hb,
    sum_map_filter]
  rw [show (14 : ℕ) = j + (1 + (13 - j)) by omega, List.range_add, List.range_add]
  simp only [List.map_append, List.sum_append]
  have hlt : ((List.range j).map fun c ↦ if b.testBit c then wHat j (LeanDa.point (2 ^ c)) else 0).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have hcj : c < j := List.mem_range.mp hc
    split_ifs <;> simp [wHat_two_pow_of_lt (by omega) hcj]
  rw [hlt, zero_add, List.map_cons, List.sum_cons, List.range_one, List.map_singleton,
    List.map_singleton, List.sum_singleton, add_zero, word_one, wHat_self (by omega)]
  congr 1
  rw [List.range'_eq_map_range]
  simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm ↦ ?_)
  have hm13 : m < 13 - j := List.mem_range.mp hm
  simp only [Function.comp_def, FACTORS, POSITION_BITS]
  have hdim : (AdditiveNtt.standard 14).dim = 14 := rfl
  have htw := twiddle_bit_eq (AdditiveNtt.standard 14)
    (layer := 13 - j) (idx := j + 1 + m - j - 1) (by omega)
  rw [hdim, show 14 - (13 - j) - 1 = j by omega, show j + 1 + m - j - 1 = m by omega] at htw
  obtain ⟨-, -, hrows⟩ := nttLoop_inv 14 le_rfl
  rw [show j + 1 + m - j - 1 = m by omega, htw, nttStandard_eq, hrows j (by omega) m hm13,
    show j + (1 + m) = j + 1 + m by omega]

/-- Product over `List.range` equals product over `Fin`. -/
theorem prod_range_eq_fin_prod {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  have h : ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Finset.prod_range_succ, ih]
  rw [h, Fin.prod_univ_eq_prod_range]

end LeanCircuitFormal.Da

end
