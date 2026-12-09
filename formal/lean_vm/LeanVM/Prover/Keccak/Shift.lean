module

public import LeanVM.Prover.Keccak.Reduction
public import LeanVM.Protocol.Keccak.ShiftComplete
import LeanVM.Prover.Mle
import LeanVM.ToMathlib.List
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The executable shift sumcheck

`corr_shift`: `shiftProve tau out input` makes the moves of the specification's honest shift prover
`hShift`, on the output words `O x w` (entry `x` of `out`'s word `w`) and the input words. Its two
pairs of tables are an opening's state of scale one (`ShiftInv`): `eq(tau, ·)` with the batched
output and input words, and `next(·, tau)` with the batched previous words, whose round polynomial
is the shift's summand `shiftPhi` over the remaining cube. The input words' share it sends, the
output words' weights and the output claim it returns are the specification's (`inputValue_eq`,
`words_eq`, `value_eq`).
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Protocol.EndToEnd.Complete (hSumcheck)

@[expose] public section

/-- The shift's left factors: `eq(tau, ·)` and `next(·, tau)`. -/
noncomputable def shL (tau : List E) (z : ℕ) (pt : List E) : E :=
  if z = 0 then eqEval tau pt else nextEval pt tau

/-- The shift's right factors: the batched output and input words, and the batched words the next
row's previous words read, as multilinear extensions over the steps. -/
noncomputable def shR (n : ℕ) (O I : ℕ → ℕ → K) (e : List E) (z : ℕ) (pt : List E) : E :=
  if z = 0 then ∑ x ∈ range (2 ^ n), eqAt pt x * shiftO O I e x
  else ∑ x ∈ range (2 ^ n), eqAt pt x * shiftP O e x

/-- A function of degree at most one in each coordinate is affine. -/
theorem affine_of_polyLE {F : List E → E}
    (h : ∀ pre post, LeanVM.Protocol.EndToEnd.Complete.PolyLE 1 fun x ↦ F (pre ++ x :: post)) :
    Affine F := by
  intro pre post x
  obtain ⟨P, hP, hev⟩ := h pre post
  have e1 := hev x
  have e0 := hev 0
  have e2 := hev 1
  simp only at e1 e0 e2
  rw [e1, e0, e2, Polynomial.eq_X_add_C_of_natDegree_le_one hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  linear_combination (-(x * P.coeff 0)) * CharTwo.two_eq_zero (R := E)

theorem affine_shL (tau : List E) (z : ℕ) : Affine (shL tau z) := by
  unfold shL
  split_ifs
  · exact affine_of_polyLE fun pre post ↦ polyLE_eqEval tau pre post
  · exact affine_of_polyLE fun pre post ↦ polyLE_nextEval pre post tau

theorem affine_shR (n : ℕ) (O I : ℕ → ℕ → K) (e : List E) (z : ℕ) : Affine (shR n O I e z) := by
  unfold shR
  split_ifs
  · exact affine_mle _ _
  · exact affine_mle _ _

/-- The shift's state at the challenges `pre`. -/
def ShiftInv (n : ℕ) (O I : ℕ → ℕ → K) (tau e pre : List E) (st : ShiftState) : Prop :=
  OpenInv 1 2 n (shL tau) (shR n O I e) pre ⟨1, [st.1, st.2]⟩

theorem polyEval_shiftRound (st : ShiftState) (x : E) :
    polyEval (shiftRound st) x = polyEval (openRound ⟨1, [st.1, st.2]⟩) x := by
  simp [shiftRound, openRound, polyEval_scaleCoeffs, polyEval_addCoeffs, polyEval_cons',
    polyEval_nil']

theorem shift_round {n : ℕ} {O I : ℕ → ℕ → K} {tau e pre : List E} {st : ShiftState}
    (h : ShiftInv n O I tau e pre st) (hlt : pre.length < n) :
    (shiftRound st).length = 3 ∧
      ∀ x, polyEval (shiftRound st) x = shiftF n O I tau e (pre ++ [x]) := by
  obtain ⟨-, hev⟩ := polyEval_openRound (affine_shL tau) (affine_shR n O I e) h hlt
  refine ⟨by rw [shiftRound, length_addCoeffs, length_prodRound, length_prodRound, max_self],
    fun x ↦ ?_⟩
  rw [polyEval_shiftRound, hev x, one_mul, shiftF, cubeSum_snoc, Finset.sum_range_succ,
    Finset.sum_range_one, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [shiftPhi, shL, shR]

theorem shift_fold {n : ℕ} {O I : ℕ → ℕ → K} {tau e pre : List E} {st : ShiftState}
    (h : ShiftInv n O I tau e pre st) (hlt : pre.length < n) (c : E) :
    ShiftInv n O I tau e (pre ++ [c]) (shiftFold st c) :=
  openInv_fold (affine_shL tau) (affine_shR n O I e) h hlt c

/-- On the cube the successor multilinear is the next row's equality weight, zero past the
last row. -/
theorem nextEval_bitsE : ∀ (n : ℕ) (tau : List E) (u : ℕ), tau.length = n → u < 2 ^ n →
    nextEval (bitsE u n) tau = if u + 1 < 2 ^ n then eqAt tau (u + 1) else 0
  | 0, [], u, _, hu => by
    simp only [bitsE, nextEval_nil, pow_zero]
    rw [ite_eq_right (by omega)]
  | n + 1, t0 :: ts, u, h, hu => by
    have hl : ts.length = n := by simpa using h
    have hu2 : u / 2 < 2 ^ n := by rw [pow_succ] at hu; omega
    rw [bitsE, nextEval_cons, eqEval_bitsE' n ts (u / 2) hl, nextEval_bitsE n ts (u / 2) hl hu2,
      eqAt_cons]
    rcases Nat.mod_two_eq_zero_or_one u with hu' | hu'
    · rw [ite_eq_right (by omega), ite_eq_left (show u + 1 < 2 ^ (n + 1) by rw [pow_succ]; omega),
        ite_eq_left (show (u + 1) % 2 = 1 by omega), show (u + 1) / 2 = u / 2 by omega]
      ring
    · rw [ite_eq_left hu', ite_eq_right (show ¬ (u + 1) % 2 = 1 by omega),
        show (u + 1) / 2 = u / 2 + 1 by omega]
      by_cases hb : u / 2 + 1 < 2 ^ n
      · rw [ite_eq_left hb, ite_eq_left (show u + 1 < 2 ^ (n + 1) by rw [pow_succ]; omega)]
        linear_combination (t0 * eqAt ts (u / 2)) * CharTwo.two_eq_zero (R := E)
      · rw [ite_eq_right hb, ite_eq_right (show ¬ u + 1 < 2 ^ (n + 1) by rw [pow_succ]; omega)]
        linear_combination (t0 * eqAt ts (u / 2)) * CharTwo.two_eq_zero (R := E)

/-- The words' function: entry `x` of word `w`. -/
def outWordsOf (out : List (Array K)) (x w : ℕ) : K := (out.getD w #[]).getD x 0

/-- **The shift's tables at the start**. -/
theorem shiftInv_start (tau a : List E) (out input : List (Array K)) :
    ShiftInv tau.length (outWordsOf out) (outWordsOf input) tau (eqKernel a) []
      ((eqTable tau, Array.ofFn (n := 2 ^ tau.length) fun x ↦
          sumE ((List.range keccakOutputWords).map fun j ↦
            (eqKernel a).getD j 0 * ofK ((out.getD j #[]).getD x.1 0)) +
          sumE ((List.range keccakInputWords).map fun v ↦
            ((List.range keccakInputWords).map fun v ↦ (eqKernel a).getD (shiftInputBase + v) 0).getD
              v 0 * ofK ((input.getD v #[]).getD x.1 0))),
        (Array.ofFn (n := 2 ^ tau.length) fun x ↦ (eqTable tau).getD (x.1 + 1) 0,
          Array.ofFn (n := 2 ^ tau.length) fun x ↦
            sumE ((List.range keccakPrevWords.length).map fun p ↦
              (eqKernel a).getD (shiftPrevBase + p) 0 *
                ofK ((out.getD (keccakPrevWords.getD p 0) #[]).getD x.1 0)))) := by
  refine ⟨rfl, rfl, fun z hz ↦ ?_⟩
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
  · refine ⟨tabInv_of _ _ _ (size_eqTable tau) fun u hu ↦ ?_,
      tabInv_of _ _ _ Array.size_ofFn fun u hu ↦ ?_⟩
    · simp only [List.getD_cons_zero, shL, ↓reduceIte]
      rw [eqTable_getD_lt _ hu, eqEval_bitsE _ tau u rfl]
    · simp only [List.getD_cons_zero, shR, ↓reduceIte]
      rw [array_getD_ofFn_lt _ hu, sum_eqAt_bitsE hu, shiftO, sumE_eq_sum, sumE_eq_sum,
        sum_map_range, sum_map_range]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun v hv ↦ ?_)
      rw [List.getD_map_range _ (Finset.mem_range.1 hv)]
      rfl
  · refine ⟨tabInv_of _ _ _ Array.size_ofFn fun u hu ↦ ?_,
      tabInv_of _ _ _ Array.size_ofFn fun u hu ↦ ?_⟩
    · simp only [List.getD_cons_succ, List.getD_cons_zero, shL, one_ne_zero, ↓reduceIte]
      rw [array_getD_ofFn_lt _ hu, eqTable_getD, nextEval_bitsE _ tau u rfl hu]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, shR, one_ne_zero, ↓reduceIte]
      rw [array_getD_ofFn_lt _ hu, sum_eqAt_bitsE hu, shiftP, sumE_eq_sum, sum_map_range]
      rfl

/-- A word's multilinear extension at a point of its steps. -/
theorem mleK_stepMle (t : Array K) (pt : List E) (hs : t.size = 2 ^ pt.length) :
    mleK t pt = stepMle pt.length pt (fun x ↦ t.getD x 0) := by
  rw [mleK_eq, multilinearEval_eq _ _ (by simp [hs]), stepMle]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : x < t.size := by rw [hs]; exact Finset.mem_range.1 hx
  simp [List.getD_eq_getElem?_getD, Array.getD, hx']

/-- The words' extensions, read through `getD`. -/
theorem getD_map_mleK {ws : List (Array K)} {N : ℕ} (hl : ws.length = N) {pt : List E}
    (hsz : ∀ w < N, (ws.getD w #[]).size = 2 ^ pt.length) {w : ℕ} (hw : w < N) :
    (ws.map (mleK · pt)).getD w 0 = stepMle pt.length pt (fun x ↦ outWordsOf ws x w) := by
  have hg : ws.getD w #[] = ws[w] := List.getD_eq_getElem _ _ (by omega)
  rw [List.getD_eq_getElem _ _ (by simp [hl, hw]), List.getElem_map, ← hg,
    mleK_stepMle _ _ (hsz w hw)]
  rfl

/-- A sum of the values a filter keeps. -/
theorem sum_filterMap_ite {α : Type} (c : α → Prop) [DecidablePred c] (g : α → E) :
    ∀ l : List α, (l.filterMap fun x ↦ if c x then some (g x) else none).sum =
      (l.map fun x ↦ if c x then g x else 0).sum
  | [] => rfl
  | x :: l => by by_cases h : c x <;> simp [h, sum_filterMap_ite c g l]

/-- A sum of the values a filter of pairs keeps. -/
theorem sum_filterMap_pair (j : ℕ) : ∀ L : List (ℕ × E),
    (L.filterMap fun (word, e) ↦ if word = j then some e else none).sum =
      (L.map fun x ↦ if x.1 = j then x.2 else 0).sum
  | [] => rfl
  | ⟨word, e⟩ :: L => by by_cases h : word = j <;> simp [h, sum_filterMap_pair j L]

theorem length_eqKernel_window {a : List E} (ha : a.length = 7) {b L : ℕ} (hbL : b + L ≤ 128) :
    (((eqKernel a).drop b).take L).length = L := by
  rw [List.length_take, List.length_drop, eqKernel_length, ha]
  exact min_eq_left (by norm_num; omega)

/-- **The output words' weights** are the specification's. -/
theorem words_eq {a : List E} (ha : a.length = 7) (tau pt : List E) :
    (List.range keccakOutputWords).map (fun j ↦ eqEval tau pt * (eqKernel a).getD j 0 +
      nextEval pt tau * sumE ((List.range keccakPrevWords.length).filterMap fun p ↦
        if keccakPrevWords.getD p 0 = j then some ((eqKernel a).getD (shiftPrevBase + p) 0)
        else none)) = shiftWords tau a pt := by
  unfold shiftWords
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.1 hj
  have ht : (List.take keccakOutputWords (eqKernel a)).getD j 0 = (eqKernel a).getD j 0 := by
    simp [List.getD_eq_getElem?_getD, hj']
  rw [ht, sumE_eq_sum, sumE_eq_sum, sum_filterMap_ite, sum_map_range,
    sum_filterMap_pair, sum_zip_map (fun word e ↦ if word = j then e else 0) _ _
      (length_eqKernel_window ha (by decide)).symm]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [getD_window' _ (Finset.mem_range.1 hp)]

/-- The input words' weights are the specification's. -/
theorem inputWeights_eq {a : List E} (ha : a.length = 7) :
    (List.range keccakInputWords).map (fun v ↦ (eqKernel a).getD (shiftInputBase + v) 0) =
      ((eqKernel a).drop shiftInputBase).take keccakInputWords := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range,
    length_eqKernel_window ha (by decide)]) fun i h1 h2 ↦ ?_
  have hi : i < keccakInputWords := by simpa using h1
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, List.getD_map_range _ hi,
    getD_window' _ hi]

/-- **The input words' share sent** is the specification's. -/
theorem inputValue_eq {a pt : List E} {n : ℕ} (hl : pt.length = n) {input : List (Array K)}
    (hin : input.length = keccakInputWords)
    (hsz : ∀ v < keccakInputWords, (input.getD v #[]).size = 2 ^ pt.length) :
    dot ((List.range keccakInputWords).map fun v ↦ (eqKernel a).getD (shiftInputBase + v) 0)
        (input.map (mleK · pt)) = inputShare n (outWordsOf input) a pt := by
  rw [dot_eq _ _ (by simp [hin]), inputShare]
  simp only [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv' := Finset.mem_range.1 hv
  rw [List.getD_map_range _ hv', getD_window' _ hv', getD_map_mleK hin hsz hv', hl]

/-- **The output claim returned** is the specification's. -/
theorem value_eq {a tau pt : List E} (ha : a.length = 7) (hl : pt.length = tau.length)
    {out input : List (Array K)} (hout : out.length = keccakOutputWords)
    (hsz : ∀ w < keccakOutputWords, (out.getD w #[]).size = 2 ^ pt.length) :
    dot (shiftWords tau a pt) (out.map (mleK · pt)) =
      shiftF tau.length (outWordsOf out) (outWordsOf input) tau (eqKernel a) pt +
        eqEval tau pt * inputShare tau.length (outWordsOf input) a pt := by
  have e := shift_split tau.length (outWordsOf out) (outWordsOf input) hl ha (tau := tau)
  rw [OutComb] at e
  rw [← e, dot_eq _ _ (by simp [shiftWords, hout])]
  simp only [shiftWords, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [getD_map_mleK hout hsz (Finset.mem_range.1 hw), hl]

/-- **The shift sumcheck makes the moves of `hShift`**, and returns what it returns: a point of
`tau`'s length and `1600` output bit weights. -/
theorem corr_shift (tau : List E) (out input : List (Array K))
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (hsz : ∀ w < keccakOutputWords, (out.getD w #[]).size = 2 ^ tau.length)
    (hszi : ∀ v < keccakInputWords, (input.getD v #[]).size = 2 ^ tau.length) :
    Corr (fun a b ↦ a = b ∧ b.1.length = tau.length ∧ b.2.1.1.length = 1600)
      (shiftProve tau out input) (hShift tau.length (outWordsOf out) (outWordsOf input) tau) := by
  unfold shiftProve hShift
  simp only [Script.bind_eq]
  refine Corr.bind (fun a a' h ↦ ?_) _ _ (corr_sampleN shiftWordBits)
  obtain ⟨rfl, ha⟩ := h
  refine Corr.bind (fun r r' h ↦ ?_) _ _
    (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num) _ shiftRound shiftFold
      (ShiftInv tau.length (outWordsOf out) (outWordsOf input) tau (eqKernel a)) tau.length
      (fun _ _ h hlt ↦ shift_round h hlt) (fun _ _ c h hlt ↦ shift_fold h hlt c) _ [] _
      (shiftInv_start tau a out input) (by simp))
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.length_replicate, List.nil_append] at h2 h3 h4
  obtain ⟨pt, v⟩ := r'
  simp only at h1 h3
  subst h1 h3
  have hE : r.2.1.1.getD 0 0 = eqEval tau r.1 := by
    have := tabInv_full (h2.2.2 0 (by norm_num)).1 h4
    simpa [shL] using this
  have hN : r.2.2.1.getD 0 0 = nextEval r.1 tau := by
    have := tabInv_full (h2.2.2 1 (by norm_num)).1 h4
    simpa [shL] using this
  rw [hE, hN, words_eq ha, value_eq (input := input) ha h4 hout (by rw [h4]; exact hsz)]
  refine corr_sendE (inputValue_eq h4 hin (by rw [h4]; exact hszi)) ?_
  refine Corr.ret_ret ?_
  refine ⟨?_, h4, by dsimp only; exact keccakOutputWeights_length _⟩
  rw [inputValue_eq h4 hin (by rw [h4]; exact hszi), inputWeights_eq ha]

end

end LeanVM.Prover.KeccakGkr
