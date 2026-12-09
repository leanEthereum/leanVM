/-
  LeanVM.Protocol.Keccak.Shift

  The shift sumcheck (`verifyShift`) as a specification: the `KECCAK` table's claims on its output
  words and on the previous row's output lanes become claims on the output words at a fresh point.
-/

module

public import LeanVM.Protocol.Keccak.Gkr
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List

/-!
# The shift sumcheck

`verifyShift` (`Statement/Verifier/Lib.lean`) takes the `KECCAK` table's claims at its point `τ`:
the output words `out`, the input words `input` and the previous row's words `prev`, previous word
`p` being output word `keccakPrevWords[p]` of row `x - 1` for `x ≥ 1` and zero at row `0`
(`prevOf`). A candidate's output words are `O x w`, row `x`'s word `w`, and its input words
`I x v`.

* **The successor multilinear** (`nextEval`, `Statement/Verifier/Multilinear.lean`): its first
  coordinate peels (`nextEval_cons`), it is affine in each coordinate (`polyLE_nextEval`), and on
  the cube, against `τ`, it shifts by one row (`nextEval_cube`):
  `Σ_u next(u, τ)·P(u) = Σ_x eq(τ, x)·P(x - 1)`, `P(-1) = 0`.
* **The batch** (`shiftDelta`): the `103` claims' mismatches on the `128` word indices, whose
  extension at the batching challenges is the claim less the sumcheck's sum (`sum_shiftDelta`).
* **The sumcheck** (`shiftF`) of `Σ_r eq(τ, r)·O(r) + next(r, τ)·P(r)`; with the batch, its
  rounds also bind the middle state's mismatch weighted by the output words' weights (`BatchZ`,
  `RoundZ`, `sumcheckSpecZ`): its point and those weights are where the Keccak reduction pins the
  committed middle state (`MidComb`).
* **The end** (`shiftEnd`): the claims on the output words (`OutComb`) and on the input words
  (`InComb`) the prover's `I` splits the last claim into give that claim.

`shiftSpec`: from doom of the claims at `τ` and the middle state's tables zero on the cube to doom
of the two claims and the weighted agreement at the point it returns; the batch's seven challenges escape at `L₀/|E|` each, every
round's at `L₀·2/|E|` (a false claim and a failing zero test are separate states, each round's
error the larger of the two), `I` at none (`doc/leanvm` §`sec:e2e-shift`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

@[expose] public section

/-! ## The successor multilinear -/

theorem nextEval_nil (t : List E) : nextEval [] t = 0 := by
  simp [nextEval, sumE]

/-- **The successor multilinear peels its first coordinate.** -/
theorem nextEval_cons (x0 t0 : E) (xs ts : List E) :
    nextEval (x0 :: xs) (t0 :: ts) =
      (1 + x0) * t0 * eqEval xs ts + x0 * (1 + t0) * nextEval xs ts := by
  unfold nextEval
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, sumE_eq_sum,
    sumE_eq_sum, List.sum_cons, ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [List.take_zero, List.zipWith_nil_left, List.foldl_nil, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero, one_mul]
  · refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    simp only [Function.comp_apply, List.take_succ_cons, List.zipWith_cons_cons,
      List.getD_cons_succ, List.drop_succ_cons, List.foldl_mul_eq_mul_prod, List.prod_cons,
      Nat.succ_eq_add_one]
    ring

theorem nextEval_nil_right : ∀ x : List E, nextEval x [] = 0
  | [] => nextEval_nil []
  | x0 :: xs => by
    simp only [nextEval, sumE_eq_sum]
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
    simp

/-- `eq_eval` against a cube point is the equality weight. -/
theorem eqEval_bitsE : ∀ (n : ℕ) (τ : List E) (u : ℕ), τ.length = n →
    eqEval τ (bitsE u n) = eqAt τ u
  | 0, [], _, _ => by simp [bitsE, eqEval]
  | n + 1, t :: ts, u, h => by
    rw [bitsE, Whir.Complete.eqEval_cons, eqEval_bitsE n ts (u / 2) (by simpa using h), eqAt_cons]
    congr 1
    split_ifs
    · linear_combination (CharTwo.two_eq_zero (R := E))
    · ring

theorem eqEval_bitsE' (n : ℕ) (τ : List E) (u : ℕ) (h : τ.length = n) :
    eqEval (bitsE u n) τ = eqAt τ u := by
  rw [Whir.Complete.eqEval_comm, eqEval_bitsE n τ u h]

/-- **On the cube the successor multilinear shifts by one row.** -/
theorem nextEval_cube : ∀ (n : ℕ) (τ : List E) (P : ℕ → E), τ.length = n →
    ∑ u ∈ range (2 ^ n), nextEval (bitsE u n) τ * P u =
      ∑ x ∈ range (2 ^ n), eqAt τ x * (if x = 0 then 0 else P (x - 1))
  | 0, [], P, _ => by simp [bitsE, nextEval_nil]
  | n + 1, t0 :: ts, P, h => by
    have hl : ts.length = n := by simpa using h
    rw [sum_cube_succ, sum_cube_succ]
    have ih := nextEval_cube n ts (fun u ↦ P (2 * u + 1)) hl
    have e : ∀ u ∈ range (2 ^ n), nextEval (bitsE (2 * u) (n + 1)) (t0 :: ts) * P (2 * u) +
        nextEval (bitsE (2 * u + 1) (n + 1)) (t0 :: ts) * P (2 * u + 1) =
        t0 * (eqAt ts u * P (2 * u)) + (1 + t0) * (nextEval (bitsE u n) ts * P (2 * u + 1)) :=
      fun u _ ↦ by
        rw [bitsE_two_mul, bitsE_two_mul_add_one, nextEval_cons, nextEval_cons,
          eqEval_bitsE' n ts u hl]
        linear_combination (CharTwo.two_eq_zero (R := E)) * (t0 * eqAt ts u * P (2 * u + 1))
    have e' : ∀ x ∈ range (2 ^ n), eqAt (t0 :: ts) (2 * x) *
        (if 2 * x = 0 then 0 else P (2 * x - 1)) +
        eqAt (t0 :: ts) (2 * x + 1) * (if 2 * x + 1 = 0 then 0 else P (2 * x + 1 - 1)) =
        t0 * (eqAt ts x * P (2 * x)) +
          (1 + t0) * (eqAt ts x * (if x = 0 then 0 else P (2 * (x - 1) + 1))) := fun x _ ↦ by
      rw [eqAt_cons, eqAt_cons, show (2 * x) % 2 = 0 by omega, show (2 * x + 1) % 2 = 1 by omega,
        show 2 * x / 2 = x by omega, show (2 * x + 1) / 2 = x by omega,
        show 2 * x + 1 - 1 = 2 * x by omega, ite_eq_right (show ¬ 2 * x + 1 = 0 by omega),
        ite_eq_right (show ¬ (0 : ℕ) = 1 by decide), ite_eq_left (show (1 : ℕ) = 1 from rfl)]
      by_cases hx : x = 0
      · rw [ite_eq_left (show 2 * x = 0 by omega), ite_eq_left hx]
        ring
      · rw [ite_eq_right (show ¬ 2 * x = 0 by omega), ite_eq_right hx,
          show 2 * x - 1 = 2 * (x - 1) + 1 by omega]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_congr rfl e', Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ih]

/-- `eq_eval` is affine in each coordinate of its right point. -/
theorem polyLE_eqEval : ∀ (τ pre post : List E), PolyLE 1 fun x ↦ eqEval τ (pre ++ x :: post)
  | [], _, _ => (PolyLE.const 1 1).congr fun _ ↦ by simp
  | t :: ts, [], post =>
    (PolyLE.affine ((1 + t) * eqEval ts post) (eqEval ts post)).congr fun x ↦ by
      rw [List.nil_append, Whir.Complete.eqEval_cons]; ring
  | t :: ts, p :: pre, post =>
    (PolyLE.const_mul (polyLE_eqEval ts pre post) (1 + t + p)).congr fun x ↦ by
      rw [List.cons_append, Whir.Complete.eqEval_cons]

/-- **The successor multilinear is affine in each coordinate.** -/
theorem polyLE_nextEval : ∀ (pre post t : List E), PolyLE 1 fun x ↦ nextEval (pre ++ x :: post) t
  | _, _, [] => (PolyLE.const 1 0).congr fun x ↦ (nextEval_nil_right _).symm
  | [], post, t0 :: ts =>
    (PolyLE.affine (t0 * eqEval post ts) (t0 * eqEval post ts + (1 + t0) * nextEval post ts)).congr
      fun x ↦ by rw [List.nil_append, nextEval_cons]; ring
  | p :: pre, post, t0 :: ts =>
    (PolyLE.add (PolyLE.const_mul ((polyLE_eqEval ts pre post).congr fun x ↦
        Whir.Complete.eqEval_comm _ _) ((1 + p) * t0))
      (PolyLE.const_mul (polyLE_nextEval pre post ts) (p * (1 + t0)))).congr fun x ↦ by
      rw [List.cons_append, nextEval_cons]

/-! ## The claims -/

variable (n : ℕ)

theorem polyLE_stepMle (pre post : List E) (f : ℕ → K) :
    PolyLE 1 fun x ↦ stepMle n (pre ++ x :: post) f :=
  polyLE_mle pre post (2 ^ n) fun x ↦ ofK (f x)

theorem stepMle_bitsE (f : ℕ → K) {u : ℕ} (hu : u < 2 ^ n) :
    stepMle n (bitsE u n) f = ofK (f u) := by
  unfold stepMle
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [eqAt_bitsE_lt hu (Finset.mem_range.1 hx)]]
  simp [Finset.mem_range.2 hu]

/-- Row `x`'s previous row's output word `w`: row `x - 1`'s, zero at row `0`. -/
def prevOf (O : ℕ → ℕ → K) (x w : ℕ) : K := if x = 0 then 0 else O (x - 1) w

/-- **The shift's claims at `tau`**: the output words, the input words and the previous row's
words. -/
def ShiftClaims (O I : ℕ → ℕ → K) (tau out input prev : List E) : Prop :=
  (∀ w < keccakOutputWords, stepMle n tau (fun x ↦ O x w) = out.getD w 0) ∧
    (∀ v < keccakInputWords, stepMle n tau (fun x ↦ I x v) = input.getD v 0) ∧
    ∀ p < keccakPrevWords.length,
      stepMle n tau (fun x ↦ prevOf O x (keccakPrevWords.getD p 0)) = prev.getD p 0

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-! ### Plain rounds carrying a zero test -/

/-- A test bound one coordinate at a time, low first: a failing test stays failing but for at
most `k/|E|` of the next coordinate's values. -/
def ZEscape (Z : β → List E → Prop) (N k : ℕ) : Prop :=
  ∀ q acc, acc.length < N → ¬ Z q acc → avgE (fun c ↦ indE (Z q (acc ++ [c]))) ≤ errE k

omit [Finite β] in
/-- The escape of a plain round's challenge that also binds a zero test's coordinate: the larger
of the round's and the zero test's. -/
theorem plainZ_escape {F : β → List E → E} {d N k : ℕ} (hF : PlainFamily F d N) (hk : k ≤ d)
    {Z : β → List E → Prop} (hZ : ZEscape Z N k) (R : β → Prop) {acc msg : List E}
    (hacc : acc.length < N) (hd : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ Z q acc ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ Z q (acc ++ [c]) ∧ R q)) ≤
      errE d := by
  by_cases hR : R q
  · by_cases hz : Z q acc
    · have hne : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ True) := fun h ↦ hq ⟨h.1, hz, hR⟩
      exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, trivial⟩).trans
        (plain_escape hF (fun _ ↦ True) hacc hd q hne)
    · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.2.1).trans
        ((hZ q acc hacc hz).trans (errE_mono hk))
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

/-- **Plain sumcheck rounds carrying a test** `Z`: as `sumcheckSpec`, each challenge also a
coordinate the test binds, escaping at `L₀ · d/|E|` (`Z`'s own escape at most `d/|E|`). -/
noncomputable def sumcheckSpecZ (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {d N k : ℕ} (hF : PlainFamily F d N) (hk : k ≤ d)
    {Z : β → List E → Prop} (hZ : ZEscape Z N k) {count : ℕ}
    (hc : 2 ≤ count) (hcd : count - 1 ≤ d) (hT : T ≤ εmax)
    (he : (L₀ : ℝ≥0∞) * errE d + T ≤ εmax) :
    (n : ℕ) → (acc : List E) → (claim : E) → acc.length + n ≤ N →
      Spec (sumcheck claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = F q acc ∧ Z q acc ∧ R q))
        (fun res h ↦ res.1.length = n ∧
          Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ Z q (acc ++ res.1) ∧ R q) h)
        εmax T T
  | 0, acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E × E) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ Z q (acc ++ res.1) ∧ R q) h)
        ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc, claim, hN => by
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE d + T) hst _ he count hc claim none).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ Z q acc ∧ R q)
        (fun c q ↦ polyEval msg c = F q (acc ++ [c]) ∧ Z q (acc ++ [c]) ∧ R q) (errE d)
        (fun q hq ↦ plainZ_escape hF hk hZ R (by omega) (by omega) q hq)).mono
          (fun h (hh : msg.length = count ∧
              RoundSplit none claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim = F q acc ∧ Z q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hz, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall] at hs
              rw [← hs]
              exact (hF q acc (by omega)).2.symm, hz, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (sumcheckSpecZ hst hcard R hF hk hZ hc hcd hT he n (acc ++ [c]) (polyEval msg c)
          (by simp; omega)).bind' fun res ↦ ?_
        exact (Spec.ret (c :: res.1, res.2)).mono
          (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The words' zero tests**: every output word's table `D w` has a zero extension with its low
coordinates bound to `acc`. -/
def WordsZero (D : ℕ → ℕ → E) (n : ℕ) (acc : List E) : Prop :=
  ∀ w < keccakOutputWords, ZeroOn (D w) acc n

/-! ## The shift sumcheck as a specification -/

/-- The output words' claim combined by `words` at `pt`. -/
def OutComb (O : ℕ → ℕ → K) (pt words : List E) (value : E) : Prop :=
  ∑ w ∈ range keccakOutputWords, words.getD w 0 * stepMle n pt (fun x ↦ O x w) = value

/-! ### Lists and windows -/

omit [Finite β] in
theorem shift_consts : keccakOutputWords = 35 ∧ keccakInputWords = 39 ∧
    keccakPrevWords.length = 29 ∧ shiftInputBase = 48 ∧ shiftPrevBase = 96 ∧
    shiftWordBits = 7 := by decide

/-- A window of the word indices: `f (u - b)` on `b ≤ u < b + L`, `0` elsewhere. -/
def win (b L : ℕ) (f : ℕ → E) (u : ℕ) : E := if b ≤ u ∧ u < b + L then f (u - b) else 0

omit [Finite β] in
theorem sum_win (g : ℕ → E) {b L N : ℕ} (hbL : b + L ≤ N) (f : ℕ → E) :
    ∑ u ∈ range N, g u * win b L f u = ∑ v ∈ range L, g (b + v) * f v := by
  have e : range N = range (b + (L + (N - b - L))) := by congr 1; omega
  rw [e, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero (s := range b) fun u hu ↦ by
      rw [win, ite_eq_right (by have := Finset.mem_range.1 hu; omega), mul_zero],
    Finset.sum_eq_zero (s := range (N - b - L)) fun u _ ↦ by
      rw [win, ite_eq_right (by omega), mul_zero], zero_add, add_zero]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [win, ite_eq_left (by have := Finset.mem_range.1 hv; omega), Nat.add_sub_cancel_left]

omit [Finite β] in
/-- The verifier's weights on a window of the word indices. -/
theorem dot_window {a : List E} (ha : a.length = 7) {b L : ℕ} (hbL : b + L ≤ 128) {l : List E}
    (hl : l.length = L) :
    dot (((eqKernel a).drop b).take L) l = ∑ v ∈ range L, eqAt a (b + v) * l.getD v 0 := by
  have hk : (eqKernel a).length = 128 := by rw [eqKernel_length, ha]; rfl
  rw [dot_eq _ _ (by simp [hk, hl]; omega), show (((eqKernel a).drop b).take L).length = L by
    simp [hk]; omega]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv' := Finset.mem_range.1 hv
  have e : (((eqKernel a).drop b).take L).getD v 0 = (eqKernel a).getD (b + v) 0 := by
    simp [List.getD_eq_getElem?_getD, hv']
  rw [e, eqKernel_getD, ha, ite_eq_left (by omega)]

omit [Finite β] in
theorem getD_window {a : List E} (ha : a.length = 7) {b L v : ℕ} (hbL : b + L ≤ 128)
    (hv : v < L) : (((eqKernel a).drop b).take L).getD v 0 = eqAt a (b + v) := by
  have e : (((eqKernel a).drop b).take L).getD v 0 = (eqKernel a).getD (b + v) 0 := by
    simp [List.getD_eq_getElem?_getD, hv]
  rw [e, eqKernel_getD, ha, ite_eq_left (by omega)]

omit [Finite β] in
/-- A sum of a list of pairs zipped from two lists. -/
theorem sum_zip_map (F : ℕ → E → E) : ∀ (l₁ : List ℕ) (l₂ : List E), l₁.length = l₂.length →
    ((l₁.zip l₂).map fun x ↦ F x.1 x.2).sum =
      ∑ i ∈ range l₁.length, F (l₁.getD i 0) (l₂.getD i 0)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_zip_map F l₁ l₂ (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

omit [Finite β] in
/-- The previous words' weights, gathered per output word (the verifier's `filterMap`), read the
output words they name. -/
theorem sum_gather (S : ℕ → E) {N : ℕ} : ∀ (L : List (ℕ × E)), (∀ x ∈ L, x.1 < N) →
    ∑ w ∈ range N, sumE (L.filterMap fun (word, e) ↦ if word = w then some e else none) * S w =
      (L.map fun x ↦ x.2 * S x.1).sum
  | [], _ => by simp [sumE_eq_sum]
  | ⟨word, e⟩ :: L, hL => by
    have ih := sum_gather S L fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    have hw := hL _ List.mem_cons_self
    have step : ∀ w, sumE ((⟨word, e⟩ :: L).filterMap fun (word, e) ↦
        if word = w then some e else none) * S w =
        (if word = w then e * S w else 0) +
          sumE (L.filterMap fun (word, e) ↦ if word = w then some e else none) * S w := by
      intro w
      by_cases h : word = w
      · simp [h, sumE_eq_sum, add_mul]
      · simp [h]
    simp only [step, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_range, hw,
      ite_true, List.map_cons, List.sum_cons]

/-! ### The program -/

/-- The batched claim of `verifyShift`. -/
def shiftClaim (a out input prev : List E) : E :=
  dot ((eqKernel a).take keccakOutputWords) out +
    dot (((eqKernel a).drop shiftInputBase).take keccakInputWords) input +
    dot (((eqKernel a).drop shiftPrevBase).take keccakPrevWords.length) prev

/-- The output words' weights at the sumcheck's point. -/
def shiftWords (tau a point : List E) : List E :=
  (List.range keccakOutputWords).map fun w ↦
    eqEval tau point * ((eqKernel a).take keccakOutputWords).getD w 0 +
      nextEval point tau * sumE ((keccakPrevWords.zip
        (((eqKernel a).drop shiftPrevBase).take keccakPrevWords.length)).filterMap
          fun (word, e) ↦ if word = w then some e else none)

/-- `verifyShift` after its batching challenges `a`. -/
def shiftTail (tau out input prev a : List E) :
    VerifierProgram (List E × (List E × E) × (List E × E)) :=
  sumcheck (shiftClaim a out input prev) 3 (List.replicate tau.length none) >>= fun r ↦
  VerifierProgram.readScalar >>= fun inputValue ↦
  pure (r.1, (keccakOutputWeights (shiftWords tau a r.1), r.2 + eqEval tau r.1 * inputValue),
    (((eqKernel a).drop shiftInputBase).take keccakInputWords, inputValue))

omit [Finite β] in
theorem verifyShift_eq (tau out input prev : List E) :
    verifyShift tau out input prev =
      VerifierProgram.sampleChallenges shiftWordBits >>= fun a ↦
        shiftTail tau out input prev a := by
  unfold verifyShift shiftTail shiftClaim shiftWords
  rfl

/-! ### The family -/

/-- Row `x`'s output and input words, batched by `e`. -/
noncomputable def shiftO (O I : ℕ → ℕ → K) (e : List E) (x : ℕ) : E :=
  ∑ w ∈ range keccakOutputWords, e.getD w 0 * ofK (O x w) +
    ∑ v ∈ range keccakInputWords, e.getD (shiftInputBase + v) 0 * ofK (I x v)

/-- Row `x`'s output words the next row's previous words read, batched by `e`. -/
noncomputable def shiftP (O : ℕ → ℕ → K) (e : List E) (x : ℕ) : E :=
  ∑ p ∈ range keccakPrevWords.length,
    e.getD (shiftPrevBase + p) 0 * ofK (O x (keccakPrevWords.getD p 0))

/-- The shift sumcheck's summand at `pt`. -/
noncomputable def shiftPhi (O I : ℕ → ℕ → K) (tau e pt : List E) : E :=
  eqEval tau pt * ∑ x ∈ range (2 ^ n), eqAt pt x * shiftO O I e x +
    nextEval pt tau * ∑ x ∈ range (2 ^ n), eqAt pt x * shiftP O e x

/-- The shift sumcheck's family. -/
noncomputable def shiftF (O I : ℕ → ℕ → K) (tau e acc : List E) : E :=
  cubeSum (shiftPhi n O I tau e) n acc

omit [Finite β] in
theorem shiftF_plainFamily (O I : β → ℕ → ℕ → K) (tau e : List E) :
    PlainFamily (fun q acc ↦ shiftF n (O q) (I q) tau e acc) 2 n :=
  cube_plainFamily (fun q pt ↦ shiftPhi n (O q) (I q) tau e pt) n fun _ pre post ↦
    PolyLE.add (PolyLE.mul (polyLE_eqEval tau pre post) (polyLE_mle pre post _ _))
      (PolyLE.mul (polyLE_nextEval pre post tau) (polyLE_mle pre post _ _))

omit [Finite β] in
theorem shiftF_nil (O I : ℕ → ℕ → K) {tau : List E} (htau : tau.length = n) (e : List E) :
    shiftF n O I tau e [] = ∑ x ∈ range (2 ^ n), eqAt tau x * shiftO O I e x +
      ∑ x ∈ range (2 ^ n), eqAt tau x * (if x = 0 then 0 else shiftP O e (x - 1)) := by
  rw [shiftF, cubeSum_nil, ← nextEval_cube n tau (shiftP O e) htau, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [shiftPhi, sum_eqAt_bitsE (Finset.mem_range.1 hu), sum_eqAt_bitsE (Finset.mem_range.1 hu),
    eqEval_bitsE n tau u htau]

omit [Finite β] in
/-- The batched words' extension, word by word. -/
theorem sum_shiftO (O I : ℕ → ℕ → K) (pt e : List E) :
    ∑ x ∈ range (2 ^ n), eqAt pt x * shiftO O I e x =
      ∑ w ∈ range keccakOutputWords, e.getD w 0 * stepMle n pt (fun x ↦ O x w) +
        ∑ v ∈ range keccakInputWords,
          e.getD (shiftInputBase + v) 0 * stepMle n pt (fun x ↦ I x v) := by
  simp only [shiftO, stepMle, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := range (2 ^ n)), Finset.sum_comm (s := range (2 ^ n))]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

omit [Finite β] in
theorem sum_shiftP (O : ℕ → ℕ → K) (pt e : List E) :
    ∑ x ∈ range (2 ^ n), eqAt pt x * shiftP O e x =
      ∑ p ∈ range keccakPrevWords.length, e.getD (shiftPrevBase + p) 0 *
        stepMle n pt (fun x ↦ O x (keccakPrevWords.getD p 0)) := by
  simp only [shiftP, stepMle, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Finite β] in
/-- The previous row's words over the steps. -/
theorem sum_prev (O : ℕ → ℕ → K) (pt : List E) (e : List E) :
    ∑ x ∈ range (2 ^ n), eqAt pt x * (if x = 0 then 0 else shiftP O e (x - 1)) =
      ∑ p ∈ range keccakPrevWords.length, e.getD (shiftPrevBase + p) 0 *
        stepMle n pt (fun x ↦ prevOf O x (keccakPrevWords.getD p 0)) := by
  have hx : ∀ x, eqAt pt x * (if x = 0 then 0 else shiftP O e (x - 1)) =
      ∑ p ∈ range keccakPrevWords.length, e.getD (shiftPrevBase + p) 0 *
        (eqAt pt x * ofK (prevOf O x (keccakPrevWords.getD p 0))) := by
    intro x
    by_cases h : x = 0
    · simp [h, prevOf, show ofK (0 : K) = 0 from map_zero (algebraMap K E)]
    · simp only [h, ite_false, shiftP, prevOf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [hx, stepMle, Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ### The batch -/

/-- The batch's mismatches on the word indices: each claim's value less the candidate's. -/
noncomputable def shiftDelta (O I : ℕ → ℕ → K) (tau out input prev : List E) (u : ℕ) : E :=
  win 0 keccakOutputWords (fun w ↦ out.getD w 0 + stepMle n tau (fun x ↦ O x w)) u +
    win shiftInputBase keccakInputWords
      (fun v ↦ input.getD v 0 + stepMle n tau (fun x ↦ I x v)) u +
    win shiftPrevBase keccakPrevWords.length (fun p ↦ prev.getD p 0 +
      stepMle n tau (fun x ↦ prevOf O x (keccakPrevWords.getD p 0))) u

omit [Finite β] in
/-- No mismatch: the claims hold. -/
theorem claims_of_shiftDelta (O I : ℕ → ℕ → K) {tau out input prev : List E}
    (hz : ZeroOn (shiftDelta n O I tau out input prev) [] 7) :
    ShiftClaims n O I tau out input prev := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := shift_consts
  rw [zeroOn_nil] at hz
  refine ⟨fun w hw ↦ ?_, fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · have := hz w (by omega)
    simp only [shiftDelta, win, c1, c2, c3, c4, c5] at this
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero,
      Nat.sub_zero] at this
    exact (add_eq_zero_iff_E.1 this).symm
  · have := hz (48 + v) (by omega)
    simp only [shiftDelta, win, c1, c2, c3, c4, c5] at this
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), zero_add, add_zero,
      Nat.add_sub_cancel_left] at this
    exact (add_eq_zero_iff_E.1 this).symm
  · have := hz (96 + p) (by omega)
    simp only [shiftDelta, win, c1, c2, c3, c4, c5] at this
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), zero_add, zero_add,
      Nat.add_sub_cancel_left] at this
    exact (add_eq_zero_iff_E.1 this).symm

omit [Finite β] in
/-- **The batch's extension** at the challenges `a` is the claim plus the sumcheck's sum. -/
theorem sum_shiftDelta (O I : ℕ → ℕ → K) {tau out input prev a : List E} (htau : tau.length = n)
    (ha : a.length = 7) (hout : out.length = keccakOutputWords)
    (hin : input.length = keccakInputWords) (hprev : prev.length = keccakPrevWords.length) :
    ∑ u ∈ range (2 ^ 7), eqAt a u * shiftDelta n O I tau out input prev u =
      shiftClaim a out input prev + shiftF n O I tau (eqKernel a) [] := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := shift_consts
  have he : ∀ u < 128, (eqKernel a).getD u 0 = eqAt a u := fun u hu ↦ by
    rw [eqKernel_getD, ha, ite_eq_left (show u < 2 ^ 7 from hu)]
  simp only [shiftDelta, mul_add, Finset.sum_add_distrib]
  rw [sum_win _ (by rw [c1]; decide), sum_win _ (by rw [c2, c4]; decide),
    sum_win _ (by rw [c3, c5]; decide), shiftClaim,
    show (eqKernel a).take keccakOutputWords = ((eqKernel a).drop 0).take keccakOutputWords by
      rw [List.drop_zero],
    dot_window ha (by rw [c1]; decide) hout, dot_window ha (by rw [c2, c4]; decide) hin,
    dot_window ha (by rw [c3, c5]; decide) hprev, shiftF_nil n O I htau, sum_shiftO,
    sum_prev]
  simp only [zero_add, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ w ∈ range keccakOutputWords, (eqKernel a).getD w 0 * stepMle n tau (fun x ↦ O x w) =
      ∑ w ∈ range keccakOutputWords, eqAt a w * stepMle n tau (fun x ↦ O x w) :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [he w (by have := Finset.mem_range.1 hw; omega)]
  have h2 : ∑ v ∈ range keccakInputWords, (eqKernel a).getD (shiftInputBase + v) 0 *
      stepMle n tau (fun x ↦ I x v) =
      ∑ v ∈ range keccakInputWords, eqAt a (shiftInputBase + v) * stepMle n tau (fun x ↦ I x v) :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [he _ (by have := Finset.mem_range.1 hv; omega)]
  have h3 : ∑ p ∈ range keccakPrevWords.length, (eqKernel a).getD (shiftPrevBase + p) 0 *
      stepMle n tau (fun x ↦ prevOf O x (keccakPrevWords.getD p 0)) =
      ∑ p ∈ range keccakPrevWords.length, eqAt a (shiftPrevBase + p) *
        stepMle n tau (fun x ↦ prevOf O x (keccakPrevWords.getD p 0)) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [he _ (by have := Finset.mem_range.1 hp; omega)]
  rw [h1, h2, h3]
  ring

/-! ### The end -/

omit [Finite β] in
theorem getD_window' (l : List E) {b L v : ℕ} (hv : v < L) :
    ((l.drop b).take L).getD v 0 = l.getD (b + v) 0 := by
  simp [List.getD_eq_getElem?_getD, hv]

omit [Finite β] in
theorem prevWords_lt : ∀ w ∈ keccakPrevWords, w < keccakOutputWords := by decide

omit [Finite β] in
/-- **The output words' weights** read any table of the words: the own words' weights at `eq`,
the previous words' at `next`. -/
theorem sum_shiftWords {tau a pt : List E} (ha : a.length = 7) (S : ℕ → E) :
    ∑ w ∈ range keccakOutputWords, (shiftWords tau a pt).getD w 0 * S w =
      eqEval tau pt * ∑ w ∈ range keccakOutputWords, (eqKernel a).getD w 0 * S w +
        nextEval pt tau * ∑ p ∈ range keccakPrevWords.length,
          (eqKernel a).getD (shiftPrevBase + p) 0 * S (keccakPrevWords.getD p 0) := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := shift_consts
  have hpw : ∑ p ∈ range keccakPrevWords.length,
      (((eqKernel a).drop shiftPrevBase).take keccakPrevWords.length).getD p 0 *
        S (keccakPrevWords.getD p 0) =
      ∑ p ∈ range keccakPrevWords.length, (eqKernel a).getD (shiftPrevBase + p) 0 *
        S (keccakPrevWords.getD p 0) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [getD_window' _ (Finset.mem_range.1 hp)]
  rw [Finset.sum_congr rfl fun w hw ↦ by
      rw [shiftWords, mapRange_getD _ _ (Finset.mem_range.1 hw),
        getD_take_lt _ (Finset.mem_range.1 hw), add_mul, mul_assoc, mul_assoc],
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_gather _ _ fun x hx ↦ prevWords_lt _ (List.of_mem_zip hx).1,
    sum_zip_map (fun word e ↦ e * S word) _ _ (by simp [eqKernel_length, ha, c3, c5]), hpw]

omit [Finite β] in
/-- **The end**: the output and input words' claims the prover's `I` splits the last claim into
give the last claim. -/
theorem shiftEnd (O I : ℕ → ℕ → K) {tau a pt : List E} (hpt : pt.length = n) (ha : a.length = 7)
    {value inputValue : E}
    (hout : OutComb n O pt (shiftWords tau a pt) (value + eqEval tau pt * inputValue))
    (hin : InComb n I pt (((eqKernel a).drop shiftInputBase).take keccakInputWords) inputValue) :
    value = shiftF n O I tau (eqKernel a) pt := by
  have hI : ∑ v ∈ range keccakInputWords,
      (((eqKernel a).drop shiftInputBase).take keccakInputWords).getD v 0 *
        stepMle n pt (fun x ↦ I x v) =
      ∑ v ∈ range keccakInputWords, (eqKernel a).getD (shiftInputBase + v) 0 *
        stepMle n pt (fun x ↦ I x v) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [getD_window' _ (Finset.mem_range.1 hv)]
  rw [OutComb, sum_shiftWords ha] at hout
  rw [InComb, hI] at hin
  rw [shiftF, cubeSum_full _ hpt, shiftPhi, sum_shiftO, sum_shiftP]
  linear_combination (-1 : E) * hout + (-eqEval tau pt) * hin +
    (-(eqEval tau pt * inputValue)) * CharTwo.two_eq_zero (R := E)

/-! ### The middle state's weighted mismatch

The Keccak reduction pins the committed middle state at the sumcheck's point `ρ` under the output
words' weights `c_w` (`shiftWords`): a wrong middle state, word `w`'s table `D w`, survives only
where `Σ_w c_w·D̃_w(ρ)` vanishes (`MidComb`). That sum is `midPsi`, a polynomial in the batching
weights `e` and the point, multilinear in the batch's challenges and of degree two in each of the
point's coordinates. The batch binds it as a zero test over the word indices at every point
(`BatchZ`, `L₀/|E|` per challenge); the rounds as a polynomial in the remaining coordinates
(`RoundZ`, `L₀·2/|E|` per round). A table zero on the cube passes both (`wordsZero_of_batchZ`
reads it back, `eq(τ, ·)` vanishing only on a hyperplane per coordinate). -/

/-- Word `w`'s table, extended over the steps, at `pt`. -/
noncomputable def midMle (D : ℕ → ℕ → E) (w : ℕ) (pt : List E) : E :=
  ∑ x ∈ range (2 ^ n), eqAt pt x * D w x

/-- The weighted mismatch at `pt`, under the batching weights `e`. -/
noncomputable def midPsi (D : ℕ → ℕ → E) (tau e pt : List E) : E :=
  ∑ w ∈ range keccakOutputWords, e.getD w 0 * (eqEval tau pt * midMle n D w pt) +
    ∑ p ∈ range keccakPrevWords.length, e.getD (shiftPrevBase + p) 0 *
      (nextEval pt tau * midMle n D (keccakPrevWords.getD p 0) pt)

/-- `midPsi`'s table over the word indices, at `pt`. -/
noncomputable def midT (D : ℕ → ℕ → E) (tau pt : List E) (u : ℕ) : E :=
  win 0 keccakOutputWords (fun w ↦ eqEval tau pt * midMle n D w pt) u +
    win shiftPrevBase keccakPrevWords.length
      (fun p ↦ nextEval pt tau * midMle n D (keccakPrevWords.getD p 0) pt) u

/-- The batch's test: at every point, `midT`'s extension with its first coordinates bound to
`acc` is zero. -/
def BatchZ (D : ℕ → ℕ → E) (tau acc : List E) : Prop :=
  ∀ pt : List E, pt.length = n → ZeroOn (midT n D tau pt) acc 7

/-- The rounds' test: `midPsi` is zero wherever its first coordinates are `acc`. -/
def RoundZ (D : ℕ → ℕ → E) (tau e acc : List E) : Prop :=
  ∀ rest : List E, rest.length = n - acc.length → midPsi n D tau e (acc ++ rest) = 0

/-- **The middle state's weighted agreement** at `pt` under the word weights `words`. -/
def MidComb (D : ℕ → ℕ → E) (pt words : List E) : Prop :=
  ∑ w ∈ range keccakOutputWords, words.getD w 0 * midMle n D w pt = 0

omit [Finite β] in
theorem sum_midT (D : ℕ → ℕ → E) {tau a : List E} (ha : a.length = 7) (pt : List E) :
    ∑ u ∈ range (2 ^ 7), eqAt a u * midT n D tau pt u = midPsi n D tau (eqKernel a) pt := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := shift_consts
  have he : ∀ u < 128, eqAt a u = (eqKernel a).getD u 0 := fun u hu ↦ by
    rw [eqKernel_getD, ha, ite_eq_left (show u < 2 ^ 7 from hu)]
  simp only [midT, mul_add, Finset.sum_add_distrib]
  rw [sum_win _ (by rw [c1]; decide), sum_win _ (by rw [c3, c5]; decide), midPsi]
  simp only [zero_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun w hw ↦ by rw [he w (by have := Finset.mem_range.1 hw; omega)])
    (Finset.sum_congr rfl fun p hp ↦ by
      rw [he (shiftPrevBase + p) (by have := Finset.mem_range.1 hp; omega)])

omit [Finite β] in
theorem batchZ_of_roundZ (D : ℕ → ℕ → E) {tau a : List E} (ha : a.length = 7)
    (h : RoundZ n D tau (eqKernel a) []) : BatchZ n D tau a := fun pt hpt ↦ by
  rw [zeroOn_full _ ha, sum_midT n D ha]
  exact h pt (by simpa using hpt)

omit [Finite β] in
theorem roundZ_of_midComb (D : ℕ → ℕ → E) {tau a pt : List E} (ha : a.length = 7)
    (hpt : pt.length = n) (h : MidComb n D pt (shiftWords tau a pt)) :
    RoundZ n D tau (eqKernel a) pt := fun rest hr ↦ by
  rw [hpt, Nat.sub_self, List.length_eq_zero_iff] at hr
  subst hr
  rw [List.append_nil, midPsi]
  unfold MidComb at h
  rw [sum_shiftWords ha, Finset.mul_sum, Finset.mul_sum] at h
  refine Eq.trans ?_ h
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

omit [Finite β] in
theorem polyLE_midPsi (D : ℕ → ℕ → E) (tau e pre post : List E) :
    PolyLE 2 fun x ↦ midPsi n D tau e (pre ++ x :: post) :=
  PolyLE.add (PolyLE.sum _ fun _ _ ↦ PolyLE.const_mul
      (PolyLE.mul (polyLE_eqEval tau pre post) (polyLE_mle pre post _ _)) _)
    (PolyLE.sum _ fun _ _ ↦ PolyLE.const_mul
      (PolyLE.mul (polyLE_nextEval pre post tau) (polyLE_mle pre post _ _)) _)

omit [Finite β] in
/-- A round binds `RoundZ` with error `2/|E|`. -/
theorem roundZ_escape (D : β → ℕ → ℕ → E) (tau e : List E) :
    ZEscape (fun q acc ↦ RoundZ n (D q) tau e acc) n 2 := by
  intro q acc hacc hne
  obtain ⟨rest, hr, hne0⟩ : ∃ rest : List E, rest.length = n - acc.length ∧
      midPsi n (D q) tau e (acc ++ rest) ≠ 0 := by
    by_contra h
    exact hne fun rest hr ↦ by_contra fun h' ↦ h ⟨rest, hr, h'⟩
  obtain ⟨r, rest', rfl⟩ : ∃ r rest', rest = r :: rest' := by
    rcases rest with _ | ⟨r, rest'⟩
    · simp at hr; omega
    · exact ⟨r, rest', rfl⟩
  obtain ⟨P, hP, hev⟩ := polyLE_midPsi n (D q) tau e acc rest'
  have hev : ∀ x, midPsi n (D q) tau e (acc ++ x :: rest') = P.eval x := hev
  have hne' : P ≠ (0 : Polynomial E) := fun h0 ↦ hne0 (by rw [hev r, h0]; simp)
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
    (sz_escape hne' (d := 2) hP (by simp))
  have := hc rest' (by simp at hr ⊢; omega)
  rw [List.append_assoc, List.singleton_append, hev c] at this
  simpa using this

omit [Finite β] in
/-- A coordinate of the batch binds `BatchZ` with error `1/|E|`. -/
theorem batchZ_escape (D : ℕ → ℕ → E) (tau : List E) {acc : List E} (hacc : acc.length < 7)
    (hne : ¬ BatchZ n D tau acc) :
    avgE (fun c ↦ indE (BatchZ n D tau (acc ++ [c]))) ≤ errE 1 := by
  obtain ⟨pt, hpt, hz⟩ : ∃ pt : List E, pt.length = n ∧ ¬ ZeroOn (midT n D tau pt) acc 7 := by
    by_contra h
    exact hne fun pt hpt ↦ by_contra fun h' ↦ h ⟨pt, hpt, h'⟩
  exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc pt hpt).trans (zeroOn_escape _ hacc hz)

omit [Finite β] in
/-- A function of degree one zero off one point is zero. -/
theorem polyLE1_zero {f : E → E} (hf : PolyLE 1 f) (b : E) (h : ∀ x, x ≠ b → f x = 0) (x : E) :
    f x = 0 := by
  obtain ⟨P, hP, hev⟩ := hf
  have h0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
    (Finset.univ.erase b) (fun i hi ↦ by rw [← hev]; exact h i (Finset.ne_of_mem_erase hi))
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_E]; omega)
  rw [hev, h0, Polynomial.eval_zero]

omit [Finite β] in
/-- **A multilinear `g` with `eq(τ, ·)·g` zero is zero**: `eq(τ, ρ)` vanishes only where some
coordinate is `1 + τ_i`, and `g` is affine in each coordinate. -/
theorem zero_of_eqEval_mul (g : List E → E) (hg : ∀ pre post, PolyLE 1 fun x ↦ g (pre ++ x :: post)) :
    ∀ (tau pre : List E), (∀ ρ : List E, ρ.length = tau.length → eqEval tau ρ * g (pre ++ ρ) = 0) →
      ∀ ρ : List E, ρ.length = tau.length → g (pre ++ ρ) = 0
  | [], pre, h, ρ, hρ => by
    rw [List.length_nil, List.length_eq_zero_iff] at hρ
    subst hρ
    simpa using h [] rfl
  | t :: ts, pre, h, ρ, hρ => by
    obtain ⟨x, ρ', rfl⟩ : ∃ x ρ', ρ = x :: ρ' := by
      rcases ρ with _ | ⟨x, ρ'⟩
      · simp at hρ
      · exact ⟨x, ρ', rfl⟩
    have hρ' : ρ'.length = ts.length := by simpa using hρ
    have hy : ∀ y, y ≠ 1 + t → g (pre ++ y :: ρ') = 0 := fun y hy ↦ by
      have := zero_of_eqEval_mul g hg ts (pre ++ [y]) (fun σ hσ ↦ by
        have e := h (y :: σ) (by simp [hσ])
        rw [Whir.Complete.eqEval_cons, mul_assoc] at e
        have e' := (mul_eq_zero.1 e).resolve_left fun h0 ↦ hy (by
          linear_combination h0 + (-(1 + t)) * (CharTwo.two_eq_zero (R := E)))
        simpa using e') ρ' hρ'
      simpa using this
    exact polyLE1_zero (hg pre ρ') (1 + t) hy x

omit [Finite β] in
/-- **The batch's test at the start is the table's zero on the cube.** -/
theorem wordsZero_of_batchZ (D : ℕ → ℕ → E) {tau : List E} (htau : tau.length = n)
    (h : BatchZ n D tau []) : WordsZero D n [] := by
  obtain ⟨c1, -, c3, -, c5, -⟩ := shift_consts
  intro w hw
  rw [zeroOn_nil]
  intro x hx
  have hg : ∀ pt : List E, pt.length = tau.length → eqEval tau pt * midMle n D w ([] ++ pt) = 0 :=
    fun pt hpt ↦ by
      have := (zeroOn_nil _ _).1 (h pt (hpt.trans htau)) w (by rw [c1] at hw; omega)
      rw [midT, win, win, ite_eq_left (by omega), ite_eq_right (by rw [c5]; omega), add_zero,
        Nat.sub_zero] at this
      simpa using this
  have := zero_of_eqEval_mul (fun pt ↦ midMle n D w pt)
    (fun pre post ↦ polyLE_mle pre post _ _) tau [] hg (bitsE x n) (by simp [htau])
  rwa [List.nil_append, midMle, sum_eqAt_bitsE hx] at this

/-! ### The specification -/

omit [Finite β] in
theorem lead_eq7 (L₀ : ℕ) :
    (∑ i ∈ range shiftWordBits, (L₀ : ℝ≥0∞) * ztE 7 (0 + i)) + 0 = (L₀ : ℝ≥0∞) * errE 7 := by
  simp only [show shiftWordBits = 7 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, ztE,
    errE]
  norm_num
  ring

omit [Finite β] in
/-- The escape of a batching challenge: the claims' zero test and the batch's test of the middle
state, `1/|E|` each, in separate states. -/
theorem batch_escape (δ : β → ℕ → E) (D : β → ℕ → ℕ → E) (tau : List E) (R : β → Prop)
    (acc : List E) (q : β) (hq : ¬ (ZeroOn (δ q) acc 7 ∧ BatchZ n (D q) tau acc ∧ R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (acc ++ [c]) 7 ∧ BatchZ n (D q) tau (acc ++ [c]) ∧ R q)) ≤
      ztE 7 acc.length := by
  unfold ztE
  split_ifs with hn
  · by_cases hR : R q
    · by_cases hz : ZeroOn (δ q) acc 7
      · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.2.1).trans
          (batchZ_escape n (D q) tau hn fun hb ↦ hq ⟨hz, hb, hR⟩)
      · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.1).trans (zeroOn_escape (δ q) hn hz)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _

/-- The shift's postcondition: the point, and the output and input words' claims there with the
middle state's weighted agreement. -/
def ShiftPost (C : List Ev → Set β) (O I : β → ℕ → ℕ → K) (D : β → ℕ → ℕ → E) (R : β → Prop)
    (r : List E × (List E × E) × (List E × E)) (h : List Ev) : Prop :=
  r.1.length = n ∧ ∃ words, r.2.1.1 = keccakOutputWeights words ∧
    Doomed C (fun q ↦ OutComb n (O q) r.1 words r.2.1.2 ∧ InComb n (I q) r.1 r.2.2.1 r.2.2.2 ∧
      MidComb n (D q) r.1 words ∧ R q) h

open Classical in
/-- **The shift sumcheck** (`verifyShift`): from doom of "the output, input and previous words'
claims hold at `tau`, and every output word's table `D q w` is zero on the cube" to doom of "the
output and input words' claims it returns hold, and the tables' combination under the output
words' weights is zero at its point". Lead `L₀·7/|E|` (the batch, a zero test on seven
coordinates); each round `L₀·2/|E|`; the follower's lead `T` after `I`. -/
noncomputable def shiftSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (O I : β → ℕ → ℕ → K) (D : β → ℕ → ℕ → E) {tau out input prev : List E}
    (htau : tau.length = n) (hout : out.length = keccakOutputWords)
    (hin : input.length = keccakInputWords) (hprev : prev.length = keccakPrevWords.length)
    (hT : T ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax) :
    Spec (verifyShift tau out input prev)
      (Doomed C (fun q ↦ ShiftClaims n (O q) (I q) tau out input prev ∧
        WordsZero (D q) n [] ∧ R q))
      (ShiftPost n C O I D R) εmax ((L₀ : ℝ≥0∞) * errE 7) T :=
  let δ := fun q ↦ shiftDelta n (O q) (I q) tau out input prev
  have he : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by rw [add_zero]; exact h2
  Spec.congr (verifyShift_eq tau out input prev).symm <|
  ((doomSampleN (εmax := εmax) hst hcard
    (fun acc q ↦ ZeroOn (δ q) acc 7 ∧ BatchZ n (D q) tau acc ∧ R q)
    (ztE 7) (fun acc q hq ↦ batch_escape n δ D tau R acc q hq) shiftWordBits []).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hb, hR⟩ ↦
      ⟨claims_of_shiftDelta n (O q) (I q) hz, wordsZero_of_batchZ n (D q) htau hb, hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (lead_eq7 L₀)) le_rfl).bind' fun a ↦
  if ha : a.length = 7 then
    ((sumcheckSpecZ (T := 0) hst hcard R (shiftF_plainFamily n O I tau (eqKernel a)) le_rfl
      (roundZ_escape n D tau (eqKernel a)) (count := 3) (by norm_num) (by norm_num) zero_le he
      tau.length [] (shiftClaim a out input prev) (by simp [htau])).mono
      (fun _ (hd : a.length = shiftWordBits ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hz, hR⟩ ↦ ⟨by
          show ZeroOn (shiftDelta n (O q) (I q) tau out input prev) a 7
          rw [zeroOn_full _ ha, sum_shiftDelta n (O q) (I q) htau ha hout hin
            hprev, hv, CharTwo.add_self_eq_zero], batchZ_of_roundZ n (D q) ha hz, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
    (Spec.readE (Pre := fun h ↦ r.1.length = tau.length ∧ Doomed C (fun q ↦
          r.2 = shiftF n (O q) (I q) tau (eqKernel a) ([] ++ r.1) ∧
            RoundZ n (D q) tau (eqKernel a) ([] ++ r.1) ∧ R q) h)
        (Post := fun iv h ↦ r.1.length = tau.length ∧ Doomed C (fun q ↦
          OutComb n (O q) r.1 (shiftWords tau a r.1) (r.2 + eqEval tau r.1 * iv) ∧
            InComb n (I q) r.1 (((eqKernel a).drop shiftInputBase).take keccakInputWords) iv ∧
              RoundZ n (D q) tau (eqKernel a) r.1 ∧ R q) h)
        (fun h₀ iv hd ↦ ⟨hd.1, (Doomed.append hst rfl).mpr (Doomed.mono hd.2
          fun q ⟨ho, hi, hz, hR⟩ ↦ ⟨by
            rw [List.nil_append]
            exact shiftEnd n (O q) (I q) (hd.1.trans htau) ha ho hi,
            by rw [List.nil_append]; exact hz, hR⟩)⟩) hT).bind' fun iv ↦
    (Spec.ret (Post := ShiftPost n C O I D R)
      (r.1, (keccakOutputWeights (shiftWords tau a r.1), r.2 + eqEval tau r.1 * iv),
        (((eqKernel a).drop shiftInputBase).take keccakInputWords, iv))).mono
      (fun _ hd ↦ ⟨hd.1.trans htau, shiftWords tau a r.1, by dsimp only,
        Doomed.mono hd.2 fun q ⟨ho, hi, hm, hR⟩ ↦
          ⟨ho, hi, roundZ_of_midComb n (D q) ha (hd.1.trans htau) hm, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ ha hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end

end LeanVM.Protocol.KeccakGkr
