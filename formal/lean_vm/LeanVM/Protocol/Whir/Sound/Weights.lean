module

public import LeanVM.Protocol.ToArkLib.Whir.JohnsonCount
public import LeanVM.Protocol.Whir.NovelBasis
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.OracleReduction.OracleInterface
public import CompPoly.Multilinear.Basic
import VCVio.OracleComp.Constructions.SampleableType
public import LeanVM.Protocol.Whir.ColumnWeight
public import LeanVM.Protocol.EndToEnd.Claims
import LeanVM.Protocol.Verifier
import LeanVM.Protocol.Whir.SubspaceAt
public import LeanVM.Protocol.Whir.Sound.Sumcheck
import Mathlib.Tactic
import LeanVM.ToMathlib.List

/-!
# The code of a level and the verifier's weights

In order:

* the code of a level: its lanes, domain, degree and thresholds;
* the verifier's weights at the terminal point and what the round-by-round analysis needs of each
  (`sum_inducedWeight_mul`).
-/

namespace LeanVM.Protocol.Whir.Sound

@[expose] public section

/-!
## The code of a level

Annex B of the leanVM specification (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`),
`sec:soundness`, "Thresholds", for the deployed code: level `i` commits `2^ℓ` lanes, each the
encoding `enc κ R` of a message on `κ` variables (`κ` the variables left after the level's
folds), on the domain `D_{κ,R}` of `n = 2^(κ+R)` points (`domain κ R`). All its rounds, and
the list it starts on, are analysed at the level's final degree `d = 2^κ − 1 + ℓ`, at the
thresholds `A_j = A − (ℓ − j)`, `0 ≤ j ≤ ℓ`, `A` the threshold of the last round (the Rust's
`agreement`, `crates/verifier/tests/whir_table/search.rs`).

* `LevelCode`: `κ`, `R`, `ℓ`, `A`, with `κ + R ≤ 64`; `dom`, `n`, `deg`, `thr j`.
* Lane oracles are indexed by integers, `O : ℕ → Fin n → E` (lane `j` of column `v`), read on `m`
  lane bits by `rowsOf m O`: lane `⟨u⟩`, bit `0` of `u` lowest, which a fold binds first.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Whir Finset

/-- **The code of a level**: message variables `κ` after its folds, log inverse rate `R`, folds
`ℓ`, threshold `A` of its last round. -/
structure LevelCode where
  /-- The message variables after the level's folds. -/
  κ : ℕ
  /-- The log inverse rate. -/
  R : ℕ
  /-- The level's folds. -/
  ℓ : ℕ
  /-- The agreement threshold of the level's last round. -/
  A : ℕ
  /-- The domain fits in `K`. -/
  h64 : κ + R ≤ 64
  /-- Rate at most `1/2`. -/
  hR : 1 ≤ R

namespace LevelCode

variable (P : LevelCode)

/-- The block length `n = 2^(κ+R)`. -/
abbrev n : ℕ := 2 ^ (P.κ + P.R)

/-- The domain `D_{κ,R}`. -/
abbrev dom : Fin P.n ↪ E := domain P.κ P.R P.h64

/-- The degree bound of every round of the level, `2^κ − 1 + ℓ`. -/
abbrev deg : ℕ := 2 ^ P.κ - 1 + P.ℓ

/-- The threshold of round `j`, `A − (ℓ − j)`. -/
abbrev thr (j : ℕ) : ℕ := P.A - (P.ℓ - j)

/-- The list bound the level starts on, `jl(n, A_0, d)`. -/
abbrev listMax : ℕ := jl P.n (P.thr 0) P.deg

/-- The message variables are fewer than `64`. -/
theorem κ_lt : P.κ < 64 := by have := P.h64; have := P.hR; omega

end LevelCode

/-! ### Lane oracles -/

/-- An integer-indexed lane oracle on `m` lane bits: lane `⟨u⟩` (bit `0` low). -/
def rowsOf (m : ℕ) {ι : Type*} (O : ℕ → ι → E) : (Fin m → Bool) → ι → E :=
  fun u ↦ O (bitsToNat u)

theorem bitsToNat_cons {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitsToNat (Fin.cons b u : Fin (m + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end

/-!
## The verifier's weights

The deployed verifier (`LeanVM.Protocol.Verifier`, transcribing `verify_whir` at leanVM
`40f877dc`, `crates/verifier/src/whir.rs`) evaluates
three kinds of weights at the terminal point and computes one kind of value from opened rows.
What the round-by-round analysis needs of each:

* **products of affine factors** are multiaffine (`isMultiaffine_prod`);
* `eqEval z` (the out-of-domain claim's weight) is multiaffine (`isMultiaffine_eqEval`), and its
  inner product with a message is the message's multilinear extension at `z`
  (`sum_eqEval_vec`, `Sound/Novel.lean`);
* the verifier's `inducedWeight` (`induced_weight`) is the column-weight sum of Annex D
  `lem:colweight` (`inducedWeight_eq_sum`, through `LeanVM.Protocol.Whir.inducedWeight_eq`; the
  verifier's own `subspaceRoots` is the Annex's roots, `subspaceRoots_eq`), hence
  multiaffine (`isMultiaffine_inducedWeight`), and its inner product with a message is the batched
  codeword entries, `Σ_q w_q Enc(G)[x_q]` (`sum_inducedWeight_mul`);
* the opening weight read at the rotated point, `w(p[ℓ₀:] ++ p[:ℓ₀])`, is multiaffine when `w` is
  the multilinear extension of its cube values (`IsMultilinearFn`, `isMultiaffine_rotL`);
* `dot(row, eq_kernel(folds))`, the lane fold of an opened row, is the row folded
  by `foldsN` (`dot_eqKernel`).

`joinMsg` regroups a message split into lanes and message bits into one message on the full
cube, `sum_joinMsg` relating the two inner products: the level interface, where the next
oracle's lanes are the first variables of the current level's message.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd Finset CompPoly CMlPolynomialEval

/-! ### Products of affine factors -/

/-- A function of one variable is affine. -/
def IsAffine1 (f : E → E) : Prop := ∀ X, f X = (1 - X) * f 0 + X * f 1

theorem getD_set (l : List E) {k : ℕ} (hk : k < l.length) (i : ℕ) (X : E) :
    (l.set k X).getD i 0 = if i = k then X else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- **Products of affine factors are multiaffine.** -/
theorem isMultiaffine_prod (n : ℕ) (f : ℕ → E → E) (hf : ∀ i, IsAffine1 (f i)) :
    IsMultiaffine n fun l ↦ ∏ i : Fin n, f i (l.getD i 0) := by
  intro l hl k hk X
  have key : ∀ Y, ∏ i : Fin n, f i ((l.set k Y).getD i 0) =
      f k Y * ∏ i ∈ univ.erase (⟨k, hk⟩ : Fin n), f i (l.getD i 0) := by
    intro Y
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨k, hk⟩ : Fin n))]
    congr 1
    · rw [getD_set l (hl ▸ hk)]; simp
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [getD_set l (hl ▸ hk)]
      have : (i : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [this]
  simp only [key]
  rw [hf k X]
  ring

/-! ### The out-of-domain weight -/

/-- `eq_eval(z, x)` is the product of its coordinate factors. -/
theorem eqEval_eq_prod (z x : List E) (h : x.length = z.length) :
    eqEval z x = ∏ i : Fin z.length, (1 + z.getD i 0 + x.getD i 0) := by
  rw [eqEval, List.foldl_mul_eq_mul_prod, one_mul]
  induction z generalizing x with
  | nil => simp
  | cons a z ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.zipWith_cons_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
        Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [ih x (by simpa using h)]

/-- `eq_eval(z, ·)` is multiaffine on `|z|` coordinates. -/
theorem isMultiaffine_eqEval (z : List E) : IsMultiaffine z.length (eqEval z) := by
  have hp := isMultiaffine_prod z.length (fun i X ↦ 1 + z.getD i 0 + X) fun i X ↦ by ring
  intro l hl k hk X
  rw [eqEval_eq_prod z _ (by simp [hl]), eqEval_eq_prod z _ (by simp [hl]),
    eqEval_eq_prod z _ (by simp [hl])]
  exact hp l hl k hk X

/-- At a cube point, `eq_eval(z, p)` is the Lagrange weight `Π (p_b ? z_b : 1 − z_b)`. -/
theorem eqEval_bitsL {n : ℕ} (z : List E) (hz : z.length = n) (p : Fin n → Bool) :
    eqEval z (bitsL p) = ∏ b : Fin n, if p b then z.getD b 0 else 1 - z.getD b 0 := by
  subst hz
  rw [eqEval_eq_prod z _ (by simp)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have : (bitsL p).getD b 0 = bitE (p b) := by simp [bitsL, List.getD_eq_getElem?_getD]
  rw [this]
  cases p b
  · simp [bitE, CharTwo.sub_eq_add]
  · simp only [bitE, ite_true]
    rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The table of a message on the cube, in CompPoly's indexing. -/
def tableOf {n : ℕ} (G : (Fin n → Bool) → E) : CMlPolynomialEval E n :=
  Vector.ofFn fun j ↦ G ((bitsEquiv n).symm j)

/-- A point as a vector. -/
def vecOf (z : List E) : Vector E z.length := ⟨z.toArray, by simp⟩

/-! ### The rotated opening weight -/

/-- `p[j:] ++ p[:j]`, the verifier's rotation of the terminal point. -/
def rotL (j : ℕ) (l : List E) : List E := l.drop j ++ l.take j

theorem length_rotL (j : ℕ) (l : List E) : (rotL j l).length = l.length := by
  simp only [rotL, List.length_append, List.length_drop, List.length_take]
  omega

theorem rotL_set (j : ℕ) (l : List E) (hj : j ≤ l.length) {k : ℕ} (hk : k < l.length) (X : E) :
    rotL j (l.set k X) = (rotL j l).set (if k < j then l.length - j + k else k - j) X := by
  simp only [rotL, List.drop_set, List.take_set]
  split_ifs with h
  · rw [List.set_append_right _ _ (by simp)]
    congr 2
    simp
  · rw [List.set_eq_of_length_le (l := l.take j) (by simp; omega),
      List.set_append_left _ _ (by simp; omega)]

/-- Rotating the point keeps a weight multiaffine. -/
theorem isMultiaffine_rotL {n j : ℕ} {w : List E → E} (hw : IsMultiaffine n w) (hj : j ≤ n) :
    IsMultiaffine n fun l ↦ w (rotL j l) := by
  intro l hl k hk X
  simp only [rotL_set j l (hl ▸ hj) (hl ▸ hk)]
  exact hw _ (by rw [length_rotL, hl]) _ (by split_ifs <;> omega) X

/-! ### The induced weight -/

/-- The per-query factor of the induced weight at coordinate `i`: `(1 + r) + r·Ŵ_i(x_q)`. -/
def colFactor (q i : ℕ) (r : E) : E := (1 + r) + r * ofK (normVanishingAt i (K.ofBits q))

/-- The product loop of `induced_weight` over the coordinates from `s`. -/
private theorem foldl_colFactor (q : ℕ) : ∀ (l : List E) (s k : ℕ) (w : E), l.length ≤ k →
    (List.zip l ((List.range' s k).map fun i ↦ normVanishingAt i (K.ofBits q))).foldl
        (fun product (cv : E × K) ↦ product * (1 + cv.1 * ofK (1 + cv.2))) w =
      w * ∏ i ∈ Finset.range l.length, colFactor q (s + i) (l.getD i 0)
  | [], _, _, w, _ => by simp
  | c :: l, s, k + 1, w, h => by
    rw [List.range'_succ, List.map_cons, List.zip_cons_cons, List.foldl_cons,
      foldl_colFactor q l (s + 1) k _ (by simpa using h), List.length_cons,
      Finset.prod_range_succ']
    simp only [List.getD_cons_zero, Nat.add_zero, List.getD_cons_succ, colFactor, ofK_add]
    rw [show (ofK 1 : E) = 1 from map_one (algebraMap K E)]
    have : ∀ i : ℕ, s + 1 + i = s + (i + 1) := fun i ↦ by omega
    simp only [this]
    ring
  | _ :: _, _, 0, _, h => by simp at h

/-- A left fold adding `f` from `0` is the sum of the `f`s. -/
theorem foldl_add_sum_map {γ : Type*} (f : γ → E) : ∀ (L : List γ) (a : E),
    L.foldl (fun acc c ↦ acc + f c) a = a + (L.map f).sum
  | [], a => by simp
  | c :: L, a => by rw [List.foldl_cons, foldl_add_sum_map f L, List.map_cons, List.sum_cons,
      add_assoc]

/-- **The induced weight in closed form**: `Σ_q w_q Π_i ((1 + r_i) + r_i Ŵ_i(x_q))`, on points of
`n` coordinates. -/
theorem inducedWeight_eq_sum (n : ℕ) (qs : List ℕ) (ws l : List E) (hl : l.length = n)
    (hw : ws.length = qs.length) :
    Verifier.inducedWeight n qs ws l =
      ((ws.zip qs).map fun wq ↦ wq.1 * ∏ i : Fin n, colFactor wq.2 i (l.getD i 0)).sum := by
  have _ := hw
  simp only [Verifier.inducedWeight]
  rw [foldl_add_sum_map, zero_add]
  refine congrArg List.sum (List.map_congr_left fun wq _ ↦ ?_)
  rw [subspaceAt_eq, List.range_eq_range', foldl_colFactor _ l 0 (n + 1) _ (by omega), hl,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ colFactor wq.2 (0 + i) (l.getD i 0))]
  simp

/-- A list-indexed linear combination of multiaffine weights is multiaffine. -/
theorem isMultiaffine_listSum {n : ℕ} {α : Type*} (xs : List α) (c : α → E)
    (F : α → List E → E) (hF : ∀ a, IsMultiaffine n (F a)) :
    IsMultiaffine n fun l ↦ (xs.map fun a ↦ c a * F a l).sum := by
  induction xs with
  | nil => simpa using (IsMultiaffine.zero (n := n))
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((hF a).const_mul (c a)).add ih

/-- The verifier's induced weight is multiaffine on `n` coordinates. -/
theorem isMultiaffine_inducedWeight (n : ℕ) (qs : List ℕ) (ws : List E)
    (hw : ws.length = qs.length) : IsMultiaffine n (Verifier.inducedWeight n qs ws) := by
  have h := isMultiaffine_listSum (n := n) (ws.zip qs) (fun wq ↦ wq.1)
    (fun wq l ↦ ∏ i : Fin n, colFactor wq.2 i (l.getD i 0))
    fun wq ↦ isMultiaffine_prod n _ fun i X ↦ by simp only [colFactor]; ring
  intro l hl k hk X
  have hlen : ∀ Y, (l.set k Y).length = n := fun Y ↦ by simp [hl]
  rw [inducedWeight_eq_sum n qs ws _ (hlen X) hw, inducedWeight_eq_sum n qs ws _ (hlen 0) hw,
    inducedWeight_eq_sum n qs ws _ (hlen 1) hw]
  exact h l hl k hk X

/-- At a cube point the column factors multiply to the column weight. -/
theorem prod_colFactor_bitsL {n : ℕ} (q : ℕ) (p : Fin n → Bool) :
    ∏ i : Fin n, colFactor q i ((bitsL p).getD i 0) = ofK (colWeight (K.ofBits q) p) := by
  rw [colWeight]
  change _ = algebraMap K E _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (bitsL p).getD i 0 = bitE (p i) := by simp [bitsL, List.getD_eq_getElem?_getD]
  rw [this, colFactor]
  cases p i
  · simp [bitE]
  · simp only [bitE, ite_true, one_mul]
    rw [CharTwo.add_self_eq_zero, zero_add]
    rfl

/-- A codeword entry at an integer position (`0` outside the domain). -/
noncomputable def encAt (n R : ℕ) (G : (Fin n → Bool) → E) (q : ℕ) : E :=
  if h : q < 2 ^ (n + R) then enc n R G ⟨q, h⟩ else 0

/-- Exchange a cube sum with a list sum of scaled terms. -/
theorem sum_listSum_mul {n : ℕ} {α : Type*} (L : List α) (c : α → E)
    (F : α → (Fin n → Bool) → E) (G : (Fin n → Bool) → E) :
    ∑ p, (L.map fun a ↦ c a * F a p).sum * G p = (L.map fun a ↦ c a * ∑ p, F a p * G p).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ by ring) rfl

/-- **The consistency claims read the codeword.** The inner product of the verifier's induced
weight with a message is the batched codeword entries `Σ_q w_q Enc(G)[x_q]`, for queries in the
domain. -/
theorem sum_inducedWeight_mul {n : ℕ} (R : ℕ) (hn : n ≤ 64) (qs : List ℕ) (ws : List E)
    (hw : ws.length = qs.length) (hq : ∀ q ∈ qs, q < 2 ^ (n + R)) (G : (Fin n → Bool) → E) :
    ∑ p, Verifier.inducedWeight n qs ws (bitsL p) * G p =
      ((ws.zip qs).map fun wq ↦ wq.1 * encAt n R G wq.2).sum := by
  simp_rw [inducedWeight_eq_sum n qs ws _ (length_bitsL _) hw, prod_colFactor_bitsL]
  rw [sum_listSum_mul (ws.zip qs) (fun wq ↦ wq.1) (fun wq p ↦ ofK (colWeight (K.ofBits wq.2) p))]
  refine congrArg List.sum (List.map_congr_left fun wq hwq ↦ ?_)
  have hlt := hq wq.2 (List.of_mem_zip hwq).2
  simp only [encAt, hlt, ↓reduceDIte, enc_eq_sum_colWeight R hn G ⟨wq.2, hlt⟩]

end

end

end LeanVM.Protocol.Whir.Sound
