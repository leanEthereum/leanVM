module

public import Zkvm.Piop.Keccak.SlotWeights
public import Zkvm.Piop.Keccak.Candidate
public import Zkvm.Piop.Keccak.Layer
import Zkvm.Piop.Keccak.Words
import Iop.ToMathlib.Finset
import Pcs.Rom.SpecRules.Grind
import Iop.Verifier.EqKernel
import Iop.Verifier.Tables

/-!
# `verifyKeccak` as a specification

The Keccak reduction (`verify_keccak`) from the claims on the output, the committed middle state
and the input words at `inst` to the invalid state of the `64` slice claims of `q_keccak` it leaves
(`gkrSpec`). In order:

* the first claim, a random combination over the segment of the two segments' output claims
  (`keccakFirstClaim`, `firstClaim_sum`, `sum_split`), and the start's mismatch table;
* the twelve layers, chained (`layersSpec`);
* the opening: the claim at depth `12`, the committed middle state's and the input words' batched
  by `gamma` into one sumcheck over the step and the slot (`openW`, `openF`), its final check
  (`openWeights_getD`, `final_open`);
* the whole reduction (`gkrSpec`), with its alive predicates and escape bounds.
-/

namespace LeanVM.Protocol.KeccakGkr

@[expose] public section

/-!
## The first claim

`verify_keccak` (`crates/verifier/src/keccak.rs`) draws the segment challenge `r_seg`, reads
`committed` and forms the first claim at the point `(r_pack, r_seg)` with instance weights
`eq(r_low, ·)` and the output's bit weights `W` (`keccakFirstClaim`). On a candidate
(`firstClaim_sum`), the claim's sum is `Σ_m eq(r_seg, m) · wSum (segment m's output)`, `wSum` the
`W`-weighted sum of a state's bits at `inst` over the steps (`doc/leanvm` §`keccak:segments`).
The reduction starts from `OutTrue` (the output's claim), `MidTrue` (the first segment's output
and the committed middle state agree under `W` at `inst`) and `InTrue` (the input words' claim).
The candidate is alive after `committed` when that value is the committed middle state's share
(`CommTrue`) and the first claim holds; before, when the mismatch table `startDelta` has a zero
extension at the segment challenge (`ZeroOn`), at `L₀/|E|` (`gkrSpec`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop Common
  Common.Parameters
open Finset
open scoped ENNReal

/-! ### Splitting the point -/

/-- A sum over (pack, segment) and instance, at `(b, seg)` with instance weights `c`, is a sum
over the steps, segment by segment, step `x` weighing `c (x mod 16) · eq(b, x / 16)`. -/
theorem sum_split {P : ℕ} {b seg : List E} (hb : b.length = P) (c : ℕ → E) (G : ℕ → ℕ → E) :
    ∑ z ∈ range (2 ^ (P + 1)), eqAt (b ++ seg) z *
        ∑ i ∈ range 16, c i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) =
      ∑ m ∈ range 2, eqAt seg m *
        ∑ x ∈ range (2 ^ (P + 4)), c (x % 16) * eqAt b (x / 16) * G m x := by
  rw [pow_succ, mul_comm (2 ^ P) 2, Finset.sum_range_mul 2 (2 ^ P)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [show 2 ^ (P + 4) = 2 ^ P * 16 by rw [pow_add]; rfl, Finset.sum_range_mul (2 ^ P) 16,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hd : (2 ^ P * m + y) / 2 ^ P = m := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
  have hmod : (2 ^ P * m + y) % 2 ^ P = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
  rw [eqAt_append, hb, hd, eqAt_mod b, hb, hmod, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [show (16 * y + i) % 16 = i by omega, show (16 * y + i) / 16 = y by omega,
    show i + 16 * y = 16 * y + i by ring]
  ring

/-! ### The first claim -/

theorem firstClaim_mu (inst segment : List E) (output : List E × E) (committed : E) :
    (keccakFirstClaim inst segment output committed).mu = eqKernel (inst.take 4) := rfl

theorem firstClaim_point (inst segment : List E) (output : List E × E) (committed : E) :
    (keccakFirstClaim inst segment output committed).point = inst.drop 4 ++ segment := rfl

theorem firstClaim_weights (inst segment : List E) (output : List E × E) (committed : E) :
    (keccakFirstClaim inst segment output committed).weights = output.1 := rfl

theorem firstClaim_shape {P : ℕ} {inst segment : List E} {output : List E × E} (committed : E)
    (hi : inst.length = P + 4) (hs : segment.length = 1) (hw : output.1.length = 1600) :
    ClaimShape P (keccakFirstClaim inst segment output committed) := by
  refine ⟨?_, ?_, hw⟩
  · rw [firstClaim_mu, eqKernel_length, List.length_take, hi, min_eq_left (by omega)]; rfl
  · rw [firstClaim_point, List.length_append, List.length_drop, hi, hs]; omega

/-- The segment part of the first claim's point. -/
theorem firstClaim_drop {P : ℕ} {inst : List E} (hi : inst.length = P + 4) (segment : List E)
    (output : List E × E) (committed : E) :
    (keccakFirstClaim inst segment output committed).point.drop P = segment := by
  rw [firstClaim_point, List.drop_append_of_le_length (by simp [hi]), List.drop_drop,
    List.drop_eq_nil_of_le (by omega), List.nil_append]

theorem getD_take_lt (l : List E) {k i : ℕ} (hi : i < k) : (l.take k).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

variable (h : ℕ)

/-- The weighted sum of the states' bits under the bit weights `W`, at `inst` over the steps. -/
def wSum (inst W : List E) (st : ℕ → KeccakState) : E :=
  ∑ x ∈ range (2 ^ h), eqAt inst x * ∑ j ∈ range 1600, W.getD j 0 * bitE (sbit (st x) j)

/-- A point of `4 + P` coordinates weighs step `x` by its instance and its pack. -/
theorem eqAt_take_drop {inst : List E} (hi : 4 ≤ inst.length) (x : ℕ) :
    eqAt inst x = eqAt (inst.take 4) (x % 16) * eqAt (inst.drop 4) (x / 16) := by
  have ha : (inst.take 4).length = 4 := by simp; omega
  conv_lhs => rw [← List.take_append_drop 4 inst]
  rw [eqAt_append, ha, eqAt_mod (inst.take 4), ha]
  rfl

/-- **The first claim on a candidate**: the two segments' outputs, weighed by `W`, combined over
the segment. -/
theorem firstClaim_sum (P : ℕ) (hP : h = P + 4) (col : ℕ → K) {inst segment : List E}
    (hi : inst.length = h) (output : List E × E) (committed : E) :
    claimSum (statesAt h col 0) P (keccakFirstClaim inst segment output committed).point
        (keccakFirstClaim inst segment output committed).mu
        (keccakFirstClaim inst segment output committed).weights =
      ∑ m ∈ range 2, eqAt segment m * wSum h inst output.1 (segState h col m 12) := by
  subst hP
  have ha : (inst.take 4).length = 4 := by simp [hi]
  have hb : (inst.drop 4).length = P := by simp [hi]
  have hmu : ∀ i ∈ range 16, (eqKernel (inst.take 4)).getD i 0 = eqAt (inst.take 4) i :=
    fun i hi' ↦ by
      rw [eqKernel_getD, ha, ite_eq_left (show i < 2 ^ 4 by
        have := Finset.mem_range.1 hi'; simpa using this)]
  simp only [firstClaim_point, firstClaim_mu, firstClaim_weights, claimSum, stAt]
  rw [Finset.sum_congr rfl fun z _ ↦ congrArg _ (Finset.sum_congr rfl fun i hi' ↦ by
      rw [hmu i hi']),
    sum_split hb (eqAt (inst.take 4))
      (fun m x ↦ ∑ j ∈ range 1600, output.1.getD j 0 * bitE (statesAt (P + 4) col 0 m x j))]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [eqAt_take_drop (by omega) x]
  rfl

/-! ### The statements and the mismatch table -/

/-- **The output's claim** at `inst`: the second segment's output under the bit weights
`output.1`. -/
def OutTrue (col : ℕ → K) (inst : List E) (output : List E × E) : Prop :=
  wSum h inst output.1 (segState h col 1 12) = output.2

/-- **The committed middle state** agrees with the first segment's output under `W` at `inst`. -/
def MidTrue (col : ℕ → K) (inst W : List E) : Prop :=
  wSum h inst W (segState h col 0 12) = wSum h inst W (inState h col 1)

/-- A weighted sum of words, `I x v` row `x`'s word `v`, holds at `pt`. -/
def InComb (I : ℕ → ℕ → K) (pt rho : List E) (value : E) : Prop :=
  ∑ v ∈ range keccakInputWords, rho.getD v 0 * stepMle h pt (fun x ↦ I x v) = value

/-- **The input words' claim** at `inst`. -/
def InTrue (col : ℕ → K) (inst : List E) (inputs : List E × E) : Prop :=
  InComb h (inWord h col) inst inputs.1 inputs.2

/-- `committed` is the committed middle state's share of the first claim. -/
def CommTrue (col : ℕ → K) (inst segment W : List E) (committed : E) : Prop :=
  committed = eqAt segment 0 * wSum h inst W (inState h col 1)

/-- The two mismatches: segment `0`'s output against the committed middle state, segment `1`'s
against the output's claim. -/
def startDelta (col : ℕ → K) (inst : List E) (output : List E × E) (m : ℕ) : E :=
  wSum h inst output.1 (segState h col m 12) +
    if m = 0 then wSum h inst output.1 (inState h col 1) else output.2

theorem add_eq_zero_iff_E {a b : E} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- A zero mismatch table: the middle state and the output's claim hold. -/
theorem claims_of_zeroOn (col : ℕ → K) (inst : List E) (output : List E × E)
    (hz : ZeroOn (startDelta h col inst output) [] 1) :
    OutTrue h col inst output ∧ MidTrue h col inst output.1 := by
  rw [zeroOn_nil] at hz
  refine ⟨?_, ?_⟩
  · have := hz 1 (by norm_num)
    rw [startDelta, ite_eq_right (by norm_num)] at this
    exact add_eq_zero_iff_E.1 this
  · have := hz 0 (by norm_num)
    rw [startDelta, ite_eq_left rfl] at this
    exact add_eq_zero_iff_E.1 this

/-- **After `committed`**: a true share and a true first claim leave the mismatch table's
extension zero at the segment challenge. -/
theorem zeroOn_of_first (P : ℕ) (hP : h = P + 4) (col : ℕ → K) {inst segment : List E}
    (hi : inst.length = h) (hs : segment.length = 1) (output : List E × E) (committed : E)
    (hcomm : CommTrue h col inst segment output.1 committed)
    (htrue : ClaimTrue (statesAt h col 0) P (keccakFirstClaim inst segment output committed)) :
    ZeroOn (startDelta h col inst output) segment 1 := by
  rw [zeroOn_full _ hs]
  rw [ClaimTrue, firstClaim_sum h P hP col hi] at htrue
  have hseg : (eqKernel segment).getD (keccakSegments - 1) 0 = eqAt segment 1 := by
    rw [eqKernel_getD, hs]; rfl
  change committed + (eqKernel segment).getD (keccakSegments - 1) 0 * output.2 = _ at htrue
  rw [hseg] at htrue
  rw [CommTrue] at hcomm
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, startDelta,
    ite_true, one_ne_zero, ite_false] at htrue ⊢
  linear_combination (-1 : E) * htrue + (-1 : E) * hcomm +
    (CharTwo.two_eq_zero (R := E)) * (eqAt segment 1 * output.2 + committed)

end

/-!
## The layers

`keccakLayers logSteps (List.range 12)` (`crates/verifier/src/keccak.rs`) runs
`verifyKeccakLayer` at steps `0, …, 11`. On a candidate's column `qk q`, the states at depth `d` are
`statesAt … d` (`12 - d` rounds into each segment), and depth `d` is the round of depth `d + 1`
(`claimTrue_round`), so `layerSpec` chains (`layersSpec`): from the invalid state of the claim at
depth `d` to the invalid state of the claim at depth `12`, on the committed inputs.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Common.Grinding
  Common.Parameters
open Snark.Gadgets
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- **The layers from depth `d`**: entry error `T` (`0` when a layer is left, as it starts with a
read); each layer's groups as in `layerSpec`. -/
noncomputable def layersSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax) (hβ : (L₀ : ℝ≥0∞) * errE 2 + T ≤ εmax) :
    (n d : ℕ) → d + n = 12 → (claim : KeccakClaim) → ClaimShape P claim →
      Spec (keccakLayers (P + 4) (List.range' d n) claim)
        (CandidatesInvalid C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShape P c ∧
          CandidatesInvalid C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P c ∧ R q) h) εmax T T
  | 0, d, hd, claim, hs =>
    (Spec.ret (Post := fun c h ↦ ClaimShape P c ∧
        CandidatesInvalid C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P c ∧ R q) h) claim).mono
      (fun _ h' ↦ ⟨hs, by rw [show d = 12 by omega] at h'; exact h'⟩) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec (T := T) hst hcard R (fun q ↦ statesAt (P + 4) (qk q) (d + 1)) d P claim hs h46
      h3 hβ).mono (fun _ h' ↦ CandidatesInvalid.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_round (P + 4) (qk q) (by omega) P claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl zero_le le_rfl).bind' fun c ↦
    if hc : ClaimShape P c then
      (layersSpec hst hcard R qk P h46 h3 hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end

/-!
## Sums over the cube

* `cube_plainFamily`: a sum over the cube of a summand of degree `d` in each coordinate is a
  plain sumcheck family of degree `d`.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop Common.Parameters
open Snark.SumcheckComplete Finset
open scoped ENNReal

/-! ### Sums over the cube -/

/-- The sum over the remaining cube of `φ`, the first coordinates bound to `acc`. -/
noncomputable def cubeSum (φ : List E → E) (n : ℕ) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), φ (acc ++ bitsE u (n - acc.length))

theorem cube_plainFamily {β : Type} (φ : β → List E → E) {d : ℕ} (n : ℕ)
    (hφ : ∀ q pre post, PolyLE d fun x ↦ φ q (pre ++ x :: post)) :
    PlainFamily (fun q acc ↦ cubeSum (φ q) n acc) d n := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, cubeSum (φ q) n (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (n - (acc.length + 1))), φ q (acc ++ x :: bitsE u (n - (acc.length + 1))) := by
      intro x
      simp only [cubeSum, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    exact PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      φ q (acc ++ x :: bitsE u (n - (acc.length + 1)))) (PolyLE.sum _ fun u _ ↦ hφ q acc _)
      fun x ↦ (e x).symm
  · simp only [cubeSum, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul, bitsE_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

theorem cubeSum_nil (φ : List E → E) (n : ℕ) :
    cubeSum φ n [] = ∑ u ∈ range (2 ^ n), φ (bitsE u n) := by
  simp [cubeSum]

theorem cubeSum_full (φ : List E → E) {n : ℕ} {acc : List E} (h : acc.length = n) :
    cubeSum φ n acc = φ acc := by
  rw [cubeSum, h, Nat.sub_self]
  simp [bitsE]

/-- A product of two multilinear extensions has degree two in each coordinate. -/
theorem polyLE_mle_mul (f g : ℕ → E) (N M : ℕ) (pre post : List E) :
    PolyLE 2 fun x ↦ (∑ o ∈ range N, eqAt (pre ++ x :: post) o * f o) *
      ∑ o ∈ range M, eqAt (pre ++ x :: post) o * g o :=
  PolyLE.mul (polyLE_mle pre post N f) (polyLE_mle pre post M g)

/-! ### The column at a point -/

/-- **The column's multilinear extension**, step bits low and slot bits high. -/
theorem col_split {h : ℕ} {a s : List E} (ha : a.length = h) (F : ℕ → E) :
    ∑ n ∈ range (2 ^ (h + s.length)), eqAt (a ++ s) n * F n =
      ∑ o ∈ range (2 ^ s.length), eqAt s o * ∑ x ∈ range (2 ^ h), eqAt a x * F (x + 2 ^ h * o) := by
  rw [pow_add, mul_comm, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  have hd : (2 ^ h * o + x) / 2 ^ h = o := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
  have hmod : (2 ^ h * o + x) % 2 ^ h = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  rw [eqAt_append, ha, hd, eqAt_mod a, ha, hmod, show 2 ^ h * o + x = x + 2 ^ h * o by ring]
  ring

end


/-!
## The opening

The claim at depth `12` is on the committed inputs, slot `25m + ℓ` of `q_keccak` holding lane `ℓ`
of segment `m`'s input; the committed middle state's claim (`committed`, weights `W` on slots
`25 + ℓ`) and the input words' (`inputs`, `inputWordWindows`) are at `inst`. With `gamma` the
three are one claim on the slices `Q_z` of `q_keccak`,
`Σ_n Σ_z openW z n · Q_z(n)`, `openW` a weight per slice and word `n = x + 2^h·o` (step `x`,
slot `o`) (`openW_sum`, `doc/leanvm` §`keccak:segments`, "One opening"). One sumcheck of degree
two over the step then the slot binds it (`openF`, a sum over the cube of the product of the two
multilinear extensions); the verifier's weights at its point are `openW`'s extension
(`openWeights_getD`), so with true slices the final check gives the last claim (`final_open`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
open Snark.SumcheckComplete Finset
open scoped ENNReal

/-- `eq_eval` of two points of one length is the sum of their equality weights' products. -/
theorem eqEval_eq_sum : ∀ (a b : List E), a.length = b.length →
    eqEval a b = ∑ x ∈ range (2 ^ a.length), eqAt a x * eqAt b x
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x0 :: a, z0 :: b, h => by
    rw [Iop.eqEval_cons, eqEval_eq_sum a b (by simpa using h), List.length_cons,
      sum_cube_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [eqAt_cons, eqAt_cons, eqAt_cons, eqAt_cons]
    simp only [show 2 * w % 2 = 0 by omega, show (2 * w + 1) % 2 = 1 by omega,
      show 2 * w / 2 = w by omega, show (2 * w + 1) / 2 = w by omega, zero_ne_one, ite_false,
      ite_true]
    linear_combination (-(x0 * z0 * (eqAt a w * eqAt b w))) * CharTwo.two_eq_zero (R := E)

variable (P : ℕ)

/-- Segment `m`'s committed state at step `x`, its bits read off `q_keccak`. -/
theorem inState_bits (col : ℕ → K) (m x : ℕ) (W : List E) :
    ∑ j ∈ range 1600, W.getD j 0 * bitE (sbit (inState (P + 4) col m x) j) =
      ∑ l ∈ range 25, ∑ z ∈ range 64, W.getD (64 * l + z) 0 *
        bitE ((col (x + 2 ^ (P + 4) * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [show 1600 = 25 * 64 from rfl, Finset.sum_range_mul 25 64]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  rw [sbit_lane _ _ (Finset.mem_range.1 hz), lane_inState _ _ _ _ (Finset.mem_range.1 hl)]
  rfl

/-- Row `x`'s input words, combined by `rho`, read off `q_keccak`'s slices. -/
theorem inWords_bits (col : ℕ → K) (rho : List E) (x : ℕ) :
    ∑ o ∈ range 64, ∑ z ∈ range 64, inW rho o z *
        bitE ((col (x + 2 ^ (P + 4) * o)).toBitVec.getLsbD z) =
      ∑ v ∈ range keccakInputWords, rho.getD v 0 * ofK (inWord (P + 4) col x v) := by
  rw [sum_inW]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hfit := inputWindows_fit v (Finset.mem_range.1 hv)
  rw [inWord, ofK_wordOf _ _ fun win hwin ↦ (hfit win hwin).1, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun win _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change _ = rho.getD v 0 * (bitE ((col (x + 2 ^ (P + 4) * win.slot)).toBitVec.getLsbD
    (win.fromBit + t)) * _)
  ring

/-- The opening's weight on slice `z` of word `n = x + 2^h·o` of `q_keccak` (`h = P + 4`): the
inputs' claim `claim` (step weight `mu(x mod 16)·eq(r_pack, x / 16)`, slot weights by segment),
and at `inst`, batched by `gamma`, the committed middle state's (the first claim `first`'s weights
on slots `25 + ℓ`) and the input words' (`inW rho`). -/
noncomputable def openW (claim first : KeccakClaim) (inst rho : List E) (gamma : E) (z n : ℕ) : E :=
  claim.mu.getD (n % 2 ^ (P + 4) % 16) 0 * eqAt (claim.point.take P) (n % 2 ^ (P + 4) / 16) *
      slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 (n / 2 ^ (P + 4)) z +
    eqAt inst (n % 2 ^ (P + 4)) * gamma *
      (slotW (eqKernel (first.point.drop P)) first.weights 1 1 (n / 2 ^ (P + 4)) z +
        gamma * inW rho (n / 2 ^ (P + 4)) z)

theorem openW_at (claim first : KeccakClaim) (inst rho : List E) (gamma : E) (z : ℕ) {x : ℕ}
    (hx : x < 2 ^ (P + 4)) (o : ℕ) :
    openW P claim first inst rho gamma z (x + 2 ^ (P + 4) * o) =
      claim.mu.getD (x % 16) 0 * eqAt (claim.point.take P) (x / 16) *
          slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z +
        eqAt inst x * gamma *
          (slotW (eqKernel (first.point.drop P)) first.weights 1 1 o z + gamma * inW rho o z) := by
  have e1 : (x + 2 ^ (P + 4) * o) % 2 ^ (P + 4) = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have e2 : (x + 2 ^ (P + 4) * o) / 2 ^ (P + 4) = o := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
  rw [openW, e1, e2]

/-- Slice `z` of word `n` of the column. -/
noncomputable def qBit (col : ℕ → K) (z n : ℕ) : E := bitE ((col n).toBitVec.getLsbD z)

/-- The opening's summand at the point `pt`: per slice, the weight's extension times the
slice's. -/
noncomputable def openPhi (col : ℕ → K) (claim first : KeccakClaim) (inst rho : List E)
    (gamma : E) (pt : List E) : E :=
  ∑ z ∈ range 64, (∑ n ∈ range (2 ^ (P + 4 + 6)), eqAt pt n * openW P claim first inst rho gamma z n) *
    ∑ n ∈ range (2 ^ (P + 4 + 6)), eqAt pt n * qBit col z n

/-- The opening's sumcheck family. -/
noncomputable def openF (col : ℕ → K) (claim first : KeccakClaim) (inst rho : List E) (gamma : E)
    (acc : List E) : E :=
  cubeSum (openPhi P col claim first inst rho gamma) (P + 4 + 6) acc

theorem openF_plainFamily {β : Type} (qk : β → ℕ → K) (claim first : KeccakClaim)
    (inst rho : List E) (gamma : E) :
    PlainFamily (fun q acc ↦ openF P (qk q) claim first inst rho gamma acc) 2 (P + 4 + 6) :=
  cube_plainFamily (fun q pt ↦ openPhi P (qk q) claim first inst rho gamma pt) (P + 4 + 6)
    fun _ pre post ↦ PolyLE.sum _ fun _ _ ↦ polyLE_mle_mul _ _ _ _ pre post

/-- The opening's claim before its rounds: each word's slices under their weights. -/
theorem openF_nil (col : ℕ → K) (claim first : KeccakClaim) (inst rho : List E) (gamma : E) :
    openF P col claim first inst rho gamma [] = ∑ n ∈ range (2 ^ (P + 4 + 6)), ∑ z ∈ range 64,
      openW P claim first inst rho gamma z n * qBit col z n := by
  rw [openF, cubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [sum_eqAt_bitsE (Finset.mem_range.1 hu), sum_eqAt_bitsE (Finset.mem_range.1 hu)]

/-- The states at depth `12` are the committed inputs. -/
theorem statesAt_12 (col : ℕ → K) (m x j : ℕ) :
    statesAt (P + 4) col 12 m x j = sbit (inState (P + 4) col m x) j := by
  rw [statesAt, Nat.sub_self, segState, roundsFrom_zero]

/-- **The opening's claim** is the claim at depth `12`, plus `gamma` times the committed middle
state's share plus `gamma` times the input words' claim. -/
theorem openW_sum (col : ℕ → K) (claim first : KeccakClaim) (hshape : ClaimShape P claim)
    {inst segment : List E} (hfirst : first.point.drop P = segment) (hs : segment.length = 1)
    (rho : List E) (gamma : E) :
    ∑ n ∈ range (2 ^ (P + 4 + 6)), ∑ z ∈ range 64,
        openW P claim first inst rho gamma z n * qBit col z n =
      claimSum (statesAt (P + 4) col 12) P claim.point claim.mu claim.weights +
        gamma * (eqAt segment 0 * wSum (P + 4) inst first.weights (inState (P + 4) col 1) +
          gamma * ∑ v ∈ range keccakInputWords,
            rho.getD v 0 * stepMle (P + 4) inst (fun x ↦ inWord (P + 4) col x v)) := by
  have hb : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hd : (claim.point.drop P).length = 1 := by simp [hshape.2.1]
  -- the claim at depth `12` over the steps
  have hsplit := sum_split (seg := claim.point.drop P) hb (fun i ↦ claim.mu.getD i 0)
    (fun m x ↦ ∑ j ∈ range 1600, claim.weights.getD j 0 * bitE (statesAt (P + 4) col 12 m x j))
  rw [List.take_append_drop] at hsplit
  rw [claimSum]
  simp only [stAt] at hsplit ⊢
  rw [hsplit]
  -- the words as (step, slot)
  rw [show 2 ^ (P + 4 + 6) = 2 ^ (P + 4) * 64 by rw [pow_add]; rfl,
    Finset.sum_range_mul' (2 ^ (P + 4)) 64, Finset.sum_comm]
  have hrow : ∀ x ∈ range (2 ^ (P + 4)), ∑ o ∈ range 64, ∑ z ∈ range 64,
      openW P claim first inst rho gamma z (x + 2 ^ (P + 4) * o) *
        qBit col z (x + 2 ^ (P + 4) * o) =
      claim.mu.getD (x % 16) 0 * eqAt (claim.point.take P) (x / 16) *
          ∑ m ∈ range 2, eqAt (claim.point.drop P) m *
            ∑ j ∈ range 1600, claim.weights.getD j 0 * bitE (statesAt (P + 4) col 12 m x j) +
        gamma * (eqAt inst x * (eqAt segment 0 *
          ∑ j ∈ range 1600, first.weights.getD j 0 * bitE (sbit (inState (P + 4) col 1 x) j)) +
          gamma * (eqAt inst x * ∑ v ∈ range keccakInputWords,
            rho.getD v 0 * ofK (inWord (P + 4) col x v))) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    simp only [openW_at P claim first inst rho gamma _ hx', add_mul, Finset.sum_add_distrib]
    have hA := sum_slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 (by norm_num)
      fun o z ↦ qBit col z (x + 2 ^ (P + 4) * o)
    have hC := sum_slotW (eqKernel (first.point.drop P)) first.weights 1 1 (by norm_num)
      fun o z ↦ qBit col z (x + 2 ^ (P + 4) * o)
    have hI : ∑ o ∈ range 64, ∑ z ∈ range 64, inW rho o z * qBit col z (x + 2 ^ (P + 4) * o) =
        ∑ v ∈ range keccakInputWords, rho.getD v 0 * ofK (inWord (P + 4) col x v) :=
      inWords_bits P col rho x
    have e1 : ∑ o ∈ range 64, ∑ z ∈ range 64, claim.mu.getD (x % 16) 0 *
        eqAt (claim.point.take P) (x / 16) *
          slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z *
            qBit col z (x + 2 ^ (P + 4) * o) =
        claim.mu.getD (x % 16) 0 * eqAt (claim.point.take P) (x / 16) *
          ∑ o ∈ range 64, ∑ z ∈ range 64,
            slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z *
              qBit col z (x + 2 ^ (P + 4) * o) := by
      simp only [Finset.mul_sum, mul_assoc]
    have e2 : ∑ o ∈ range 64, ∑ z ∈ range 64, eqAt inst x * gamma *
        (slotW (eqKernel (first.point.drop P)) first.weights 1 1 o z + gamma * inW rho o z) *
          qBit col z (x + 2 ^ (P + 4) * o) =
        gamma * (eqAt inst x * ∑ o ∈ range 64, ∑ z ∈ range 64,
            slotW (eqKernel (first.point.drop P)) first.weights 1 1 o z *
              qBit col z (x + 2 ^ (P + 4) * o) +
          gamma * (eqAt inst x * ∑ o ∈ range 64, ∑ z ∈ range 64, inW rho o z *
            qBit col z (x + 2 ^ (P + 4) * o))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    have hA' : ∑ s ∈ range 2, (eqKernel (claim.point.drop P)).getD s 0 *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          qBit col z (x + 2 ^ (P + 4) * (25 * (0 + s) + l)) =
        ∑ m ∈ range 2, eqAt (claim.point.drop P) m *
          ∑ j ∈ range 1600, claim.weights.getD j 0 * bitE (statesAt (P + 4) col 12 m x j) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eqKernel_getD, hd, ite_eq_left (by simpa using Finset.mem_range.1 hm)]
      simp only [statesAt_12]
      rw [inState_bits]
      simp only [qBit, zero_add]
    have hC' : ∑ s ∈ range 1, (eqKernel (first.point.drop P)).getD s 0 *
        ∑ l ∈ range 25, ∑ z ∈ range 64, first.weights.getD (64 * l + z) 0 *
          qBit col z (x + 2 ^ (P + 4) * (25 * (1 + s) + l)) =
        eqAt segment 0 *
          ∑ j ∈ range 1600, first.weights.getD j 0 * bitE (sbit (inState (P + 4) col 1 x) j) := by
      rw [Finset.sum_range_one, hfirst, eqKernel_getD, hs, ite_eq_left (by norm_num),
        inState_bits]
      simp only [qBit]
    rw [e1, e2, hA, hC, hI, hA', hC']
  have hA : ∀ (F : ℕ → E) (G : ℕ → ℕ → E) (e : ℕ → E),
      ∑ x ∈ range (2 ^ (P + 4)), F x * ∑ m ∈ range 2, e m * G m x =
        ∑ m ∈ range 2, e m * ∑ x ∈ range (2 ^ (P + 4)), F x * G m x := by
    intro F G e
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hB : ∑ x ∈ range (2 ^ (P + 4)), eqAt inst x * (eqAt segment 0 *
      ∑ j ∈ range 1600, first.weights.getD j 0 * bitE (sbit (inState (P + 4) col 1 x) j)) =
      eqAt segment 0 * wSum (P + 4) inst first.weights (inState (P + 4) col 1) := by
    rw [wSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hV : ∑ x ∈ range (2 ^ (P + 4)), eqAt inst x * ∑ v ∈ range keccakInputWords,
      rho.getD v 0 * ofK (inWord (P + 4) col x v) =
      ∑ v ∈ range keccakInputWords,
        rho.getD v 0 * stepMle (P + 4) inst (fun x ↦ inWord (P + 4) col x v) := by
    simp only [stepMle, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB, hV]

/-- **The verifier's weights** of the final check (`verify_keccak`), at the point `point`. -/
def openWeights (h : ℕ) (inst : List E) (first claim : KeccakClaim) (rho : List E) (gamma : E)
    (point : List E) : List E :=
  (List.range kBits).map fun z ↦
    multilinearEval claim.mu ((point.take h).take 4) *
        eqEval (claim.point.take (h - 4)) ((point.take h).drop 4) *
        (keccakSlotRow h claim 0 keccakSegments (eqKernel (point.drop h))).getD z 0 +
      eqEval inst (point.take h) * gamma *
        ((keccakSlotRow h first 1 (keccakSegments - 1) (eqKernel (point.drop h))).getD z 0 +
          gamma * (keccakInputSliceWeights rho (eqKernel (point.drop h))).getD z 0)

/-- Two products of sums, as one double sum. -/
theorem sum_two_shape (f g a b c : ℕ → E) (gamma : E) (N M : ℕ) :
    (∑ x ∈ range N, f x) * (∑ o ∈ range M, a o) +
        (∑ x ∈ range N, g x) * gamma * ((∑ o ∈ range M, b o) + gamma * ∑ o ∈ range M, c o) =
      ∑ o ∈ range M, ∑ x ∈ range N, (f x * a o + g x * gamma * (b o + gamma * c o)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **The verifier's weights are `openW`'s extension** at its point. -/
theorem openWeights_getD (claim first : KeccakClaim) (hshape : ClaimShape P claim)
    {inst : List E} (hi : inst.length = P + 4) (rho : List E) (gamma : E) {point : List E}
    (hpt : point.length = P + 4 + 6) {z : ℕ} (hz : z < 64) :
    (openWeights (P + 4) inst first claim rho gamma point).getD z 0 =
      ∑ n ∈ range (2 ^ (P + 4 + 6)), eqAt point n * openW P claim first inst rho gamma z n := by
  have hstep : (point.take (P + 4)).length = P + 4 := by simp [hpt]
  have hslot : (point.drop (P + 4)).length = 6 := by simp [hpt]
  have h4 : ((point.take (P + 4)).take 4).length = 4 := by simp [hstep]
  have hmu : claim.mu.length = 2 ^ ((point.take (P + 4)).take 4).length := by
    rw [hshape.1, h4]; rfl
  have hb : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hsd : ((point.take (P + 4)).drop 4).length = P := by simp [hstep]
  -- the step weights
  have hsteps : (∑ w ∈ range (2 ^ ((point.take (P + 4)).take 4).length),
        eqAt ((point.take (P + 4)).take 4) w * claim.mu.getD w 0) *
      ∑ y ∈ range (2 ^ (claim.point.take P).length),
        eqAt (claim.point.take P) y * eqAt ((point.take (P + 4)).drop 4) y =
      ∑ x ∈ range (2 ^ (P + 4)), eqAt (point.take (P + 4)) x *
        (claim.mu.getD (x % 16) 0 * eqAt (claim.point.take P) (x / 16)) := by
    rw [h4, hb, Finset.sum_mul_sum,
      show 2 ^ (P + 4) = 2 ^ 4 * 2 ^ P by rw [pow_add, mul_comm], Finset.sum_range_mul' (2 ^ 4)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i hi' ↦ ?_
    have hi'' := Finset.mem_range.1 hi'
    rw [eqAt_take_drop (inst := point.take (P + 4)) (by rw [hstep]; omega) (i + 2 ^ 4 * y),
      show (i + 2 ^ 4 * y) % 16 = i by omega,
      show (i + 2 ^ 4 * y) / 16 = y by omega]
    ring
  rw [openWeights, mapRange_getD _ _ (show z < kBits from hz), show P + 4 - 4 = P by omega,
    slotRow_getD _ _ _ _ (by decide) _ hz, slotRow_getD _ _ _ _ (by decide) _ hz,
    inputSliceWeights_getD _ _ hz, multilinearEval_eq _ _ hmu,
    eqEval_eq_sum _ _ (by rw [hb, hsd]), hsteps, eqEval_eq_sum _ _ (by rw [hi, hstep]), hi,
    show P + 4 - 4 = P by omega, sum_two_shape]
  conv_rhs => rw [← List.take_append_drop (P + 4) point]
  rw [show P + 4 + 6 = P + 4 + (point.drop (P + 4)).length by rw [hslot],
    col_split hstep, hslot, show (2 : ℕ) ^ 6 = 64 from rfl]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [openW_at P claim first inst rho gamma z (Finset.mem_range.1 hx) o, eqKernel_getD, hslot,
    ite_eq_left (show o < 2 ^ 6 from Finset.mem_range.1 ho)]
  simp only [show keccakSegments = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
  ring

theorem openWeights_length (h : ℕ) (inst : List E) (first claim : KeccakClaim) (rho : List E)
    (gamma : E) (point : List E) : (openWeights h inst first claim rho gamma point).length = 64 := by
  simp [openWeights]; rfl

/-- **The final check**: with true slices, the check gives the sumcheck's last claim. -/
theorem final_open (col : ℕ → K) (claim first : KeccakClaim) (hshape : ClaimShape P claim)
    {inst : List E} (hi : inst.length = P + 4) (rho : List E) (gamma : E)
    {point slices : List E} {value : E} (hs : slicesTrue (P + 4) col point slices)
    (hc : dot (openWeights (P + 4) inst first claim rho gamma point) slices = value) :
    value = openF P col claim first inst rho gamma point := by
  obtain ⟨hpt, hsl, hsv⟩ := hs
  have hlen := openWeights_length (P + 4) inst first claim rho gamma point
  rw [← hc, openF, cubeSum_full _ hpt, openPhi, dot_eq _ _ (by rw [hlen, hsl]), hlen]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [openWeights_getD P claim first hshape hi rho gamma hpt (Finset.mem_range.1 hz),
    hsv z (Finset.mem_range.1 hz)]
  rfl

end

/-!
## `verifyKeccak` as a specification

`verify_keccak` (`crates/verifier/src/keccak.rs`) is `gkrProg` (`verifyKeccak_eq`, its two grinds
of zero bits dropped): the segment challenge, `committed`, twelve layers, `gamma` and the opening
(`openTail`). Candidates are stacks of type `β`, each with its `q_keccak` column `qk q` (word `n` at
`qk q n`); `C h` is the set of candidates a history binds (`Stable`, at most `L₀`).

**Alive predicates**, in order (`R` is carried throughout):

| after | a candidate `q` is alive when |
| --- | --- |
| the start | `OutTrue`, `MidTrue` and `InTrue` at `inst` |
| the segment challenge | the mismatch table's extension at it is zero (`ZeroOn`) |
| `committed` | the first claim holds of `q`'s states, and `committed` is its middle state's share |
| each layer | as in `layerSpec`; the share and the input words' claim are carried |
| `gamma` | the batched claim is the opening's sum (`openF`) |
| the opening | as in `sumcheckSpec`, then its slice claims hold |

**Escape bounds** (each group, `|E| = 2^128`): the segment challenge `L₀/|E|` (the lead); per
layer, `s` at `L₀·46/|E|` after a grind of `grindingBits 46 = 3` bits (`h46`), each pack and
position round at `L₀·3/|E|` (`h3`), `β` at `L₀·2/|E|` (the last one's follower `gamma` at
`L₀·2/|E|`, `h2`); `gamma` at `L₀·2/|E|`, the batch being quadratic in it; each of the `h + 6`
opening rounds at `L₀·2/|E|`.

The statement needs `MidTrue` at `inst`, which the table sumcheck's zero test and the batch of the
table's claims give (the middle state's words agree at the table's point, `Phase.lean`): `inst` is
drawn before this phase.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop Pcs LeanVM.Protocol.Verifier
  Common.Grinding Common.Parameters
open Snark.Gadgets Finset
open scoped ENNReal

/-! ### The program -/

/-- The opening of `verify_keccak`: the sumcheck over the step and the slot from the batched
claim, the `64` slices, the final check; it returns the point and the slices. -/
def openTail (h : ℕ) (inst : List E) (first claim : KeccakClaim) (committed : E)
    (inputs : List E × E) (gamma : E) : VerifierProgram (List E × List E) :=
  sumcheck (claim.value + gamma * (committed + gamma * inputs.2)) 3
      (List.replicate (h + qkeccakSlotBits) none) >>= fun r ↦
  VerifierProgram.readScalars kBits >>= fun slices ↦
  VerifierProgram.require (dot (openWeights h inst first claim inputs.1 gamma r.1) slices = r.2)
    >>= fun _ ↦
  pure (r.1, slices)

/-- `verify_keccak`, its `do` block's join points inlined. -/
theorem verifyKeccak_split (h : ℕ) (inst : List E) (output inputs : List E × E) :
    verifyKeccak h inst output inputs =
      (VerifierProgram.grindProofOfWork (grindingBits keccakSegmentBits) >>= fun _ ↦
      VerifierProgram.sampleChallenges keccakSegmentBits >>= fun segment ↦
      VerifierProgram.readScalar >>= fun committed ↦
      keccakLayers h (List.range keccakDepth) (keccakFirstClaim inst segment output committed)
        >>= fun claim ↦
      VerifierProgram.grindProofOfWork (grindingBits 2) >>= fun _ ↦
      VerifierProgram.sampleChallenge >>= fun gamma ↦
      openTail h inst (keccakFirstClaim inst segment output committed) claim committed inputs
        gamma) := by
  unfold verifyKeccak openTail openWeights
  rfl

/-- `verify_keccak` without its two grinds, of zero bits. -/
def gkrProg (h : ℕ) (inst : List E) (output inputs : List E × E) :
    VerifierProgram (List E × List E) :=
  VerifierProgram.sampleChallenges keccakSegmentBits >>= fun segment ↦
  VerifierProgram.readScalar >>= fun committed ↦
  keccakLayers h (List.range keccakDepth) (keccakFirstClaim inst segment output committed)
    >>= fun claim ↦
  VerifierProgram.sampleChallenge >>= fun gamma ↦
  openTail h inst (keccakFirstClaim inst segment output committed) claim committed inputs gamma

theorem verifyKeccak_eq (h : ℕ) (inst : List E) (output inputs : List E × E) :
    verifyKeccak h inst output inputs = gkrProg h inst output inputs := by
  rw [verifyKeccak_split, grindingBits_eq_zero_of_le (show keccakSegmentBits ≤ 8 by decide),
    grindingBits_eq_zero_of_le (show 2 ≤ 8 by decide)]
  rfl

/-! ### The specification -/

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The postcondition: the opening's `64` slice claims, at a point of `h + 6` coordinates. -/
def KeccakPost (qk : β → ℕ → K) (R : β → Prop) (P : ℕ) (C : List Ev → Set β)
    (res : List E × List E) (h : List Ev) : Prop :=
  res.1.length = P + 4 + 6 ∧ res.2.length = 64 ∧
    CandidatesInvalid C (fun q ↦ slicesTrue (P + 4) (qk q) res.1 res.2 ∧ R q) h

open Classical in
/-- **The opening**, after `gamma`: lead `0`, each round's group `L₀·2/|E|`, the follower's lead
`T` after the slices. -/
noncomputable def openSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {claim : KeccakClaim} (hshape : ClaimShape P claim)
    (first : KeccakClaim) {inst : List E} (hi : inst.length = P + 4) (committed : E)
    (inputs : List E × E) (gamma : E) (hT : T ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax) :
    Spec (openTail (P + 4) inst first claim committed inputs gamma)
      (CandidatesInvalid C (fun q ↦ claim.value + gamma * (committed + gamma * inputs.2) =
        openF P (qk q) claim first inst inputs.1 gamma [] ∧ R q))
      (KeccakPost qk R P C) εmax 0 T :=
  have he : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by rw [add_zero]; exact h2
  (sumcheckSpec (T := 0) hst hcard R (openF_plainFamily P qk claim first inst inputs.1 gamma)
    (count := 3) (by norm_num) (by norm_num) zero_le he (P + 4 + qkeccakSlotBits) []
    _ (by rw [qkeccakSlotBits_eq]; simp)).bind' fun r ↦
  if hr : r.1.length = P + 4 + 6 then
    ((invalidReadN (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun slices ↦
    (Spec.require
      (Pre := fun h ↦ slices.length = 63 + 1 ∧ CandidatesInvalid C (fun q ↦
        r.2 = openF P (qk q) claim first inst inputs.1 gamma ([] ++ r.1) ∧ R q) h)
      (Post := fun _ h ↦ slices.length = 64 ∧
        CandidatesInvalid C (fun q ↦ slicesTrue (P + 4) (qk q) r.1 slices ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, CandidatesInvalid.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_open P (qk q) claim first hshape hi _ gamma hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (Post := KeccakPost qk R P C) (r.1, slices)).mono (fun _ hd ↦ ⟨hr, hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr (hd.1.trans (by rw [qkeccakSlotBits_eq])))
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- The alive predicate after `committed`. -/
def AliveC (qk : β → ℕ → K) (R : β → Prop) (P : ℕ) (inst segment : List E)
    (output inputs : List E × E) (committed : E) (q : β) : Prop :=
  ClaimTrue (statesAt (P + 4) (qk q) 0) P (keccakFirstClaim inst segment output committed) ∧
    (CommTrue (P + 4) (qk q) inst segment output.1 committed ∧
      InTrue (P + 4) (qk q) inst inputs ∧ R q)

open Classical in
/-- After `committed`: the layers, `gamma` and the opening. Lead `L₀·2/|E|`. -/
noncomputable def midSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {inst segment : List E} {output inputs : List E × E}
    (hi : inst.length = P + 4) (hs : segment.length = 1) (hw : output.1.length = 1600)
    (committed : E) (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + (L₀ : ℝ≥0∞) * errE 2 ≤ εmax) :
    Spec (keccakLayers (P + 4) (List.range keccakDepth)
        (keccakFirstClaim inst segment output committed) >>= fun claim ↦
      VerifierProgram.sampleChallenge >>= fun gamma ↦
      openTail (P + 4) inst (keccakFirstClaim inst segment output committed) claim committed
        inputs gamma)
      (CandidatesInvalid C (AliveC qk R P inst segment output inputs committed))
      (KeccakPost qk R P C) εmax ((L₀ : ℝ≥0∞) * errE 2) T :=
  have h2' : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax := le_trans le_add_self h2
  let first := keccakFirstClaim inst segment output committed
  (Spec.congr (p := keccakLayers (P + 4) (List.range' 0 12) first)
    (by rw [List.range_eq_range']; rfl)
    (layersSpec (T := (L₀ : ℝ≥0∞) * errE 2) hst hcard (fun q ↦
        CommTrue (P + 4) (qk q) inst segment output.1 committed ∧
          InTrue (P + 4) (qk q) inst inputs ∧ R q)
      qk P h46 h3 h2 12 0 rfl first (firstClaim_shape committed hi hs hw))).bind' fun claim ↦
  if hc : ClaimShape P claim then
    ((invalidSample (εmax := εmax) (T := 0) hst hcard _
      (fun gamma q ↦ claim.value + gamma * (committed + gamma * inputs.2) =
        openF P (qk q) claim first inst inputs.1 gamma [] ∧ R q) (errE 2) fun q hq ↦ by
        by_cases hR : R q
        · refine (avgE_mono fun g ↦ indE_mono fun hg ↦ ?_).trans
            (quad_escape (t0 := claim.value) (t1 := committed) (t2 := inputs.2) fun ht ↦
              hq ⟨ht.1, ht.2.1, ht.2.2.symm, hR⟩)
          have e := hg.1
          rw [openF_nil, openW_sum P (qk q) claim first hc (firstClaim_drop hi segment output
            committed) hs] at e
          exact e
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)).mono
      (fun _ (hd : ClaimShape P claim ∧ CandidatesInvalid C _ _) ↦ hd.2) (fun _ _ h' ↦ h') le_rfl
      (by rw [add_zero]) le_rfl).bind' fun gamma ↦
    openSpec hst hcard R qk P hc first hi committed inputs gamma hT h2'
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ### The start -/

/-- The escape bound of the `i`-th of `n` zero-test coordinates (`1` past them, never used). -/
noncomputable def ztE (n i : ℕ) : ℝ≥0∞ := if i < n then errE 1 else 1

omit [Finite β] in
theorem zt_escape {N : ℕ} (δ : β → ℕ → E) (R : β → Prop) (pre : List E) {n : ℕ}
    (hpre : pre.length + n = N) (acc : List E) (q : β)
    (hq : ¬ (ZeroOn (δ q) (pre ++ acc) N ∧ R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (pre ++ (acc ++ [c])) N ∧ R q)) ≤ ztE n acc.length := by
  unfold ztE
  split_ifs with hn
  · by_cases hR : R q
    · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
        (zeroOn_escape (δ q) (acc := pre ++ acc) (by simp; omega) fun h ↦ hq ⟨h, hR⟩)
      rw [List.append_assoc]; exact hc.1
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _

theorem keccakSegmentBits_eq : keccakSegmentBits = 1 := by decide

theorem entryError_eq (L₀ : ℕ) :
    (∑ i ∈ range keccakSegmentBits, (L₀ : ℝ≥0∞) * ztE 1 (0 + i)) + 0 =
      (L₀ : ℝ≥0∞) * errE 1 := by
  rw [keccakSegmentBits_eq]
  simp [ztE]

open Classical in
/-- **The Keccak reduction** (`verify_keccak`, `keccak.rs`), round by round: from the invalid state of "the
output's claim, the middle state's agreement and the input words' claim hold at `inst`" to the invalid state of
"the `64` slice claims it leaves hold". The lead is the segment challenge's, `L₀/|E|`; every
other group's lead is at most `L₀·46/|E|` after its grind; the follower's lead `T` after the
slices. -/
noncomputable def gkrSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {inst : List E} {output inputs : List E × E}
    (hi : inst.length = P + 4) (hw : output.1.length = 1600) (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + (L₀ : ℝ≥0∞) * errE 2 ≤ εmax) :
    Spec (verifyKeccak (P + 4) inst output inputs)
      (CandidatesInvalid C (fun q ↦ OutTrue (P + 4) (qk q) inst output ∧
        MidTrue (P + 4) (qk q) inst output.1 ∧ InTrue (P + 4) (qk q) inst inputs ∧ R q))
      (KeccakPost qk R P C) εmax ((L₀ : ℝ≥0∞) * errE 1) T :=
  let δ := fun q ↦ startDelta (P + 4) (qk q) inst output
  let R' := fun q ↦ InTrue (P + 4) (qk q) inst inputs ∧ R q
  Spec.congr (verifyKeccak_eq (P + 4) inst output inputs).symm <|
  ((invalidSampleN (εmax := εmax) hst hcard (fun acc q ↦ ZeroOn (δ q) ([] ++ acc) 1 ∧ R' q)
    (ztE 1) (fun acc q hq ↦ zt_escape δ R' [] (by simp) acc q hq) keccakSegmentBits []).mono
    (fun _ hd ↦ CandidatesInvalid.mono hd fun q ⟨hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOn (P + 4) (qk q) inst output (by simpa using hz)
      exact ⟨h1, h2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (entryError_eq L₀)) le_rfl).bind' fun segment ↦
  if hs : segment.length = 1 then
    (Spec.readE (Pre := fun h ↦ segment.length = keccakSegmentBits ∧
          CandidatesInvalid C (fun q ↦ ZeroOn (δ q) ([] ++ segment) 1 ∧ R' q) h)
        (Post := fun c h ↦ CandidatesInvalid C (AliveC qk R P inst segment output inputs c) h)
        (fun h₀ c hd ↦ (CandidatesInvalid.append hst rfl).mpr (CandidatesInvalid.mono hd.2 fun q ⟨htrue, hcomm, hR⟩ ↦
          ⟨by
            rw [List.nil_append]
            exact zeroOn_of_first (P + 4) P rfl (qk q) hi hs output c hcomm htrue, hR⟩))
        (le_trans le_add_self h2)).bind' fun committed ↦
      midSpec hst hcard R qk P hi hs hw committed hT h46 h3 h2
  else Spec.dead.mono (fun _ hd ↦ hs (hd.1.trans keccakSegmentBits_eq)) (fun _ _ h' ↦ h')
    le_rfl le_rfl le_rfl

end

end

end LeanVM.Protocol.KeccakGkr
