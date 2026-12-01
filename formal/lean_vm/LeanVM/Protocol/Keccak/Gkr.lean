module

public import LeanVM.Protocol.Keccak.SlotWeights
public import LeanVM.Protocol.Keccak.Candidate
public import LeanVM.Protocol.Keccak.Layer
import LeanVM.Protocol.Keccak.Words
import LeanVM.ToMathlib.Finset
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import LeanVM.Protocol.Compile.SpecRules.Grind

open EthLib.Cryptography.Hash.Keccak (State keccakF rounds_zero)

-- LeanVM/Protocol/Keccak/Start.lean
section

/-!
# The first claim

`verify_keccak` (`crates/verifier/src/keccak.rs`) draws the segment challenge `r_seg` and
five lane challenges, reads `committed` and forms the first claim at the point `(r_pack, r_seg)`
with instance weights `eq(r_low, ·)` and position weights `eq(r_lane, ℓ)·x^z` (`firstClaim`). On a
candidate (`firstClaim_sum`), the claim's sum is

  `Σ_m eq(r_seg, m) Σ_ℓ eq(r_lane, ℓ) · stepMle inst (lane ℓ of segment m's output)`,

a random combination of the fifty lane claims of the two segments (`doc/leanvm`
§`keccak:segments`, "The first claim"). The candidate is alive after `committed` when that value
opens the committed middle state (`OpenTrue`) and the first claim holds; before, when the
mismatch table `startDelta` (the fifty differences between the lanes' claimed and true values)
has a zero extension at the challenges drawn (`ZeroOn`). The six challenges escape at `L₀/|E|`
each (`gkrSpec`).

`sum_split`: the claims' (pack, segment) and instance sums are a sum over the steps with the
equality weights of `(r_low, r_pack)`, the reading of every claim on the committed states.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

@[expose] public section

/-! ## Splitting the point -/

/-- A sum over (pack, segment) and instance, at `(b, seg)` and `a`, is a sum over the steps at
`a ++ b`, segment by segment. -/
theorem sum_split {P : ℕ} {a b seg : List E} (ha : a.length = 4) (hb : b.length = P)
    (G : ℕ → ℕ → E) :
    ∑ z ∈ range (2 ^ (P + 1)), eqAt (b ++ seg) z *
        ∑ i ∈ range 16, eqAt a i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) =
      ∑ m ∈ range 2, eqAt seg m * ∑ x ∈ range (2 ^ (P + 4)), eqAt (a ++ b) x * G m x := by
  rw [pow_succ, mul_comm (2 ^ P) 2, Finset.sum_range_mul 2 (2 ^ P)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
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
  have e1 : (16 * y + i) / 2 ^ 4 = y := by omega
  have e2 : (16 * y + i) % 2 ^ 4 = i := by omega
  rw [eqAt_append a b (16 * y + i), ha, e1, eqAt_mod a (16 * y + i), ha, e2,
    show i + 16 * y = 16 * y + i by ring]
  ring

/-! ## The first claim -/

/-- The first claim's position weights: `eq(r_lane, ℓ)·x^z` (`keccak.rs`). -/
def firstWeights (lanesPt : List E) : List E :=
  (List.range keccakBits).map fun j ↦ (eqKernel lanesPt).getD (j / 64) 0 * eOfNat (2 ^ (j % 64))

/-- The first claim (`keccak.rs`). -/
def firstClaim (inst segment lanesPt output : List E) (committed : E) : KeccakClaim :=
  ⟨committed + (eqKernel segment).getD (keccakSegments - 1) 0 *
      dot ((eqKernel lanesPt).take 25) output,
    eqKernel (inst.take 4), inst.drop 4 ++ segment, firstWeights lanesPt⟩

theorem firstClaim_mu (inst segment lanesPt output : List E) (committed : E) :
    (firstClaim inst segment lanesPt output committed).mu = eqKernel (inst.take 4) := by
  simp only [firstClaim]

theorem firstClaim_point (inst segment lanesPt output : List E) (committed : E) :
    (firstClaim inst segment lanesPt output committed).point = inst.drop 4 ++ segment := by
  simp only [firstClaim]

theorem firstClaim_weights (inst segment lanesPt output : List E) (committed : E) :
    (firstClaim inst segment lanesPt output committed).weights = firstWeights lanesPt := by
  simp only [firstClaim]

theorem firstWeights_length (lanesPt : List E) : (firstWeights lanesPt).length = 1600 := by
  rw [firstWeights, List.length_map, List.length_range]; rfl

theorem firstClaim_shape {P : ℕ} {inst segment lanesPt output : List E} (committed : E)
    (hi : inst.length = P + 4) (hs : segment.length = 1) :
    ClaimShape P (firstClaim inst segment lanesPt output committed) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [firstClaim_mu, eqKernel_length, List.length_take, hi, min_eq_left (by omega)]; rfl
  · rw [firstClaim_point, List.length_append, List.length_drop, hi, hs]; omega
  · rw [firstClaim_weights]; exact firstWeights_length lanesPt

/-- The first claim's weights read a state's lanes as words. -/
theorem sum_firstWeights {lanesPt : List E} (hl : lanesPt.length = 5) (a : State) :
    ∑ j ∈ range 1600, (firstWeights lanesPt).getD j 0 * bitE (a.bit (Fin.ofNat 1600 j)) =
      ∑ l ∈ range 25, eqAt lanesPt l * ofK (laneWord a l) := by
  rw [show range 1600 = range (25 * 64) from rfl, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [laneWord, ofK_ofLane, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hj : 64 * l + z < 1600 := by omega
  rw [firstWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  have e1 : (64 * l + z) / 64 = l := by omega
  have e2 : (64 * l + z) % 64 = z := by omega
  have hb : a.bit (Fin.ofNat 1600 (64 * l + z)) = (State.getD a l).toBitVec.getLsbD z := by
    rw [show Fin.ofNat 1600 (64 * l + z) =
        ⟨64 * (⟨l, hl''⟩ : Fin 25).val + (⟨z, hz'⟩ : Fin 64).val, by omega⟩ from
        Fin.ext (by simp only [Fin.val_ofNat]; omega), State.bit_get, ← State.getD_val]
  rw [e1, e2, eqKernel_getD, hl, ite_eq_left (by omega), hb]
  ring

variable (h : ℕ)

/-- **The first claim on a candidate**: the lanes of the two segments' outputs, combined. -/
theorem firstClaim_sum (P : ℕ) (hP : h = P + 4) (col : ℕ → K) {inst segment lanesPt : List E}
    (hi : inst.length = h) (hl : lanesPt.length = 5) (output : List E) (committed : E) :
    claimSum (statesAt h col 0) P (firstClaim inst segment lanesPt output committed).point
        (firstClaim inst segment lanesPt output committed).mu
        (firstClaim inst segment lanesPt output committed).weights =
      ∑ m ∈ range 2, eqAt segment m * ∑ l ∈ range 25, eqAt lanesPt l *
        stepMle h inst (fun x ↦ laneWord (segState h col m 12 x) l) := by
  subst hP
  have ha : (inst.take 4).length = 4 := by simp [hi]
  have hb : (inst.drop 4).length = P := by simp [hi]
  simp only [firstClaim, claimSum, stAt]
  have hmu : ∀ i ∈ range 16, (eqKernel (inst.take 4)).getD i 0 = eqAt (inst.take 4) i :=
    fun i hi' ↦ by
      rw [eqKernel_getD, ha, ite_eq_left (show i < 2 ^ 4 by
        have := Finset.mem_range.1 hi'; simpa using this)]
  have e : ∀ z, ∑ i ∈ range 16, (eqKernel (inst.take 4)).getD i 0 * ∑ j ∈ range 1600,
      (firstWeights lanesPt).getD j 0 *
        bitE ((statesAt (P + 4) col 0 (z / 2 ^ P) (i + 16 * (z % 2 ^ P))).bit (Fin.ofNat 1600 j)) =
      ∑ i ∈ range 16, eqAt (inst.take 4) i * (fun m x ↦ ∑ l ∈ range 25, eqAt lanesPt l *
        ofK (laneWord (segState (P + 4) col m 12 x) l)) (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    intro z
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [hmu i hi']
    exact congrArg _ (sum_firstWeights hl _)
  simp only [e]
  rw [sum_split ha hb (fun m x ↦ ∑ l ∈ range 25, eqAt lanesPt l *
    ofK (laneWord (segState (P + 4) col m 12 x) l)), List.take_append_drop]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  simp only [stepMle, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## The mismatch table -/

/-- The committed middle state's lane `l` at `inst`. -/
def midMle (col : ℕ → K) (inst : List E) (l : ℕ) : E := stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + l)))

/-- The fifty mismatches, index `m + 2ℓ`: segment `0`'s output against the committed middle
state, segment `1`'s output against the claimed `output`. -/
def startDelta (col : ℕ → K) (inst output : List E) (u : ℕ) : E :=
  if u / 2 < 25 then
    (if u % 2 = 0 then stepMle h inst (fun x ↦ laneWord (segState h col 0 12 x) (u / 2)) +
        midMle h col inst (u / 2)
      else stepMle h inst (fun x ↦ laneWord (segState h col 1 12 x) (u / 2)) +
        output.getD (u / 2) 0)
  else 0

theorem add_eq_zero_iff_E {a b : E} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- A zero mismatch table: the middle-state and output claims hold. -/
theorem claims_of_zeroOn (col : ℕ → K) (inst output : List E)
    (hz : ZeroOn (startDelta h col inst output) [] 6) :
    outClaimsTrueMid h col inst output ∧ midAgree h col inst := by
  rw [zeroOn_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have := hz (1 + 2 * l) (by omega)
    have e1 : (1 + 2 * l) / 2 = l := by omega
    have e2 : (1 + 2 * l) % 2 = 1 := by omega
    rw [startDelta, e1, e2, ite_eq_left hl, ite_eq_right (by norm_num)] at this
    exact add_eq_zero_iff_E.1 this
  · have := hz (2 * l) (by omega)
    have e1 : 2 * l / 2 = l := by omega
    have e2 : 2 * l % 2 = 0 := by omega
    rw [startDelta, e1, e2, ite_eq_left hl, ite_eq_left rfl] at this
    exact add_eq_zero_iff_E.1 this

/-- The candidate's state after `committed`: the value opens the committed middle state. -/
def OpenTrue (col : ℕ → K) (inst segment lanesPt : List E) (committed : E) : Prop :=
  committed = eqAt segment 0 * ∑ l ∈ range 25, eqAt lanesPt l * midMle h col inst l

/-- **After `committed`**: an open value and a true first claim leave the mismatch table's
extension zero at the challenges. -/
theorem zeroOn_of_first (P : ℕ) (hP : h = P + 4) (col : ℕ → K) {inst segment lanesPt output : List E}
    (hi : inst.length = h) (hs : segment.length = 1) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : E)
    (hopen : OpenTrue h col inst segment lanesPt committed)
    (htrue : ClaimTrue (statesAt h col 0) P (firstClaim inst segment lanesPt output committed)) :
    ZeroOn (startDelta h col inst output) (segment ++ lanesPt) 6 := by
  rw [zeroOn_full _ (by simp [hs, hl])]
  rw [ClaimTrue, firstClaim_sum h P hP col hi hl] at htrue
  have hdot : dot ((eqKernel lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAt lanesPt l * output.getD l 0 := by
    rw [dot_eq _ _ (by simp [eqKernel_length, hl, ho])]
    simp only [List.length_take, eqKernel_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernel_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernel segment).getD (keccakSegments - 1) 0 = eqAt segment 1 := by
    rw [eqKernel_getD, hs]; rfl
  change committed + (eqKernel segment).getD (keccakSegments - 1) 0 *
    dot ((eqKernel lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  -- the sum over the 64 indices, split into segment and lane
  have hsplit : ∑ w ∈ range (2 ^ 6), eqAt (segment ++ lanesPt) w * startDelta h col inst output w =
      ∑ m ∈ range 2, eqAt segment m * ∑ l ∈ range 32, eqAt lanesPt l *
        startDelta h col inst output (2 * l + m) := by
    rw [show 2 ^ 6 = 32 * 2 from rfl, Finset.sum_range_mul 32 2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (2 * l + m) / 2 = l := by omega
    rw [eqAt_append, hs, eqAt_mod segment, hs, pow_one, e1,
      show (2 * l + m) % 2 = m by omega]
    ring
  have hzero : ∀ m < 2, ∑ x ∈ range 7, eqAt lanesPt (25 + x) *
      startDelta h col inst output (2 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDelta, ite_eq_right (by omega), mul_zero]
  have hm0 : ∑ l ∈ range 32, eqAt lanesPt l * startDelta h col inst output (2 * l + 0) =
      ∑ l ∈ range 25, eqAt lanesPt l *
        stepMle h inst (fun x ↦ laneWord (segState h col 0 12 x) l) +
      ∑ l ∈ range 25, eqAt lanesPt l * midMle h col inst l := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 0 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDelta, ite_eq_left (by omega), ite_eq_left (by omega),
      show (2 * l + 0) / 2 = l by omega, mul_add]
  have hm1 : ∑ l ∈ range 32, eqAt lanesPt l * startDelta h col inst output (2 * l + 1) =
      ∑ l ∈ range 25, eqAt lanesPt l *
        stepMle h inst (fun x ↦ laneWord (segState h col 1 12 x) l) +
      ∑ l ∈ range 25, eqAt lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 1 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDelta, ite_eq_left (by omega), ite_eq_right (by omega),
      show (2 * l + 1) / 2 = l by omega, mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 1), Finset.sum_range_succ (n := 0),
    Finset.sum_range_zero, zero_add, hm0, hm1]
  rw [Finset.sum_range_succ (n := 1), Finset.sum_range_succ (n := 0), Finset.sum_range_zero,
    zero_add] at htrue
  rw [OpenTrue] at hopen
  linear_combination (-1 : E) * htrue + (-1 : E) * hopen +
    (CharTwo.two_eq_zero (R := E)) * (eqAt segment 1 *
      ∑ l ∈ range 25, eqAt lanesPt l * output.getD l 0 + committed)

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/Layers.lean
section

/-!
# The layers

`keccakLayers logSteps (List.range 12)` (`crates/verifier/src/keccak.rs`) runs
`verifyKeccakLayer` at steps `0, …, 11`. On a candidate's column `qk q`, the states at depth `d` are
`statesAt … d` (`12 - d` rounds into each segment), and depth `d` is the round of depth `d + 1`
(`claimTrue_round`), so `layerSpec` chains (`layersSpec`): from doom of the claim at depth `d` to
doom of the claim at depth `12`, on the committed inputs.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

@[expose] public section

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- **The layers from depth `d`**: lead `T` (`0` when a layer is left, as it starts with a
read); each layer's groups as in `layerSpec`. -/
noncomputable def layersSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax) (hβ : (L₀ : ℝ≥0∞) * errE 2 + T ≤ εmax) :
    (n d : ℕ) → d + n = 12 → (claim : KeccakClaim) → ClaimShape P claim →
      Spec (keccakLayers (P + 4) (List.range' d n) claim)
        (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShape P c ∧
          Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P c ∧ R q) h) εmax T T
  | 0, d, hd, claim, hs =>
    (Spec.ret (Post := fun c h ↦ ClaimShape P c ∧
        Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P c ∧ R q) h) claim).mono
      (fun _ h' ↦ ⟨hs, by rw [show d = 12 by omega] at h'; exact h'⟩) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec (T := T) hst hcard R (fun q ↦ statesAt (P + 4) (qk q) (d + 1)) d P claim hs h46
      h3 hβ).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_round (P + 4) (qk q) (by omega) P claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl zero_le le_rfl).bind' fun c ↦
    if hc : ClaimShape P c then
      (layersSpec hst hcard R qk P h46 h3 hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/OpenOut.lean
section

/-!
# The committed outputs' opening

`committed` claims `eq(r_seg, 0)·Σ_ℓ eq(r_lane, ℓ)·mid_ℓ(inst)` (`OpenTrue`), the middle state's
lanes being the slots `25 + ℓ` of `q_keccak` at the steps' point `inst`. `keccakOpen` with
`first = 1, count = 1` (`open`, `crates/verifier/src/keccak.rs`) proves it by a degree-two
sumcheck over the six slot bits of

  `Σ_o W(o) · Q(o)`,  `W(o) = slotW … o 0` (the slot weights at slice `0`),
  `Q(o) = stepMle inst (q(· + 2^h·o))`,

ending at the slot point `ρ` on `W̃(ρ)·Q̃(ρ)`; the verifier computes `W̃(ρ)` (the fold's slice
`0`), reads `word` and checks `W̃(ρ)·word`. `Q̃(ρ)` is the column's multilinear extension at
`inst ++ ρ` (`col_split`), the column claim it leaves.

* `cube_plainFamily`: a sum over the cube of a summand of degree `d` in each coordinate is a
  plain sumcheck family of degree `d`;
* `Fo`, `Fo_plainFamily`: the sumcheck's family, plain of degree `2`; `Fo_nil`: before the slot
  challenges it is the middle-state value; `fold_out`: the verifier's slot weight after the fold
  is `W̃(ρ)`. `Gkr.lean` runs the sumcheck as `sumcheckSpec` on `Fo`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

@[expose] public section

/-! ## Sums over the cube -/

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

/-! ## The column at a point -/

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

/-! ## The committed opening -/

variable (h : ℕ)

/-- The slot weights at slice `0`, extended over the slot bits. -/
noncomputable def Wo (segment lanesPt pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * slotW (eqKernel segment) (firstWeights lanesPt) 1 1 o 0

/-- The column's slots at the steps' point `inst`, extended over the slot bits. -/
noncomputable def Qo (col : ℕ → K) (inst pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * stepMle h inst (fun x ↦ col (x + 2 ^ h * o))

/-- The committed opening's sumcheck family. -/
noncomputable def Fo (col : ℕ → K) (inst segment lanesPt : List E) (acc : List E) : E :=
  cubeSum (fun pt ↦ Wo segment lanesPt pt * Qo h col inst pt) 6 acc

theorem Fo_plainFamily {β : Type} (qk : β → ℕ → K) (inst segment lanesPt : List E) :
    PlainFamily (fun q acc ↦ Fo h (qk q) inst segment lanesPt acc) 2 6 :=
  cube_plainFamily (fun q pt ↦ Wo segment lanesPt pt * Qo h (qk q) inst pt) 6
    fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post

theorem slotW_out {segment lanesPt : List E} (hs : segment.length = 1) (hl : lanesPt.length = 5)
    (o : ℕ) : slotW (eqKernel segment) (firstWeights lanesPt) 1 1 o 0 =
      if 25 ≤ o ∧ o < 50 then eqAt segment 0 * eqAt lanesPt (o - 25) else 0 := by
  rw [slotW]
  by_cases ho : 25 ≤ o ∧ o < 50
  · rw [ite_eq_left (show 25 * 1 ≤ o ∧ o < 25 * (1 + 1) ∧ 0 < 64 by omega), ite_eq_left ho]
    have e1 : o / 25 - 1 = 0 := by omega
    have e2 : 64 * (o % 25) + 0 < 1600 := by omega
    rw [e1, eqKernel_getD, hs, ite_eq_left (by norm_num), firstWeights,
      List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by simpa [keccakBits] using e2)]
    simp only [Option.map_some, Option.getD_some]
    have e3 : (64 * (o % 25) + 0) / 64 = o - 25 := by omega
    have e4 : (64 * (o % 25) + 0) % 64 = 0 := by omega
    rw [e3, e4, eqKernel_getD, hl, ite_eq_left (by omega), pow_zero, eOfNat_one, mul_one]
  · rw [ite_eq_right (show ¬ (25 * 1 ≤ o ∧ o < 25 * (1 + 1) ∧ 0 < 64) by omega), ite_eq_right ho]

/-- Before the slot challenges, the family is the middle-state value `OpenTrue` speaks of. -/
theorem Fo_nil (col : ℕ → K) (inst : List E) {segment lanesPt : List E}
    (hs : segment.length = 1) (hl : lanesPt.length = 5) :
    Fo h col inst segment lanesPt [] =
      eqAt segment 0 * ∑ l ∈ range 25, eqAt lanesPt l * midMle h col inst l := by
  rw [Fo, cubeSum_nil]
  have hu : ∀ u ∈ range (2 ^ 6), Wo segment lanesPt (bitsE u 6) * Qo h col inst (bitsE u 6) =
      slotW (eqKernel segment) (firstWeights lanesPt) 1 1 u 0 *
        stepMle h inst (fun x ↦ col (x + 2 ^ h * u)) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [Wo, Qo, sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']
  rw [Finset.sum_congr rfl hu, show 2 ^ 6 = 25 + (25 + 14) from rfl, Finset.sum_range_add,
    Finset.sum_range_add, Finset.mul_sum]
  have h1 : ∑ u ∈ range 25, slotW (eqKernel segment) (firstWeights lanesPt) 1 1 u 0 *
      stepMle h inst (fun x ↦ col (x + 2 ^ h * u)) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rw [slotW_out hs hl, ite_eq_right (by have := Finset.mem_range.1 hu; omega), zero_mul]
  have h3 : ∑ u ∈ range 14, slotW (eqKernel segment) (firstWeights lanesPt) 1 1 (25 + (25 + u)) 0 *
      stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + (25 + u)))) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [slotW_out hs hl, ite_eq_right (by omega), zero_mul]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [slotW_out hs hl, ite_eq_left (by omega), show 25 + l - 25 = l by omega, midMle]
  ring

/-- **The verifier's slot weight** at slice `0` after the fold is `W̃(ρ)`. -/
theorem fold_out {P : ℕ} {inst segment lanesPt output : List E} (hi : inst.length = P + 4)
    (committed : E) {slot : List E} (hslot : slot.length = 6) :
    ((foldAll slot (keccakSlotWeights (P + 4) (firstClaim inst segment lanesPt output committed)
      1 1)).headD []).headD 0 = Wo segment lanesPt slot := by
  have hrows := slotWeights_length (P + 4) (firstClaim inst segment lanesPt output committed) 1 1
    (by norm_num)
  obtain ⟨-, -, h3⟩ := foldAll_eq slot _ (by rw [hrows, hslot]; rfl) fun o ho ↦
    slotWeights_row_length _ _ 1 1 (by norm_num) (by omega)
  rw [List.headD_eq_getD, h3 0 (by norm_num), Wo, hslot]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [slotWeights_getD _ _ 1 1 (by norm_num) (Finset.mem_range.1 ho), firstClaim_point,
    firstClaim_weights, show P + 4 - 4 = P by omega,
    List.drop_left' (by simp [hi])]

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/OpenIn.lean
section

/-!
# The inputs' opening

The claim at depth `12` is on the committed inputs, slot `25m + ℓ` of `q_keccak` holding lane
`ℓ` of segment `m`'s input (`doc/leanvm` eq. `keccak:eq:in` with §`keccak:segments`). With
`Φ(i)` the claim's sum restricted to instance `i`:

* the instance rounds (`crates/verifier/src/keccak.rs`):
  `Fl acc = Σ_u μ̃(acc ++ u)·Φ̃(acc ++ u)`, a plain family of degree two on four bits, `claimSum`
  before (`Fl_nil`);
* the slot rounds (`keccakOpen` with `first = 0, count = 2`): with the instance point `λ`,
  `Fs acc = μ̃(λ) · Σ_u Σ_z W̃_z(acc ++ u)·S̃_z(acc ++ u)`, `W_z(o)` the slot weights
  (`slotW`), `S_z(o)` slice `z` of slot `o` at the point `(λ, r_pack)` (`sliceMle`); before,
  `μ̃(λ)·Φ̃(λ)` (`Fs_nil`, by `phi_eq`: the claim's positions are the slots' slices);
* `S̃_z(ρ)` is slice `z`'s multilinear extension at `(λ, r_pack, ρ)`, the slice claims.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

@[expose] public section

variable (P : ℕ)

/-- The claim at depth `12` restricted to instance `i`. -/
noncomputable def PhiI (col : ℕ → K) (claim : KeccakClaim) (i : ℕ) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt claim.point z *
    ∑ j ∈ range 1600, claim.weights.getD j 0 *
      bitE ((stAt (statesAt (P + 4) col 12) P z i).bit (Fin.ofNat 1600 j))

/-- The instance weights, extended over the four instance bits. -/
noncomputable def MuT (mu pt : List E) : E := ∑ i ∈ range (2 ^ 4), eqAt pt i * mu.getD i 0

/-- `Φ`, extended over the four instance bits. -/
noncomputable def PhiT (col : ℕ → K) (claim : KeccakClaim) (pt : List E) : E :=
  ∑ i ∈ range (2 ^ 4), eqAt pt i * PhiI P col claim i

/-- The instance rounds' family. -/
noncomputable def Fl (col : ℕ → K) (claim : KeccakClaim) (acc : List E) : E :=
  cubeSum (fun pt ↦ MuT claim.mu pt * PhiT P col claim pt) 4 acc

theorem Fl_plainFamily {β : Type} (qk : β → ℕ → K) (claim : KeccakClaim) :
    PlainFamily (fun q acc ↦ Fl P (qk q) claim acc) 2 4 :=
  cube_plainFamily (fun q pt ↦ MuT claim.mu pt * PhiT P (qk q) claim pt) 4
    fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post

theorem Fl_nil (col : ℕ → K) (claim : KeccakClaim) :
    Fl P col claim [] = claimSum (statesAt (P + 4) col 12) P claim.point claim.mu claim.weights := by
  rw [Fl, cubeSum_nil]
  have hu : ∀ u ∈ range (2 ^ 4), MuT claim.mu (bitsE u 4) * PhiT P col claim (bitsE u 4) =
      claim.mu.getD u 0 * PhiI P col claim u := by
    intro u hu
    rw [MuT, PhiT, sum_eqAt_bitsE (Finset.mem_range.1 hu), sum_eqAt_bitsE (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, claimSum]
  simp only [PhiI, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Slice `z` of slot `o` at the steps' point `a`. -/
noncomputable def sliceMle (col : ℕ → K) (a : List E) (o z : ℕ) : E :=
  ∑ x ∈ range (2 ^ (P + 4)), eqAt a x * bitE ((col (x + 2 ^ (P + 4) * o)).toBitVec.getLsbD z)

/-- The slot weights of the claim at depth `12`, slice `z`, extended over the slot bits. -/
noncomputable def Ws (claim : KeccakClaim) (z : ℕ) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z

/-- Slice `z` at `(λ, r_pack)`, extended over the slot bits. -/
noncomputable def Qs (col : ℕ → K) (a : List E) (z : ℕ) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * sliceMle P col a o z

/-- The slot rounds' family, at the instance point `low`. -/
noncomputable def Fs (col : ℕ → K) (claim : KeccakClaim) (low : List E) (acc : List E) : E :=
  cubeSum (fun pt ↦ MuT claim.mu low * ∑ z ∈ range 64,
    Ws P claim z pt * Qs P col (low ++ claim.point.take P) z pt) 6 acc

theorem Fs_plainFamily {β : Type} (qk : β → ℕ → K) (claim : KeccakClaim) (low : List E) :
    PlainFamily (fun q acc ↦ Fs P (qk q) claim low acc) 2 6 :=
  cube_plainFamily (fun q pt ↦ MuT claim.mu low * ∑ z ∈ range 64,
      Ws P claim z pt * Qs P (qk q) (low ++ claim.point.take P) z pt) 6
    fun _ pre post ↦ PolyLE.const_mul (PolyLE.sum _ fun _ _ ↦
      polyLE_mle_mul _ _ _ _ pre post) _

/-- The states at depth `12` are the committed inputs' bits. -/
theorem statesAt_12 (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    (statesAt (P + 4) col 12 m x).bit (Fin.ofNat 1600 j) =
      (col (x + 2 ^ (P + 4) * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  rw [statesAt, Nat.sub_self, segState, rounds_zero,
    show Fin.ofNat 1600 j = ⟨64 * (⟨j / 64, by omega⟩ : Fin 25).val +
      (⟨j % 64, by omega⟩ : Fin 64).val, by omega⟩ from
      Fin.ext (by simp only [Fin.val_ofNat]; omega), State.bit_get, inState, State.get_ofFn]
  rfl

/-- The claim at depth `12` on segment `m` and step `x`. -/
noncomputable def Gin (col : ℕ → K) (claim : KeccakClaim) (m x : ℕ) : E :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitE ((col (x + 2 ^ (P + 4) * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))

theorem Gin_eq (col : ℕ → K) (claim : KeccakClaim) (m x : ℕ) :
    Gin P col claim m x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitE ((col (x + 2 ^ (P + 4) * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [Gin, show 1600 = 25 * 64 from rfl, Finset.sum_range_mul 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- **The claim's positions are the slots' slices**: `Φ̃(λ)` is the slot-weighted sum of the
slices at `(λ, r_pack)`. -/
theorem phi_eq (col : ℕ → K) (claim : KeccakClaim) (hshape : ClaimShape P claim) {low : List E}
    (hlow : low.length = 4) :
    PhiT P col claim low = ∑ o ∈ range (2 ^ 6), ∑ z ∈ range 64,
      slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z *
        sliceMle P col (low ++ claim.point.take P) o z := by
  have hb : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hsd : (claim.point.drop P).length = 1 := by simp [hshape.2.1]
  have hX : ∀ z i, ∑ j ∈ range 1600, claim.weights.getD j 0 *
      bitE ((stAt (statesAt (P + 4) col 12) P z i).bit (Fin.ofNat 1600 j)) =
        Gin P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := fun z i ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [stAt, statesAt_12 P col _ _ (Finset.mem_range.1 hj)]
  have hphi : PhiT P col claim low = ∑ z ∈ range (2 ^ (P + 1)),
      eqAt (claim.point.take P ++ claim.point.drop P) z *
        ∑ i ∈ range 16, eqAt low i * Gin P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    rw [List.take_append_drop, PhiT]
    simp only [PhiI, hX]
    rw [show (2 : ℕ) ^ 4 = 16 from rfl]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hphi, sum_split hlow hb (Gin P col claim)]
  -- the slots: `o = 25m + ℓ` for `o < 50`, nothing above
  rw [show 2 ^ 6 = 2 * 25 + 14 from rfl, Finset.sum_range_add, Finset.sum_range_mul 2 25]
  have hzero : ∑ x ∈ range 14, ∑ z ∈ range 64,
      slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 (2 * 25 + x) z *
        sliceMle P col (low ++ claim.point.take P) (2 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotW, ite_eq_right (by omega), zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  simp only [Gin_eq, sliceMle, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl' := Finset.mem_range.1 hl
  have hz' := Finset.mem_range.1 hz
  rw [slotW, ite_eq_left (show 25 * 0 ≤ 25 * m + l ∧ 25 * m + l < 25 * (0 + 2) ∧ z < 64 by
    omega)]
  have e3 : (25 * m + l) / 25 - 0 = m := by omega
  have e4 : (25 * m + l) % 25 = l := by omega
  rw [e3, e4, eqKernel_getD, hsd, ite_eq_left (by omega)]
  ring

theorem Fs_nil (col : ℕ → K) (claim : KeccakClaim) (hshape : ClaimShape P claim) {low : List E}
    (hlow : low.length = 4) :
    Fs P col claim low [] = MuT claim.mu low * PhiT P col claim low := by
  rw [Fs, cubeSum_nil, ← Finset.mul_sum, phi_eq P col claim hshape hlow]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [Ws, Qs, sum_eqAt_bitsE (Finset.mem_range.1 hu), sum_eqAt_bitsE (Finset.mem_range.1 hu)]

/-- **The verifier's slot weights** after the fold are `W̃_z(ρ)`. -/
theorem fold_in (claim : KeccakClaim) {slot : List E} (hslot : slot.length = 6) {z : ℕ}
    (hz : z < 64) :
    ((foldAll slot (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD []).getD z 0 =
      Ws P claim z slot := by
  have hrows := slotWeights_length (P + 4) claim 0 keccakSegments (by decide)
  obtain ⟨-, -, h3⟩ := foldAll_eq slot _ (by rw [hrows, hslot]; rfl) fun o ho ↦
    slotWeights_row_length _ _ 0 keccakSegments (by decide) (by omega)
  rw [h3 z hz, Ws, hslot]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [slotWeights_getD _ _ 0 keccakSegments (by decide) (Finset.mem_range.1 ho),
    show P + 4 - 4 = P by omega]
  rfl

theorem fold_in_length (claim : KeccakClaim) {slot : List E} (hslot : slot.length = 6) :
    ((foldAll slot (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD []).length = 64 := by
  have hrows := slotWeights_length (P + 4) claim 0 keccakSegments (by decide)
  exact (foldAll_eq slot _ (by rw [hrows, hslot]; rfl) fun o ho ↦
    slotWeights_row_length _ _ 0 keccakSegments (by decide) (by omega)).2.1

/-- The slices at `(λ, r_pack, ρ)` are `S̃_z(ρ)`. -/
theorem slices_eq (col : ℕ → K) {a slot : List E} (ha : a.length = P + 4) (hslot : slot.length = 6)
    (z : ℕ) :
    ∑ n ∈ range (2 ^ (P + 4 + 6)), eqAt (a ++ slot) n * bitE ((col n).toBitVec.getLsbD z) =
      Qs P col a z slot := by
  rw [← hslot, col_split ha, Qs, hslot]
  rfl

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/GkrTail.lean
section

/-!
# The inputs' opening as a specification

`inputTail` is the end of `verify_keccak` (`crates/verifier/src/keccak.rs`): the instance
rounds, the slot rounds (`keccakOpen` with `first = 0, count = 2`), the `64` slices and the check
`μ̃(λ)·⟨W̃(ρ), s⟩ = value`. `inputSpec`: from doom of "the claim at depth `12` holds of the
committed inputs" to doom of "the `64` slice claims hold at `(λ, r_pack, ρ)`", each of the ten
challenges escaping at `L₀·2/|E|`; the carried predicate `R` rides along.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

@[expose] public section

/-- The end of `verify_keccak`, after the outputs' opening. -/
def inputTail (h : ℕ) (claim : KeccakClaim) (outputs : List ColumnClaim) :
    VerifierProgram (List ColumnClaim × List E × List E) :=
  sumcheck claim.value 3 (List.replicate 4 none) >>= fun y ↦
  keccakOpen h claim 0 keccakSegments y.2 >>= fun x ↦
  VerifierProgram.readScalars kBits >>= fun slices ↦
  VerifierProgram.require (multilinearEval claim.mu y.1 * dot x.2.1 slices = x.2.2) >>= fun _ ↦
  pure (outputs, y.1 ++ claim.point.take (h - 4) ++ x.1, slices)

theorem multilinearEval_mu {mu low : List E} (hmu : mu.length = 16) (hlow : low.length = 4) :
    multilinearEval mu low = MuT mu low := by
  rw [multilinearEval_eq low mu (by rw [hmu, hlow]; rfl), MuT, hlow]

/-- **The final check**: with true slices, the check gives the slot rounds' last claim. -/
theorem final_in (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    {low slot slices : List E} (hlow : low.length = 4) (hslot : slot.length = 6) (value : E)
    (hs : slicesTrue (P + 4) col (low ++ claim.point.take P ++ slot) slices)
    (hc : multilinearEval claim.mu low *
      dot ((foldAll slot (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD []) slices =
        value) :
    value = Fs P col claim low slot := by
  have ha : (low ++ claim.point.take P).length = P + 4 := by
    simp [hlow, hshape.2.1]; omega
  rw [← hc, Fs, cubeSum_full _ hslot, multilinearEval_mu hshape.1 hlow,
    dot_eq _ _ (by rw [fold_in_length P claim hslot, hs.2.1]), fold_in_length P claim hslot]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hz' := Finset.mem_range.1 hz
  rw [fold_in P claim hslot hz', hs.2.2 z hz', ← slices_eq P col ha hslot z]

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- **The inputs' opening.** Lead `0`; the ten sumcheck challenges' groups `L₀·2/|E|`, the
follower's lead `T` after the slices. -/
noncomputable def inputSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (outs : List ColumnClaim) (hT : T ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax) :
    Spec (inputTail (P + 4) claim outs)
      (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧ R q))
      (fun res h ↦ res.1 = outs ∧
        Doomed C (fun q ↦ slicesTrue (P + 4) (qk q) res.2.1 res.2.2 ∧ R q) h) εmax 0 T :=
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  have he : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by rw [add_zero]; exact h2
  ((sumcheckSpec (T := 0) hst hcard R (Fl_plainFamily P qk claim) (count := 3) (by norm_num)
    (by norm_num) h0 he 4 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by rw [ClaimTrue, ← Fl_nil, hv], hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun y ↦
  if hy : y.1.length = 4 then
    (Spec.congr (keccakOpen_eq (P + 4) claim 0 keccakSegments y.2).symm <|
      Spec.congr (p := sumcheck y.2 3 (List.replicate 6 none) >>= fun x ↦
        VerifierProgram.ret (x.1, (foldAll x.1 (keccakSlotWeights (P + 4) claim 0
            keccakSegments)).headD [],
          x.2)) (by rw [qkeccakSlotBits_eq]) <|
      ((sumcheckSpec (T := 0) hst hcard R (Fs_plainFamily P qk claim y.1) (count := 3)
        (by norm_num) (by norm_num) h0 he 6 [] y.2 (by simp)).mono
        (fun _ (hd : y.1.length = 4 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [List.nil_append, Fl, cubeSum_full _ hy, hv, Fs_nil P (qk q) claim hshape hy], hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun x ↦
      (Spec.ret (Post := fun (x' : List E × List E × E) h ↦ x'.1.length = 6 ∧
          x'.2.1 = (foldAll x'.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [] ∧
          Doomed C (fun q ↦ x'.2.2 = Fs P (qk q) claim y.1 x'.1 ∧ R q) h)
        (x.1, (foldAll x.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [], x.2)).mono
        (fun _ hd ↦ ⟨hd.1, rfl, by simpa using hd.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
        le_rfl).bind' fun x ↦
    if hx : x.1.length = 6 ∧
        x.2.1 = (foldAll x.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [] then
      ((doomReadN (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl
        le_rfl le_rfl).bind' fun slices ↦
      (Spec.require
        (Pre := fun h ↦ slices.length = 63 + 1 ∧
          Doomed C (fun q ↦ x.2.2 = Fs P (qk q) claim y.1 x.1 ∧ R q) h)
        (Post := fun _ h ↦ Doomed C (fun q ↦
          slicesTrue (P + 4) (qk q) (y.1 ++ claim.point.take (P + 4 - 4) ++ x.1) slices ∧ R q) h)
        fun _ hd hc ↦ Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
          rw [show P + 4 - 4 = P by omega] at hs
          rw [hx.2] at hc
          exact final_in P (qk q) claim hshape hy hx.1 _ hs hc, hR⟩).bind' fun _ ↦
      (Spec.ret (outs, y.1 ++ claim.point.take (P + 4 - 4) ++ x.1, slices)).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hx ⟨hd.1, hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/Gkr.lean
section

/-!
# `verifyKeccak` as a specification

`verify_keccak` (`crates/verifier/src/keccak.rs`) is `gkrProg` (by `rfl`): the segment and
lane challenges, `committed`, twelve layers, the committed outputs' opening and the inputs' opening
(`inputTail`). Candidates are stacks of type `β`, each with its `q_keccak` column `qk q` (word `n`
at `qk q n`); `C h` is the set of candidates a history binds (`Stable`, at most `L₀`).

**Alive predicates**, in order (`R` is carried throughout):

| after | a candidate `q` is alive when |
| --- | --- |
| the start | `outClaimsTrueMid` and `midAgree` at `inst` |
| `j` of the six segment and lane challenges | the mismatch table's extension at them is zero (`ZeroOn`) |
| `committed` | the first claim holds of `q`'s states, and `committed` opens `q`'s middle state |
| each layer | as in `layerSpec`; the open value is carried |
| the outputs' slot rounds | as in `sumcheckSpec`, for the family `Fo` |
| `word` and the check | the column claim at `(inst, ρ)` holds; the claim at depth `12` is carried |
| the inputs' opening | as in `inputSpec` |

**Escape bounds** (each group, `|E| = 2^128`): the start's six challenges `L₀/|E|` each (lead
`L₀·6/|E|`, after a grind of zero bits); per layer, `s` at `L₀·46/|E|` after a grind of
`grindingBits 46 = 3` bits (`h46`, the discounted bound), each of the `P + 1` pack rounds and `11`
position rounds at `L₀·3/|E|` (`h3`), `β` at `L₀·2/|E|` after a grind of zero bits; the openings'
`6 + 4 + 6` rounds at `L₀·2/|E|`. At `L₀ = 1` each is within `2^-125`.

`gkrSpec` states it with `Pre := Doomed C (outClaimsTrueMid ∧ midAgree ∧ R)`. A statement in terms
of `keccakF` of the inputs needs `RegionValid` (the committed middle state is twelve rounds of
the input at every step), which cannot be dropped from the carried predicate: `inst` is drawn
before this phase, and a middle state wrong at some step but agreeing with twelve rounds of the
input at `inst` passes every check here (the phase drawing `inst` charges that, `zeroOn_escape`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

@[expose] public section

/-! ## The program -/

/-- `verify_keccak`, the `do` block's join points inlined. -/
def gkrProg (h : ℕ) (inst output : List E) : VerifierProgram (List ColumnClaim × List E × List E) :=
  VerifierProgram.sampleChallenges keccakSegmentBits >>= fun segment ↦
  VerifierProgram.sampleChallenges keccakLaneBits >>= fun lanesPt ↦
  VerifierProgram.readScalar >>= fun committed ↦
  keccakLayers h (List.range keccakDepth) (firstClaim inst segment lanesPt output committed) >>=
    fun claim ↦
  keccakOpen h (firstClaim inst segment lanesPt output committed) 1 (keccakSegments - 1)
    committed >>= fun x ↦
  VerifierProgram.readScalar >>= fun word ↦
  VerifierProgram.require (x.2.1.headD 0 * word = x.2.2) >>= fun _ ↦
  inputTail h claim [(⟨qkeccak, inst ++ x.1, word⟩ : ColumnClaim)]

/-- The grind before the segment and lane challenges, for six coordinates, is of zero bits:
`verify_keccak` is `gkrProg`. -/
theorem verifyKeccak_eq (h : ℕ) (inst output : List E) :
    verifyKeccak h inst output = gkrProg h inst output := by
  unfold verifyKeccak
  rw [grindingBits_eq_zero_of_le (show keccakSegmentBits + keccakLaneBits ≤ 8 by decide)]
  rfl

/-! ## The committed outputs' check -/

/-- **The outputs' check**: a true column claim and the check give the slot rounds' last
claim. -/
theorem final_out (P : ℕ) (col : ℕ → K) {inst segment lanesPt output : List E}
    (hi : inst.length = P + 4) (committed : E) {slot : List E} (hslot : slot.length = 6)
    (word value : E)
    (htrue : colTrue (P + 4) col ⟨qkeccak, inst ++ slot, word⟩)
    (hc : ((foldAll slot (keccakSlotWeights (P + 4)
      (firstClaim inst segment lanesPt output committed) 1 1)).headD []).headD 0 * word = value) :
    value = Fo (P + 4) col inst segment lanesPt slot := by
  rw [← hc, fold_out hi committed hslot, Fo, cubeSum_full _ hslot]
  refine congrArg (HMul.hMul _) ?_
  obtain ⟨-, -, hv⟩ := htrue
  change word = _ at hv
  rw [hv, ← hslot, col_split hi, Qo, hslot]
  rfl

/-! ## The specification -/

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The alive predicate after `committed`. -/
def AliveC (qk : β → ℕ → K) (R : β → Prop) (P : ℕ) (inst segment lanesPt output : List E)
    (committed : E) (q : β) : Prop :=
  ClaimTrue (statesAt (P + 4) (qk q) 0) P (firstClaim inst segment lanesPt output committed) ∧
    (OpenTrue (P + 4) (qk q) inst segment lanesPt committed ∧ R q)

/-- The postcondition: the column claims and the slice claims. -/
def KeccakPost (qk : β → ℕ → K) (R : β → Prop) (P : ℕ) (C : List Ev → Set β)
    (res : List ColumnClaim × List E × List E) (h : List Ev) : Prop :=
  Doomed C (fun q ↦ (∀ c ∈ res.1, colTrue (P + 4) (qk q) c) ∧
    slicesTrue (P + 4) (qk q) res.2.1 res.2.2 ∧ R q) h

open Classical in
/-- After `committed`: the layers and the two openings. Lead `0`. -/
noncomputable def midSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {inst segment lanesPt : List E} (output : List E)
    (hi : inst.length = P + 4) (hs : segment.length = 1) (hl : lanesPt.length = 5)
    (committed : E) (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax) :
    Spec (keccakLayers (P + 4) (List.range keccakDepth)
        (firstClaim inst segment lanesPt output committed) >>= fun claim ↦
      keccakOpen (P + 4) (firstClaim inst segment lanesPt output committed) 1 (keccakSegments - 1)
        committed >>= fun x ↦
      VerifierProgram.readScalar >>= fun word ↦
      VerifierProgram.require (x.2.1.headD 0 * word = x.2.2) >>= fun _ ↦
      inputTail (P + 4) claim [(⟨qkeccak, inst ++ x.1, word⟩ : ColumnClaim)])
      (Doomed C (AliveC qk R P inst segment lanesPt output committed))
      (KeccakPost qk R P C) εmax 0 T :=
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  have h2 : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax := le_trans (by gcongr; exact errE_mono (by norm_num)) h3
  have h2' : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by rw [add_zero]; exact h2
  let first := firstClaim inst segment lanesPt output committed
  (Spec.congr (p := keccakLayers (P + 4) (List.range' 0 12) first) (by rw [List.range_eq_range']; rfl)
    (layersSpec (T := 0) hst hcard (fun q ↦ OpenTrue (P + 4) (qk q) inst segment lanesPt committed ∧ R q)
      qk P h46 h3 h2' 12 0 rfl first (firstClaim_shape committed hi hs))).bind' fun claim ↦
  if hc : ClaimShape P claim then
    (Spec.congr (keccakOpen_eq (P + 4) first 1 (keccakSegments - 1) committed).symm <|
      Spec.congr (p := sumcheck committed 3 (List.replicate 6 none) >>= fun x ↦
        VerifierProgram.ret (x.1, (foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD
            [], x.2))
        (by rw [qkeccakSlotBits_eq]; rfl) <|
      ((sumcheckSpec (T := 0) hst hcard
        (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧ R q)
        (Fo_plainFamily (P + 4) qk inst segment lanesPt) (count := 3) (by norm_num)
        (by norm_num) h0 h2' 6 [] committed (by simp)).mono
        (fun _ (hd : ClaimShape P claim ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hct, hR⟩ ↦ ⟨hct, by
            rw [OpenTrue, hv, Fo_nil (P + 4) (qk q) inst hs hl], hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun x ↦
      (Spec.ret (Post := fun (x' : List E × List E × E) h ↦ x'.1.length = 6 ∧
          x'.2.1 = (foldAll x'.1 (keccakSlotWeights (P + 4) first 1 1)).headD [] ∧
          Doomed C (fun q ↦ x'.2.2 = Fo (P + 4) (qk q) inst segment lanesPt x'.1 ∧
            (ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧ R q)) h)
        (x.1, (foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD [], x.2)).mono
        (fun _ hd ↦ ⟨hd.1, rfl, by simpa using hd.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
        le_rfl).bind' fun x ↦
    if hx : x.1.length = 6 ∧
        x.2.1 = (foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD [] then
      ((doomRead (T := 0) hst _ h0).mono (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl
        le_rfl).bind' fun word ↦
      (Spec.require
        (Pre := Doomed C (fun q ↦ x.2.2 = Fo (P + 4) (qk q) inst segment lanesPt x.1 ∧
            (ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧ R q)))
        (Post := fun _ h ↦ Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧
          ((∀ c ∈ [(⟨qkeccak, inst ++ x.1, word⟩ : ColumnClaim)],
            colTrue (P + 4) (qk q) c) ∧ R q)) h)
        fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
          rw [hx.2] at hcheck
          exact final_out P (qk q) hi committed hx.1 word _ (hcol _ (List.mem_singleton_self _))
            hcheck, hct, hR⟩).bind' fun _ ↦
      (inputSpec hst hcard _ qk P claim hc _ hT h2).mono (fun _ h' ↦ h')
        (fun res h' (hr : res.1 = _ ∧ _) ↦ Doomed.mono hr.2 fun q ⟨hcol, hsl, hR⟩ ↦
          ⟨hsl, by rw [← hr.1]; exact hcol, hR⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hx ⟨hd.1, hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## The start -/

/-- The escape bound of the `i`-th of `n` zero-test coordinates (`1` past them, never used). -/
noncomputable def ztE (n i : ℕ) : ℝ≥0∞ := if i < n then errE 1 else 1

omit [Finite β] in
theorem zt_escape (δ : β → ℕ → E) (R : β → Prop) (pre : List E) {n : ℕ}
    (hpre : pre.length + n = 6) (acc : List E) (q : β)
    (hq : ¬ (ZeroOn (δ q) (pre ++ acc) 6 ∧ R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (pre ++ (acc ++ [c])) 6 ∧ R q)) ≤ ztE n acc.length := by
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

theorem lead_eq (L₀ : ℕ) :
    (∑ i ∈ range 1, (L₀ : ℝ≥0∞) * ztE 6 (0 + i)) +
        ((∑ i ∈ range 5, (L₀ : ℝ≥0∞) * ztE 5 (0 + i)) + 0) = (L₀ : ℝ≥0∞) * errE 6 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ztE, errE]
  norm_num
  ring

open Classical in
/-- **The Keccak reduction** (`verify_keccak`, `keccak.rs`), round by round: from
doom of "the output-lane claims (against the committed middle state) and the middle state's
claims hold at `inst`" to doom of "the column claims and the `64` slice claims it leaves hold".
Lead `L₀·6/|E|` (the segment and lane challenges); every other group's lead is at most
`L₀·46/|E| ≤ εmax`; the follower's lead `T` after the slices. -/
noncomputable def gkrSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {inst output : List E} (hi : inst.length = P + 4)
    (ho : output.length = 25) (hT : T ≤ εmax) (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax) :
    Spec (verifyKeccak (P + 4) inst output)
      (Doomed C (fun q ↦ outClaimsTrueMid (P + 4) (qk q) inst output ∧
        midAgree (P + 4) (qk q) inst ∧ R q))
      (KeccakPost qk R P C) εmax ((L₀ : ℝ≥0∞) * errE 6) T :=
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  let δ := fun q ↦ startDelta (P + 4) (qk q) inst output
  Spec.congr (verifyKeccak_eq (P + 4) inst output).symm <|
  Spec.congr (by rw [gkrProg, keccakSegmentBits_eq]; rfl) <|
  ((doomSampleN (εmax := εmax) hst hcard (fun acc q ↦ ZeroOn (δ q) ([] ++ acc) 6 ∧ R q)
    (ztE 6) (fun acc q hq ↦ zt_escape δ R [] (by simp) acc q hq) 1 []).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOn (P + 4) (qk q) inst output (by simpa using hz)
      exact ⟨h1, h2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (lead_eq L₀)) le_rfl).bind' fun segment ↦
  if hs : segment.length = 1 then
    ((doomSampleN (εmax := εmax) hst hcard (fun acc q ↦ ZeroOn (δ q) (segment ++ acc) 6 ∧ R q)
      (ztE 5) (fun acc q hq ↦ zt_escape δ R segment (by rw [hs]) acc q hq) 5 []).mono
      (fun _ (hd : segment.length = 1 ∧ _) ↦ by simpa using hd.2) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl).bind' fun lanesPt ↦
    if hl : lanesPt.length = 5 then
      (Spec.readE (Pre := fun h ↦ lanesPt.length = 5 ∧
          Doomed C (fun q ↦ ZeroOn (δ q) (segment ++ ([] ++ lanesPt)) 6 ∧ R q) h)
        (Post := fun c h ↦ Doomed C (AliveC qk R P inst segment lanesPt output c) h)
        (fun h₀ c hd ↦ (Doomed.append hst rfl).mpr (Doomed.mono hd.2 fun q ⟨htrue, hopen, hR⟩ ↦
          ⟨by
            rw [List.nil_append]
            exact zeroOn_of_first (P + 4) P rfl (qk q) hi hs hl ho c hopen htrue, hR⟩))
        h0).bind' fun committed ↦
      midSpec hst hcard R qk P output hi hs hl committed hT h46 h3
    else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end
end LeanVM.Protocol.KeccakGkr

end
