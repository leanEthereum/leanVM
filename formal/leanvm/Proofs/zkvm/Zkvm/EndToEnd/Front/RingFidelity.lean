/-
  Zkvm.EndToEnd.Front.RingFidelity

  The program's ring-switching claim on `q_keccak` paired with a stack, given where the layout
  places `q_keccak`: it holds exactly at the target's honest value under the drawn map.

  The verifier program's ring switching specified in the doom calculus: from the Keccak
  reduction's 64 bit-slice claims to the switched claim, its sixteen challenges one group.
-/

module

public import Zkvm.EndToEnd.Front.KeccakLayout
import Zkvm.EndToEnd.Complete.Gkr
public import Pcs.Ring.Reduction
public import Zkvm.Piop.Keccak.Multilinear
public import Zkvm.Piop.Keccak.Linear
import Zkvm.EndToEnd.Front.LayoutStack
import Snark.Gadgets.LayoutArith
import Iop.Verifier.Tables
public import Pcs.RingVerifier
public import Snark.Compiler.Ood
import Iop.RoundByRound.Prob
public import Iop.RoundByRound.SpecRules.Leaves

/-!
# Ring switching as a specification

`ringSwitch point s` (`crates/verifier/src/ring_switch.rs`; Annex A) grinds
`batchGrindingBits = 13` bits, draws sixteen challenges `f_0..f_7, g_0..g_7`, and returns the
target `Σ_i x^i Φ(s_i)` and the weight of `Φ(eq(point, ·))`, `Φ = frobPhi 8 f g`
(`Ring.ringSwitch_eq`). The stacked opening's batching challenge `λ` is drawn right after, under
the same grind: the sixteen and `λ` are one group.

The bound of Annex A §A.4 holds for the sixteen jointly, not challenge by challenge (`f` is drawn
before `g`, and a single challenge can cancel a nonzero family's first pairing): slice claims
`s ≠ ẑ` meet the honest value at a fraction `2/|E|` of the challenge lists
(`Ring.ringBad_ratio_le`). So the phase is one `Spec.ofNoMove` over the sixteen, after the grind
(`Spec.grindPos`), with lead `L₀ · 2/|E|` plus the follower's (the opening's `λ`).

The specification is stated for a set `S` of candidates (the assembly passes the stack word's
candidates left by the OOD sample, `oodCands`, at most one), a predicate `G` of the claims they
must also meet, each candidate's true slices `z q`, and a reading `RC` of the returned ring claim
on a candidate, assumed to hold only at a bad challenge list (`RingClaimBad`; for the verifier's
claim on the stack, `Front.ringClaim_holds_iff`):

* `RingPre`: no candidate meets `G` with true slices equal to the claims;
* `RingPost`: no candidate meets `G` and the ring claim;
* `escRet_ring_le`: the group escapes with probability at most `L₀ · 2/|E|`;
* `ringSpec`: the phase.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Compile Pcs.Ring Iop Iop.VerifierProgram Common Common.Parameters _root_.Pcs
open scoped ENNReal

@[expose] public section

section Ring

variable {β : Type} (S : Set β) (G : β → Prop) (z : β → Fin 64 → E) (sv : Fin 64 → E)
  (RC : E × (List E → E) → β → Prop)

/-- What `ringSwitch point (List.ofFn sv)` returns at the challenge list `ch`. -/
def ringResult (point : List E) (sv : Fin 64 → E) (ch : List E) : E × (List E → E) :=
  (ringTarget (List.ofFn sv) (ch.take 8) (ch.drop 8),
    fun r' ↦ Verifier.ringWeight point r' (ringCoefficients (ch.take 8) (ch.drop 8)))

/-- The ring switch is the grind, then the challenges and the result. -/
theorem ringSwitch_eq_result (point : List E) (sv : Fin 64 → E) :
    Verifier.ringSwitch point (List.ofFn sv) =
      (grindProofOfWork Pcs.Parameters.Whir.batchGrindingBits).bind fun _ ↦
        (sampleChallenges 16).bind fun ch ↦ ret (ringResult point sv ch) :=
  ringSwitch_eq point _

/-- The reading of the ring claim holds only at bad challenge lists. -/
def RingClaimBad (point : List E) : Prop :=
  ∀ q ch, ch.length = 16 → RC (ringResult point sv ch) q → RingBad (List.ofFn sv) (z q) ch

/-- **Ring switching's precondition**: no candidate meets `G` with its true slices equal to the
claimed ones. -/
def RingPre (_ : List Ev) : Prop := ∀ q ∈ S, ¬ (G q ∧ z q = sv)

/-- **Ring switching's postcondition**: no candidate meets `G` and the returned ring claim. -/
def RingPost (r : E × (List E → E)) (_ : List Ev) : Prop := ∀ q ∈ S, ¬ (G q ∧ RC r q)

open Classical in
/-- **The group's escape**: from `RingPre`, the sixteen challenges reach `RingPost`'s failure with
probability at most `L₀ · 2/|E|`, a union over the candidates of `Ring.ringBad_ratio_le`. -/
theorem escRet_ring_le {point : List E} (hRC : RingClaimBad z sv RC point) (hS : S.Finite)
    {L₀ : ℕ} (hL : S.ncard ≤ L₀) (h₀ : List Ev) (hpre : RingPre S G z sv h₀) :
    escRet (RingPost S G RC) h₀ [] ((sampleChallenges 16).bind fun ch ↦ ret (ringResult point sv ch))
      ≤ L₀ * (2 / Fintype.card E) := by
  unfold escRet
  rw [Iop.retExp_bind]
  have hret : (fun (ch : List E) (h : List Ev) ↦ retExp (fun a h ↦ if RingPost S G RC a h then
      (0 : ℝ≥0∞) else 1) h [] (ret (ringResult point sv ch))) =
      fun ch _ ↦ if RingPost S G RC (ringResult point sv ch) [] then 0 else 1 := by
    funext ch h
    simp [retExp, RingPost]
  rw [hret, Iop.retExp_sampleN]
  set T := hS.toFinset
  -- The bad event is covered by the candidates' bad events.
  have hcover : ∀ f : Fin 16 → E,
      (if RingPost S G RC (ringResult point sv (List.ofFn f)) [] then 0 else 1 : ℝ≥0∞) ≤
        ∑ q ∈ T, (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then 1 else 0) := by
    intro f
    split_ifs with hp
    · exact zero_le
    · simp only [RingPost, not_forall, not_not, exists_prop] at hp
      obtain ⟨q, hq, hG, hr⟩ := hp
      have hz : z q ≠ sv := fun h ↦ hpre q hq ⟨hG, h⟩
      have hb := hRC q (List.ofFn f) (List.length_ofFn) hr
      refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦
        (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then (1 : ℝ≥0∞) else 0))
        (fun _ _ ↦ zero_le) (hS.mem_toFinset.2 hq))
      split_ifs with h
      · exact le_rfl
      · exact absurd ⟨hb, hz⟩ h
  calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 16 * ∑ f : Fin 16 → E, _
      ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 16 * ∑ f : Fin 16 → E, ∑ q ∈ T,
          (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then (1 : ℝ≥0∞) else 0) := by
        gcongr with f; exact hcover f
    _ = ∑ q ∈ T, (Fintype.card E : ℝ≥0∞)⁻¹ ^ 16 * ∑ f : Fin 16 → E,
          (if RingBad (List.ofFn sv) (z q) (List.ofFn f) ∧ z q ≠ sv then (1 : ℝ≥0∞) else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _q ∈ T, 2 / (Fintype.card E : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        by_cases hz : z q = sv
        · simp [hz]
        · have hz' : sv ≠ z q := Ne.symm hz
          simpa [hz] using ringBad_ratio_le hz'
    _ = T.card * (2 / Fintype.card E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * (2 / Fintype.card E) := by
        gcongr
        rw [← Set.ncard_eq_toFinset_card S hS]
        exact_mod_cast hL

variable {εmax T : ℝ≥0∞}

/-- **Ring switching's specification**: from `RingPre` to `RingPost`, the grind's boundary
discounting the group's escape `L₀ · 2/|E|` and the follower's lead `T` (the opening's `λ`).
Lead `0`. -/
noncomputable def ringSpec {point : List E} (hRC : RingClaimBad z sv RC point) (hS : S.Finite)
    {L₀ : ℕ} (hL : S.ncard ≤ L₀) (he : (L₀ : ℝ≥0∞) * (2 / Fintype.card E) < 1)
    (hε : (2 : ℝ≥0∞)⁻¹ ^ Pcs.Parameters.Whir.batchGrindingBits * (L₀ * (2 / Fintype.card E) + T) ≤ εmax) :
    Spec (Verifier.ringSwitch point (List.ofFn sv)) (RingPre S G z sv) (RingPost S G RC) εmax 0 T :=
  Spec.congr (ringSwitch_eq_result point sv).symm <|
    (Spec.grindPos (Post := fun _ h ↦ RingPre S G z sv h) (by decide) (fun _ h ↦ h) hε).bind
      fun _ ↦ Spec.ofNoMove (((Snark.samplesOnly_sampleN 16).bind fun _ ↦ Snark.SamplesOnly.ret _).noMove) he
        fun h₀ hpre ↦ escRet_ring_le S G z sv RC hRC hS hL h₀ hpre

end Ring

end
end LeanVM.Protocol.EndToEnd.Front

/-!
# The ring claim on the stack

The program's claim on the stack (`ringSwitchClaim`, `crates/verifier/src/lib.rs` at
leanVM) with the weight `ring_weight` of the drawn map (`ring_switch.rs`); the map,
its coefficients and target are `RingMap`'s (`Ring.ringSwitch_eq`), and the claim on a column of
words is pcs's (`Pcs.RingClaimHolds`, `Pcs/Ring/Reduction.lean`):

* `sliceExt`: the extension of bit slice `i` of `q_keccak`'s words, with the Keccak GKR's equality
  weights, pcs's `bitSliceExt` at a point of `h + 6` coordinates (`sliceExt_eq_bitSliceExt`);
* `pair_ringSwitchClaim`: where the layout places `q_keccak` on an aligned block of `2^(h + 6)`
  cells (`RingLayoutHyp`), a claim with the placement's selector paired with a stack is the
  weight paired with the block; so (`ringSwitchClaim_holds_iff`) the stack's ring claim is pcs's
  weighted claim on the block, and (`pair_ringClaim`, `Ring.sum_ringWeight_mul`) at the drawn map
  it is `Σ_i x^i Φ(ẑ_i(point))`;
* `ringClaim_holds_iff`: the claim holds exactly when the target is that honest value;
* `ringLayoutHyp_verifierLayout`: the verifier's layout places `q_keccak` so.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open Pcs.Ring

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop Pcs.Verifier Pcs.Ring LeanVM.Protocol.KeccakGkr
  Pcs Snark.Gadgets Common.Parameters
open LeanVM.Semantics LeanVM.Protocol.LeanIsa

@[expose] public section

/-! ## The equality weights -/

/-- The Frobenius of an equality weight raises the point. -/
theorem eqAt_frob (k : ℕ) : ∀ (pt : List E) (w : ℕ),
    eqAt pt w ^ 2 ^ k = eqAt (pt.map (· ^ 2 ^ k)) w
  | [], _ => by simp
  | r :: rs, w => by
    rw [List.map_cons, eqAt_cons, eqAt_cons, mul_pow, eqAt_frob k rs]
    split_ifs
    · rfl
    · rw [ring_frob_add, one_pow]

/-! ## Slices -/

/-- Bit slice `i` of a word column, extended at `pt` over `2^(h + 6)` words. -/
def sliceExt (h : ℕ) (col : ℕ → K) (pt : List E) (i : ℕ) : E :=
  ∑ n ∈ Finset.range (2 ^ (h + 6)), eqAt pt n * bitE ((col n).toBitVec.getLsbD i)

/-! ## The layout -/

/-- Word `n` of the block of a stack at `off`. -/
def qkAt {μ : ℕ} (off : ℕ) (q : Column μ) (n : ℕ) : K := q.values.toArray.getD (off + n) 0

/-- `q_keccak`'s words on a stack of the layout are the block's at its placement. -/
theorem qkOf_eq_qkAt (layout : Verifier.Layout) (q : Column layout.stackLog) :
    qkOf layout q = qkAt (layout.placement qkeccak).index q := rfl

/-- **What ring switching needs of the layout**: `q_keccak` is placed on `h + 6` variables, at an
offset aligned to its size, inside the stack. -/
structure RingLayoutHyp (layout : Verifier.Layout) (h off : ℕ) : Prop where
  /-- `q_keccak`'s placement: `h + 6` variables at `off`. -/
  placement : layout.placement qkeccak = { variableCount := h + 6, index := off }
  /-- The offset is aligned to the block's size. -/
  aligned : 2 ^ (h + 6) ∣ off
  /-- The block lies inside the stack. -/
  fits : off + 2 ^ (h + 6) ≤ 2 ^ layout.stackLog

/-- `eq_eval` against a cube point on as many coordinates is the equality weight `eqAt`. -/
theorem eqEval_boolPoint_eqAt : ∀ (p : List E) (y : ℕ), eqEval p (boolPoint p.length y) = eqAt p y
  | [], _ => by simp [eqEval, boolPoint]
  | r :: p, y => by
    rw [List.length_cons, Iop.boolPoint_succ, Iop.eqEval_cons,
      eqEval_boolPoint_eqAt p, eqAt_cons]
    congr 1
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · simp [hy]
    · simp only [hy, decide_true, ↓reduceIte]
      linear_combination CharTwo.add_self_eq_zero (1 : E)

/-- **The Keccak GKR's slice extension is pcs's** at a point of `h + 6` coordinates. -/
theorem sliceExt_eq_bitSliceExt {h : ℕ} {pt : List E} (hpt : pt.length = h + 6) (col : ℕ → K)
    (i : ℕ) : sliceExt h col pt i = bitSliceExt h col pt i := by
  unfold sliceExt bitSliceExt
  rw [← hpt]
  simp only [eqEval_boolPoint_eqAt, bitE]

/-- **An aligned placement's weight at a cube point**: the indicator of the block times the
weight at the offset inside it. -/
theorem eqAbove_mul_boolPoint {v off μ x : ℕ} (hfit : off + 2 ^ v ≤ 2 ^ μ) (hx : x < 2 ^ μ)
    (W : List E → E) :
    ({ variableCount := v, index := off } : Placement).eqAbove (boolPoint μ x) *
        W ((boolPoint μ x).take v) =
      if x / 2 ^ v = off / 2 ^ v then W (boolPoint v (x % 2 ^ v)) else 0 := by
  have hv : v ≤ μ := by
    have : 2 ^ v ≤ 2 ^ μ := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hpow : 2 ^ μ = 2 ^ v * 2 ^ (μ - v) := by rw [← pow_add, Nat.add_sub_cancel' hv]
  have hoff : off / 2 ^ v < 2 ^ (μ - v) :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; have := Nat.two_pow_pos v; omega)
  have hxv : x / 2 ^ v < 2 ^ (μ - v) := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx)
  simp only [Placement.eqAbove, Snark.length_boolPoint, selectorPoint_eq_boolPoint,
    Nat.shiftRight_eq_div_pow, drop_boolPoint]
  rw [Snark.Piop.eqEval_boolPoint_boolPoint _ _ _ hoff hxv, take_boolPoint μ v x hv, boolPoint_mod]
  by_cases h : x / 2 ^ v = off / 2 ^ v
  · simp [h]
  · simp [h, Ne.symm h]

/-- **A sum over the stack weighted by an aligned placement** is the sum over the block. -/
theorem sum_placed {v off μ : ℕ} (hal : 2 ^ v ∣ off) (hfit : off + 2 ^ v ≤ 2 ^ μ)
    (W : List E → E) (q : Column μ) :
    ∑ x : Fin (2 ^ μ), ({ variableCount := v, index := off } : Placement).eqAbove (boolPoint μ x) *
        W ((boolPoint μ x).take v) * ofK (q.values.getD x 0) =
      ∑ n ∈ Finset.range (2 ^ v), W (boolPoint v n) * ofK (qkAt off q n) := by
  obtain ⟨t, rfl⟩ := hal
  have hpos := Nat.two_pow_pos v
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ ({ variableCount := v, index := 2 ^ v * t } :
      Placement).eqAbove
    (boolPoint μ x) * W ((boolPoint μ x).take v) * ofK (q.values.getD x 0))]
  have hsub : Finset.Ico (2 ^ v * t) (2 ^ v * t + 2 ^ v) ⊆ Finset.range (2 ^ μ) := fun x hx ↦ by
    simp only [Finset.mem_Ico] at hx
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub fun x hx hn ↦ ?_, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    rw [eqAbove_mul_boolPoint hfit (by omega) W,
      Nat.mul_add_div hpos, Nat.div_eq_of_lt hn', add_zero, Nat.mul_div_cancel_left _ hpos]
    simp only [↓reduceIte]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn', qkAt]
    rfl
  · have hx := Finset.mem_range.mp hx
    rw [eqAbove_mul_boolPoint hfit hx W, Nat.mul_div_cancel_left _ hpos]
    suffices hne : x / 2 ^ v ≠ t by simp [hne]
    intro he
    refine hn (Finset.mem_Ico.mpr ⟨?_, ?_⟩)
    · rw [← he]; exact Nat.mul_div_le x _
    · have := Nat.lt_mul_div_succ x hpos
      rw [he, mul_add, mul_one] at this
      exact this

/-! ## The ring claim on the stack -/

/-- **A claim on `q_keccak`'s block paired with a stack** (any stack size `μ` the block fits in):
with `q_keccak` placed on `h + 6` variables at an aligned `off`, the pairing of a claim with the
placement's selector is the weight paired with the block. -/
theorem pair_ringSwitchClaim {layout : Verifier.Layout} {h off μ : ℕ}
    (hpl : layout.placement qkeccak = { variableCount := h + 6, index := off })
    (hal : 2 ^ (h + 6) ∣ off) (hfit : off + 2 ^ (h + 6) ≤ 2 ^ μ) (q : Column μ) (target : E)
    (W : List E → E) :
    ∑ x : Fin (2 ^ μ), (ringSwitchClaim layout target W).1 (boolPoint μ x) *
        ofK (q.values.getD x 0) =
      ∑ n ∈ Finset.range (2 ^ (h + 6)), W (boolPoint (h + 6) n) * ofK (qkAt off q n) := by
  simp only [ringSwitchClaim, hpl]
  exact sum_placed hal hfit W q

/-- **The stack's ring claim is pcs's weighted claim on the block**: with `q_keccak` placed on
`h + 6` variables at an aligned `off`, the program's claim holds of a stack iff the weighted claim
holds of `q_keccak`'s words. -/
theorem ringSwitchClaim_holds_iff {layout : Verifier.Layout} {h off μ : ℕ}
    (hpl : layout.placement qkeccak = { variableCount := h + 6, index := off })
    (hal : 2 ^ (h + 6) ∣ off) (hfit : off + 2 ^ (h + 6) ≤ 2 ^ μ) (q : Column μ)
    (y : E × (List E → E)) :
    StackClaim.Holds μ (ringSwitchClaim layout y.1 y.2) q ↔ RingClaimHolds h y (qkAt off q) := by
  unfold StackClaim.Holds RingClaimHolds
  rw [pair_ringSwitchClaim hpl hal hfit]
  exact Iff.rfl

/-- **The ring claim paired with a stack**: at the drawn map `Φ = frobPhi 8 f g`, the pairing of
the program's ring claim is `Σ_i x^i Φ(ẑ_i(point))`. -/
theorem pair_ringClaim {layout : Verifier.Layout} {h off μ : ℕ}
    (hpl : layout.placement qkeccak = { variableCount := h + 6, index := off })
    (hal : 2 ^ (h + 6) ∣ off) (hfit : off + 2 ^ (h + 6) ≤ 2 ^ μ) (q : Column μ) {pt : List E}
    (hpt : pt.length = h + 6) (f g : Fin 8 → E) (target : E) :
    ∑ x : Fin (2 ^ μ), (ringSwitchClaim layout target
        fun rPrime ↦ ringWeight pt rPrime (Ring.ringCoefficients (List.ofFn f) (List.ofFn g))).1
          (boolPoint μ x) * ofK (q.values.getD x 0) =
      ∑ i : Fin 64, ringW i * frobPhi 8 f g (sliceExt h (qkAt off q) pt i) := by
  rw [pair_ringSwitchClaim hpl hal hfit, Ring.sum_ringWeight_mul]
  simp only [sliceExt_eq_bitSliceExt hpt]

/-- **The ring claim holds exactly at the target's honest value**: the program's claim at the
drawn map holds of a stack iff the target is `Σ_i x^i Φ(ẑ_i(point))`. -/
theorem ringClaim_holds_iff {layout : Verifier.Layout} {h off μ : ℕ}
    (hpl : layout.placement qkeccak = { variableCount := h + 6, index := off })
    (hal : 2 ^ (h + 6) ∣ off) (hfit : off + 2 ^ (h + 6) ≤ 2 ^ μ) (q : Column μ) {pt : List E}
    (hpt : pt.length = h + 6) (f g : Fin 8 → E) (target : E) :
    StackClaim.Holds μ (ringSwitchClaim layout target
        fun rPrime ↦ ringWeight pt rPrime (Ring.ringCoefficients (List.ofFn f) (List.ofFn g))) q ↔
      target = ∑ i : Fin 64, ringW i * frobPhi 8 f g (sliceExt h (qkAt off q) pt i) := by
  unfold StackClaim.Holds
  rw [pair_ringClaim hpl hal hfit q hpt f g, eq_comm]
  rfl

/-! ## The verifier's layout -/

/-- **The verifier's layout places `q_keccak` as ring switching needs**: on `τ_KECCAK + 6`
variables at its block's offset, aligned and inside the stack. -/
theorem ringLayoutHyp_verifierLayout (prog : LeanIsaProgram) (s : Sizes) :
    RingLayoutHyp (verifierLayout prog s) (s.τ 5) ((blocks prog s).offset (keccakBlock prog s)) where
  placement := placement_qkeccak prog s
  aligned := by
    have h := (blocks prog s).pow_size_dvd_offset (keccakBlock prog s)
    rwa [size_keccakBlock] at h
  fits := by
    have h1 := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
    have h2 := blocks_fits prog s
    rw [size_keccakBlock] at h1
    rw [stackLog_verifierLayout]
    omega

end
end LeanVM.Protocol.EndToEnd.Front
