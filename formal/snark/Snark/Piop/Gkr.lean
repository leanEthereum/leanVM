/-
  Snark.Piop.Gkr

  The grand-product GKR over `n` trees as a claim reduction: the verifier program (radix-two then
  radix-four layer steps, every step drawing its combiner first), from the trees' claimed roots to
  their leaves' extensions at a point, and its input and output relations.
-/

module

public import Snark.Piop.Sumcheck
public import Snark.Bridges.ToArkLib.GrandProduct

/-!
# The grand-product GKR as a claim reduction

`n` product trees of `2 ^ μ` leaves each. The statement is public data `w` and one claimed root
per tree; the reduced statement is the data, a point `ζ` of `μ` coordinates and one value per tree.
The leaves are tables computed from the data and the oracle (`leaves w o`); so are the *riders*
(`riders w o`), tables on at most `μ` variables each, for a protocol that reuses `ζ` as a zerocheck
point (`Snark.Bridges.ToArkLib.GrandProduct`).

* **The program** (`gkrReduction W n μ`): the walk `gkrLayers n μ` from the roots, one level first
  when `μ` is odd and two at a time after (radix at most four). A step of `step` levels
  (`gkrStep`) grinds for the trees' batch, draws the combiner `λ`, runs the equality-mode sumcheck
  of the batched layer identity against the point (`Iop.sumcheck`, degree `2 ^ step` per round),
  reads every tree's `2 ^ step` children (`readChildren`), checks their batched products against
  the sumcheck's final claim, grinds for the children's degree (doubled on the `last` step), and
  draws the `step` combination challenges `y`; the new point is `y ++ x` and each tree's new value
  is its children's extension at `y`.
* **The relations**: `GkrIn` (every rider table is zero, and every root is its tree's product) and
  `GkrOut` (every value is its tree's leaves' extension at the point, and every rider's extension
  vanishes at the point's low coordinates). Soundness is `Snark.Piop.gkrReduction_sound`
  (`Snark/Piop/GkrSound.lean`), completeness `Snark.Piop.gkrReduction_complete`
  (`Snark/Piop/GkrComplete.lean`).

The deployed verifier's walk (`verify_gkr_grand_products`, `crates/verifier/src/bus.rs`;
`LeanVM.Protocol.Verifier.verifyGkrGrandProducts`) is this walk at `n = 3` after reading the push
and pull trees' shared root and the count tree's root.
-/

namespace Snark.Piop

open Common.Parameters Common.Transcript Iop Snark.Gadgets Common.Grinding
open CompPoly CMlPolynomialEval

@[expose] public section

/-! ## The program -/

/-- The state of the GKR walk: the trees' values at `point`. -/
structure GkrState where
  /-- The trees' values. -/
  values : List E
  /-- The point they are at. -/
  point : List E

/-- Read `n` lists of `k` scalars each, in order. -/
def readChildren (k : ℕ) : ℕ → VerifierProgram (List (List E))
  | 0 => return []
  | n + 1 => do
    let c ← VerifierProgram.readScalars k
    let cs ← readChildren k n
    return c :: cs

/-- One step of `step` levels of the walk over `n` trees: a grind for the trees' batch and the
combiner, the sumcheck, every tree's children and their check, then a grind for the children's
degree `step` in `y`, doubled on the `last` step, and the combination challenges `y`. -/
def gkrStep (n step : ℕ) (last : Bool) (state : GkrState) : VerifierProgram GkrState := do
  VerifierProgram.grindProofOfWork (grindingBits (n - 1))
  let combiner ← VerifierProgram.sampleChallenge
  let claim := polyEval state.values combiner
  let (x, claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let children ← readChildren (2 ^ step) n
  let products := children.map prodE
  VerifierProgram.require (claim = polyEval products combiner)
  VerifierProgram.grindProofOfWork (grindingBits (if last then 2 * step else step))
  let y ← VerifierProgram.sampleChallenges step
  let values := children.map (multilinearEval · y)
  return ⟨values, y ++ x⟩

/-- The walk over `n` trees down the remaining depth: one level when it is odd, two otherwise; the
step that ends the walk is the last. -/
def gkrLayers (n : ℕ) : ℕ → GkrState → VerifierProgram GkrState
  | 0, s => return s
  | 1, s => do
    let s ← gkrStep n 1 true s
    gkrLayers n 0 s
  | r + 2, s =>
    if r % 2 = 1 then do
      let s ← gkrStep n 1 false s
      gkrLayers n (r + 1) s
    else do
      let s ← gkrStep n 2 (r = 0) s
      gkrLayers n r s

/-! ## Scalar-only, proofs of work bounded -/

/-- More numerators, no fewer bits. -/
theorem grindingBits_mono {a b : ℕ} (h : a ≤ b) : grindingBits a ≤ grindingBits b := by
  unfold grindingBits
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.sub_le_sub_right (Nat.zero_le _) _
  · omega
  · have : Nat.log2 (a - 1) ≤ Nat.log2 (b - 1) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    omega

/-- A proof of work for a numerator up to `2 ^ 64` has at most `64` bits. -/
theorem grindingBits_le_64 {N : ℕ} (hN : N ≤ 2 ^ 64) : grindingBits N ≤ 64 := by
  unfold grindingBits
  split_ifs with h
  · omega
  · have : Nat.log2 (N - 1) < 64 := (Nat.log2_lt (by omega)).2 (by omega)
    omega

namespace ScalarLe

variable {B : ℕ}

theorem sampleChallenges : ∀ k, ScalarLe B (VerifierProgram.sampleChallenges k)
  | 0 => .ret _
  | k + 1 => (ScalarLe.sample fun c ↦ .ret c).bind fun _ ↦ (sampleChallenges k).bind fun _ ↦ .ret _

theorem require (c : Prop) [Decidable c] : ScalarLe B (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split_ifs
  exacts [.ret _, .fail]

/-- A round polynomial of `count` coefficients in either mode, its grind within `B` bits. -/
theorem sumcheckRoundPoly {count : ℕ} (hc : grindingBits count ≤ B) (claim : E) :
    ∀ eq, ScalarLe B (Iop.sumcheckRoundPoly count claim eq)
  | none => (ScalarLe.read fun x ↦ .ret x).bind fun _ ↦ (readScalars _).bind fun _ ↦
      (grindProofOfWork ((grindingBits_mono (Nat.sub_le _ _)).trans hc)).bind fun _ ↦ .ret _
  | some _ => (readScalars _).bind fun _ ↦
      (grindProofOfWork ((grindingBits_mono (show count - 1 + 1 ≤ max count 1 by omega)).trans
        (by
          rcases Nat.eq_zero_or_pos count with h | h
          · subst h
            exact (show grindingBits 1 = 0 by decide) ▸ Nat.zero_le _
          · rwa [Nat.max_eq_left h]))).bind fun _ ↦ .ret _

/-- The sumcheck rounds of `count` coefficients in any modes, their grinds within `B` bits. -/
theorem sumcheckModes {count : ℕ} (hc : grindingBits count ≤ B) :
    ∀ eqs (claim : E), ScalarLe B (Iop.sumcheck claim count eqs)
  | [], _ => .ret _
  | eq :: eqs, claim => (sumcheckRoundPoly hc claim eq).bind fun _ ↦
      (ScalarLe.sample fun c ↦ .ret c).bind fun _ ↦ (sumcheckModes hc eqs _).bind fun _ ↦ .ret _

theorem readChildren (k : ℕ) : ∀ n, ScalarLe B (Snark.Piop.readChildren k n)
  | 0 => .ret _
  | n + 1 => (readScalars k).bind fun _ ↦ (readChildren k n).bind fun _ ↦ .ret _

/-- A step of radix at most four: every proof of work but the trees' batch is of zero bits. -/
theorem gkrStep {n step : ℕ} (hn : grindingBits (n - 1) ≤ B) (hs : step ≤ 2) (last : Bool)
    (s : GkrState) : ScalarLe B (Snark.Piop.gkrStep n step last s) :=
  (grindProofOfWork hn).bind fun _ ↦ (ScalarLe.sample fun c ↦ .ret c).bind fun _ ↦
    (sumcheckModes ((grindingBits_mono (show 2 ^ step + 1 ≤ 5 by
      have : 2 ^ step ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
      omega)).trans ((show grindingBits 5 = 0 by decide) ▸ Nat.zero_le _)) _ _).bind
      fun ⟨_, _⟩ ↦ (readChildren _ _).bind fun _ ↦ (require _).bind fun _ ↦
        (grindProofOfWork ((grindingBits_mono (show (if last then 2 * step else step) ≤ 4 by
          split <;> omega)).trans ((show grindingBits 4 = 0 by decide) ▸ Nat.zero_le _))).bind
          fun _ ↦ (sampleChallenges _).bind fun _ ↦ .ret _

theorem gkrLayers {n : ℕ} (hn : grindingBits (n - 1) ≤ B) :
    ∀ r s, ScalarLe B (Snark.Piop.gkrLayers n r s)
  | 0, _ => .ret _
  | 1, s => (gkrStep hn (by norm_num) _ s).bind fun _ ↦ gkrLayers hn 0 _
  | r + 2, s => by
    unfold Snark.Piop.gkrLayers
    split_ifs
    · exact (gkrStep hn (by norm_num) _ s).bind fun _ ↦ gkrLayers hn (r + 1) _
    · exact (gkrStep hn le_rfl _ s).bind fun _ ↦ gkrLayers hn r _

end ScalarLe

/-! ## The reduction -/

/-- **The grand-product GKR over `n` trees of depth `μ`**, as a claim reduction: from public data
and the trees' claimed roots to the data, the walk's point and the trees' values there. -/
def gkrReduction (W : Type) (n μ : ℕ) : ClaimReduction (W × (Fin n → E)) (W × List E × List E) where
  prog x := do
    let s ← gkrLayers n μ ⟨List.ofFn x.2, []⟩
    return (x.1, s.point, s.values)
  scalarOnly _ := ((ScalarLe.gkrLayers le_rfl μ _).bind fun _ ↦ .ret _).scalarOnly

/-! ## The relations -/

variable {W O : Type} {n μ : ℕ}

/-- **The GKR's input relation**: every rider table is zero, and every tree's claimed root is the
product of its leaves. -/
def GkrIn (leaves : W → O → Fin n → CMlPolynomialEval E μ)
    (riders : W → O → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) :
    ClaimRel O (W × (Fin n → E)) :=
  fun x o ↦ (∀ r ∈ riders x.1 o, ∀ i : Fin (2 ^ (r.1 : ℕ)), r.2[i] = 0) ∧
    ∀ t, x.2 t = ∏ i : Fin (2 ^ μ), (leaves x.1 o t)[i]

/-- **The GKR's output relation**: every tree's value is the extension of its leaves at the point,
and every rider's extension vanishes at the point's low coordinates. -/
def GkrOut (leaves : W → O → Fin n → CMlPolynomialEval E μ)
    (riders : W → O → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) :
    ClaimRel O (W × List E × List E) :=
  fun y o ↦ (∀ t, evalMle (leaves y.1 o t) (vecOf μ y.2.1) = y.2.2.getD t 0) ∧
    ∀ r ∈ riders y.1 o, evalMle r.2 (Gkr.lowPoint (vecOf μ y.2.1) r.1) = 0

end
end Snark.Piop
