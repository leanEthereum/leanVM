module

public import LeanVM.Pcs.Weights.Denote
public import LeanVM.Pcs.Ladder
public import LeanVM.Protocol.Whir.Sound.Sumcheck
import LeanVM.Protocol.Whir.Sound.Weights
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two

/-!
# The weight that the verifier's state denotes

The verifier of leanPCS keeps its weight as a `WhirState`: glued claims on the main cells, a list
on the cells after them, and a function of the next `α` for the queries of the last code switch.
This file says which weight table that state stands for, and proves the linear identities of a
level for all data, honest or not.

## The layout

* The message of a level with `ℓ` folds and `d` main variables has the entry of lane `u` in row
  `row` at `Level.messageIndex u row = row 2^ℓ + u`. Its first `2^(ℓ + d)` entries are the main
  cells, entry `t` at the cube point `boolPoint (ℓ + d) t`, lane bits lowest. Entry
  `2^(ℓ + d) + k` is carried cell `k = h 2^ℓ + u`, aux cell `h` of lane `u`.
* A lane has its cells in the weight order `[f | r | s | v]`: `Level.laneWeight W u c` is the
  weight of cell `c` of lane `u` under the weight `W` of the message, zero on the seed and mask
  cells.
* The folded lane `F` is one lane in the weight order, and the next message is `F ++ r_ood`.

## The denotation

* `WhirState.mainWeightAt s x` is the weight of the glued claims at the point `x` of the variables
  left, the value the base case computes (`foldl_glued_eq_mainWeightAt`).
* `WhirState.denote s level t` is the weight of entry `t` of the message of `level`, for a state
  before the rounds of `level` (`WhirState.Before`).
* `WhirState.denoteFolded s level c` is the weight of cell `c` of `F`, for a state after the
  rounds of `level` (`WhirState.After`).

## The identities

* `inputState`, `roundsState`, `switchState` are the states of `verifyWhir`, `sumcheckRounds` and
  `codeSwitch` (`verifyWhir_eq`, `sumcheckRounds_eq`, `codeSwitch_eq`), and they keep the
  invariants (`inputState_before`, `roundsState_after`, `switchState_before`).
* `denote_inputState`, `sum_denote_inputState`: level `0` starts with `Σ_j ε^j eq(point_j, ·)`.
* `denoteFolded_roundsState`: after the rounds the state denotes `ε` times the weight folded at
  `α`, plus `sl_U(α, m)` on the mask cells (ZOOK eq. (12)).
* `denote_switchState`: after a code switch, entry `t` of `F ++ r_ood` weighs
  `W'[t] + λ eq(oodPoint, t) + λ² Σ_q λ^q X_j(x_q)` on `F`, with `j` the coefficient index of
  cell `t`, and `λ β` on the pad. `sum_denote_switchState` is the same on a message:
  `⟨W_(i+1), F ++ r_ood⟩ = ⟨W', F⟩ + λ (⟨eq(oodPoint, ·), F⟩ + ⟨β, r_ood⟩) + λ² Σ_q λ^q P_F(x_q)`.
* `mainWeightAt_eq_multilinearEval`: at the base case the glued claims at `α ++ tail` are the
  multilinear extension at `tail` of the weight on the main cells of `F`.
-/

set_option warningAsError false -- TODO(WP-W): remove with the last `sorry`

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile Finset
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)

/-! ## The levels of a code switch -/

/-- The mask of a level has an even number of cells, at most six: `p_0 = 6` and `p_i = 2`. -/
def Level.MaskOK (level : Level) : Prop := level.maskLen % 2 = 0 ∧ level.maskLen ≤ 6

/-- **What a code switch from `level` to `next` needs of the two levels**: the folds of `next`
leave `d_(i+1) = d_i - ℓ_(i+1)` variables, the carried cells and the pad fill the aux rows of
`next`, and the main cells of `F` have room for the seed and mask coefficients and for the carried
cells. -/
structure Level.Switch (level next : Level) : Prop where
  mainVars_eq : next.fold + next.mainVars = level.mainVars
  carried_eq : level.seedMaskAuxLen + level.padLen = next.auxLen * 2 ^ next.fold
  seedMaskLen_lt : level.seedMaskLen < 2 ^ level.mainVars
  carried_le : level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars

/-- Consecutive levels of a valid shape make a code switch. -/
theorem LadderFacts.switch {shape : Shape} {levels : List Level} (h : LadderFacts shape levels)
    {i : ℕ} {level next : Level} (hlevel : levels[i]? = some level)
    (hnext : levels[i + 1]? = some next) : level.Switch next := by
  sorry

/-- Every level of a valid shape has a mask of six or two cells. -/
theorem LadderFacts.maskOK {shape : Shape} {levels : List Level} (h : LadderFacts shape levels)
    {level : Level} (hlevel : level ∈ levels) : level.MaskOK := by
  sorry

/-! ## The weight of a lane -/

/-- **The weight of cell `c` of lane `u`**, in the weight order, under the weight `W` of the
level's message: the main cells from the rows below `2^(d_i)`, zero on the seed and mask cells,
the aux cells from the rows after. -/
def Level.laneWeight (level : Level) (W : ℕ → E) (u c : ℕ) : E :=
  if c < 2 ^ level.mainVars then W (level.messageIndex u c)
  else if c < 2 ^ level.mainVars + level.seedMaskLen then 0
  else W (level.messageIndex u (c - level.seedMaskLen))

/-- **The mask weight on the cells of a lane**: `maskWeight` with the sum `sum` on the mask cells,
zero on the others. With `sum = Σ_b u_b` it is `sl_U(u, m)` of lane `u`, and with `sum = Σ_b α_b`
it is `sl_U(α, m)` on `F`. -/
def Level.maskCell (level : Level) (sum : E) (c : ℕ) : E :=
  if 2 ^ level.mainVars + level.seedLen ≤ c then
    (maskWeight level.maskLen sum).getD (c - (2 ^ level.mainVars + level.seedLen)) 0
  else 0

/-- The mask weight on `F` is the combination of the mask weights of the lanes. -/
theorem Level.sum_eqKernel_mul_maskCell (level : Level) (hmask : level.MaskOK) (alphas : List E)
    (c : ℕ) :
    ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 *
        level.maskCell (sumE (selectorPoint u alphas.length)) c =
      level.maskCell (sumE alphas) c := by
  sorry

/-! ## The denotation of a state -/

/-- **The weight of the glued claims** at the point `x` of the variables left: each claim reads
the fold challenges since its `foldStart`, then `x`. -/
def WhirState.mainWeightAt (s : WhirState) (x : List E) : E :=
  (s.glued.map fun glued ↦
    glued.scalar * glued.weightAt ((s.alphas ++ x).drop glued.foldStart)).sum

/-- The weight the base case computes from the glued claims is `mainWeightAt` at the tail. -/
theorem foldl_glued_eq_mainWeightAt (s : WhirState) (tail : List E) :
    s.glued.foldl (fun weight glued ↦
      weight + glued.scalar * glued.weightAt ((s.alphas ++ tail).drop glued.foldStart)) 0 =
      s.mainWeightAt tail := by
  sorry

/-- **The weight on the message of `level` that a state denotes before the rounds of `level`**.
Entry `t < 2^(ℓ_i + d_i)` is a main cell and weighs the glued claims at its cube point. Entry
`2^(ℓ_i + d_i) + k` is carried cell `k = h 2^(ℓ_i) + u`, aux cell `h` of lane `u`: it weighs
`auxWeight[k]`, plus entry `h` of `auxQueryWeight` at the cube point of `u`. -/
def WhirState.denote (s : WhirState) (level : Level) (t : ℕ) : E :=
  if t < 2 ^ (level.fold + level.mainVars) then
    s.mainWeightAt (boolPoint (level.fold + level.mainVars) t)
  else
    let k := t - 2 ^ (level.fold + level.mainVars)
    let lane := boolPoint level.fold (k % 2 ^ level.fold)
    s.auxWeight.getD k 0 + match s.auxQueryWeight with
      | some weight => (weight lane (eqKernel lane)).getD (k / 2 ^ level.fold) 0
      | none => 0

/-- **The weight on the folded lane `F` that a state denotes after the rounds of `level`**: cell
`c < 2^(d_i)` weighs the glued claims at its cube point, and cell `2^(d_i) + k` weighs
`auxWeight[k]`. -/
def WhirState.denoteFolded (s : WhirState) (level : Level) (c : ℕ) : E :=
  if c < 2 ^ level.mainVars then s.mainWeightAt (boolPoint level.mainVars c)
  else s.auxWeight.getD (c - 2 ^ level.mainVars) 0

/-- Every glued claim was glued no later than now, and its weight is multiaffine in the variables
left when it was glued, `n` the number of variables of the committed polynomial. -/
def WhirState.GluedOK (n : ℕ) (s : WhirState) : Prop :=
  ∀ glued ∈ s.glued, glued.foldStart ≤ s.alphas.length ∧
    IsMultiaffine (n - glued.foldStart) glued.weightAt

/-- **A state before the rounds of `level`**, on `n` variables: the glued claims are multiaffine,
`ℓ_i + d_i` variables are left, `auxWeight` covers the aux cells, and `auxQueryWeight` at `α` is
the combination of its values at the lanes with the coefficients `eq(α, u)`. -/
structure WhirState.Before (n : ℕ) (level : Level) (s : WhirState) : Prop where
  glued : s.GluedOK n
  vars : s.alphas.length + (level.fold + level.mainVars) = n
  length_auxWeight : s.auxWeight.length = level.auxLen * 2 ^ level.fold
  length_auxQuery : ∀ weight, s.auxQueryWeight = some weight → ∀ alphas : List E,
    alphas.length = level.fold → (weight alphas (eqKernel alphas)).length = level.auxLen
  auxQuery_fold : ∀ weight, s.auxQueryWeight = some weight → ∀ alphas : List E,
    alphas.length = level.fold → ∀ h < level.auxLen,
      (weight alphas (eqKernel alphas)).getD h 0 = ∑ u ∈ range (2 ^ level.fold),
        (eqKernel alphas).getD u 0 *
          (weight (boolPoint level.fold u) (eqKernel (boolPoint level.fold u))).getD h 0

/-- **A state after the rounds of `level`**, on `n` variables: the glued claims are multiaffine,
`d_i` variables are left, and `auxWeight` covers the cells `[r̄ | s̄ | v̄]` of `F`. -/
structure WhirState.After (n : ℕ) (level : Level) (s : WhirState) : Prop where
  glued : s.GluedOK n
  vars : s.alphas.length + level.mainVars = n
  length_auxWeight : s.auxWeight.length = level.seedMaskAuxLen
  auxQuery : s.auxQueryWeight = none

/-- The weight of the glued claims is multiaffine in the variables left. -/
theorem WhirState.isMultiaffine_mainWeightAt {n : ℕ} {s : WhirState} (hs : s.GluedOK n) :
    IsMultiaffine (n - s.alphas.length) s.mainWeightAt := by
  sorry

/-! ## Level `0` -/

/-- **The state of level `0`** at its batching challenge `ε`: the claims `(point, value)` batched
by the powers of `ε`, each glued with the weight `eq(point, ·)` on the words. -/
def inputState (claims : List (List E × E)) (epsilon : E) : WhirState :=
  let scalars := powers epsilon claims.length
  { claim := dot scalars (claims.map (·.2))
    alphas := []
    glued := List.zipWith (fun scalar (point, _) ↦ ⟨scalar, 0, eqEval point⟩) scalars claims
    auxWeight := []
    auxQueryWeight := none }

theorem verifyWhir_eq (levels : List Level) (claims : List (List E × E)) :
    verifyWhir levels claims = whirLevels 0 levels (inputState claims) := rfl

theorem inputState_before {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n)
    (haux : level.auxLen = 0) : (inputState claims epsilon).Before n level := by
  sorry

/-- **The weight of level `0`**: word `t` weighs `Σ_j ε^j eq(point_j, t)`. -/
theorem denote_inputState {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n)
    (t : ℕ) :
    (inputState claims epsilon).denote level t =
      if t < 2 ^ n then
        weightedSum (powers epsilon claims.length) claims fun claim ↦ (eqKernel claim.1).getD t 0
      else 0 := by
  sorry

/-- **The weight of level `0` against the words** is the batch of the values of their
multilinear extension at the points of the claims. -/
theorem sum_denote_inputState {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n)
    (words : List E) (hwords : words.length = 2 ^ n) :
    ∑ t ∈ range (2 ^ n), (inputState claims epsilon).denote level t * words.getD t 0 =
      weightedSum (powers epsilon claims.length) claims fun claim ↦
        multilinearEval words claim.1 := by
  sorry

/-- The claim of level `0` is the batch of the values of the claims. -/
theorem claim_inputState (claims : List (List E × E)) (epsilon : E) :
    (inputState claims epsilon).claim =
      weightedSum (powers epsilon claims.length) claims fun claim ↦ claim.2 := by
  sorry

/-! ## The rounds -/

/-- **The state after the rounds of `level`** from the state `s` before them, with the batching
challenge `ε`, the fold challenges `α` and the claim that the sumcheck leaves. -/
def roundsState (level : Level) (s : WhirState) (epsilon : E) (alphas : List E) (claim : E) :
    WhirState :=
  let lanes := 2 ^ level.fold
  let eqs := eqKernel alphas
  let carried := (List.range level.auxLen).map fun h ↦
    dot eqs ((s.auxWeight.drop (h * lanes)).take lanes)
  let foldedQueryWeight := match s.auxQueryWeight with
    | some auxQueryWeight => auxQueryWeight alphas eqs
    | none => List.replicate level.auxLen 0
  let aux := List.zipWith (· + ·) carried foldedQueryWeight
  { claim := claim
    alphas := s.alphas ++ alphas
    glued := s.glued.map fun glued ↦ { glued with scalar := epsilon * glued.scalar }
    auxWeight := List.replicate level.seedLen 0 ++ maskWeight level.maskLen (sumE alphas) ++
      aux.map (epsilon * ·)
    auxQueryWeight := none }

theorem sumcheckRounds_eq (level : Level) (stateOf : E → WhirState) :
    sumcheckRounds level stateOf = (do
      let maskSum ← VerifierProgram.readScalar
      let epsilon ← VerifierProgram.sampleChallenge
      let (alphas, claim) ← sumcheck (maskSum + epsilon * (stateOf epsilon).claim) 3
        (List.replicate level.fold none)
      return (eqKernel alphas, roundsState level (stateOf epsilon) epsilon alphas claim)) := rfl

theorem roundsState_after {n : ℕ} {level : Level} {s : WhirState} (hs : s.Before n level)
    (hmask : level.MaskOK) (epsilon : E) {alphas : List E} (halphas : alphas.length = level.fold)
    (claim : E) : (roundsState level s epsilon alphas claim).After n level := by
  sorry

/-- **The weight after the rounds** (ZOOK eq. (12)): cell `c` of `F` weighs `ε` times the weights
of cell `c` of the lanes combined with the coefficients `eq(α, u)`, plus the mask weight
`sl_U(α, m)`. -/
theorem denoteFolded_roundsState {n : ℕ} {level : Level} {s : WhirState} (hs : s.Before n level)
    (hmask : level.MaskOK) (epsilon : E) {alphas : List E} (halphas : alphas.length = level.fold)
    (claim : E) {c : ℕ} (hc : c < level.laneLen) :
    (roundsState level s epsilon alphas claim).denoteFolded level c =
      epsilon * ∑ u ∈ range (2 ^ level.fold),
        (eqKernel alphas).getD u 0 * level.laneWeight (s.denote level) u c +
      level.maskCell (sumE alphas) c := by
  sorry

/-- **The weight after the rounds as the fold of the lane weights with their masks**: the weight
`ε W_u + sl_U(u, m)` of lane `u`, combined with the coefficients `eq(α, u)`. -/
theorem denoteFolded_roundsState_eq_fold {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.Before n level) (hmask : level.MaskOK) (epsilon : E) {alphas : List E}
    (halphas : alphas.length = level.fold) (claim : E) {c : ℕ} (hc : c < level.laneLen) :
    (roundsState level s epsilon alphas claim).denoteFolded level c =
      ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 *
        (epsilon * level.laneWeight (s.denote level) u c +
          level.maskCell (sumE (selectorPoint u level.fold)) c) := by
  sorry

/-! ## The code switch -/

/-- **The state after the code switch of `level`** from the state `s` after its rounds, with the
out-of-domain point, the pad weights `β`, the batching challenge `λ`, the queried leaves and the
new claim. -/
def switchState (level : Level) (s : WhirState) (oodPoint betas : List E) (lam : E)
    (queries : List ℕ) (claim : E) : WhirState :=
  let queryWeights := powers lam queries.length
  let whats := queries.map (subspaceAtLeaf level)
  let oodWeight := fun point ↦
    eqEval oodPoint (point ++ List.replicate (level.logLaneLen - level.mainVars) 0)
  { s with
    claim := claim
    glued := s.glued ++ [⟨lam, s.alphas.length, oodWeight⟩,
      ⟨lam * lam, s.alphas.length, inducedWeight level.seedMaskLen whats queryWeights⟩]
    auxWeight := List.zipWith (· + ·) s.auxWeight (carriedOodWeight level oodPoint lam) ++
      betas.map (lam * ·)
    auxQueryWeight := some fun alphas eqs ↦
      (inducedAuxWeight level whats queryWeights alphas eqs).map (lam * lam * ·) }

theorem codeSwitch_eq (index : ℕ) (level next : Level) (eqs : List E) (s : WhirState) :
    codeSwitch index level next eqs s = (do
      VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges level.logLaneLen
      let betas ← VerifierProgram.sampleChallenges level.padLen
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries level.logDomain level.queries
      let lam ← VerifierProgram.sampleChallenge
      let leaves ← VerifierProgram.queryOpenings index queries
      let lanesOf : List K → List E := fun leaf ↦ if index = 0 then leaf.map ofK else extRow leaf
      let batched := sumE (List.zipWith (fun leaf queryWeight ↦
        queryWeight * dot eqs (lanesOf leaf)) leaves (powers lam queries.length))
      return (switchState level s oodPoint betas lam queries
        (s.claim + lam * oodValue + lam * lam * batched), betas)) := rfl

theorem switchState_before {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) :
    (switchState level s oodPoint betas lam queries claim).Before n next := by
  sorry

/-- **The weight after a code switch**, on the next message `F ++ r_ood`: cell `t` of `F` weighs
`W'[t] + λ eq(oodPoint, t) + λ² Σ_q λ^q X_j(K(x_q))`, with `j` the coefficient index of cell `t`,
and pad cell `t - laneLen` weighs `λ β`. -/
theorem denote_switchState {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) {t : ℕ} (ht : t < level.laneLen + level.padLen) :
    (switchState level s oodPoint betas lam queries claim).denote next t =
      if t < level.laneLen then
        s.denoteFolded level t + lam * (eqKernel oodPoint).getD t 0 +
          lam * lam * weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level))
            fun what ↦ ofK (basisAt what (level.coefficientIndex t))
      else lam * betas.getD (t - level.laneLen) 0 := by
  sorry

/-- **The weight after a code switch against a message** `F ++ r_ood`:
`⟨W_(i+1), F ++ r_ood⟩ = ⟨W', F⟩ + λ (⟨eq(oodPoint, ·), F⟩ + ⟨β, r_ood⟩) + λ² Σ_q λ^q P_F(x_q)`,
with `P_F(x_q)` the lane polynomial of `F` at leaf `x_q`. -/
theorem sum_denote_switchState {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) {F pad : List E} (hF : F.length = level.laneLen)
    (hpad : pad.length = level.padLen) :
    ∑ t ∈ range (level.laneLen + level.padLen),
        (switchState level s oodPoint betas lam queries claim).denote next t *
          (F ++ pad).getD t 0 =
      ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.getD c 0 +
        lam * (dot (eqKernel oodPoint) F + dot betas pad) +
        lam * lam * weightedSum (powers lam queries.length) queries fun x ↦
          novelEval (toCoefficientOrder level F) (subspaceAtLeaf level x) := by
  sorry

/-- **The claim after a code switch is the weight against the next message**, whenever the claim
after the rounds is `⟨W', F⟩`, the out-of-domain value is `⟨eq(oodPoint, ·), F⟩ + ⟨β, r_ood⟩`
and each opened leaf folds to `P_F(x_q)`. -/
theorem claim_switchState {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) {F pad : List E} (hF : F.length = level.laneLen)
    (hpad : pad.length = level.padLen) {oodValue batched : E}
    (hclaim : s.claim = ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.getD c 0)
    (hoodValue : oodValue = dot (eqKernel oodPoint) F + dot betas pad)
    (hbatched : batched = weightedSum (powers lam queries.length) queries fun x ↦
      novelEval (toCoefficientOrder level F) (subspaceAtLeaf level x)) :
    (switchState level s oodPoint betas lam queries
        (s.claim + lam * oodValue + lam * lam * batched)).claim =
      ∑ t ∈ range (level.laneLen + level.padLen),
        (switchState level s oodPoint betas lam queries
          (s.claim + lam * oodValue + lam * lam * batched)).denote next t *
          (F ++ pad).getD t 0 := by
  sorry

/-! ## The base case -/

/-- **The terminal identity**: the glued claims at `α ++ tail` are the multilinear extension at
`tail` of the weight on the main cells of `F`. -/
theorem mainWeightAt_eq_multilinearEval {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.After n level) {tail : List E} (htail : tail.length = level.mainVars) :
    s.mainWeightAt tail =
      multilinearEval ((List.range (2 ^ level.mainVars)).map (s.denoteFolded level)) tail := by
  sorry

/-- **The weight against a lane in the weight order**, as the base case splits it: the main cells
against the weight on the main cells, and the cells after them against `auxWeight`. -/
theorem sum_denoteFolded_mul {n : ℕ} {level : Level} {s : WhirState} (hs : s.After n level)
    {answer : List E} (hanswer : answer.length = level.laneLen) :
    ∑ c ∈ range level.laneLen, s.denoteFolded level c * answer.getD c 0 =
      dot ((List.range (2 ^ level.mainVars)).map (s.denoteFolded level))
          (answer.take (2 ^ level.mainVars)) +
        dot s.auxWeight (answer.drop (2 ^ level.mainVars)) := by
  sorry

end LeanPcs

end
