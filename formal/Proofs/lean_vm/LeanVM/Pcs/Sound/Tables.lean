module

public import LeanVM.Pcs.Sound.Batch
public import LeanVM.Pcs.Sound.Ood
public import LeanVM.Pcs.Sound.Ghost
public import LeanVM.Pcs.Params.Deployed
public import LeanVM.Protocol.Whir.Sound.Novel
public import LeanVM.Protocol.Whir.Sound.Weights

/-!
# The weight tables of the round-by-round invariant

The invariant of leanPCS (`TViolW`) holds a tuple of lane polynomials to a claim through a weight
table on the lanes' novel-basis coefficients, multiaffine in the lane bits. This file gives the
tables that the verifier's states denote (`LeanVM.Pcs.Weights.State`), in the coefficient order,
and states what the specification needs of them.

* `laneTable ℓ T`: the table whose value at the lane `u` and the coefficient `j` is `T u j`,
  extended to lane coordinates in `E` by the weights `eq(r, u)`. It is multiaffine
  (`isMultiaffine_laneTable`).
* `preTable level s`: the table of a state before the rounds of `level`; `maskTable level`: the
  mask weight `sl_U`; `claimTable level n point`: the weight `eq(point, ·)` of a claim on the
  words; `postTable level s`: the table on the folded lane `F` of a state after the rounds.
* `switchPol`, `switchDec`: the lane polynomial and the out-of-domain message `(F, pad)` that a
  tuple of the next level stands for.

The identities between them are the weight algebra's. They are stated here in the form the
specification uses, on the levels of a valid shape, and are proved from
`LeanVM.Pcs.Weights.State`: `postTable_roundsState` (ZOOK eq. (12)),
`tclaimW_preTable_switchState` (the claim after a code switch), `tclaimW_postTable_polyOf` (the
base case's split), `preTable_inputState` (level `0`).
-/

set_option warningAsError false -- TODO(WP-W): remove with the last `sorry`

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Compile Polynomial Finset

@[expose] public section

/-! ## Tables -/

/-- The bits of `k`, lowest first. -/
def natBits (m k : ℕ) : Fin m → Bool := fun b ↦ k.testBit b

/-- **The table of a weight on the coefficients of the lanes**: `T u j` at the lane `u < 2^ℓ` and
the coefficient `j`, extended to lane coordinates `r` in `E` by the weights `eq(r, u)`. -/
def laneTable (ℓ : ℕ) {κ : ℕ} (T : ℕ → ℕ → E) : List E → (Fin κ → Bool) → E :=
  fun r c ↦ ∑ u ∈ range (2 ^ ℓ), T u (bitsToNat c) * eqEval (boolPoint ℓ u) r

/-- A table of lane weights is multiaffine in the lane coordinates. -/
theorem isMultiaffine_laneTable (ℓ : ℕ) {κ : ℕ} (T : ℕ → ℕ → E) (c : Fin κ → Bool) :
    IsMultiaffine ℓ fun r ↦ laneTable ℓ T r c := by
  refine IsMultiaffine.sum _ _ fun u _ ↦ ?_
  have h := isMultiaffine_eqEval (boolPoint ℓ u)
  rw [show (boolPoint ℓ u).length = ℓ by simp [boolPoint]] at h
  exact h.const_mul _

/-- **The table of a state before the rounds of `level`**: coefficient `j < laneLen` of lane `u`
weighs what the state denotes on its cell, and the seed and mask cells weigh nothing. -/
def preTable (level : Level) (s : WhirState) : List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then level.laneWeight (s.denote level) u (level.weightIndex j) else 0

/-- **The table of the mask weight** `sl_U` of ZOOK Definition 6.1 on the lanes of `level`. -/
def maskTable (level : Level) : List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then
      level.maskCell (sumE (selectorPoint u level.fold)) (level.weightIndex j)
    else 0

/-- **The table of a claim on the `2^n` words** at `point`: word `t` weighs `eq(point, t)`. -/
def claimTable (level : Level) (n : ℕ) (point : List E) :
    List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then
      level.laneWeight (fun t ↦ if t < 2 ^ n then (eqKernel point).getD t 0 else 0) u
        (level.weightIndex j)
    else 0

/-- **The table on the folded lane `F` of a state after the rounds of `level`**. -/
def postTable (level : Level) (s : WhirState) (c : Fin level.logLaneLen → Bool) : E :=
  if bitsToNat c < level.laneLen then s.denoteFolded level (level.weightIndex (bitsToNat c)) else 0

theorem isMultiaffine_batchW {ℓ κ J : ℕ} (sl : List E → (Fin κ → Bool) → E)
    (W : Fin J → List E → (Fin κ → Bool) → E) (hsl : ∀ c, IsMultiaffine ℓ fun r ↦ sl r c)
    (hW : ∀ j c, IsMultiaffine ℓ fun r ↦ W j r c) (ε : E) (c : Fin κ → Bool) :
    IsMultiaffine ℓ fun r ↦ batchW sl W ε r c :=
  (hsl c).add (IsMultiaffine.sum _ _ fun j _ ↦ (hW j c).const_mul _)

/-! ## The message of a tuple of the next level -/

section Switch

variable (level next : Level) (U : (Fin next.fold → Bool) → E[X])

/-- **Entry `t` of the message that a tuple of `next` stands for**: the coefficient
`seedMaskLen + row` of lane `u`, for `t = row 2^ℓ + u` (`Level.messageIndex`). The message is the
folded lane `F` of the level before, then the pad. -/
noncomputable def msgAt (t : ℕ) : E :=
  lowMsg next.logLaneLen (U (natBits next.fold (t % 2 ^ next.fold)))
    (natBits next.logLaneLen (next.seedMaskLen + t / 2 ^ next.fold))

/-- The folded lane `F` of `level` in the message of a tuple of `next`, in the weight order. -/
noncomputable def switchF : List E := (List.range level.laneLen).map (msgAt next U)

/-- **The lane polynomial of `F`**, a word of the code of `level`. -/
noncomputable def switchPol : E[X] := polyOf (toCoefficientOrder level (switchF level next U))

/-- **The out-of-domain message of a tuple of `next`**: `F` on the cube of `logLaneLen`
coordinates, zero past its cells, and the pad. -/
noncomputable def switchDec : ((Fin level.logLaneLen → Bool) → E) × (Fin level.padLen → E) :=
  (fun e ↦ (switchF level next U).getD (bitsToNat e) 0,
    fun j ↦ msgAt next U (level.laneLen + j))

variable {level next}

/-- Tuples with the same out-of-domain message have the same lane polynomial. -/
theorem switchPol_eq_of_dec {U U' : (Fin next.fold → Bool) → E[X]}
    (hlen : level.laneLen ≤ 2 ^ level.logLaneLen)
    (h : switchDec level next U = switchDec level next U') :
    switchPol level next U = switchPol level next U' := by
  have hF : switchF level next U = switchF level next U' := by
    refine List.ext_getElem (by simp [switchF]) fun c h₁ _ ↦ ?_
    have hc : c < level.laneLen := by simpa [switchF] using h₁
    have := congrFun (congrArg Prod.fst h)
      ((bitsEquiv level.logLaneLen).symm ⟨c, lt_of_lt_of_le hc hlen⟩)
    have hb : bitsToNat ((bitsEquiv level.logLaneLen).symm ⟨c, lt_of_lt_of_le hc hlen⟩) = c := by
      rw [← bitsEquiv_val, Equiv.apply_symm_apply]
    simp only [switchDec, hb] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem (show c < (switchF level next U').length by simpa [switchF] using hc)]
      using this
  rw [switchPol, switchPol, hF]

end Switch

/-! ## What the specification needs of the weight algebra -/

section Iface

variable {shape : Shape}

/-- **The table after the rounds** (ZOOK eq. (12)): the mask weight at `α`, plus `ε` times the
table before the rounds at `α`. -/
theorem postTable_roundsState (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) {s : WhirState} (hs : s.Before shape.n level)
    (epsilon : E) {alphas : List E} (halphas : alphas.length = level.fold) (claim : E)
    (c : Fin level.logLaneLen → Bool) :
    postTable level (roundsState level s epsilon alphas claim) c =
      maskTable level alphas c + epsilon * preTable level s alphas c := by
  sorry -- TODO(WP-W): from `denoteFolded_roundsState_eq_fold`

/-- **The claim after a code switch**: against the table of the next state, a tuple of the next
level gives the claim of its `F` against the table after the rounds, plus `λ` times its
out-of-domain value, plus `λ²` times the batch of the values of its lane polynomial at the opened
leaves. -/
theorem tclaimW_preTable_switchState (hv : shape.Valid) {i : ℕ} {level next : Level}
    (hl : (pcsLevels shape)[i]? = some level) (hn : (pcsLevels shape)[i + 1]? = some next)
    {s : WhirState} (hs : s.After shape.n level) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) (U : (Fin next.fold → Bool) → E[X])
    (hU : DegLE (next.laneLen - 1) U) :
    tclaimW next.logLaneLen (preTable next (switchState level s oodPoint betas lam queries claim))
        U =
      tclaimW level.logLaneLen (fun _ ↦ postTable level s)
          (fun _ : Fin 0 → Bool ↦ switchPol level next U) +
        lam * oodPadValue (switchDec level next U).1 (switchDec level next U).2
          (fun b ↦ oodPoint.getD b 0) (fun j ↦ betas.getD j 0) +
        lam * lam * ∑ k : Fin queries.length,
          lam ^ (k : ℕ) * (switchPol level next U).eval (ofK (K.ofBits queries[k])) := by
  sorry -- TODO(WP-W): from `sum_denote_switchState`

/-- **The base case's split of the claim**: against the table after the rounds, the lane
polynomial of `answer` gives its main cells against the glued claims plus its other cells against
`auxWeight`. -/
theorem tclaimW_postTable_polyOf (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) {s : WhirState} (hs : s.After shape.n level)
    {answer : List E} (hanswer : answer.length = level.laneLen) :
    tclaimW level.logLaneLen (fun _ ↦ postTable level s)
        (fun _ : Fin 0 → Bool ↦ polyOf (toCoefficientOrder level answer)) =
      ∑ u : Fin level.mainVars → Bool, s.mainWeightAt (bitsL u) *
          (answer.take (2 ^ level.mainVars)).getD (bitsToNat u) 0 +
        dot s.auxWeight (answer.drop (2 ^ level.mainVars)) := by
  sorry -- TODO(WP-W): from `sum_denoteFolded_mul`

/-- **The table of level `0`**: `ε` times the table of the input state is the batch of the
claims' tables by `ε, ε², ...`. -/
theorem preTable_inputState (hv : shape.Valid) {level : Level}
    (hl : (pcsLevels shape)[0]? = some level) (claims : List (List E × E))
    (hclaims : ∀ claim ∈ claims, claim.1.length = shape.n) (epsilon : E) (r : List E)
    (c : Fin level.logLaneLen → Bool) :
    epsilon * preTable level (inputState claims epsilon) r c =
      ∑ j : Fin claims.length, epsilon ^ (j.val + 1) * claimTable level shape.n claims[j].1 r c := by
  sorry -- TODO(WP-W): from `denote_inputState`

/-- The claim of level `0`, times `ε`, is the batch of the claims' values by `ε, ε², ...`. -/
theorem claim_inputState_mul (claims : List (List E × E)) (epsilon : E) :
    epsilon * (inputState claims epsilon).claim =
      ∑ j : Fin claims.length, epsilon ^ (j.val + 1) * claims[j].2 := by
  sorry -- TODO(WP-W): from `claim_inputState`, or `dot_powers_map`

end Iface

end
end LeanPcs
