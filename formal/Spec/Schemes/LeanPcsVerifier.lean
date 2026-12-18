module

public import Spec.Verifier.Whir

/-!
# The leanPCS verifier

leanPCS commits to `2^n` words of `K` and opens their multilinear extension `f` at one point of
`E^n`. The public data hold the claimed value and the two values `f` takes at two points that the
commitment fixes. The protocol is honest-verifier zero knowledge for one honest opening, given
these values. It is ZOOK [CFW26] (ePrint 2026/391) Construction 11.1 on leanVM's transcript and
novel basis, with a Merkle tree of SHAKE256-320 (`shake256_320With`), for `securityBits` bits of
security, in the form of leanVM's WHIR verifier (`Verifier/Whir.lean`): a running claim, its weight
on the main cells held as glued claims (`GluedClaim`) that are evaluated once at the terminal point,
and the other weights carried through the levels (`WhirState` before the rounds of a level,
`Folded` after them).

## Notation

Stage `i + 1` of ZOOK is level `i`, which folds `ℓ_i` variables, leaves `d_i` and makes `ω_i`
queries, on a code of `2^(d_i + ν_i)` points. Its claim is `μ`, the prover sends the mask sum `μ̃`,
and the verifier samples the batching challenge `ε` and the fold challenges `α`.

* A lane is one of the `2^(ℓ_i)` vectors of a level, a row in ZOOK. A cell is one entry of a lane,
  cell `c` of lane `u`. Lane `u` has `2^(d_i)` main cells `f_u`, `ω_i + 1` seed cells `r_u`, `p_i`
  mask cells `s_u` and `a_i` auxiliary (aux) cells `v_u`.
* The sumcheck, the fold and the weights use the weight order `[f_u | r_u | s_u | v_u]`. The lane
  polynomial `P_lane` has the cells in the coefficient order `[r_u | s_u | f_u | v_u]` as its
  coefficients in the novel basis.
* Leaf `x` is the domain point `K(x) = K.ofBits x` and holds `P_lane(x)` of each lane. The codeword
  of a lane is its values at all leaves.
* The folded lane is `F = [f̄ | r̄ | s̄ | v̄]`, the lanes folded at `α`. The message of the next
  level is `F`, then the pad `r_ood`, which the pad weights `β` weigh.
* The carried cells are the cells `[r̄ | s̄ | v̄ | r_ood]` of this message after `f̄`. They are the
  aux cells of the next level. ZOOK eq. (13) has the order `(v̄, s̄, r̄, r_ood)`.
* `g` is the random mask lane of the base case, which the prover commits with the last level. Its
  codeword `P_g` is ZOOK's `g`.

| ZOOK                 | here                          | what             |
| -------------------- | ----------------------------- | ---------------- |
| `k_(i+1)`            | `ℓ_i`                         | folded variables |
| `ℓ_(i+1)`            | `2^(d_i)`                     | main cells       |
| `r_(i+1)`, `t_(i+1)` | `ω_i + 1`, `ω_i`              | seeds, queries   |
| `m_(i+1)`            | `2^(d_i + ν_i)`               | code length      |
| `γ`                  | `α`                           | fold challenges  |
| `ρ`                  | `λ`                           | query batching   |
| `ρ_ood`              | `(oodPoint, β)`               | OOD challenge    |
| `y`                  | `oodValue`                    | OOD answer       |
| `(f̄, v̄, s̄, r̄)`       | `F = [f̄, r̄, s̄, v̄]`            | folded lane      |
| `c`                  | `glued`                       | main weight      |
| `d`                  | `auxWeightAt`                 | aux weight       |
| `μ⋆`, `γ⋆`           | `μ*`, `γ*`                    | base case        |
| `(f*, v*, s*, r*)`   | `answer = [f*, r*, s*, v*]`   | disclosed lane   |

## The protocol, in order

* **The levels** (`ladder`), from `n` and the rate exponent.
* **The claim.** A commitment is the Merkle root of level `0` and the values of `f` at the two
  points that `n` and the root fix (`oodPointsWith`). The transcript starts from the hash of the
  claim's bytes (`claimSeedWith`).
* **Steps 1 and 2**, before each level: `μ̃` and `ε`. At level `0` the powers of `ε` batch the
  three initial claims (`initialState`).
* **Step 3** (`sumcheckRounds`): the sumcheck rounds that give `α`, each after a grind.
* **Step 4** (`codeSwitch`), before the last level: the next root, `oodPoint` and `β`, the OOD
  value, the grind, the queries, `λ` and the opened leaves.
* **Step 5** (`baseCase`), at the last level: `μ*`, a grind, `γ*`, `answer`, the grind, the
  queries, a sumcheck on the main cells and the opened leaves, each completed with `P_g(x)`.

The verifier is a program of the stock language (`VerifierProgram`) whose roots and openings are
those of the tree of SHAKE256-320 and whose openings complete each leaf before they hash it
(`PcsProgram`, `openWith`, `run`). It accepts only if every check passes and it reads every byte of
the proof.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The public shape -/

/-- The smallest number of variables `n`. -/
def minVariables : Nat := 16

/-- The largest number of variables `n`. -/
def maxVariables : Nat := 32

/-- The security target in bits. The round-by-round error of each verifier message is at most
`2^-securityBits`, that of a ground message after its grind, and a collision of the hash
(`shake256_320With`) costs `2^securityBits` hashes. -/
def securityBits : Nat := 160

/-- `ℓ_0`, the number of variables that level `0` folds: leanVM's `Whir.initialFold`, capped so
that, for a valid shape, a lane keeps at least `2^12` main cells. -/
def firstFold (n : Nat) : Nat := min (n - 12) Whir.initialFold

/-- The public shape of a commitment: `2^n` words, and `2^(ν_0)` domain points for each main cell
of level `0`. -/
structure Shape where
  /-- `n`, the number of variables of `f`. -/
  n : Nat
  /-- `ν_0`, the rate exponent of level `0`. -/
  logInvRate : Nat
  deriving DecidableEq, Repr

/-- `2^(ℓ_0)`, the number of lanes of level `0`. -/
def Shape.lanes (shape : Shape) : Nat := 2 ^ firstFold shape.n

/-- **A valid shape**: `16 ≤ n ≤ 32` and `1 ≤ ν_0 ≤ 4`. -/
def Shape.Valid (shape : Shape) : Prop :=
  minVariables ≤ shape.n ∧ shape.n ≤ maxVariables ∧ 1 ≤ shape.logInvRate ∧ shape.logInvRate ≤ 4

instance {shape : Shape} : Decidable shape.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-! ## The query counts and the levels -/

/-- The query counts: list `ν_0 - 1` for the rate exponent `ν_0`, entry `n - minVariables` for
`2^n` words, one count `ω_i` for each level. They are tabulated, not derived. They come from a
parameter search for ZOOK Construction 11.1 with the round-by-round analysis of leanVM's `thm:rbr`
adapted to these levels, for an error of at most `2^-securityBits` for each verifier message, with
a query grind of `Whir.queryGrindingBits` bits and the fold grinds of `foldGrindingTable`. -/
def queryTable : List (List (List Nat)) := [
  [[322, 82, 63], [322, 82, 63], [322, 82, 63], [303, 77, 53], [295, 74, 47, 47], [291, 73, 44, 40],
   [289, 73, 43, 36], [288, 72, 42, 33], [288, 72, 42, 31, 30], [288, 72, 42, 30, 27],
   [288, 72, 42, 30, 25], [288, 72, 41, 29, 24], [289, 72, 41, 29, 23, 22],
   [289, 72, 41, 29, 23, 21], [290, 72, 42, 29, 23, 20], [291, 72, 42, 29, 23, 19],
   [292, 72, 42, 29, 23, 19, 18]],
  [[147, 62, 50], [147, 62, 50], [147, 62, 50], [146, 60, 44], [145, 59, 40, 39], [144, 58, 38, 34],
   [144, 58, 37, 31], [144, 58, 37, 29], [144, 58, 37, 28, 27], [144, 58, 36, 27, 25],
   [144, 58, 36, 27, 23], [144, 58, 36, 27, 22], [144, 58, 36, 27, 22, 21],
   [145, 58, 36, 27, 21, 20], [145, 58, 36, 27, 21, 19], [145, 58, 36, 27, 21, 18],
   [146, 58, 37, 27, 21, 18, 17]],
  [[97, 51, 41], [97, 51, 41], [97, 51, 41], [96, 49, 37], [96, 49, 35, 34], [96, 49, 34, 30],
   [96, 48, 33, 28], [96, 48, 33, 26], [96, 48, 33, 26, 24], [96, 48, 32, 25, 23],
   [96, 48, 32, 25, 22], [96, 48, 32, 25, 21], [96, 48, 32, 25, 20, 19], [97, 48, 32, 25, 20, 18],
   [97, 49, 33, 25, 20, 18], [97, 49, 33, 25, 20, 17], [97, 49, 33, 25, 20, 17, 16]],
  [[73, 43, 36], [73, 43, 36], [73, 43, 36], [72, 42, 33], [72, 42, 31, 30], [72, 42, 30, 27],
   [72, 42, 30, 25], [72, 41, 29, 24], [72, 41, 29, 23, 22], [72, 41, 29, 23, 21],
   [72, 42, 29, 23, 20], [72, 42, 29, 23, 19], [72, 42, 29, 23, 19, 18], [73, 42, 29, 23, 19, 17],
   [73, 42, 29, 23, 19, 17], [73, 42, 29, 23, 19, 17], [73, 42, 30, 23, 19, 19, 17]]]

/-- The bits of the proof of work before each fold challenge `α` of a level, and before `γ*` at
the last one, indexed as `queryTable`, one count for each level. They are tabulated, not derived,
by the same parameter search. -/
def foldGrindingTable : List (List (List Nat)) := [
  [[15, 4, 11], [15, 4, 11], [15, 4, 11], [12, 3, 1], [11, 10, 10, 0], [12, 7, 11, 1],
   [13, 4, 3, 0], [14, 11, 6, 2], [14, 10, 4, 6, 3], [14, 10, 4, 7, 8], [15, 11, 5, 4, 13],
   [16, 12, 16, 13, 9], [15, 12, 16, 11, 16, 12], [16, 13, 16, 11, 9, 9], [16, 14, 8, 12, 9, 10],
   [16, 15, 9, 12, 9, 15], [16, 16, 10, 13, 10, 12, 13]],
  [[15, 5, 0], [15, 5, 0], [15, 5, 0], [6, 3, 0], [7, 3, 4, 4], [11, 9, 7, 8], [11, 6, 8, 6],
   [11, 6, 4, 7], [12, 7, 4, 6, 4], [13, 8, 13, 10, 5], [14, 9, 13, 7, 11], [15, 9, 13, 7, 12],
   [16, 10, 13, 7, 8, 7], [14, 11, 14, 8, 15, 9], [15, 12, 15, 9, 13, 11], [16, 13, 16, 10, 13, 13],
   [15, 14, 11, 11, 13, 14, 13]],
  [[7, 1, 4], [7, 1, 4], [7, 1, 4], [15, 12, 6], [10, 3, 3, 1], [10, 3, 3, 9], [10, 11, 5, 5],
   [11, 11, 4, 15], [12, 11, 4, 5, 13], [13, 12, 14, 8, 6], [14, 13, 14, 7, 7], [15, 14, 14, 7, 8],
   [16, 15, 15, 8, 12, 13], [13, 16, 16, 9, 11, 15], [14, 11, 10, 10, 12, 13],
   [15, 12, 11, 11, 13, 14], [16, 13, 12, 12, 14, 16, 15]],
  [[4, 3, 0], [4, 3, 0], [4, 3, 0], [10, 6, 2], [10, 4, 6, 3], [10, 4, 7, 8], [11, 5, 4, 13],
   [12, 16, 13, 9], [12, 16, 11, 16, 12], [13, 16, 11, 9, 9], [14, 8, 12, 9, 10],
   [15, 9, 12, 9, 15], [16, 10, 13, 10, 12, 13], [13, 11, 14, 11, 13, 15], [14, 12, 15, 12, 14, 15],
   [15, 13, 16, 13, 15, 16], [16, 14, 12, 14, 16, 16, 16]]]

/-- One level of the opening, stage `i + 1` of ZOOK Construction 11.1, with `2^(ℓ_i)` lanes. -/
structure Level where
  /-- `ℓ_i`, the number of lane variables that it folds. -/
  fold : Nat
  /-- `ν_i`: the domain has `2^(d_i + ν_i)` points for `2^(d_i)` main cells. -/
  logInvRate : Nat
  /-- `ω_i`, the number of queries, repetitions included. -/
  queries : Nat
  /-- `d_i`, the number of variables left after its folds. A lane has `2^(d_i)` main cells. -/
  mainVars : Nat
  /-- `p_i`, the number of mask cells of a lane. -/
  maskLen : Nat
  /-- `a_i`, the number of aux cells of a lane, zero at level `0`. -/
  auxLen : Nat
  /-- The number of cells of the pad `r_ood` of the next message, zero at the last level. -/
  padLen : Nat
  /-- The bits of the proof of work before each of its fold challenges, and before `γ*` at the
  last level. -/
  foldGrindingBits : Nat
  deriving DecidableEq, Repr

namespace Level

variable (level : Level)

/-- `ω_i + 1`, the number of seed cells. The extra seed allows unsalted Merkle leaves (ZOOK
Section 11 and Appendix B). -/
def seedLen : Nat := level.queries + 1

/-- `ω_i + 1 + p_i`, the number of seed and mask cells, the index of the first main coefficient. -/
def seedMaskLen : Nat := level.seedLen + level.maskLen

/-- `ω_i + 1 + p_i + a_i`, the number of seed, mask and aux cells of a lane. After the fold, these
cells come before the pad in the next message. -/
def seedMaskAuxLen : Nat := level.seedMaskLen + level.auxLen

/-- `2^(d_i) + ω_i + 1 + p_i + a_i`, the number of cells of a lane. -/
def laneLen : Nat := 2 ^ level.mainVars + level.seedMaskAuxLen

/-- `⌈log₂ laneLen⌉`, the number of coordinates of the out-of-domain point of the code switch. -/
def logLaneLen : Nat := log2Ceil level.laneLen

/-- `d_i + ν_i`, the log of the code length. -/
def logDomain : Nat := level.mainVars + level.logInvRate

end Level

/-- The pairs `(ℓ_i, ν_i)` of the levels of `2^n` words at the rate exponent `logInvRate`:
leanVM's `Whir.ladderShape` with the first fold `ℓ_0 = firstFold n`. For a valid shape, the rate
exponent of level `1` is `logInvRate + Whir.initialFold - Whir.initialReduction`. -/
def ladderShape (n logInvRate : Nat) : List (Nat × Nat) :=
  (firstFold n, logInvRate) ::
    Whir.levelsFrom n (n - firstFold n) Whir.initialFold logInvRate Whir.initialReduction

/-- Level `i = index` and the levels after it, from the pairs `(ℓ_i, ν_i), ...` (`ladderShape`) and
the query counts `ω_i, ω_(i+1), ...` and the fold grinds of the same levels, with `mainVarsBefore`
the number of variables before the folds of level `i` (`n` at level `0`) and `a_i = auxLen`. It
stops when a list ends.

* The mask has `p_0 = 2 · 3` cells of `K` at level `0`, two triples that the generators `1, y, y²`
  of `E` over `K` weigh (`maskWeight`), and `p_i = 2` cells of `E` after (ZOOK Definition 6.1).
* Before the last level, `padLen` is the smallest positive count for which
  `seedMaskAuxLen + padLen` is a multiple of `2^(ℓ_(i+1))`, the multiple `a_(i+1) 2^(ℓ_(i+1))` of
  ZOOK eq. (10). -/
def levelsFrom (index mainVarsBefore auxLen : Nat) :
    List (Nat × Nat) → List Nat → List Nat → List Level
  | (fold, logInvRate) :: rest, queries :: moreQueries, foldGrindingBits :: moreBits =>
    let maskLen := if index = 0 then 2 * 3 else 2
    let seedMaskAuxLen := queries + 1 + maskLen + auxLen
    let (nextAuxLen, padLen) := match rest with
      | (nextFold, _) :: _ =>
        let nextAuxLen := (seedMaskAuxLen + 2 ^ nextFold) / 2 ^ nextFold
        (nextAuxLen, nextAuxLen * 2 ^ nextFold - seedMaskAuxLen)
      | [] => (0, 0)
    ⟨fold, logInvRate, queries, mainVarsBefore - fold, maskLen, auxLen, padLen, foldGrindingBits⟩ ::
      levelsFrom (index + 1) (mainVarsBefore - fold) nextAuxLen rest moreQueries moreBits
  | _, _, _ => []

/-- **The levels of `2^n` words** at the rate exponent `logInvRate`, with the tabulated query
counts and fold grinds. `none` outside the valid shapes, and `none` if the tables do not have one
count and one fold grind for each level, so that no level or grind is silently dropped.

On each valid shape the result has at least three levels, `logDomain ≤ 64` and
`laneLen < 2^logDomain` at each level, and at each level `i` before the last
`seedMaskLen < 2^(d_i)` and `seedMaskAuxLen + padLen = a_(i+1) 2^(ℓ_(i+1)) ≤ 2^(d_i)`, which the
weights of the queries and of the carried cells need. The tests check them on each valid shape. -/
def ladder (n logInvRate : Nat) : Option (List Level) :=
  if Shape.Valid ⟨n, logInvRate⟩ then
    let shape := ladderShape n logInvRate
    let queries := (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) []
    let foldGrindingBits :=
      (foldGrindingTable.getD (logInvRate - 1) []).getD (n - minVariables) []
    if shape.length = queries.length ∧ shape.length = foldGrindingBits.length then
      some (levelsFrom 0 n 0 shape queries foldGrindingBits)
    else none
  else none

/-! ## The lane layout -/

/-- **A lane in the coefficient order** `[r_u | s_u | f_u | v_u]`, from the weight order
`[f_u | r_u | s_u | v_u]`: `P_lane(x) = novelEval (toCoefficientOrder level lane) what` at leaf `x`,
with `what` the values `What_b(K(x))` (`subspaceAtLeaf`). -/
def toCoefficientOrder {A : Type} (level : Level) (lane : List A) : List A :=
  (lane.drop (2 ^ level.mainVars)).take level.seedMaskLen ++ lane.take (2 ^ level.mainVars) ++
    lane.drop (2 ^ level.mainVars + level.seedMaskLen)

/-- `What_b(K(x))` for `b < ⌈log₂ laneLen⌉`, the normalized subspace polynomials at the domain
point `K(x)` of leaf `x` (leanVM Annex D, `lem:subspace`). They give the first `laneLen` elements
of the novel basis, and they include `What_(d_i)` as `laneLen > 2^(d_i)`. -/
def subspaceAtLeaf (level : Level) (x : Nat) : List K :=
  subspaceAt (level.logLaneLen - 1) (K.ofBits x)

/-! ## The weights

The weights are held in `WhirState` and `Folded`. In `eq(point, j)` the integer `j` stands for its
bits, lowest first. Query `q`, numbered from `0`, opens leaf `x_q` with the weight `w_q = λ^q`, and
a repeated leaf keeps the weight of each of its queries. -/

/-- `(1, y, y²)`, the generators of `E` over `K`. -/
def generators : List E := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

/-- **The mask weight** `sl_U(α, m)` of ZOOK Definition 6.1 on `p_i` mask cells, with
`sum = Σ_b α_b`. `m` is `(1, y, y²)` for `p_0 = 6` and `(1)` for `p_i = 2`, and the weight is `m`,
then `m` times `sum`. -/
def maskWeight (maskLen : Nat) (sum : E) : List E :=
  generators.take (maskLen / 2) ++ (generators.take (maskLen / 2)).map (· * sum)

/-- **The state of `verifyWhir` before the rounds of a level**, the stock `WhirState` with the
weight on the aux cells. The claim is `μ = Σ_u ⟨W_u, lane_u⟩`, with `W_u` the weight on lane `u`. -/
structure WhirState where
  claim : E
  /-- Every fold challenge so far, the coordinates the weight is folded at. -/
  alphas : List E
  /-- The weight on the main cells, as the stock glued claims. The scalars of the three initial
  claims start at `1`, `ε`, `ε²` of level `0`, and a code switch adds the scalars `λ` and `λ²`. The
  rounds of each level multiply every scalar present by its `ε`. -/
  glued : List GluedClaim
  /-- The weight on the aux cells, folded at the `α` of the level, as a function of `α` and of
  `eqKernel α`. Entry `h` is `Σ_u eq(α, u) W_u[h]`, with `W_u[h]` the weight of aux cell `h` of
  lane `u`. It is empty at level `0`. -/
  auxWeightAt : List E → List E → List E

/-- **The state of `verifyWhir` after the rounds of a level**. The rounds fold the lanes of the
level into the one lane `F` at `α`, and the claim becomes `μ' = ⟨W', F⟩`, with `W'` the folded
weight and the mask weight. -/
structure Folded where
  claim : E
  alphas : List E
  /-- `W'` on the main cells of `F`. -/
  glued : List GluedClaim
  /-- `W'` on the carried cells `[r̄ | s̄ | v̄]` of `F`, before the pad `r_ood`. -/
  carriedWeight : List E
  /-- `eqKernel α` at the `α` of the level, which folds an opened leaf. -/
  eqs : List E

/-- **The out-of-domain weight of the carried cells before the pad**, times `λ`. Carried cell `k`
is cell `2^(d_i) + k` of `F`, so its entry is `λ eq(oodPoint, 2^(d_i) + k)`. With
`lowBits = ⌈log₂ seedMaskAuxLen⌉ ≤ d_i` (`ladder`), this is
`λ eq(oodPoint[lowBits..], 2^(d_i - lowBits))` times `eq(oodPoint[..lowBits], k)`. -/
def carriedOodWeight (level : Level) (oodPoint : List E) (lam : E) : List E :=
  let lowBits := log2Ceil level.seedMaskAuxLen
  let lamHigh := lam * eqEval (oodPoint.drop lowBits)
    (selectorPoint (2 ^ (level.mainVars - lowBits)) (level.logLaneLen - lowBits))
  ((eqKernel (oodPoint.take lowBits)).take level.seedMaskAuxLen).map (lamHigh * ·)

/-- **The batched query claims as one weight on the main cells**: the stock `inducedWeight` with
main cell `c` at the coefficient index `start + c`. `whats[q]` holds the values `What_b(K(x_q))`
for `b ≤ |point|`. The value is the plain sum

`Σ_q w_q Σ_c eq(point, c) X_(start + c)(K(x_q))`, over `c < 2^|point|`, for `start < 2^|point|`.

The fold runs over the bits of `c`, lowest first: `noCarry` sums the terms with no carry into the
next bit of `start + c`, and `carry` the others. With `start = 0` the carry stays zero, and each
bit gives the stock factor `1 + point[b] (1 + What_b)`. -/
def inducedWeight (start : Nat) (whats : List (List K)) (queryWeights point : List E) : E :=
  (List.zip queryWeights whats).foldl (fun total (weight, what) ↦
    let (noCarry, carry) := (List.zip point what).zipIdx.foldl
      (fun ((noCarry, carry) : E × E) ((coordinate, value), b) ↦
        let pNoCarry := coordinate * noCarry
        let pCarry := coordinate * carry
        if start.testBit b then
          ((noCarry + pNoCarry) * ofK value, pNoCarry + carry + pCarry + pCarry * ofK value)
        else
          (noCarry + pNoCarry + (pNoCarry + carry + pCarry) * ofK value, pCarry))
      (1, 0)
    total + weight * (noCarry + carry * ofK (what.getD point.length 0))) 0

/-- **The batched query claims of a code switch as a weight on the aux cells of the next level**,
folded at the next level's `α = alphas`, with `eqs = eqKernel α`. Here `level` is level `i` of the
code switch, the queries and `whats` are as in `inducedWeight`, and carried cell
`k = h 2^(ℓ_(i+1)) + u` is aux cell `h` of lane `u` of the next level. In a lane polynomial of
level `i`, its coefficient index is `k` for a seed or mask cell and `2^(d_i) + k` for an aux cell,
and a pad cell has none. Entry `h` is the plain sum

`Σ_q w_q Σ_u eq(α, u) φ_k X_k(K(x_q))`, with `φ_k = 1`, `What_(d_i)` or `0` for the three kinds,

as `X_(2^(d_i) + k) = What_(d_i) X_k` for `k < 2^(d_i)` (`ladder`). The basis splits as
`X_k = X_h(What_(ℓ_(i+1) + ·)) X_u` (`auxBasis`, `laneBasis`). Let `φ` be the factor of the
middle cell `h 2^(ℓ_(i+1)) + 2^(ℓ_(i+1) - 1)` and `laneSum = w_q Π_b (1 + α_b (1 + What_b))`. The
term of query `q` on aux cell `h` is `X_h (φ laneSum + Σ_u w_q eq(α, u) (φ_k + φ) X_u)`, with the
sum over the cells `k = h 2^(ℓ_(i+1)) + u` of another kind than the middle cell. -/
def inducedAuxWeight (level : Level) (whats : List (List K)) (queryWeights alphas eqs : List E) :
    List E :=
  let lanes := 2 ^ alphas.length
  let nextAuxLen := (level.seedMaskAuxLen + level.padLen) / lanes
  let kind := fun k ↦ (decide (k < level.seedMaskLen), decide (k < level.seedMaskAuxLen))
  (List.zip queryWeights whats).foldl (fun total (weight, what) ↦
    let top := what.getD level.mainVars 0
    let factor := fun k ↦
      if k < level.seedMaskLen then (1 : K) else if k < level.seedMaskAuxLen then top else 0
    let laneSum := (List.zip alphas what).foldl
      (fun product (alpha, value) ↦ product * (1 + alpha * ofK (1 + value))) weight
    let auxBasis := novelBasis (what.drop alphas.length) nextAuxLen
    let laneBasis := novelBasis what lanes
    List.zipWith (· + ·) total ((List.range nextAuxLen).map fun h ↦
      let middle := h * lanes + lanes / 2
      let corrections := (List.range lanes).filter fun u ↦ kind (h * lanes + u) != kind middle
      let sumOverLanes := ofK (factor middle) * laneSum + sumE (corrections.map fun u ↦
        weight * eqs.getD u 0 * ofK ((factor (h * lanes + u) + factor middle) * laneBasis.getD u 0))
      ofK (auxBasis.getD h 0) * sumOverLanes))
    (List.replicate nextAuxLen 0)

/-! ## The hash

leanPCS hashes with SHAKE256 (FIPS 202) read to 320 bits: the leaves and the nodes of its Merkle
trees, the out-of-domain points and the seed of the transcript. A collision among the 320-bit
digests costs `2^securityBits` hashes, which the sponge's capacity of 512 bits does not lower. -/

/-- A SHAKE256-320 digest: its `40` bytes as five little-endian 64-bit words, the first five lanes
of the last state. -/
abbrev Digest320 := Vector UInt64 5

/-- The digest of `40` bytes, five little-endian words. -/
def digestOfBytes (bytes : Bytes) : Digest320 := Vector.ofFn fun i ↦ littleEndianLane bytes i

/-- The `40` bytes of a digest. -/
def digestBytes (digest : Digest320) : Bytes := digest.toList.flatMap wordBytes

/-- **A root as the two scalars it travels in**: its first three words, then its last two and a
zero word. -/
def rootScalars (root : Digest320) : E × E :=
  (E.ofLimbs (K.ofLane root[0]) (K.ofLane root[1]) (K.ofLane root[2]),
    E.ofLimbs (K.ofLane root[3]) (K.ofLane root[4]) 0)

section Hash

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- The last block of SHAKE256: the remaining `0` to `135` bytes, `0x1F` after them, zeros, and
`padLast` XORed into the last byte of the block. -/
def shakePadBlock (remainingBytes : Bytes) : Bytes :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ 0x1F)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of `136` bytes, then the
padded last block (`shakePadBlock`), which holds the remaining `0` to `135` bytes. -/
def shakeAbsorbWith : (wholeBlockCount : Nat) → KeccakState → Bytes → M KeccakState
  | 0, state, data => absorbBlockWith π state (shakePadBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    shakeAbsorbWith wholeBlockCount state (data.drop rate)

/-- **SHAKE256-320** over `π`: SHAKE256 (FIPS 202) of `data`, read to 320 bits, the first five
lanes of the state after the last block. -/
def shake256_320With (data : Bytes) : M Digest320 := do
  let state ← shakeAbsorbWith π (data.length / rate) (Vector.replicate 25 0) data
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3,
    Keccak.lane state 4]

/-- A leaf of the Merkle tree: the hash of its words, little-endian. -/
def hashLeafWith (leaf : List K) : M Digest320 := shake256_320With π (leaf.flatMap K.toBytes)

/-- A node of the Merkle tree: the hash of its two children, left then right. -/
def hashPairWith (left right : Digest320) : M Digest320 :=
  shake256_320With π (digestBytes left ++ digestBytes right)

end Hash

/-! ## The opening with completed leaves

`PcsProgram` is the stock language `VerifierProgram` with its own roots and openings, those of
the tree of SHAKE256-320: a leaf is a row of `row` words of the proof, and `query` takes a function
`complete x leaf`, which the verifier applies to the leaf `x` before it hashes it. At the last
level it appends the three words of `P_g(x)`. A stock program that reads no root and opens nothing
is a `PcsProgram` (`PcsProgram.lift`). -/

/-- The verifier language of leanPCS: `VerifierProgram`, with roots and openings of its own. -/
inductive PcsProgram (A : Type) : Type where
  | ret (a : A)
  | fail
  /-- Read the next prover scalar, absorbed into the sponge. -/
  | read (k : E → PcsProgram A)
  /-- Sample a challenge, squeezed from the sponge. -/
  | sample (k : E → PcsProgram A)
  /-- Check a proof of work of `bits` bits, the nonce read, absorbed and permuted. The programs
  build it with `bits ≥ 1` only (`grindProofOfWork`). -/
  | grind (bits : Nat) (k : PcsProgram A)
  /-- Read a Merkle root as its two scalars (`rootScalars`), absorbed, the committed matrix being
  `2^height` leaves, each its row of `row` words, then completed. -/
  | commit (height row : Nat) (k : PcsProgram A)
  /-- Open the `i`-th commitment at `positions`, each leaf completed by `complete` (`openWith`);
  continue with the completed leaves. -/
  | query (i : Nat) (positions : List Nat) (complete : Nat → List K → List K)
      (k : List (List K) → PcsProgram A)

namespace PcsProgram

variable {A B : Type}

def bind : PcsProgram A → (A → PcsProgram B) → PcsProgram B
  | ret a, continuation => continuation a
  | fail, _ => fail
  | read k, continuation => read fun x ↦ (k x).bind continuation
  | sample k, continuation => sample fun x ↦ (k x).bind continuation
  | grind bits k, continuation => grind bits (k.bind continuation)
  | commit height row k, continuation => commit height row (k.bind continuation)
  | query i ps complete k, continuation =>
    query i ps complete fun leaves ↦ (k leaves).bind continuation

instance : Monad PcsProgram where
  pure := ret
  bind := bind

/-- A stock program that reads scalars, samples and grinds. A stock root or opening, which is of
the tree of Keccak-256, is no move of leanPCS: the program fails there. -/
def lift : VerifierProgram A → PcsProgram A
  | .ret a => ret a
  | .fail => fail
  | .read k => read fun x ↦ lift (k x)
  | .sample k => sample fun x ↦ lift (k x)
  | .grind bits k => grind bits (lift k)
  | .commit _ _ _ _ => fail
  | .query _ _ _ => fail

instance : MonadLift VerifierProgram PcsProgram := ⟨lift⟩

/-- Read a commitment to `2^height` leaves of `row` words. -/
def readCommitment (height row : Nat) : PcsProgram Unit := commit height row (ret ())

/-- The `query` move that returns the completed leaves. -/
def queryOpenings (i : Nat) (positions : List Nat) (complete : Nat → List K → List K) :
    PcsProgram (List (List K)) :=
  query i positions complete ret

end PcsProgram

/-- The state of a run: the sponge, the bytes not yet read, and the roots read so far, each with
the height of its tree and the width of its rows. -/
structure PcsState where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest320 × Nat × Nat)

/-- A digest from the back: the last `40` bytes. -/
def takeDigestBack (bytes : Bytes) : Option (Digest320 × Bytes) :=
  (takeBytesBack 40 bytes).map fun (digest, rest) ↦ (digestOfBytes digest, rest)

/-- A root from the front, as its two scalars (`rootScalars`): the root, the scalars and the bytes
left, if the last word of the second scalar is zero. -/
def takeRoot (bytes : Bytes) : Option (Digest320 × E × E × Bytes) := do
  let (low, bytes) ← takeScalar bytes
  let (high, bytes) ← takeScalar bytes
  guard (high.c2 = 0)
  pure (#v[low.c0.lane, low.c1.lane, low.c2.lane, high.c0.lane, high.c1.lane], low, high, bytes)

/-- Node `i` beside its sibling: the index of the parent, the left node and the right one. -/
def beside (i : Nat) (node sibling : Digest320) : Nat × Digest320 × Digest320 :=
  if i % 2 = 0 then (i / 2, node, sibling) else (i / 2, sibling, node)

/-- One level of the nodes of an opening, ascending, each beside its sibling: the next node where
it is the sibling, else a digest read from the back. -/
def pairUp : List (Nat × Digest320) → Bytes → Option (List (Nat × Digest320 × Digest320) × Bytes)
  | [], bytes => some ([], bytes)
  | [(i, node)], bytes =>
    (takeDigestBack bytes).map fun (sibling, bytes) ↦ ([beside i node sibling], bytes)
  | (i, node) :: (j, next) :: rest, bytes =>
    if i % 2 = 0 ∧ j = i + 1 then
      (pairUp rest bytes).map fun (pairs, bytes) ↦ ((i / 2, node, next) :: pairs, bytes)
    else do
      let (sibling, bytes) ← takeDigestBack bytes
      let (pairs, bytes) ← pairUp ((j, next) :: rest) bytes
      pure (beside i node sibling :: pairs, bytes)
termination_by nodes => nodes.length

section Run

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- Climb `height` levels from `nodes`, ascending, reading from the back each sibling that no node
gives: the nodes reached and the bytes left before those read. -/
def climbLevels : Nat → List (Nat × Digest320) → Bytes →
    M (Option (List (Nat × Digest320) × Bytes))
  | 0, nodes, bytes => pure (some (nodes, bytes))
  | height + 1, nodes, bytes => match pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let parents ← pairs.mapM fun (i, left, right) ↦ do pure (i, ← hashPairWith π left right)
      climbLevels height parents bytes

/-- **Open a commitment** at `positions` from the back of the proof's bytes, a token at a time, as
the stock `Compile.openWith` in the tree of SHAKE256-320, with `complete x` applied to each leaf
`x` before it is hashed: the leaves at the distinct positions, ascending, each a row of `row`
words read, then completed; then, a level at a time from the leaves up, each node beside its
sibling, a digest read where no other node gives it. It rejects on a missing byte or unless every
node reached at the top is `root`, and otherwise gives the completed leaves in query order and the
bytes left before those read. -/
def openWith (root : Digest320) (height row : Nat) (complete : Nat → List K → List K)
    (positions : List Nat) (bytes : Bytes) : M (Option (List (List K) × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (Nat × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, complete q words)], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← hashLeafWith π leaf)
    match ← climbLevels π height nodes bytes with
    | none => pure none
    | some (top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []), bytes))
      else pure none

/-- **The compiled reading of a program**, as the stock `Compile.run`, in the tree of SHAKE256-320
and with the leaves of each opening completed (`openWith`): run it on the state, every challenge
squeezed out of the sponge and every opening authenticated; `none` on rejection, the bytes running
out included. A commitment reads the two scalars of its root, absorbs them, and rejects unless the
last word of the second is zero (`takeRoot`). -/
def run {A : Type} : PcsProgram A → PcsState → M (Option (A × PcsState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb π s.sponge x dsObserve
      run (k x) { s with sponge := sponge, proof := rest }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    run (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      if powOk bits pow then run k { s with sponge := sponge, proof := rest }
      else pure none
    | _, _ => pure none
  | .commit height row k, s => match takeRoot s.proof, s.sponge.ground with
    | some (root, low, high, rest), none => do
      let sponge ← absorb π s.sponge low dsObserve
      let sponge ← absorb π sponge high dsObserve
      let roots := s.roots ++ [(root, height, row)]
      run k { s with sponge := sponge, proof := rest, roots := roots }
    | _, _ => pure none
  | .query i ps complete k, s => match s.roots[i]? with
    | some (root, height, row) => do
      match ← openWith π root height row complete ps s.proof with
      | some (leaves, rest) => run (k leaves) { s with proof := rest }
      | none => pure none
    | none => pure none

end Run

/-! ## The steps of a level -/

/-- **The state of level `0` at its `ε`**: the initial claims `(point, value)` batched with the
powers `1, ε, ε², ...`. The claim is the sum of the values times the powers, and the weight on the
words is the sum of `eq(point, ·)` times the powers, each a glued claim. -/
def initialState (epsilon : E) (claims : List (List E × E)) : WhirState :=
  let scalars := powers epsilon claims.length
  { claim := dot scalars (claims.map (·.2))
    alphas := []
    glued := List.zipWith (fun scalar (point, _) ↦ ⟨scalar, 0, eqEval point⟩) scalars claims
    auxWeightAt := fun _ _ ↦ [] }

/-- `rounds` sumcheck rounds of degree `2` from `claim`, as the stock `sumcheck` in plain mode,
the challenge of each round after a grind of `bits` bits: the challenges in order, and the final
claim. -/
def groundSumcheck (bits : Nat) : Nat → E → VerifierProgram (List E × E)
  | 0, claim => return ([], claim)
  | rounds + 1, claim => do
    let message ← sumcheckRoundPoly 3 claim none
    VerifierProgram.grindProofOfWork bits
    let challenge ← VerifierProgram.sampleChallenge
    let (point, final) ← groundSumcheck bits rounds (polyEval message challenge)
    return (challenge :: point, final)

/-- **Step 3** of ZOOK Construction 11.1, at a level with `state`, the mask sum `μ̃` and the
batching challenge `ε` of steps 1 and 2. The verifier runs `ℓ_i` sumcheck rounds on `μ̃ + ε μ`,
lowest lane bit first, each `α` after a grind (`groundSumcheck`). The new weight is ZOOK eq. (12):
`ε` times the weight folded at `α`, and `sl_U(α, m)` on the mask cells. -/
def sumcheckRounds (level : Level) (maskSum epsilon : E) (state : WhirState) :
    PcsProgram Folded := do
  let (alphas, claim) ← groundSumcheck level.foldGrindingBits level.fold
    (maskSum + epsilon * state.claim)
  let eqs := eqKernel alphas
  return {
    claim := claim
    alphas := state.alphas ++ alphas
    glued := state.glued.map fun glued ↦ { glued with scalar := epsilon * glued.scalar }
    carriedWeight := List.replicate level.seedLen 0 ++ maskWeight level.maskLen (sumE alphas) ++
      (state.auxWeightAt alphas eqs).map (epsilon * ·)
    eqs := eqs }

/-- **Step 4** of ZOOK Construction 11.1, the code switch from `level` to `next`. The claim
becomes `μ' + λ oodValue + λ² Σ_q λ^q P_F(x_q)`, where `P_F(x_q)` is the opened leaf `x_q` folded
at `α`, the dot product of its lanes with `eqKernel α`. The weight gains these terms:

* on the main cells, `λ eq(oodPoint, (point, 0))` and `λ²` times `inducedWeight`;
* on the carried cells before the pad, `carriedOodWeight`;
* on the pad, `λ β`;
* on the aux cells of `next`, `λ²` times `inducedAuxWeight`, at the `α` of `next`.

It returns the state and `β`. -/
def codeSwitch (index : Nat) (level next : Level) (folded : Folded) :
    PcsProgram (WhirState × List E) := do
  PcsProgram.readCommitment next.logDomain (3 * 2 ^ next.fold)
  let oodPoint ← VerifierProgram.sampleChallenges level.logLaneLen
  let betas ← VerifierProgram.sampleChallenges level.padLen
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries level.logDomain level.queries
  let lam ← VerifierProgram.sampleChallenge
  let queryWeights := powers lam queries.length
  let whats := queries.map (subspaceAtLeaf level)
  let leaves ← PcsProgram.queryOpenings index queries fun _ leaf ↦ leaf
  -- The lanes of an opened leaf: one word of `K` a lane at level `0`, three words a lane after.
  let lanesOf : List K → List E := fun leaf ↦ if index = 0 then leaf.map ofK else extRow leaf
  let batched := sumE (List.zipWith (fun leaf queryWeight ↦
    queryWeight * dot folded.eqs (lanesOf leaf)) leaves queryWeights)
  let oodWeight := fun point ↦
    eqEval oodPoint (point ++ List.replicate (level.logLaneLen - level.mainVars) 0)
  -- The weight on the carried cells and the pad, which are the aux cells of the lanes of `next`.
  let auxWeight := List.zipWith (· + ·) folded.carriedWeight
    (carriedOodWeight level oodPoint lam) ++ betas.map (lam * ·)
  let lanes := 2 ^ next.fold
  return ({
    claim := folded.claim + lam * oodValue + lam * lam * batched
    alphas := folded.alphas
    glued := folded.glued ++ [⟨lam, folded.alphas.length, oodWeight⟩,
      ⟨lam * lam, folded.alphas.length, inducedWeight level.seedMaskLen whats queryWeights⟩]
    auxWeightAt := fun alphas eqs ↦ List.zipWith (· + ·)
      ((List.range next.auxLen).map fun h ↦ dot eqs ((auxWeight.drop (h * lanes)).take lanes))
      ((inducedAuxWeight level whats queryWeights alphas eqs).map (lam * lam * ·)) }, betas)

/-- **Step 5** of ZOOK Construction 11.1, the base case at the last level. The prover sends
`μ* = ⟨W', g⟩`, grinds, receives `γ*` and discloses `answer = g + γ* F` in the weight order. The
verifier checks `⟨W', answer⟩ = μ* + γ* μ'` by a sumcheck on the main cells of `answer`. The part
`⟨carriedWeight, answer[2^(d_i)..]⟩` of the seed, mask and aux cells goes into the start of the
sumcheck (`E` has characteristic 2). Each glued claim reads the terminal point from its
`foldStart` on. The verifier completes the opened leaf `x` with `P_g(x) = P_answer(x) + γ* P_F(x)`,
where `P_F(x)` is the leaf folded at `α`, the dot product of its lanes with `eqKernel α`. -/
def baseCase (index : Nat) (level : Level) (folded : Folded) : PcsProgram Unit := do
  let muStar ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork level.foldGrindingBits
  let gammaStar ← VerifierProgram.sampleChallenge
  let answer ← VerifierProgram.readScalars level.laneLen
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries level.logDomain level.queries
  let main := 2 ^ level.mainVars
  let (tail, claim) ← sumcheck
    (muStar + gammaStar * folded.claim + dot folded.carriedWeight (answer.drop main)) 3
    (List.replicate level.mainVars none)
  let point := folded.alphas ++ tail
  let weight := folded.glued.foldl
    (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart)) 0
  VerifierProgram.require (weight * multilinearEval (answer.take main) tail = claim)
  let coefficients := toCoefficientOrder level answer
  let _ ← PcsProgram.queryOpenings index queries fun x row ↦
    let gAtLeaf := novelEval coefficients (subspaceAtLeaf level x) +
      gammaStar * dot folded.eqs (extRow row)
    row ++ [gAtLeaf.c0, gAtLeaf.c1, gAtLeaf.c2]

/-- **Level `index` from step 3 and every level after it**, at the `μ̃` and `ε` of level `index`
and from `state`. It returns `β` of each code switch in order, which the honest prover checks. -/
def whirLevels : (index : Nat) → List Level → (maskSum epsilon : E) → WhirState →
    PcsProgram (List (List E))
  | _, [], _, _, _ => PcsProgram.fail
  | index, level :: rest, maskSum, epsilon, state => do
    let folded ← sumcheckRounds level maskSum epsilon state
    match rest with
    | [] =>
      baseCase index level folded
      return []
    | next :: _ =>
      let (state, betas) ← codeSwitch index level next folded
      -- Step 1 and step 2 of the next level.
      let maskSum ← VerifierProgram.readScalar
      let epsilon ← VerifierProgram.sampleChallenge
      return betas :: (← whirLevels (index + 1) rest maskSum epsilon state)

/-- **The verifier's program of the WHIR opening** on `levels` of the initial claims
`(point, value)`, the root of level `0` being commitment `0`: the initial claims batched by the
powers of `ε` of level `0`, each glued with the weight `eq(point, ·)` on the words. -/
def verifyWhir (levels : List Level) (claims : List (List E × E)) :
    PcsProgram (List (List E)) := do
  -- Steps 1 and 2 of level `0`. Its `ε` batches the initial claims before step 3.
  let maskSum ← VerifierProgram.readScalar
  let epsilon ← VerifierProgram.sampleChallenge
  whirLevels 0 levels maskSum epsilon (initialState epsilon claims)

/-! ## The claim and its bytes -/

/-- The version of the claim's bytes. -/
def version : Nat := 1

/-- **A commitment** to `2^n` words with the multilinear extension `f`: the Merkle root of level
`0` and the values `f` takes at the two points that `n` and the root fix (`oodPointsWith`). Except
with a probability that the knowledge-soundness bound counts, the two values select at most one
polynomial near the committed oracle. -/
structure Commitment where
  root : Digest320
  oodValues : E × E

/-- **A claim** on `2^n` committed words: their multilinear extension takes `value` at `point`. The
commitment is given separately. -/
structure PcsClaim (n : Nat) where
  point : Vector E n
  value : E

/-- **The 24 bytes of an element** `c_0 + c_1 y + c_2 y²` of `E`: the integer
`c_0 + c_1 2^64 + c_2 2^128`, big-endian, as the EVM holds an integer. They are the little-endian
bytes `E.toBytes` in reverse order. -/
def elementBytes (x : E) : Bytes := x.toBytes.reverse

/-- The element of `E` whose `elementBytes` are the last 24 bytes of `bytes`, with zeros on the left
if `bytes` is shorter. `decodeClaim` rejects a claim of the wrong length. -/
def elementOfBytes (bytes : Bytes) : E :=
  let limb := fun index ↦ K.ofLane (littleEndianLane bytes.reverse index)
  E.ofLimbs (limb 0) (limb 1) (limb 2)

/-- The bytes of a commitment: the root, then the two values. -/
def Commitment.bytes (commitment : Commitment) : Bytes :=
  digestBytes commitment.root ++ elementBytes commitment.oodValues.1 ++
    elementBytes commitment.oodValues.2

/-- **The bytes of a claim**: the header `[version, n]` of one byte each, then the commitment, the
point and the value. -/
def claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) : Bytes :=
  [version.toUInt8, shape.n.toUInt8] ++ commitment.bytes ++
    claim.point.toList.flatMap elementBytes ++ elementBytes claim.value

/-- **The claim that `bytes` encode** at the rate exponent `logInvRate`: the valid shape, the
commitment and the claim whose `claimBytes` are `bytes`, if there are any. -/
def decodeClaim (logInvRate : Nat) (bytes : Bytes) :
    Option ((shape : Shape) × Commitment × PcsClaim shape.n) := do
  let _ :: n :: rest := bytes | none
  let shape : Shape := ⟨n.toNat, logInvRate⟩
  let (root, rest) ← takeBytes 40 rest
  let element := fun k ↦ elementOfBytes ((rest.drop (24 * k)).take 24)
  let commitment : Commitment := ⟨digestOfBytes root, (element 0, element 1)⟩
  let claim : PcsClaim shape.n := ⟨Vector.ofFn fun j ↦ element (j + 2), element (shape.n + 2)⟩
  guard (shape.Valid ∧ claimBytes shape commitment claim = bytes)
  pure ⟨shape, commitment, claim⟩

/-! ## The verifier -/

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The out-of-domain points** of a root, over `π`. Coordinate `b` of point `index ∈ {0, 1}` is
the element of the last 24 bytes of the Keccak-256 hash of `leanPCS-ood`, the version, `n`, the
root, `index` and `b`. -/
def oodPointsWith (shape : Shape) (root : Digest320) : M (List E × List E) := do
  let coordinate := fun index b : Nat ↦ do
    let digest ← keccak256With π ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [index.toUInt8, b.toUInt8])
    pure (elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24)))
  let point := fun index ↦ (List.range shape.n).mapM (coordinate index)
  pure (← point 0, ← point 1)

/-- **The sponge's seed of an opening**, over `π`, as the stock `spongeSeedWith`: `π` of the stock
seed input (`seedInput`) from the SHAKE256-320 hash of the claim's bytes, its first four words the
IV and its fifth the first word of the public input, the others zero. -/
def claimSeedWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    M KeccakState := do
  let digest ← shake256_320With π (claimBytes shape commitment claim)
  π (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- **The three claims of an opening**, each a point and the value of `f` there: the claim, then
the two values of the commitment at its out-of-domain points (`oodPointsWith`). -/
def initialClaims {n : Nat} (commitment : Commitment) (claim : PcsClaim n)
    (oodPoints : List E × List E) : List (List E × E) :=
  [(claim.point.toList, claim.value), (oodPoints.1, commitment.oodValues.1),
    (oodPoints.2, commitment.oodValues.2)]

/-- **The verifier of an opening** of `claim` on `commitment` at a shape, over `π`. It rejects a
shape with no levels, and otherwise runs `verifyWhir` on the three claims (`initialClaims`) from
`claimSeedWith`, the root of level `0` as commitment `0`, its leaves of `2^(ℓ_0)` words. Every
byte of the proof must be read. -/
def verifyWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M Bool :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoints ← oodPointsWith π shape commitment.root
    let seed ← claimSeedWith π shape commitment claim
    let program := verifyWhir levels (initialClaims commitment claim oodPoints)
    let roots := [(commitment.root, first.logDomain, shape.lanes)]
    match ← run π program ⟨⟨seed, [], none⟩, proof, roots⟩ with
    | some (_, s) => pure s.proof.isEmpty
    | none => pure false
  | _ => pure false

/-- **The verifier on bytes**, over `π`: it decodes the claim at the rate exponent `logInvRate`
(`decodeClaim`) and verifies the opening `proof` of it. The bytes do not hold the rate exponent. -/
def verifyBytesWith (logInvRate : Nat) (bytes proof : Bytes) : M Bool :=
  match decodeClaim logInvRate bytes with
  | none => pure false
  | some ⟨shape, commitment, claim⟩ => verifyWith π shape commitment claim proof

end Verify

end LeanPcs

end
