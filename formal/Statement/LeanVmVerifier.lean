module

/-!
# The leanVM verifier: its constants

The leanVM verifier, in reading order:

* this file: the WHIR parameters, the security target and the grinding rule, the stacked claims'
  cap; a test outside `formal/` reads `queryTable` and these constants from this file by path;
* `Verifier/Transcript.lean`: the duplex sponge, the Merkle openings, and a program
  `VerifierProgram` of a small language, which `runProof` reads on a proof over a permutation
  `π : KeccakState → m KeccakState` in any monad `m`;
* `Verifier/Multilinear.lean`, `Verifier/Layout.lean`, `Verifier/Bus.lean`, `Verifier/Whir.lean`,
  `Verifier/Keccak.lean`, `Verifier/RingSwitch.lean`: the arithmetic, the layout, the sumchecks
  and the bus, the WHIR opening, Keccak by GKR, ring switching;
* `Verifier/Lib.lean`: the verifier, `verifyWith π bytecode publicInput proof`, and the deferring
  verifier `verifyDeferred`, which an aggregate runs on a child's proof (`verifyBusBalance` says
  how they differ).
-/

@[expose] public section

/-!
## The WHIR parameters

The deployed WHIR parameters: the ladder geometry (`ladderShape`) and the query counts
(`queryTable`). The specification describes the protocol these parameters instantiate (Annex B,
`fig:protocol`, `doc/leanvm/body/b-polynomial-commitment-scheme.tex`) and gives no numbers.

An opening of a stack of `2^μ` elements of `K` at rate `2^-R` runs a *ladder* of levels
(`ladderShape`): each level folds some variables, opens `queries` positions and, but for the last,
commits its folded lane; the final level closes the variables that remain with a sumcheck.
-/

namespace LeanVM.Parameters.Whir

/-- Variables folded at level 0: the lane fold. -/
def initialFold : Nat := 6

/-- Variables folded at every later level. -/
def subsequentFold : Nat := 4

/-- Bits the Reed-Solomon domain shrinks by after level 0, so that the rate exponent rises by
`initialFold - initialReduction`. -/
def initialReduction : Nat := 3

/-- Bits the domain shrinks by after every later level. -/
def subsequentReduction : Nat := 1

/-- Folding stops once at most this many variables remain; the final level closes them with a
sumcheck. -/
def residualMaxLog : Nat := 5

/-- Grinding bits before each level's query positions are sampled. -/
def queryGrindingBits : Nat := 17

/-- Grinding bits before each fold round's `(α, β)`. -/
def foldGrindingBits : Nat := 7

/-- Grinding bits before the stacked opening's batching: the ring-switching map and `λ`. A
non-final level's `λ` is drawn with its query positions, in the same message, after their grind. -/
def batchGrindingBits : Nat := 13

/-- Grinding bits before every commitment's out-of-domain point, the stack's (`readOod`) and
each later level's. -/
def oodGrindingBits : Nat := 15

/-- The smallest stack the PCS commits, a smaller witness padded up to it. -/
def minLogStack : Nat := 16

/-- The largest stack the PCS commits, the cap every size shares. -/
def maxLogStack : Nat := 30

/-- One level of an opening: the number of fold rounds it makes (`ℓ_i`), the rate exponent of
the code its commitment is in (`ν_i`), and the number of positions queried (`ω_i`), in the
notation of Annex B. -/
structure Level where
  /-- `ℓ_i`: the fold rounds it makes. -/
  fold : Nat
  /-- `ν_i`: the rate exponent of its commitment's code. -/
  logInvRate : Nat
  /-- `ω_i`: the positions queried. -/
  queries : Nat
  deriving DecidableEq

/-- The levels after the first, as pairs (fold, rate exponent): while more than `residualMaxLog`
variables remain, fold `subsequentFold` of them (or all that remain) at the rate exponent the
previous level's fold and the pending domain reduction give. `fuel` bounds the recursion; every
level folds at least one variable, so `remaining` fuel is enough. -/
def levelsFrom : (fuel remaining prevFold prevRate reduction : Nat) → List (Nat × Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, remaining, prevFold, prevRate, reduction =>
    if remaining ≤ residualMaxLog then []
    else
      let rate := prevRate + prevFold - reduction
      let fold := min subsequentFold remaining
      (fold, rate) :: levelsFrom fuel (remaining - fold) fold rate subsequentReduction

/-- The ladder geometry of a `μ`-variable stack at rate exponent `logInvRate`: level 0 folds
`initialFold` at that rate, then `levelsFrom`. -/
def ladderShape (μ logInvRate : Nat) : List (Nat × Nat) :=
  (initialFold, logInvRate) ::
    levelsFrom μ (μ - initialFold) initialFold logInvRate initialReduction

/-- The query counts: row `R - 1` for the rate exponent `R`, entry `μ - minLogStack` for the
stack size `μ`, one count per level. They are tabulated, not derived: a search minimises each
level's queries subject to the round-by-round target `2^-securityBits` of Annex B's Theorem
`thm:rbr`, through an exact integer check of each count, which this file does not restate. -/
def queryTable : List (List (List Nat)) := [
  [[230, 60, 42], [225, 58, 38], [222, 57, 35], [220, 56, 34], [219, 55, 33, 27],
   [218, 55, 32, 25], [218, 55, 32, 24], [218, 55, 32, 23], [218, 55, 32, 23, 20],
   [218, 55, 32, 23, 19], [218, 55, 32, 23, 18], [218, 55, 32, 23, 18], [218, 55, 32, 23, 18, 16],
   [218, 55, 32, 23, 18, 15], [218, 55, 32, 23, 18, 15]],
  [[112, 47, 35], [111, 46, 32], [110, 45, 31], [110, 45, 29], [109, 44, 29, 24],
   [109, 44, 28, 23], [109, 44, 28, 22], [109, 44, 28, 21], [109, 44, 28, 21, 18],
   [109, 44, 28, 21, 17], [109, 44, 28, 21, 17], [109, 44, 28, 21, 17], [109, 44, 28, 21, 17, 15],
   [109, 44, 28, 21, 17, 15], [109, 44, 28, 21, 17, 15]],
  [[74, 39, 30], [74, 38, 28], [73, 37, 27], [73, 37, 26], [73, 37, 25, 22],
   [73, 37, 25, 20], [73, 37, 25, 20], [73, 37, 25, 19], [73, 37, 25, 19, 17], [73, 37, 25, 19, 16],
   [73, 37, 25, 19, 16], [73, 37, 25, 19, 16], [73, 37, 25, 19, 16, 15], [73, 37, 25, 19, 16, 14],
   [73, 37, 25, 19, 16, 15]],
  [[56, 33, 27], [55, 32, 25], [55, 32, 24], [55, 32, 23], [55, 32, 23, 20],
   [55, 32, 23, 19], [55, 32, 23, 18], [55, 32, 23, 18], [55, 32, 23, 18, 16], [55, 32, 23, 18, 15],
   [55, 32, 23, 18, 15], [55, 32, 23, 18, 15], [55, 32, 23, 18, 15, 14], [55, 32, 23, 18, 16, 14],
   [55, 32, 23, 18, 16, 14]]]

/-- The window the parameters are defined on: the stacking window and the rate exponents `1`
to `4`. -/
def Admissible (μ logInvRate : Nat) : Prop :=
  minLogStack ≤ μ ∧ μ ≤ maxLogStack ∧ 1 ≤ logInvRate ∧ logInvRate ≤ 4

instance {μ logInvRate : Nat} : Decidable (Admissible μ logInvRate) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The ladder of an admissible stack size and rate: the geometry of `ladderShape` paired with
the tabulated query counts, level by level. `none` outside the window, and `none` if the table did
not have one count per level, so that no level is silently dropped. It takes the stack size `μ`;
the proof announces the rate exponent with the sizes. -/
def ladder (μ logInvRate : Nat) : Option (List Level) :=
  if Admissible μ logInvRate then
    let geometry := ladderShape μ logInvRate
    let queries := (queryTable.getD (logInvRate - 1) []).getD (μ - minLogStack) []
    if geometry.length = queries.length then
      some (List.zipWith (fun (g : Nat × Nat) q ↦ ⟨g.1, g.2, q⟩) geometry queries)
    else none
  else none

end LeanVM.Parameters.Whir

/-! ## The security target and the stacked claims' cap -/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

/-- Every verifier message's round-by-round error, after its grind, is at most
`2^-securityBits`. -/
def securityBits : Nat := 125

/-- The grind before a verifier message whose round-by-round error is `numerator / |E|`,
`|E| = 2^128`: the fewest bits that bring it to `2^-securityBits`. -/
def grindingBits (numerator : Nat) : Nat :=
  (if numerator ≤ 1 then 0 else Nat.log2 (numerator - 1) + 1) - (128 - securityBits)

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

/-- The stacked opening's batching is accounted for up to this many claims, the ring-switched
one included. -/
def maxStackedClaims : Nat := 512

end LeanVM.Protocol.Verifier

end
