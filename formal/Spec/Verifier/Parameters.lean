module


/-!
# The leanVM verifier: its constants

The leanVM verifier, in reading order:

* this file: the WHIR parameters, the security target, the stacked claims' cap; a test outside `formal/` reads `queryTable` and these constants from this file by path;
* `Verifier/Transcript.lean`: the duplex sponge, the Merkle openings, and a program
  `VerifierProgram` of a small language, which `runProof` reads on a proof over a permutation
  `π : KeccakState → m KeccakState` in any monad `m`;
* `Verifier/Multilinear.lean`, `Verifier/Layout.lean`, `Verifier/Bus.lean`, `Verifier/Whir.lean`,
  `Verifier/Keccak.lean`, `Verifier/RingSwitch.lean`: the arithmetic, the layout, the sumchecks
  and the bus, the WHIR opening, Keccak by GKR, ring switching;
* `Verifier/Lib.lean`: the verifier, `verifyWith π bytecode publicInput proof`, and the deferring
  verifier `verifyDeferred`, which an aggregate runs on a child's proof (`claimedBytecodeValue`
  says how they differ).
-/

@[expose] public section

/-!
## The WHIR parameters

The deployed WHIR parameters: the ladder geometry (`ladderShape`) and the query counts
(`queryTable`). The specification describes the protocol these parameters instantiate (Annex C,
`fig:protocol`, `doc/leanvm/body/c-polynomial-commitment-scheme.tex`) and gives no numbers.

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

/-- Grinding bits before each level's query positions are sampled, and a non-final level's `λ`,
drawn in the same message. No other verifier message grinds. -/
def queryGrindingBits : Nat := 17

/-- The smallest stack the PCS commits, a smaller witness padded up to it. -/
def minLogStack : Nat := 16

def maxLogStack : Nat := 32

/-- One level of an opening, in the notation of Annex C. -/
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

/-- The ladder's geometry, a pair (fold, rate exponent) per level, for a stack of `2^μ` elements at
rate exponent `logInvRate`. -/
def ladderShape (μ logInvRate : Nat) : List (Nat × Nat) :=
  (initialFold, logInvRate) ::
    levelsFrom μ (μ - initialFold) initialFold logInvRate initialReduction

/-- The query counts: row `R - 1` for the rate exponent `R`, entry `μ - minLogStack` for the
stack size `μ`, one count per level. They are tabulated, not derived: a search minimises each
level's queries subject to the round-by-round target `2^-securityBits` of Annex C's Theorem
`thm:rbr`, through an exact integer check of each count, which this file does not restate. -/
def queryTable : List (List (List Nat)) := [
  [[222, 56, 30], [222, 56, 31], [222, 56, 32], [222, 56, 32], [222, 56, 32, 22], [223, 56, 32, 22],
   [223, 56, 32, 22], [223, 56, 32, 23], [223, 56, 32, 23, 17], [223, 56, 32, 23, 17],
   [223, 56, 32, 23, 17], [223, 56, 32, 23, 18], [223, 56, 32, 23, 18, 14],
   [223, 56, 32, 23, 18, 14], [223, 56, 32, 23, 18, 14], [223, 56, 32, 23, 18, 14],
   [223, 56, 32, 23, 18, 14, 12]],
  [[111, 45, 27], [111, 45, 28], [112, 45, 28], [112, 45, 28], [112, 45, 28, 20], [112, 45, 28, 20],
   [112, 45, 28, 21], [112, 45, 28, 21], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16],
   [112, 45, 28, 21, 16], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16, 13],
   [112, 45, 28, 21, 16, 13], [112, 45, 28, 21, 16, 13], [112, 45, 28, 21, 16, 14],
   [112, 45, 28, 21, 16, 14, 11]],
  [[74, 37, 24], [74, 37, 25], [75, 37, 25], [75, 37, 25], [75, 37, 25, 18], [75, 37, 25, 19],
   [75, 37, 25, 19], [75, 38, 25, 19], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15],
   [75, 38, 25, 19, 15], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15, 13], [75, 38, 25, 19, 15, 13],
   [75, 38, 25, 19, 15, 13], [75, 38, 25, 19, 15, 13], [75, 38, 25, 19, 15, 13, 11]],
  [[56, 32, 22], [56, 32, 22], [56, 32, 22], [56, 32, 23], [56, 32, 23, 17], [56, 32, 23, 17],
   [56, 32, 23, 17], [56, 32, 23, 18], [56, 32, 23, 18, 14], [56, 32, 23, 18, 14],
   [56, 32, 23, 18, 14], [56, 32, 23, 18, 14], [56, 32, 23, 18, 14, 12], [56, 32, 23, 18, 14, 12],
   [56, 32, 23, 18, 14, 12], [56, 32, 23, 18, 14, 12], [56, 32, 23, 18, 14, 12, 10]]]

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
`2^-securityBits`. Outside the WHIR queries an error is at most `N / |E|`, `|E| = 2^192`, with
`N ≤ 2^64` (the stack's out-of-domain sample binds its commitment to one polynomial), so no other
message grinds. -/
def securityBits : Nat := 128

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

/-- The stacked opening's batching is accounted for up to this many claims, the ring-switched
one included. -/
def maxStackedClaims : Nat := 512

end LeanVM.Protocol.Verifier

end
