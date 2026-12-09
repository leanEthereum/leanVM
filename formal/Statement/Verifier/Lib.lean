module

public import Statement.Verifier.Bus
public import Statement.Verifier.Whir
public import Statement.Verifier.Keccak
public import Statement.Verifier.RingSwitch

/-!
# The leanVM verifier

`verifyExecution` is the verifier in the verifier language, one `VerifierProgram` function per
numbered step. The seed and the check that the proof is consumed are the compiled verifier's
(`verifyWith`, `runProof`).
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile
open LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- The announced sizes, read and checked, and the layout they give: the layout and the WHIR rate
exponent. -/
def readAnnouncedSizes (bytecode : List K) : VerifierProgram (Layout × Nat) := do
  let announced ← VerifierProgram.readScalars (2 + tables.length)
  VerifierProgram.require (announced.all fun value ↦ value.limb 1 = 0)
  let logMemory := kToNat ((announced.headD 0).limb 0)
  let tableRows := ((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)
  let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
  VerifierProgram.require (1 ≤ logInverseRate ∧ logInverseRate ≤ 4)
  let layout ← liftOption (buildLayout bytecode logMemory tableRows)
  VerifierProgram.require (Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack)
  return (layout, logInverseRate)

/-- Step 4, the table sumcheck at the bus point: a grind for the batch's degree in `xi`, its
`nConstraints + nTrees` powers less one, then `xi`; each table's point and evaluations. -/
def tablePhase (layout : Layout) (bus : BusResult) : VerifierProgram (List (List E × List E)) := do
  let nConstraints := (tables.map Table.nConstraints).sum
  let nPowers := nConstraints + nTrees
  VerifierProgram.grindProofOfWork (grindingBits (nPowers - 1))
  let xi ← VerifierProgram.sampleChallenge
  let xiPowers := powers xi nPowers
  let constraintPowers := xiPowers.take nConstraints
  let formPowers := xiPowers.drop nConstraints
  let target := dot formPowers bus.totals
  tableSumcheck layout.tableLogHeights bus.forms constraintPowers formPowers bus.point target

def tableColumnClaims (evaluations : List (List E × List E)) : List ColumnClaim :=
  (globalColumnBases.zip evaluations).flatMap fun (base, point, values) ↦
    values.zipIdx.map fun (value, column) ↦ ⟨base + column, point, value⟩

/-- Step 5, binding the public input: a challenge, with no grind (a line has error `1/|E|`), and
claims on the two memory columns at `(challenge, 0, …, 0)`, each limb's claim the line through that
limb of the public input's two halves, evaluated at the challenge by the verifier itself. The
prover sends nothing. -/
def publicInputPhase (layout : Layout) (publicInput : Digest256) : VerifierProgram
    (List ColumnClaim) := do
  let publicChallenge ← VerifierProgram.sampleChallenge
  let halves := digestHalves publicInput
  let publicLimbs := ([0, 1] : List (Fin 2)).map fun limb ↦
    multilinearEval [ofK (halves.1.limb limb), ofK (halves.2.limb limb)] [publicChallenge]
  let publicPoint := publicChallenge ::
    List.replicate ((layout.placement memory0).variableCount - 1) 0
  return List.zipWith (fun column value ↦ ⟨column, publicPoint, value⟩)
    [memory0, memory1] publicLimbs

/-- The variables of the word index the shift sumcheck batches its claims with: the output words
from `0`, the input words from `shiftInputBase`, the previous row's words from
`shiftPrevBase`. -/
def shiftWordBits : Nat := 7
def shiftInputBase : Nat := 48
def shiftPrevBase : Nat := 96

/-- **The shift sumcheck**: the `KECCAK` table's claims at its point `tau` on its output words
`out`, its input words `input` and the previous row's words `prev` become one claim on the output
and one on the input words at a fresh point, what the Keccak reduction takes. `prev(r) = out(r − 1)`,
zero at row `0`, so `prev(tau) = Σ_r next(r, tau)·out(r)` (`nextEval`), previous word `p` being
output word `keccakPrevWords[p]`. An equality table `e` over `shiftWordBits` challenges batches the
claims, degree `7` in them, with no grind. A sumcheck over the row binds
`Σ_r eq(tau, r)·O(r) + next(r, tau)·P(r)`, `O` and `P` the two weighted sums of words, degree `2` a
round, with no grind. It ends at `rho` on
`eq(tau, rho)·(Σ_w e_w out_w(rho) + I) + next(rho, tau)·Σ_p e_p out_(w(p))(rho)`, where the prover
sends `I = Σ_v e_v in_v(rho)`: what is left is linear in the output words. It returns the point,
the output's claim (a weight per bit, `keccakOutputWeights`, and its value) and the input words'
(a weight per word and its value). -/
def verifyShift (tau out input prev : List E) :
    VerifierProgram (List E × (List E × E) × (List E × E)) := do
  let weights := eqKernel (← VerifierProgram.sampleChallenges shiftWordBits)
  let ownWeights := weights.take keccakOutputWords
  let inputWeights := (weights.drop shiftInputBase).take keccakInputWords
  let previousWeights := (weights.drop shiftPrevBase).take keccakPrevWords.length
  let claim := dot ownWeights out + dot inputWeights input + dot previousWeights prev
  let (point, value) ← sumcheck claim 3 (List.replicate tau.length none)
  let inputValue ← VerifierProgram.readScalar
  let eq := eqEval tau point
  let next := nextEval point tau
  let words := (List.range keccakOutputWords).map fun w ↦ eq * ownWeights.getD w 0 +
    next * sumE ((keccakPrevWords.zip previousWeights).filterMap fun (word, e) ↦
      if word = w then some e else none)
  return (point, (keccakOutputWeights words, value + eq * inputValue), (inputWeights, inputValue))

/-- Step 6, `KECCAK`'s validity: the `KECCAK` table's claims on its output, input and previous
words become a claim on the output and one on the input words at a fresh point (`verifyShift`),
which the Keccak reduction takes. It leaves `q_keccak`'s `64` slices at a point, for ring
switching. -/
def keccakPhase (layout : Layout) (evaluations : List (List E × List E)) :
    VerifierProgram (List E × List E) := do
  let (point, values) := evaluations.getD opKeccak ([], [])
  let (inst, output, inputs) ← verifyShift point
    ((List.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
    ((List.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0)
    ((List.range keccakPrevWords.length).map fun p ↦ values.getD (keccakPrev + p) 0)
  verifyKeccak (layout.tableLogHeights.getD opKeccak 0) inst output inputs

/-- Step 7's ring-switching claim on the stack: supported on `q_keccak`'s region, its weight
carries the placement's selector. -/
def ringSwitchClaim (layout : Layout) (target : E) (weight : List E → E) : StackClaim :=
  let qkeccakPlacement := layout.placement qkeccak
  (fun x ↦ qkeccakPlacement.eqAbove x * weight (x.take qkeccakPlacement.variableCount), target)

/-- The verifier's steps, without the check that the proof is consumed (`runProof`), the fixed
polynomial's claimed value checked last by `bytecodeValue`. The stacked opening's claims are the
ring-switched one, every column claim with a placement, then the stack commitment's out-of-domain
claim. -/
def verifyExecution (bytecodeValue : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (publicInput : Digest256) : VerifierProgram Unit := do
  -- 1] memory log-size, table row counts, and the WHIR rate
  let (layout, logInverseRate) ← readAnnouncedSizes bytecode
  -- 2] the stack's commitment, and its out-of-domain sample
  commitStack layout.stackLog logInverseRate layout.stackLanes
  let ood ← readOod layout.stackLog
  -- 3] the bus
  let bus ← verifyBusBalance layout
  -- 4] the table sumcheck, and the tables' column claims
  let evaluations ← tablePhase layout bus
  let claims := bus.claims ++ tableColumnClaims evaluations
  -- 5] the public input
  let publicClaims ← publicInputPhase layout publicInput
  let claims := claims ++ publicClaims
  -- 6] KECCAK validity: the shift, then GKR over the rounds
  let (point, slices) ← keccakPhase layout evaluations
  -- 7] ring switching, then one opening of the stack for every claim with a placement
  let (target, weight) ← ringSwitch point slices
  verifyStackedOpening layout.stackLog logInverseRate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  -- 8] the bus's bytecode claim
  bytecodeValue layout.bytecode bus.bytecodePoint bus.bytecodeValue

/-! ### The fixed polynomial's value -/

def computedBytecodeValue (words : List K) (point : List E) (value : E) : VerifierProgram Unit :=
  VerifierProgram.require (multilinearEval (words.map ofK) point = value)

/-- What a proof claims of the fixed polynomial, for a verifier that does not evaluate it: the
bytecode's value at the point its bytecode sumcheck leaves. -/
structure BytecodeClaim where
  /-- The point the proof's bytecode sumcheck leaves. -/
  bytecodePoint : List E
  /-- The value the proof claims there. -/
  bytecodeValue : E

def BytecodeClaim.Holds (bytecode : List K) (claim : BytecodeClaim) : Prop :=
  2 ^ claim.bytecodePoint.length = bytecode.length ∧
    multilinearEval (bytecode.map ofK) claim.bytecodePoint = claim.bytecodeValue

/-- The claim `claim` in place of the evaluation: the point the proof's bytecode sumcheck leaves
and the value it claims there must be the claim's, so the run fails unless the proof defers exactly
`claim`. -/
def claimedBytecodeValue (claim : BytecodeClaim) (_ : List K) (point : List E) (value : E) :
    VerifierProgram Unit :=
  VerifierProgram.require (point = claim.bytecodePoint ∧ value = claim.bytecodeValue)

/-! ### The seed and the compiled verifier -/

def versionTag : Bytes := "leanvm-v1".toUTF8.toList

section Hash

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The IV over the permutation `π`: Keccak-256 over `π` of the tag, then the bytecode as its
little-endian words. -/
def fiatShamirIvWith (bytecode : List K) : m Digest256 :=
  keccak256With π (versionTag ++ bytecode.flatMap K.toBytes)

/-- The sponge's initial state over the permutation `π`: `π` of `seedInput` on the IV hashed from
the bytecode and the public input. As in Keccak-256's initial state, its input's capacity lanes
are zero, and nothing separates its domain from a Keccak-256 block: in the random-permutation model
the duplex and Keccak-256 query the one permutation from states of the same kind. This is harmless
for the end statements, which are proved for exactly this experiment. -/
def spongeSeedWith (bytecode : List K) (publicInput : Digest256) : m KeccakState := do
  let fiatShamirIv ← fiatShamirIvWith π bytecode
  π (seedInput fiatShamirIv publicInput)

def verifyWith (bytecode : List K) (publicInput : Digest256) (proof : Proof) : m Bool := do
  let seed ← spongeSeedWith π bytecode publicInput
  runProof π (verifyExecution computedBytecodeValue bytecode publicInput) seed proof

/-- **The deferring verifier** over the permutation `π`, as an aggregate runs it on a child's proof
(`verify_sub`): the IV is given rather than hashed from the bytecode, and the fixed polynomial's
point and value are held to `claim` instead of evaluated. Only the bytecode's length is read. -/
def verifyDeferredWith (bytecode : List K) (iv publicInput : Digest256) (claim : BytecodeClaim)
    (proof : Proof) : m Bool := do
  let seed ← π (seedInput iv publicInput)
  runProof π (verifyExecution (claimedBytecodeValue claim) bytecode publicInput) seed proof

end Hash

def fiatShamirIv (bytecode : List K) : Digest256 :=
  Id.run (fiatShamirIvWith (m := Id) keccakF1600 bytecode)

def verifyDeferred (bytecode : List K) (iv publicInput : Digest256) (claim : BytecodeClaim)
    (proof : Proof) : Bool :=
  Id.run (verifyDeferredWith (m := Id) keccakF1600 bytecode iv publicInput claim proof)

end LeanVM.Protocol.Verifier

/-! ## The sizes a proof announces

The verifier's first step reads the announced sizes and nothing else (`readAnnouncedSizes`): its
reads only absorb, so no hash or permutation is consulted for a value, and running it with every
permutation answered by `default` gives the layout the proof announces. The extractor's budget
(`Statement/CostMachine.lean`) grows with the stack size it announces. -/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

/-- A run with every permutation answered by `default`, for the steps that only read scalars: what
they read does not depend on the sponge. -/
def runPure {α : Type} (program : VerifierProgram α) (s : VerifierProgramState) : Option
    (α × VerifierProgramState) :=
  Id.run (run (m := Id) (fun _ ↦ default) program s)

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Protocol.Compile

def announcedLayoutAndRate (bytecode : List K) (proof : Proof) : Option (Layout × Nat) :=
  (runPure (readAnnouncedSizes bytecode) ⟨⟨default, [], none⟩, proof, [], {}⟩).map (·.1)

end LeanVM.Protocol.Verifier

end
