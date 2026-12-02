module

public import LeanCircuitFormal.Spec.VerifierLayout

/-!
# The leanCircuit verifier

`circuitVerifierProgram` is `verifier::circuit::verify_circuit`
(`crates/verifier/src/circuit/verify.rs`) in the verifier language of `Statement/Verifier/`, one
function per numbered step, on leanVM's pieces: the transcript and its run (`runProof`), the bus's
batched GKR (`verifyGkrGrandProducts`), the sumcheck, the Keccak reduction (`verifyKeccak`), ring
switching and the WHIR opening (`verifyWhir`), the stack's OOD sample (`readOod`). What differs
from leanVM is the arithmetization: no memory, no bytecode, no state channel; the public input is
a tuple the verifier pushes itself; structure columns are evaluated by the verifier in closed
form; the stacked opening's batching grind follows its claim count.

1. the PCS rate, the stack's root and its OOD sample (`commitPhase`);
2. the bus: its grind, the fingerprint, the GKR over the push, pull and count trees, and what the
   tables owe each tree (`busPhase`);
3. the table sumcheck over every table at the bus point, each structure column's evaluation
   checked against its closed form (`tablePhase`);
4. the Keccak reduction from the Keccak table's output lanes, then the ring switch (`keccakPhase`);
5. one stacked opening of every committed column, the Keccak reduction's claim on the committed
   outputs and the OOD sample (`verifyStackedOpeningWith`).

`verifyCircuitWith π c publicInput proof` runs it from the seed of the circuit's IV and the public
input over the permutation `π`; `verifyCircuit` is the deployed one, over Keccak-f[1600].
-/

@[expose] public section

namespace LeanCircuitFormal.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-- Step 1: the PCS rate, a scalar with a zero high limb and a low limb from `1` to `4`; then the
stack's root and its OOD sample. The rate exponent and the OOD claim. -/
def commitPhase (layout : CircuitLayout) : VerifierProgram (ℕ × StackClaim) := do
  let rate ← VerifierProgram.readScalar
  VerifierProgram.require (rate.limb 1 = 0)
  let logInvRate := kToNat (rate.limb 0)
  VerifierProgram.require (1 ≤ logInvRate ∧ logInvRate ≤ 4)
  commitStack layout.stackLog logInvRate
  let ood ← readOod layout.stackLog
  return (logInvRate, ood)

/-! ## The bus -/

/-- One flush of one table, as a block of a bus tree: its table, the flush, and its selector at
the GKR point. -/
structure Block where
  /-- The flush's table. -/
  table : ℕ
  /-- The flush. -/
  flush : Flush
  /-- The block's selector at the GKR point. -/
  selector : E

/-- What the bus phase leaves: the GKR point `ζ`, the fingerprint's slot weights and `β`, each
side's blocks, and what the tables owe each of the three trees. -/
structure BusResult where
  /-- The GKR point. -/
  zeta : List E
  /-- The slot weights. -/
  weights : List E
  /-- The fingerprint's `β`. -/
  beta : E
  /-- The push side's and the pull side's blocks. -/
  blocks : List (List Block)
  /-- The push, pull and count trees' totals. -/
  totals : List E

/-- What the tables owe one side's tree, and its blocks: the tree's leaf claim plus one (the
identity outside every block), less the public tuple's leaf on the push side, and each block's
selector times one plus its padding correction (the identity its padding rows hold where the
tables' forms sum their padding rows). -/
def sideTotal (c : Circuit) (publicInput : Digest256) (weights : List E) (beta : E)
    (zeta : List E) (side : ℕ) (bus : BusSide) (treeValue : E) : List Block × E :=
  let offsets := (stackOffsets bus.sizes).1
  let selector (b : ℕ) : E :=
    ({ variableCount := bus.sizes.getD b 0, index := offsets.getD b 0 } : Placement).eqAbove zeta
  let framework := if side = 0 then 1 else 0
  let publicLeaf :=
    if side = 0 then selector 0 * (1 + beta + dot weights ((publicTupleWords c publicInput).map ew))
    else 0
  let blocks := bus.blocks.zipIdx.map fun ((t, flush), b) ↦
    Block.mk t flush (selector (framework + b))
  let padding := sumE (blocks.map fun block ↦
    let table := c.tables.getD block.table default
    block.selector *
      (1 + paddingCorrection table block.flush weights beta (zeta.take table.logHeight)))
  (blocks, treeValue + 1 + publicLeaf + padding)

/-- Step 2, the bus: a grind for its depth, the fingerprint's `2^busBits` slot weights and `β`,
the batched GKR over the push, pull and count trees, whose count root must not vanish; then each
side's total. The count tree has no block: every leaf is the identity. -/
def busPhase (c : Circuit) (publicInput : Digest256) : VerifierProgram BusResult := do
  let sides := busBlocks c
  let depth := busDepth c
  VerifierProgram.require (depth < 64)
  VerifierProgram.grindProofOfWork (busGrindingBits depth)
  let weights ← VerifierProgram.sampleChallenges (2 ^ busBits)
  let beta ← VerifierProgram.sampleChallenge
  let (countRoot, zeta, treeValues) ← verifyGkrGrandProducts depth
  VerifierProgram.require (countRoot ≠ 0)
  let (pushBlocks, pushTotal) :=
    sideTotal c publicInput weights beta zeta 0 (sides.getD 0 ⟨[], []⟩) (treeValues.getD 0 0)
  let (pullBlocks, pullTotal) :=
    sideTotal c publicInput weights beta zeta 1 (sides.getD 1 ⟨[], []⟩) (treeValues.getD 1 0)
  return ⟨zeta, weights, beta, [pushBlocks, pullBlocks],
    [pushTotal, pullTotal, treeValues.getD 2 0 + 1]⟩

/-! ## The table sumcheck -/

/-- Whether a table has a registered column. -/
def Table.hasRegistered (t : Table) : Bool :=
  t.columns.any fun
    | .structure s => s.registered.isSome
    | _ => false

/-- Every structure column's evaluation is its closed form at its table's point
(`Structure.mleWithKernel`, the kernel `eq(point, ·)` built for a table with a registered
column). -/
def structuresMatch (c : Circuit) (point : List E) (evaluations : List (List E)) : Bool :=
  c.tables.zipIdx.all fun (table, t) ↦
    let tablePoint := point.take table.logHeight
    let kernel := if table.hasRegistered then eqKernel tablePoint else []
    table.columns.zipIdx.all fun (column, j) ↦ match column with
      | .structure s =>
        decide (s.mleWithKernel tablePoint kernel = (evaluations.getD t []).getD j 0)
      | _ => true

/-- The table sumcheck's terminal value: per table, its weight at the point times its constraints
at its evaluations, by its own range of `xi`'s powers, plus each side's form (its blocks'
selectors times their leaves) by the side's power. -/
def tableTerminal (c : Circuit) (bus : BusResult)
    (constraintPowers formPowers tableWeights : List E)
    (evaluations : List (List E)) : E :=
  sumE (c.tables.zipIdx.map fun (table, t) ↦
    let values := evaluations.getD t []
    let column := fun j ↦ values.getD j 0
    let cursor := ((c.tables.take t).map (·.constraints.length)).sum
    let constraints := dot ((constraintPowers.drop cursor).take table.constraints.length)
      (table.constraints.map (·.eval column))
    let forms := sumE ((List.range 2).map fun side ↦
      formPowers.getD side 0 * sumE (((bus.blocks.getD side []).filter (·.table = t)).map
        fun block ↦ block.selector * leaf block.flush bus.weights bus.beta column))
    tableWeights.getD t 0 * (constraints + forms))

/-- Step 3, the table sumcheck over every table at the bus point: a grind for its degree in `xi`,
then `xi`; a sumcheck from the trees' totals by the forms' powers, over the tallest table's rows,
its challenges reversed the point; every table's evaluations there. Every structure column's
evaluation must be its closed form, and the terminal the sumcheck's claim. The point and the
evaluations. -/
def tablePhase (c : Circuit) (bus : BusResult) : VerifierProgram (List E × List (List E)) := do
  let nConstraints := (c.tables.map (·.constraints.length)).sum
  let nPowers := nConstraints + nTrees
  VerifierProgram.grindProofOfWork (grindingBits (nPowers - 1))
  let xi ← VerifierProgram.sampleChallenge
  let xiPowers := powers xi nPowers
  let constraintPowers := xiPowers.take nConstraints
  let formPowers := xiPowers.drop nConstraints
  let heights := c.tables.map (·.logHeight)
  let (challenges, claim) ←
    sumcheck (dot formPowers bus.totals) 4 (List.replicate (heights.foldl max 0) none)
  let point := challenges.reverse
  let weights := tableWeights heights bus.zeta point
  let evaluations ← c.tables.mapM fun table ↦ VerifierProgram.readScalars table.width
  VerifierProgram.require (structuresMatch c point evaluations)
  VerifierProgram.require
    (tableTerminal c bus constraintPowers formPowers weights evaluations = claim)
  return (point, evaluations)

/-! ## The Keccak reduction and the stacked opening -/

/-- `Statement`'s `ringSwitch` with its grind made a parameter, `bits`, as Rust's `ring_switch`
takes it: the stacked opening's batching challenge, drawn next, shares the grind, which must cover
the opening's claims (`batchGrindingBitsFor`). -/
def ringSwitchWith (bits : ℕ) (point s : List E) : VerifierProgram (E × (List E → E)) := do
  VerifierProgram.grindProofOfWork bits
  let challenges ← VerifierProgram.sampleChallenges (2 * ringMapWidth)
  let f := challenges.take ringMapWidth
  let g := challenges.drop ringMapWidth
  let coefficients := ringCoefficients f g
  return (ringTarget s f g, fun rPrime ↦ ringWeight point rPrime coefficients)

/-- The values of the Keccak table's output lanes, lane by lane, among its evaluations. -/
def outputLanes (table : Table) (values : List E) : List E :=
  (List.range 25).map fun l ↦ values.getD (table.columns.idxOf (.keccakOut l)) 0

/-- Step 4: the Keccak reduction from the output lanes at the Keccak table's point, then the ring
switch under the grind the stacked opening's claim count needs. The ring-switched claim (supported
on `q_keccak`, its weight carrying the placement's selector), and the reduction's claims on the
committed outputs, at their points on the stack. -/
def keccakPhase (c : Circuit) (layout : CircuitLayout) (point : List E)
    (evaluations : List (List E)) : VerifierProgram (StackClaim × List StackClaim) := do
  let table := c.tables.getD c.keccakTable default
  let (outputs, inputPoint, slices) ← verifyKeccak table.logHeight (point.take table.logHeight)
    (outputLanes table (evaluations.getD c.keccakTable []))
  let q := layout.keccak
  let outputClaims : List StackClaim := outputs.map fun claim ↦
    (fun x ↦ eqEval (q.stackPoint claim.point layout.stackLog) x, claim.value)
  let (target, weight) ←
    ringSwitchWith (batchGrindingBitsFor (stackedClaims layout)) inputPoint slices
  return ((fun x ↦ q.eqAbove x * weight (x.take q.variableCount), target), outputClaims)

/-- Every committed column's claim at its table's point, on the stack. -/
def columnClaims (c : Circuit) (layout : CircuitLayout) (point : List E)
    (evaluations : List (List E)) : List StackClaim :=
  c.tables.zipIdx.flatMap fun (table, t) ↦
    ((layout.placements.getD t []).zipIdx.filterMap fun (placement, j) ↦
      placement.map fun p ↦
        (fun x ↦ eqEval (p.stackPoint (point.take table.logHeight) layout.stackLog) x,
          (evaluations.getD t []).getD j 0))

/-- Step 5, the stacked opening: `Statement`'s `verifyStackedOpening` with the grinding bound made
a parameter, as Rust's `verify_stacked_opening` takes it: at most `maxBatchedClaims` claims, and
no more than the ring switch's grind `bits` covers; batched with the powers of one challenge into
one WHIR opening. -/
def verifyStackedOpeningWith (bits stackLog logInvRate : ℕ) (claims : List StackClaim) :
    VerifierProgram Unit := do
  VerifierProgram.require
    (claims.length ≤ maxBatchedClaims ∧ batchGrindingBitsFor claims.length ≤ bits)
  let scales := powers (← VerifierProgram.sampleChallenge) claims.length
  verifyWhir stackLog logInvRate (dot scales (claims.map (·.2)))
    fun point ↦ dot scales (claims.map fun claim ↦ claim.1 point)

/-! ## The verifier -/

/-- **The leanCircuit verifier program**: a well-formed circuit, its layout, then the five steps;
accepting when every step passes. -/
def circuitVerifierProgram (c : Circuit) (publicInput : Digest256) : VerifierProgram Bool := do
  VerifierProgram.require c.validate
  let layout ← liftOption (CircuitLayout.new c)
  -- 1] the PCS rate, then the commitment and its OOD sample
  let (logInvRate, ood) ← commitPhase layout
  -- 2] the bus
  let bus ← busPhase c publicInput
  -- 3] the table sumcheck
  let (point, evaluations) ← tablePhase c bus
  -- 4] the Keccak reduction, then the ring switch
  let (ringClaim, outputClaims) ← keccakPhase c layout point evaluations
  -- 5] one opening of every claim on the stack
  verifyStackedOpeningWith (batchGrindingBitsFor (stackedClaims layout)) layout.stackLog
    logInvRate (ringClaim :: columnClaims c layout point evaluations ++ outputClaims ++ [ood])
  return true

section Hash

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The leanCircuit verifier** over the permutation `π`, with the circuit's IV given
(`verify_circuit_with_iv`): the program run on the proof from `π` of the IV and the public input,
the proof's stream and openings consumed. -/
def verifyCircuitWithIv (c : Circuit) (iv publicInput : Digest256) (proof : Proof) : m Bool := do
  let seed ← π (seedInput iv publicInput)
  runProof π (circuitVerifierProgram c publicInput) seed proof

/-- **The leanCircuit verifier** over the permutation `π` (`verify_circuit`): the IV hashed from
the circuit over `π`. -/
def verifyCircuitWith (c : Circuit) (publicInput : Digest256) (proof : Proof) : m Bool := do
  verifyCircuitWithIv π c (← fiatShamirIvWith π c) publicInput proof

end Hash

/-- The deployed verifier, over Keccak-f[1600]. -/
def verifyCircuit (c : Circuit) (publicInput : Digest256) (proof : Proof) : Bool :=
  Id.run (verifyCircuitWith (m := Id) keccakF1600 c publicInput proof)

end LeanCircuitFormal.Verifier

end
