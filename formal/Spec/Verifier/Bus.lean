module

public import Spec.Verifier.Layout
public import Spec.Verifier.Transcript

/-!
# Sumcheck, the bus and the table sumcheck

## Sumcheck rounds

A round polynomial of `count` coefficients is sent with one coefficient left out, which the
verifier derives from the running claim: in plain mode (no equality factor)
`q(0) + q(1) = claim` fixes `c1`; in equality mode (equality factor `r`)
`(1 + r)·q(0) + r·q(1) = claim` fixes `c0`
(characteristic two). No round grinds: its error, the degree of the whole round polynomial over
`|E|`, is far below `2^-securityBits`.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

def liftOption {α : Type} : Option α → VerifierProgram α
  | none => VerifierProgram.fail
  | some a => VerifierProgram.ret a

/-- Read a round polynomial of `count` coefficients, deriving the one the claim fixes; its
coefficients, constant first. The last argument is the equality factor, `none` in plain mode. -/
def sumcheckRoundPoly (count : Nat) (claim : E) : Option E → VerifierProgram (List E)
  | none => do
    let constant ← VerifierProgram.readScalar
    let tail ← VerifierProgram.readScalars (count - 2)
    return constant :: (claim + sumE tail) :: tail
  | some eqFactor => do
    let tail ← VerifierProgram.readScalars (count - 1)
    return (claim + eqFactor * sumE tail) :: tail

/-- A sumcheck from `claim`, a round per equality factor (`none` in plain mode), each reading its
polynomial and sampling its challenge; the challenges in order, and the final claim. -/
def sumcheck (claim : E) (count : Nat) : List (Option E) → VerifierProgram (List E × E)
  | [] => return ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← VerifierProgram.sampleChallenge
    let (point, final) ← sumcheck (polyEval message challenge) count equalities
    return (challenge :: point, final)

/-!
## The bus phase

The fingerprint is the slot weights `eq(a, ·)`, `a` a point of four challenges, and `β`
(`sec:gp`). The three GKR trees (push, pull, count) are batched, their roots read as
`shared, count` (push and pull share their root, which is the balance), the layers walked two at a
time, one first when the depth is odd. The bytecode's share of the bytecode leaf is one value of
the stacked bytecode, at the GKR point's low coordinates then `a` (`sec:e2e-bc`), which the proof
sends and the verifier checks (or, an aggregate's verifier, defers). The leaf decomposition is
pure (`accumulateSide`): every side's framework blocks are evaluated outright, its table blocks
accumulate into the owner's form for that side, and the side's total is the GKR value less the
framework and the padding.
-/

/-- The trees the bus GKR batches: push, pull and count. -/
def nTrees : Nat := 3

/-- The state of the GKR walk: the push, pull and count trees' values at `point`. -/
structure GkrState where
  /-- The push, pull and count trees' values. -/
  values : List E
  point : List E

/-- One step of `step` levels of the GKR walk: the combiner, the sumcheck, every tree's children,
then `y`. -/
def gkrStep (step : Nat) (state : GkrState) : VerifierProgram GkrState := do
  let combiner ← VerifierProgram.sampleChallenge
  let claim := polyEval state.values combiner
  let (x, claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let child0 ← VerifierProgram.readScalars (2 ^ step)
  let child1 ← VerifierProgram.readScalars (2 ^ step)
  let child2 ← VerifierProgram.readScalars (2 ^ step)
  let children := [child0, child1, child2]
  let products := children.map prodE
  VerifierProgram.require (claim = polyEval products combiner)
  let y ← VerifierProgram.sampleChallenges step
  let values := children.map (multilinearEval · y)
  return ⟨values, y ++ x⟩

/-- The GKR walk down the remaining depth: one level when it is odd, two otherwise. -/
def gkrLayers : Nat → GkrState → VerifierProgram GkrState
  | 0, s => return s
  | 1, s => do
    let s ← gkrStep 1 s
    gkrLayers 0 s
  | n + 2, s =>
    if n % 2 = 1 then do
      let s ← gkrStep 1 s
      gkrLayers (n + 1) s
    else do
      let s ← gkrStep 2 s
      gkrLayers n s

/-- The GKR walk over trees of depth `depth`: the count root, the GKR point, and the three
trees' values there. -/
def verifyGkrGrandProducts (depth : Nat) : VerifierProgram (E × List E × List E) := do
  let shared ← VerifierProgram.readScalar
  let count ← VerifierProgram.readScalar
  let s ← gkrLayers depth ⟨[shared, shared, count], []⟩
  return (count, s.point, s.values)

/-- What the bus phase returns: the framework columns' claims, the stacked bytecode's point
`(bytecodeLow, slotPoint)` and the value claimed there (the claim an aggregate defers), the GKR
point (which the table sumcheck reuses), each table's form per side (`forms[table][side]`), and the
three sides' totals. -/
structure BusResult where
  claims : List ColumnClaim
  /-- The bytecode's point: the GKR point's low coordinates, then the fingerprint's slot point. -/
  bytecodePoint : List E
  /-- The value the proof claims at `bytecodePoint`. -/
  bytecodeValue : E
  point : List E
  forms : List (List Form)
  totals : List E
  deriving Inhabited

/-- The four framework fingerprints of a side, each its tuple's coordinates weighted by the
slot weights: the boundary state, the public input's reads (the three limbs of `input`), the memory
cell (the three limbs of `memory`), and the bytecode tuple, the program's share of it
`bytecodeShare`. -/
def fingerprints (weights input inputLow memory memoryLow bytecodeLow : List E) (bytecodeShare : E)
    (pc inputCount memoryCount bytecodeCount : E) : List E :=
  [dot (weights.take 3) [sepState, pc, gpow 0],
    dot (weights.take 6) ([sepMem, indexMle inputLow, inputCount] ++ input),
    dot (weights.take 6) ([sepMem, indexMle memoryLow, memoryCount] ++ memory),
    dot (weights.take 3) [sepBytecode, indexMle bytecodeLow, bytecodeCount] + bytecodeShare]

/-- One table block's form on a side: `sideBeta` plus the block's fingerprint, one tuple slot at
a time. -/
def blockForm (block : BusBlock) (sideWeights : List E) (sideBeta : E) : Form :=
  block.coordinates.zipIdx.foldl
    (fun form (coordinate, slot) ↦ form.addScaled coordinate (sideWeights.getD slot 0))
    (Form.const sideBeta)

/-- One side of the leaf decomposition: the forms with the side's table blocks added, and the
side's total. A table's form is summed over its padding rows too, whose leaves hold `1` instead:
the difference, `paddingRows`, is public. -/
def accumulateSide (forms : List (List Form)) (side : Nat) (blocks : List BusBlock)
    (sideLayout : BusLayout) (frameworkFingerprints sideWeights : List E) (sideBeta : E)
    (point : List E) (treeValue : E) : List (List Form) × E :=
  let frameworkSelectors := sideLayout.framework.map (·.eqAbove point)
  let tableSelectors := sideLayout.tables.map (·.eqAbove point)
  let known := dot frameworkSelectors (frameworkFingerprints.map (sideBeta + ·))
  let (forms, paddingRows) := (List.zip tableSelectors blocks).foldl
    (fun (forms, paddingRows) (selector, block) ↦
      let form := blockForm block sideWeights sideBeta
      let padding := (tables.getD block.owner default).padding
      (forms.modify block.owner fun row ↦ row.modify side fun f ↦ f.addScaled form selector,
        paddingRows + selector * paddingWeight (point.take block.logRows) block.rows *
          (form.evaluate (padding.getD · 0) + 1))) (forms, 0)
  let onesPadding := sumE (frameworkSelectors ++ tableSelectors) + 1
  (forms, treeValue + known + onesPadding + paddingRows)

/-- The bus phase (`sec:gp`): the fingerprint, the GKR walk, the framework claims and the leaf
decomposition of each side. Slot `x` weighs `eq(slotPoint, x)`, so the program's share of a
bytecode leaf, `Σ_x weights[x]·P(bytecodeLow, x)` over the stacked bytecode's slots, is
`P(bytecodeLow, slotPoint)`: one value read from the proof, which `verifyExecution`'s
`bytecodeValue` checks against `P` (`sec:e2e-bc`). The public input's block holds the verifier's
two reads of cells `g^0` and `g^1` at count one (`sec:memchan`), each pulling its count and pushing
`g` times it: row `x`'s value is the public input's half `x`, so at the point's first coordinate
`z` its limbs are the lines through the two halves' limbs. -/
def verifyBusBalance (layout : Layout) (publicInput : Digest256) : VerifierProgram BusResult := do
  let frameworkLogRows := [0, 1, layout.logMemory, layout.logBytecode]
  let pushLayout := busLayout frameworkLogRows layout.push
  let pullLayout := busLayout frameworkLogRows layout.pull
  let countLayout := busLayout [] layout.count
  let slotPoint ← VerifierProgram.sampleChallenges busBits
  let weights := eqKernel slotPoint
  let beta ← VerifierProgram.sampleChallenge
  let (countRoot, point, treeValues) ← verifyGkrGrandProducts pushLayout.depth
  VerifierProgram.require (countRoot ≠ 0)
  let memoryLow := point.take layout.logMemory
  let bytecodeLow := point.take layout.logBytecode
  let memory ← VerifierProgram.readScalars 3
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let claims : List ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [memory0, memory1, memory2]
      memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩, ⟨bytecodeFinalCounters, bytecodeLow,
      bytecodeFinal⟩]
  let value ← VerifierProgram.readScalar
  let halves := digestHalves publicInput
  let z := point.headD 0
  let input := ([0, 1, 2] : List (Fin 3)).map fun limb ↦
    (1 + z) * ofK (halves.1.limb limb) + z * ofK (halves.2.limb limb)
  let fp := fingerprints weights input (point.take 1) memory memoryLow bytecodeLow value
  let pcFinal := gpow (2 ^ layout.logBytecode - 1)
  let forms0 : List (List Form) := tables.map fun _ ↦ [{}, {}, {}]
  let (forms1, total0) := accumulateSide forms0 0 layout.push pushLayout (fp (gpow 0) (gpow 1) 1 1)
    weights beta point (treeValues.getD 0 0)
  let (forms2, total1) := accumulateSide forms1 1 layout.pull pullLayout
    (fp pcFinal 1 memoryFinal bytecodeFinal) weights beta point (treeValues.getD 1 0)
  let (forms3, total2) := accumulateSide forms2 2 layout.count countLayout [] [1] 0 point
    (treeValues.getD 2 0)
  return ⟨claims, bytecodeLow ++ slotPoint, value, point, forms3, [total0, total1, total2]⟩

/-!
## The table sumcheck

One plain-mode sumcheck over `max` of the tables' log-heights, its challenges reversed the point;
the terminal claim is `Σ weight · forms`, and a table of log-height `h` has its evaluations at the
point's first `h` coordinates.
-/

/-- The tables' weights at the point: coordinate `v` contributes `1 + equalityPoint[v] + r_v`
to a table taller than `v`, and `r_v` to the others. -/
def tableWeights (heights : List Nat) (equalityPoint point : List E) : List E :=
  point.zipIdx.foldl (fun weights (challenge, coord) ↦
    let equality := 1 + equalityPoint.getD coord 0 + challenge
    List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ ↦ 1)

/-- The per-table loop of `tableSumcheck`: read each table's row evaluations, add its weighted
terms to `final`, and collect its point and evaluations. Summing as it reads gives the same reads,
in the same order, as reading every table first. -/
def tableTerms (formPowers point : List E) :
    List (Table × Nat × List Form × E) → E → VerifierProgram (E × List (List E × List E))
  | [], final => return (final, [])
  | (table, height, forms, weight) :: rest, final => do
    let evaluations ← VerifierProgram.readScalars table.width
    let final := final + weight * dot formPowers (forms.map (·.evaluate (evaluations.getD · 0)))
    let (final, rows) ← tableTerms formPowers point rest final
    return (final, (point.take height, evaluations) :: rows)

/-- The table sumcheck from `target`: each table's point and its columns' evaluations
there. -/
def tableSumcheck (heights : List Nat) (busForms : List (List Form))
    (formPowers equalityPoint : List E) (target : E) : VerifierProgram
    (List (List E × List E)) := do
  let nRounds := heights.foldl max 0
  let (challenges, claim) ← sumcheck target 4 (List.replicate nRounds none)
  let point := challenges.reverse
  let weights := tableWeights heights equalityPoint point
  let rows := List.zip tables (List.zip heights (List.zip busForms weights))
  let (final, evaluations) ← tableTerms formPowers point rows 0
  VerifierProgram.require (final = claim)
  return evaluations

end LeanVM.Protocol.Verifier

end
