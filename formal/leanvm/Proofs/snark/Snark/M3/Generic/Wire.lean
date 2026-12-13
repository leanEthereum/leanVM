/-
  Snark.M3.Generic.Wire

  The generic wire M3: the bus phase and the table sumcheck as verifier programs over a
  vocabulary of forms, blocks, placements, tables and claims, with a fixed protocol shape (three
  trees, one fingerprint grind, a boundary hook) and every table and boundary datum a parameter;
  and the M3 core, the bus, the table sumcheck and the public phase, as a claim reduction.
-/

module

public import Snark.Piop.Gkr
public import Theory.Iop.Interface.ClaimReduction

/-!
# The generic wire M3

A deployed verifier's bus phase and table sumcheck read its instance's tables, its framework
blocks (state, memory, bytecode) and its numbering of columns. Here they are programs over a
record of that data (`Wire`), with the same protocol shape:

* the bus (`wire W lay`): the depth check and the fingerprint's grind, `2 ^ slotBits` slot weights
  and `β`, the shared and count roots and the grand-product GKR over the push, pull and count trees
  (`Snark.Piop.gkrReduction Unit 3`), `count ≠ 0`, the **boundary hook** (`Wire.hook`: what a side
  adds beyond the tables, its reads, sub-protocols and claims, and each side's framework
  fingerprints), and each side's leaf decomposition (`accumulateSide`: every table block's form
  accumulated into its owner's, the side's total);
* the table sumcheck (`tablePhase W lay bus`): the batching challenge `ξ` after its grind, one
  plain sumcheck of degree three over the tallest table, every table's row evaluations at the
  point, its weighted terms against the final claim, and the column claims (`Vocab.colClaim`);
* the core (`core W lay`): the bus, the table sumcheck, then the public phase (`Wire.pub`), as a
  claim reduction from no statement to the column claims.

The vocabulary (`Vocab`) is the type of forms with their operations, of placements with the
equality weight above their window, of blocks, of tables and of claims, so that an instance's
vocabulary is its own definitions (`Zkvm/Piop/Wire.lean`), its programs equal by unfolding.
-/

namespace Snark.M3.Generic

open Common.Parameters Common.Transcript Iop Snark.Piop Common.Grinding

@[expose] public section

/-! ## The vocabulary -/

/-- Where a side's blocks sit in the stacked leaf cube: its log-size, the framework blocks'
placements and the table blocks'. -/
structure BusLayoutOf (P : Type) where
  /-- The log-size of the stacked leaf cube. -/
  depth : ℕ
  /-- The framework blocks' placements. -/
  framework : List P
  /-- The table blocks' placements, in the side's block order. -/
  tables : List P

/-- **The wire's vocabulary**: forms (polynomials in a table's columns) and their operations,
placements and their equality weight above the window, bus blocks, tables and column claims. -/
structure Vocab where
  /-- A form. -/
  Form : Type
  /-- The zero form. -/
  zero : Form
  /-- A constant form. -/
  const : E → Form
  /-- `f + weight · g`. -/
  addScaled : Form → Form → E → Form
  /-- A form's value at the columns' values. -/
  evaluate : Form → (ℕ → E) → E
  /-- A placement in the leaf cube. -/
  Placement : Type
  /-- The equality weight of a point's coordinates above a placement's window. -/
  eqAbove : Placement → List E → E
  /-- A bus block, owned by a table. -/
  Block : Type
  /-- A block's owner's log-height. -/
  logRows : Block → ℕ
  /-- A block's owner's row count. -/
  rows : Block → ℕ
  /-- A block's flushed tuple over its owner's columns. -/
  coordinates : Block → List Form
  /-- A block's owner. -/
  owner : Block → ℕ
  /-- A side's layout from its framework log-sizes and its blocks. -/
  busLayout : List ℕ → List Block → BusLayoutOf Placement
  /-- A table. -/
  Table : Type
  /-- A table's width. -/
  width : Table → ℕ
  /-- A table's constraint count. -/
  nConstraints : Table → ℕ
  /-- A table's constraints on a row's evaluations. -/
  constraints : Table → List E → List E
  /-- A table's padding row. -/
  padding : Table → List E
  /-- A column claim. -/
  Claim : Type
  /-- The claim that column `column` of a table is `value` at `point`. -/
  colClaim : Table → ℕ → List E → E → Claim

/-- **The wire's data**: the vocabulary, the slot bits, the tables, the boundary hook, each
side's blocks per layout, the tables' log-heights, and the public phase. -/
structure Wire (Lay : Type) where
  /-- The vocabulary. -/
  V : Vocab
  /-- The slot bits: `2 ^ slotBits` slot weights. -/
  slotBits : ℕ
  /-- The tables, in owner order. -/
  tables : List V.Table
  /-- The table read past the last. -/
  defaultTable : V.Table
  /-- What the boundary hook returns beside its claims and fingerprints. -/
  Extra : Type
  /-- The framework blocks' log-sizes. -/
  frameworkLogRows : Lay → List ℕ
  /-- The push side's blocks. -/
  push : Lay → List V.Block
  /-- The pull side's blocks. -/
  pull : Lay → List V.Block
  /-- The count side's blocks. -/
  count : Lay → List V.Block
  /-- The tables' log-heights. -/
  tableLogHeights : Lay → List ℕ
  /-- **The boundary hook**, after the GKR at the slot weights and the point: its claims, what
  else it returns, and the push and pull sides' framework fingerprints. -/
  hook : Lay → List E → List E → VerifierProgram (List V.Claim × Extra × List E × List E)
  /-- The hook commits nothing and opens nothing. -/
  hook_scalarOnly : ∀ lay weights point, ScalarOnly (hook lay weights point)
  /-- The public phase's claims. -/
  pub : Lay → VerifierProgram (List V.Claim)
  /-- The public phase commits nothing and opens nothing. -/
  pub_scalarOnly : ∀ lay, ScalarOnly (pub lay)

variable {Lay : Type}

/-- What the bus returns: the hook's claims and extra, the GKR point, each table's form per
side, and the three sides' totals. -/
structure BusOut (W : Wire Lay) where
  /-- The hook's claims. -/
  claims : List W.V.Claim
  /-- The hook's extra. -/
  extra : W.Extra
  /-- The GKR point. -/
  point : List E
  /-- Each table's form per side. -/
  forms : List (List W.V.Form)
  /-- The three sides' totals. -/
  totals : List E

/-! ## The bus -/

/-- One table block's form on a side: `sideBeta` plus the block's fingerprint. -/
def blockForm (V : Vocab) (block : V.Block) (sideWeights : List E) (sideBeta : E) : V.Form :=
  (V.coordinates block).zipIdx.foldl
    (fun form (coordinate, slot) ↦ V.addScaled form coordinate (sideWeights.getD slot 0))
    (V.const sideBeta)

/-- One side of the leaf decomposition: the forms with the side's table blocks added, and the
side's total. -/
def accumulateSide (W : Wire Lay) (forms : List (List W.V.Form)) (side : ℕ)
    (blocks : List W.V.Block) (sideLayout : BusLayoutOf W.V.Placement)
    (frameworkFingerprints sideWeights : List E) (sideBeta : E) (point : List E)
    (treeValue : E) : List (List W.V.Form) × E :=
  let frameworkSelectors := sideLayout.framework.map (W.V.eqAbove · point)
  let tableSelectors := sideLayout.tables.map (W.V.eqAbove · point)
  let known := dot frameworkSelectors (frameworkFingerprints.map (sideBeta + ·))
  let (forms, paddingRows) := (List.zip tableSelectors blocks).foldl
    (fun (forms, paddingRows) (selector, block) ↦
      let form := blockForm W.V block sideWeights sideBeta
      let padding := W.V.padding (W.tables.getD (W.V.owner block) W.defaultTable)
      (forms.modify (W.V.owner block) fun row ↦
          row.modify side fun f ↦ W.V.addScaled f form selector,
        paddingRows + selector * paddingWeight (point.take (W.V.logRows block)) (W.V.rows block) *
          (W.V.evaluate form (padding.getD · 0) + 1))) (forms, 0)
  let onesPadding := sumE (frameworkSelectors ++ tableSelectors) + 1
  (forms, treeValue + known + onesPadding + paddingRows)

/-- The roots and the GKR walk over the three trees: the count root, the point and the trees'
values there. -/
def gkrRoots (depth : ℕ) : VerifierProgram (E × List E × List E) := do
  let shared ← VerifierProgram.readScalar
  let count ← VerifierProgram.readScalar
  let y ← (gkrReduction Unit 3 depth).prog ((), ![shared, shared, count])
  return (count, y.2.1, y.2.2)

/-- What the boundary hook returns: its claims, its extra, and the push and pull sides' framework
fingerprints. -/
abbrev Wire.HookOut (W : Wire Lay) : Type := List W.V.Claim × W.Extra × List E × List E

/-- **The bus's result** at the slot weights, `β`, the GKR's point and tree values and the hook's
return: each side's leaf decomposition. -/
def busResult (W : Wire Lay) (lay : Lay) (weights : List E) (beta : E) (point treeValues : List E)
    (hk : W.HookOut) : BusOut W :=
  let pushLayout := W.V.busLayout (W.frameworkLogRows lay) (W.push lay)
  let pullLayout := W.V.busLayout (W.frameworkLogRows lay) (W.pull lay)
  let countLayout := W.V.busLayout [] (W.count lay)
  let forms0 : List (List W.V.Form) := W.tables.map fun _ ↦ [W.V.zero, W.V.zero, W.V.zero]
  let r1 := accumulateSide W forms0 0 (W.push lay) pushLayout hk.2.2.1 weights beta point
    (treeValues.getD 0 0)
  let r2 := accumulateSide W r1.1 1 (W.pull lay) pullLayout hk.2.2.2 weights beta point
    (treeValues.getD 1 0)
  let r3 := accumulateSide W r2.1 2 (W.count lay) countLayout [] [1] 0 point
    (treeValues.getD 2 0)
  ⟨hk.1, hk.2.1, point, r3.1, [r1.2, r2.2, r3.2]⟩

/-- **The bus phase**: the depth check and the fingerprint's grind, the slot weights and `β`, the
GKR, the boundary hook and each side's leaf decomposition. -/
def wire (W : Wire Lay) (lay : Lay) : VerifierProgram (BusOut W) :=
  let depth := (W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth
  (VerifierProgram.require (depth < 64)).bind fun _ ↦
  (VerifierProgram.grindProofOfWork (grindingBits (2 ^ depth))).bind fun _ ↦
  (VerifierProgram.sampleChallenges (2 ^ W.slotBits)).bind fun weights ↦
  VerifierProgram.sampleChallenge.bind fun beta ↦
  (gkrRoots depth).bind fun g ↦
  (VerifierProgram.require (g.1 ≠ 0)).bind fun _ ↦
  (W.hook lay weights g.2.1).bind fun hk ↦
  .ret (busResult W lay weights beta g.2.1 g.2.2 hk)

/-! ## The table sumcheck -/

/-- The tables' weights at the point: coordinate `v` contributes `1 + equalityPoint[v] + r_v`
to a table taller than `v`, and `r_v` to the others. -/
def tableWeights (heights : List ℕ) (equalityPoint point : List E) : List E :=
  point.zipIdx.foldl (fun weights (challenge, coord) ↦
    let equality := 1 + equalityPoint.getD coord 0 + challenge
    List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ ↦ 1)

/-- The per-table loop: read each table's row evaluations, add its weighted terms to `final`,
and collect its column claims. -/
def tableTermsClaims (V : Vocab) (constraintPowers formPowers point : List E) :
    List (V.Table × ℕ × List V.Form × E) → ℕ → E → List V.Claim →
      VerifierProgram (E × List V.Claim)
  | [], _, final, claims => return (final, claims)
  | (table, height, forms, weight) :: rest, cursor, final, claims => do
    let evaluations ← VerifierProgram.readScalars (V.width table)
    let summand := dot ((constraintPowers.drop cursor).take (V.nConstraints table))
      (V.constraints table evaluations)
    let final := final +
      weight * (summand + dot formPowers (forms.map (V.evaluate · (evaluations.getD · 0))))
    let claims := claims ++ evaluations.zipIdx.map fun (value, column) ↦
      V.colClaim table column (point.take height) value
    tableTermsClaims V constraintPowers formPowers point rest (cursor + V.nConstraints table)
      final claims

/-- The table sumcheck from `target`: the tables' column claims. -/
def tableSumcheckClaims (W : Wire Lay) (heights : List ℕ) (busForms : List (List W.V.Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    VerifierProgram (List W.V.Claim) := do
  let nRounds := heights.foldl max 0
  let (challenges, claim) ← sumcheck target 4 (List.replicate nRounds none)
  let point := challenges.reverse
  let weights := tableWeights heights equalityPoint point
  let rows := List.zip W.tables (List.zip heights (List.zip busForms weights))
  let (final, claims) ← tableTermsClaims W.V constraintPowers formPowers point rows 0 0 []
  VerifierProgram.require (final = claim)
  return claims

/-- **The table phase**: the batching challenge after its grind, then the table sumcheck; the
bus's claims and the tables'. -/
def tablePhase (W : Wire Lay) (lay : Lay) (bus : BusOut W) : VerifierProgram (List W.V.Claim) := do
  let nConstraints := (W.tables.map W.V.nConstraints).sum
  let nPowers := nConstraints + 3
  VerifierProgram.grindProofOfWork (grindingBits (nPowers - 1))
  let xi ← VerifierProgram.sampleChallenge
  let xiPowers := powers xi nPowers
  let constraintPowers := xiPowers.take nConstraints
  let formPowers := xiPowers.drop nConstraints
  let target := dot formPowers bus.totals
  let tableClaims ← tableSumcheckClaims W (W.tableLogHeights lay) bus.forms constraintPowers
    formPowers bus.point target
  return bus.claims ++ tableClaims

/-! ## The core -/

/-- **The M3 core's program**: the bus, the table sumcheck and the public phase. -/
def coreProg (W : Wire Lay) (lay : Lay) : VerifierProgram (List W.V.Claim) :=
  ((wire W lay).bind (tablePhase W lay)).bind fun cl ↦ (W.pub lay).bind fun pc ↦ .ret (cl ++ pc)

theorem scalarOnly_wire (W : Wire Lay) (lay : Lay) : ScalarOnly (wire W lay) := by
  unfold wire gkrRoots
  simp only [VerifierProgram.bind_eq]
  refine (ScalarLe.require (B := 0) _).scalarOnly.bind fun _ ↦
    ScalarOnly.bind ?_ fun _ ↦ (ScalarLe.sampleChallenges (B := 0) _).scalarOnly.bind fun _ ↦
      (ScalarOnly.sample fun c ↦ .ret c).bind fun _ ↦
        (((ScalarOnly.read fun x ↦ .ret x).bind fun _ ↦ (ScalarOnly.read fun x ↦ .ret x).bind
          fun _ ↦ ((gkrReduction Unit 3 _).scalarOnly _).bind fun _ ↦ .ret _).bind fun _ ↦
          (ScalarLe.require (B := 0) _).scalarOnly.bind fun _ ↦
            (W.hook_scalarOnly _ _ _).bind fun _ ↦ .ret _)
  unfold VerifierProgram.grindProofOfWork
  split_ifs
  exacts [.ret _, .grind _ (.ret _)]

theorem scalarOnly_tableTermsClaims (V : Vocab) (cP fP point : List E) :
    ∀ rows cursor final claims,
      ScalarOnly (tableTermsClaims V cP fP point rows cursor final claims)
  | [], _, _, _ => .ret _
  | _ :: rest, _, _, _ => (ScalarLe.readScalars (B := 0) _).scalarOnly.bind fun _ ↦
      scalarOnly_tableTermsClaims V cP fP point rest _ _ _

theorem scalarOnly_tablePhase (W : Wire Lay) (lay : Lay) (bus : BusOut W) :
    ScalarOnly (tablePhase W lay bus) := by
  unfold tablePhase tableSumcheckClaims
  simp only [VerifierProgram.bind_eq]
  refine ScalarOnly.bind ?_ fun _ ↦ (ScalarOnly.sample fun c ↦ .ret c).bind fun _ ↦
    ((ScalarLe.sumcheck (B := grindingBits 3) le_rfl _ _).scalarOnly.bind fun _ ↦
      (scalarOnly_tableTermsClaims _ _ _ _ _ _ _ _).bind fun _ ↦
        (ScalarLe.require (B := 0) _).scalarOnly.bind fun _ ↦ .ret _).bind fun _ ↦ .ret _
  unfold VerifierProgram.grindProofOfWork
  split_ifs
  exacts [.ret _, .grind _ (.ret _)]

/-- **The M3 core as a claim reduction** from no statement to the bus's, the tables' and the
public phase's column claims. -/
def core (W : Wire Lay) (lay : Lay) : ClaimReduction Unit (List W.V.Claim) where
  prog _ := coreProg W lay
  scalarOnly _ := ((scalarOnly_wire W lay).bind (scalarOnly_tablePhase W lay)).bind fun _ ↦
    (W.pub_scalarOnly lay).bind fun _ ↦ .ret _

/-- **The M3 core returning the hook's extra**: `core`'s program, returning beside its claims the
extra the bus's hook returned. -/
def coreExtra (W : Wire Lay) (lay : Lay) : ClaimReduction Unit (List W.V.Claim × W.Extra) where
  prog _ := (wire W lay).bind fun bus ↦ (tablePhase W lay bus).bind fun cl ↦
    (W.pub lay).bind fun pc ↦ .ret (cl ++ pc, bus.extra)
  scalarOnly _ := (scalarOnly_wire W lay).bind fun bus ↦
    (scalarOnly_tablePhase W lay bus).bind fun _ ↦ (W.pub_scalarOnly lay).bind fun _ ↦ .ret _

/-- The core returning the extra, its claims kept, is the core. -/
theorem coreExtra_fst (W : Wire Lay) (lay : Lay) (x : Unit) :
    ((coreExtra W lay).prog x).bind (fun r ↦ .ret r.1) = (core W lay).prog x := by
  simp only [coreExtra, core, coreProg, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

end

end Snark.M3.Generic
