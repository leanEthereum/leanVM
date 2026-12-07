module

public import Rv64mc.Model.Complete.Invariant

/-!
# Completeness: the goals

The completeness modules prove the goals stated here, each a `def …Goal : Prop`, as
`theorem … : …Goal`; the assembly (`Model.Complete.D8`) takes them as hypotheses (`TrackGoals`)
and proves `AssemblyGoal`. Nothing here is proved.

* Steps 2 to 5 (`A2` to `A5`): `CommitGoal`, `BusCompGoal`, `BusReturnsGoal`, `TablePhaseCompGoal`,
  `TableReturnsGoal`, `TableClaimsSizedGoal`, `PublicInputCompGoal`, `PublicReturnsGoal`.
* Steps 6, 7a (`B6`, `B7a`): `KeccakPhaseCompGoal`, `KeccakReturnsGoal`, `RingSwitchCompGoal`.
* Step 7b (the `C7b` modules): `StackClaimCompEqGoal`, `StackClaimCompOodGoal`,
  `StackClaimCompRingGoal`, `GluedCompOodGoal`, `GluedCompQueriesGoal`, `StackedOpeningCompGoal`.
* Step 8 (`D8`): `AssemblyGoal`, `Final.modelCompleteF` (`Final/Complete.lean`, the same statement)
  from `TrackGoals`.

A `Returns` goal is what `Comp.bind` passes downstream of a step beyond its `SimR` relation
(`SimR.and_returns`); a `Comp` goal is the step's completeness.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Steps 2 to 5: the layout to the public input -/

/-- Step 2: a root's read returns wherever the statement reads one. -/
def CommitGoal : Prop :=
  ∀ height width : ℕ, Comp (TM.commit height width) (VerifierProgram.readCommitment height width)

/-- Step 3: the bus returns wherever the statement's does, on the layout step 1 leaves
(`Comp.verifyBusBalance` with its side conditions discharged). -/
def BusCompGoal : Prop :=
  ∀ (words : List K) (bc : BytecodeRust) (a : LayoutRust × List (BitVec 64) × BitVec 64)
    (b : Layout × ℕ), BytecodeOk words bc → words.length < 2 ^ 64 → AnnouncedOk words a b →
    Comp (verifyBusBalanceRust a.1 bc) (verifyBusBalance computedBytecodeValue b.1)

/-- Step 3's result: its claims sized, three totals, a row of three forms per table. -/
def BusReturnsGoal : Prop :=
  ∀ (l : LayoutRust) (bc : BytecodeRust), LayoutBuilt l →
    Returns (verifyBusBalanceRust l bc) fun bus ↦ (∀ c ∈ bus.claims, ClaimSized l c) ∧
      bus.totals.length = 3 ∧ bus.forms.length = 6 ∧ ∀ f ∈ bus.forms, f.length = 3

/-- Step 4: the table phase returns wherever the statement's does, on the bus's result. -/
def TablePhaseCompGoal : Prop :=
  ∀ (l : LayoutRust) (L : Layout), l.Rel L → LayoutBuilt l →
    ∀ (bus : BusResultRust) (bus' : BusResult), bus.Rel bus' → bus.totals.length = 3 →
      bus.forms.length = 6 → (∀ f ∈ bus.forms, f.length = 3) →
      Comp (tablePhaseRust l bus) (tablePhase L bus')

/-- Step 4's result: the evaluations' shape. -/
def TableReturnsGoal : Prop :=
  ∀ (l : LayoutRust) (bus : BusResultRust), LayoutBuilt l →
    Returns (tablePhaseRust l bus) (EvalShaped l)

/-- Step 4's claims are sized: each table's row at its height, on its own columns. -/
def TableClaimsSizedGoal : Prop :=
  ∀ l : LayoutRust, LayoutBuilt l → ∀ evs, EvalShaped l evs →
    ∀ c ∈ tableClaimsRust evs, ClaimSized l c

/-- Step 5: the public input's claims return wherever the statement's do. -/
def PublicInputCompGoal : Prop :=
  ∀ (l : LayoutRust) (L : Layout), l.Rel L → LayoutBuilt l → ∀ d : Digest,
    Comp (publicInputRust l (digestBits d)) (publicInputPhase L d)

/-- Step 5's result: its claims sized. -/
def PublicReturnsGoal : Prop :=
  ∀ (l : LayoutRust) (publicInput : List (BitVec 8)), LayoutBuilt l →
    Returns (publicInputRust l publicInput) fun cs ↦ ∀ c ∈ cs, ClaimSized l c

/-! ## Steps 6 and 7a: Keccak and the ring switch -/

/-- Step 6: the Keccak phase returns wherever the statement's does, on the tables' evaluations. -/
def KeccakPhaseCompGoal : Prop :=
  ∀ (l : LayoutRust) (L : Layout), l.Rel L → LayoutBuilt l → ∀ evs, EvalShaped l evs →
    Comp (keccakPhaseRust l evs) (keccakPhase L evs)

/-- Step 6's result: the outputs' claim on `q_keccak` sized (`logSteps + 6`), and the ring point. -/
def KeccakReturnsGoal : Prop :=
  ∀ (l : LayoutRust) (evs : List (List E × List E)), LayoutBuilt l → EvalShaped l evs →
    Returns (keccakPhaseRust l evs) fun r ↦
      (∀ c ∈ r.1.outputs.toList.map (fun pw ↦ (⟨4, pw.1, pw.2⟩ : ColumnClaim)), ClaimSized l c) ∧
        RingSized l r.1.inputs.1

/-- Step 7a: the ring switch returns wherever the statement's does. -/
def RingSwitchCompGoal : Prop :=
  ∀ point s : List E, Comp (ringSwitchRust point s) (ringSwitch point s)

/-! ## Step 7b: the stacked opening -/

/-- A sized column claim's equality weight on the stack, both ways. -/
def StackClaimCompEqGoal : Prop :=
  ∀ (l : LayoutRust) (L : Layout), l.Rel L → l.stackLog ≤ 64 →
    (∀ op ∈ l.placements, ∀ p ∈ op, p.variableCount ≤ l.stackLog) →
    ∀ c : ColumnClaim, ClaimSized l c → ∀ a b, onStackRust l c = some a → c.onStack L = some b →
      StackClaimComp l.stackLog a b

/-- The out-of-domain claim, at a point of the stack's variables, both ways. -/
def StackClaimCompOodGoal : Prop :=
  ∀ (stackLog : ℕ) (z : List E) (v : E), z.length = stackLog →
    StackClaimComp stackLog (.eq z, v) (fun x ↦ eqEval z x, v)

/-- The ring-switched claim, its ring point of `q_keccak`'s variables, both ways. -/
def StackClaimCompRingGoal : Prop :=
  ∀ stackLog : ℕ, stackLog ≤ 64 → ∀ (L : Layout) (p : PlacementRust),
    p.toSpec = L.placement qkeccak → p.variableCount ≤ stackLog →
    ∀ (w : RingWeightRust) (f : List E → E), w.point.length = p.variableCount →
      (∀ x v, w.evaluate x = some v → v = f x) → ∀ target : E,
      StackClaimComp stackLog (.placedRing p w, target) (ringSwitchClaim L target f)

/-- A level's out-of-domain glued claim, at a point of its message coordinates, both ways. -/
def GluedCompOodGoal : Prop :=
  ∀ (logN : ℕ) (scalar : E) (foldStart : ℕ) (z : List E), z.length = logN - foldStart →
    GluedComp logN ⟨scalar, foldStart, .ood z⟩ ⟨scalar, foldStart, fun x ↦ eqEval z x⟩

/-- A level's queries' glued claim, `mu` its message coordinates, both ways. -/
def GluedCompQueriesGoal : Prop :=
  ∀ (logN : ℕ) (scalar : E) (foldStart mu : ℕ) (queries : List (BitVec 64)) (queryWeights : List E),
    mu = logN - foldStart → mu < 64 →
    GluedComp logN ⟨scalar, foldStart, .queries mu queries queryWeights⟩
      ⟨scalar, foldStart, inducedWeight mu (queries.map BitVec.toNat) queryWeights⟩

/-- Step 7b: the stacked opening returns wherever the statement's does, from the stack's root, on
claims both ways, at every stack and rate the walk opens. A level's root is read by `TM.commit`:
it takes `CommitGoal`. -/
def StackedOpeningCompGoal : Prop :=
  CommitGoal → ∀ (stackLog logInvRate : ℕ) (d : Digest) (claims : List (StackWeightRust × E))
    (claims' : List StackClaim), 16 ≤ stackLog → stackLog ≤ 30 → 1 ≤ logInvRate → logInvRate ≤ 4 →
    List.Forall₂ (StackClaimComp stackLog) claims claims' →
    CompRoots (StackRoots stackLog logInvRate d)
      (verifyStackedOpeningRust (digestBits d) stackLog logInvRate claims)
      (verifyStackedOpening stackLog logInvRate claims')

/-! ## Step 8: the assembly -/

/-- Every goal the assembly consumes. -/
structure TrackGoals : Prop where
  commit : CommitGoal
  busComp : BusCompGoal
  busReturns : BusReturnsGoal
  tablePhaseComp : TablePhaseCompGoal
  tableReturns : TableReturnsGoal
  tableClaimsSized : TableClaimsSizedGoal
  publicInputComp : PublicInputCompGoal
  publicReturns : PublicReturnsGoal
  keccakPhaseComp : KeccakPhaseCompGoal
  keccakReturns : KeccakReturnsGoal
  ringSwitchComp : RingSwitchCompGoal
  stackEq : StackClaimCompEqGoal
  stackOod : StackClaimCompOodGoal
  stackRing : StackClaimCompRingGoal
  stackedOpening : StackedOpeningCompGoal

/-- **The assembly's target**: from the goals, `Final.modelCompleteF`'s statement (`Final/Complete.lean`), its
`verify` unfolded to `verifyWith` over Keccak-f[1600] (`EndStatement.lean`'s definition), so that
this file needs no machine-side import. -/
def AssemblyGoal : Prop :=
  TrackGoals → ∀ (program : LeanIsaProgram) (publicInput : Digest) (proof : Proof),
    (∀ phase ∈ proof.openings, ∀ o ∈ phase, o.leafIndex < 2 ^ 64) →
    verifyWith (m := Id) keccakF1600 (bytecodeWords program) publicInput proof = true →
    mainVerdictRust ((bytecodeWords program).map BF64.toBitVec) (digestBits publicInput) proof = true

end

end Rv64mc.Model
