/-
  LeanCircuit.Recursion.Deferred

  Clean/Lean recursive deferred wiring batching verifier (`verifyDeferredBatch`),
  mirroring `crates/lean_circuit/src/recursion/deferred.rs`.
-/

module

public import LeanCircuit.Recursion.Verify

@[expose] public section

namespace LeanCircuit.Recursion.Deferred

open LeanCircuit
open LeanCircuit.CircuitLayout
open LeanCircuit.Recursion.Builder
open LeanCircuit.Recursion.Transcript
open LeanCircuit.Recursion.Verify

def DEFERRED_WIRING_LABEL : String := "leancircuit/deferred-wiring/v1"

def digestLanesToScalars (lanes : Array UInt64) : Array E :=
  #[⟨lanes[0]!, lanes[1]!⟩, ⟨lanes[2]!, lanes[3]!⟩]

def deferredWiringIvScalars : Array E :=
  digestLanesToScalars (Keccak.keccak256Lanes DEFERRED_WIRING_LABEL.toUTF8)

structure FreshWiringVars where
  active : Option Var
  fresh : FreshRegistered
deriving Inhabited

structure CarriedWiringVars where
  active : Option Var
  point : Array Var
  value : Var
deriving Inhabited

/-- Verify a deferred wiring batching sumcheck over `stack`, returning `(challenges, w_star)`. -/
def verifyDeferredBatch
    (stack : RegisteredStack)
    (fresh : Array FreshWiringVars)
    (carried : Array CarriedWiringVars) : BuildM (Array Var × Var) := do
  let kReg := stack.vars
  let nSlots := stack.slots.size
  let nTerms := fresh.size + carried.size
  let iv := deferredWiringIvScalars.map Var.constantOf
  let mut tx ← fromWires iv #[Var.zero, Var.zero]

  -- 1] Observe every claim in the transcript.
  for f in fresh do
    if let some a := f.active then
      tx ← observeVar tx a
    for p in f.fresh.tablePoint do
      tx ← observeVar tx p
    for e in f.fresh.evals do
      tx ← observeVar tx e
  for c in carried do
    if let some a := c.active then
      tx ← observeVar tx a
    for p in c.point do
      tx ← observeVar tx p
    tx ← observeVar tx c.value

  -- 2] Sample `alpha` and `lam` and form the combined sumcheck target.
  let alpha ←
    if !fresh.isEmpty && nSlots > 1 then
      tx ← grind tx (grindingBits (nSlots - 1))
      let (tx', a) ← sample tx
      tx := tx'
      pure a
    else
      pure Var.one
  let alphaPows ← powers alpha nSlots

  let lam ←
    if nTerms > 1 then
      tx ← grind tx (grindingBits (nTerms - 1))
      let (tx', l) ← sample tx
      tx := tx'
      pure l
    else
      pure Var.one
  let lamPows ← powers lam nTerms

  let mut freshWeights : Array Var := Array.mkEmpty fresh.size
  let mut target := Var.zero
  for i in [:fresh.size] do
    let f := fresh[i]!
    let w ← match f.active with
      | none => pure lamPows[i]!
      | some a => mul a lamPows[i]!
    let folded ← dot alphaPows f.fresh.evals
    target ← mulAdd w folded target
    freshWeights := freshWeights.push w

  let mut carriedWeights : Array Var := Array.mkEmpty carried.size
  for j in [:carried.size] do
    let c := carried[j]!
    let w ← match c.active with
      | none => pure lamPows[fresh.size + j]!
      | some a => mul a lamPows[fresh.size + j]!
    target ← mulAdd w c.value target
    carriedWeights := carriedWeights.push w

  -- 3] Run the `kReg`-round degree-2 sumcheck and hint `w_star`.
  let (tx', challenges, finalClaim) ← sumcheck tx target 3 (Array.replicate kReg none)
  let _ := tx'
  let wStar ← hint

  -- 4] Evaluate `Q(challenges)` in-circuit, grouping registered slots by height `h` in sorted order.
  let mut byHeight : Std.HashMap Nat (Array (Nat × UInt64)) := {}
  for slotIdx in [:stack.slots.size] do
    let slot := stack.slots[slotIdx]!
    let h := slot.placement.vars
    let prev := byHeight.getD h #[]
    byHeight := byHeight.insert h (prev.push (slotIdx, slot.placement.index >>> h.toUInt64))
  let sortedHeights := (byHeight.toList.toArray).qsort fun a b => a.1 < b.1

  let mut selSums : Array (Nat × Var) := Array.mkEmpty sortedHeights.size
  if !fresh.isEmpty then
    for (h, group) in sortedHeights do
      let mut sum := Var.zero
      for (slotIdx, selector) in group do
        let eqAbove ← eqBits selector (challenges.extract h challenges.size)
        sum ← mulAdd alphaPows[slotIdx]! eqAbove sum
      selSums := selSums.push (h, sum)

  let mut qAtR := Var.zero
  for i in [:fresh.size] do
    let f := fresh[i]!
    let mut qi := Var.zero
    for (h, selSum) in selSums do
      let eqLow ← eqEval (f.fresh.tablePoint.extract 0 h) (challenges.extract 0 h)
      qi ← mulAdd eqLow selSum qi
    qAtR ← mulAdd freshWeights[i]! qi qAtR

  for j in [:carried.size] do
    let c := carried[j]!
    let eqC ← eqEval c.point challenges
    qAtR ← mulAdd carriedWeights[j]! eqC qAtR

  assertMulAddZero wStar qAtR finalClaim
  return (challenges, wStar)

end LeanCircuit.Recursion.Deferred
