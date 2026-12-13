module

public import Spec.Pcs.Prover.Whir
public import Spec.Zkvm.Verifier.Lib

/-!
# The stacked opening of leanVM's claims

The honest prover of the stacked opening on leanVM's claims (`verifyStackedOpening`), its WHIR
levels and ring switching being `Spec/Pcs/Prover/Whir.lean`'s. The claims are descriptions (`ClaimDesc`) whose denotations
are the verifier's stack claims; their weights are closures the prover does not evaluate on the
cube: the starting weight table is built by scatter, a column claim's equality kernel on its block
of the stack and the ring claim's `Φ` of the equality kernel on `q_keccak`'s block
(`basisTableA`).
-/

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol.Verifier Iop Pcs.Verifier
  LeanVM.Protocol.Compile Iop.Prover Pcs.Prover Common.Parameters

/-! ## The claims -/

/-- A claim on the stack, as the opening receives it. -/
inductive ClaimDesc where
  /-- The ring-switching claim: its target, the Keccak reduction's point and the map's
  challenges `f`, `g`. -/
  | ring (layout : Layout) (target : E) (point f g : List E)
  /-- A column claim. -/
  | column (layout : Layout) (claim : ColumnClaim)
  /-- The stack commitment's out-of-domain claim: the stack's multilinear at `z` is `value`. -/
  | ood (z : List E) (value : E)

/-- **The stack claim a description stands for**: the ring-switching claim with the weight
`ringWeight point · (ringCoefficients f g)`, the column claim on the stack, or the out-of-domain
claim. -/
def ClaimDesc.denote : ClaimDesc → StackClaim
  | .ring layout target point f g =>
    ringSwitchClaim layout target fun rPrime ↦ ringWeight point rPrime (ringCoefficients f g)
  | .column layout c =>
    (fun x ↦ eqEval ((layout.placement c.column).stackPoint c.point layout.stackLog) x, c.value)
  | .ood z value => (fun x ↦ eqEval z x, value)

/-- The ring-switching claim of ring switching's result. -/
def _root_.Pcs.Prover.RingOut.claim (r : RingOut) (layout : Layout) : ClaimDesc :=
  .ring layout r.target r.point r.f r.g

/-- The block of `2^v` positions a placement at `index` selects on a cube of `2^μ` positions: its
first position. -/
def blockOff (μ v index : Nat) : Nat := index / 2 ^ v % 2 ^ (μ - v) * 2 ^ v

/-- Add `s·vals[j]` at the positions `off + j`, `j < n`, in place. -/
def addSlice (off : Nat) (vals : Array E) (s : E) : Nat → Array E → Array E
  | 0, acc => acc
  | n + 1, acc => addSlice off vals s n (acc.modify (off + n) (· + s * vals.getD n 0))

/-- Add `s·w(y)` at every position `y` (the weight's formula; a claim of no other shape). -/
def addFull (μ : Nat) (w : List E → E) (s : E) (acc : Array E) : Array E :=
  Array.ofFn (n := acc.size) fun y ↦ acc.getD y.val 0 + s * w (cubePoint μ y.val)

/-- Add `s` times a claim's weight on the cube of `2^μ` positions, in the stack's order: a column
claim's equality kernel on its block, the ring claim's `Φ ∘ eq` on the block of `q_keccak`, the
out-of-domain claim's equality kernel on the whole stack. -/
def addClaim (μ : Nat) (acc : Array E) (s : E) (d : ClaimDesc) : Array E :=
  match d with
  | .column layout c =>
    let pl := layout.placement c.column
    if c.point.length = pl.variableCount ∧ pl.variableCount ≤ μ ∧ layout.stackLog = μ then
      let vals := eqTable c.point
      addSlice (blockOff μ pl.variableCount pl.index) vals s vals.size acc
    else addFull μ d.denote.1 s acc
  | .ring layout _ point f g =>
    let pl := layout.placement qkeccak
    if point.length = pl.variableCount ∧ pl.variableCount ≤ μ ∧ f.length = ringMapWidth ∧
        g.length = ringMapWidth then
      let vals := (eqTable point).map (ringPhi f g)
      addSlice (blockOff μ pl.variableCount pl.index) vals s vals.size acc
    else addFull μ d.denote.1 s acc
  | .ood z _ =>
    if z.length = μ then
      let vals := eqTable z
      addSlice 0 vals s vals.size acc
    else addFull μ d.denote.1 s acc

/-- The batched weight `Σ_k s_k·w_k` on the cube, in the stack's order. -/
def basisNat (μ : Nat) (scales : List E) (claims : List ClaimDesc) : Array E :=
  (List.zip scales claims).foldl (fun acc sd ↦ addClaim μ acc sd.1 sd.2)
    (Array.replicate (2 ^ μ) 0)

/-- **The weight table of the starting claim** (`basisTable`): the batched weight at the rotated
cube point, entry `i` at the stack position `⌊i / 64⌋ + 2^(μ-6)·(i mod 64)`. -/
def basisTableA (μ : Nat) (scales : List E) (claims : List ClaimDesc) : Array E :=
  if 6 ≤ μ then
    let N := basisNat μ scales claims
    Array.ofFn (n := 2 ^ μ) fun i ↦ N.getD (i.val / 2 ^ 6 + 2 ^ (μ - 6) * (i.val % 2 ^ 6)) 0
  else
    Array.ofFn (n := 2 ^ μ) fun i ↦
      dot scales (claims.map fun c ↦
        c.denote.1 ((cubePoint μ i.val).drop 6 ++ (cubePoint μ i.val).take 6))

/-- **The honest prover of the stacked opening** (`verify_stacked_opening`, then `verify_whir`):
receive the batching challenge, then run the levels from the stack table and the weight table of
the claims. -/
def openingFast (μ R : Nat) (stack : Array K) (claims : List ClaimDesc) : Script Unit := do
  let c ← Script.sampleE
  let scales := powers c claims.length
  match Whir.ladder μ R with
  | none => return ()
  | some config => levelsA μ config (stackTableA μ stack) (basisTableA μ scales claims)

end LeanVM.Prover

end
