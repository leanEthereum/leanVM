module

public import Statement.Prover.Ntt
public import Statement.Prover.Mle

/-!
# Ring switching and the WHIR opening

The honest prover of ring switching (`ringSwitch`) and of the stacked opening
(`verifyStackedOpening`), on arrays.

The claims are descriptions (`ClaimDesc`) whose denotations are the verifier's stack claims; their
weights are closures the prover does not evaluate on the cube: the starting weight table is built
by scatter, a column claim's equality kernel on its block of the stack and the ring claim's `Φ` of
the equality kernel on `q_keccak`'s block (`basisTableA`). The lanes are tables of novel-basis
coefficients, coefficient `c` of lane `l` at `c·stride + l`, which are the folded polynomial's
values on the cube: a fold round is a sumcheck round on the product of the weight and the lanes
(`prodRound`), folding both at the low coordinate, the lane bit (`prodFold`). A level's word is the
additive NTT of the folded polynomial (`levelWordFast`), its query table the queries' tensor
products `∏_c (1, Ŵ_c(x_q))` summed (`queryTableA`). The prover's messages do not depend on the
running claim, which it does not track.
-/

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

/-! ## Ring switching -/

/-- What ring switching leaves for the opening: the target `Σ_i x^i Φ(s_i)`, the Keccak
reduction's point on `q_keccak`, and the map's challenges `f` and `g`. -/
structure RingOut where
  target : E
  point : List E
  f : List E
  g : List E

/-- **The honest prover of ring switching** (`ringSwitch`): it sends nothing; the sixteen
challenges, `f` then `g`; the target with the point and the challenges. -/
def ringFast (point slices : List E) : Script RingOut := do
  let challenges ← Script.sampleN (2 * ringMapWidth)
  let f := challenges.take ringMapWidth
  let g := challenges.drop ringMapWidth
  return ⟨ringTarget slices f g, point, f, g⟩

/-- `Φ(value) = Σ_p f_p Ψ(value)^(2^(8p))`, `Ψ(v) = Σ_b g_b v^(2^b)`, stage by stage, by
squarings. -/
def ringPhi (f g : List E) (value : E) : E :=
  (f.foldl (fun (acc : E × E) fP ↦
    (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (0, ringPsi value g)).1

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
def RingOut.claim (r : RingOut) (layout : Layout) : ClaimDesc :=
  .ring layout r.target r.point r.f r.g

/-! ## Tables -/

/-- Gluing the claims' tables into the weight table, `W + Σ_k λ^(k+1)·T_k` (`glueTables`). -/
def glueTablesA (lam : E) (W : Array E) (Ts : List (Array E)) : Array E :=
  (Ts.foldl (fun (acc : Array E × E) T ↦
    let s := acc.2 * lam
    (Array.zipWith (fun a b ↦ a + s * b) acc.1 T, s)) (W, 1)).1

/-- The tensor product `⊗_c (1, w_c)`: entry `i` is `∏_{c : i_c} w_c`, bit `0` first. -/
def tensorA (ws : List K) : Array K := ws.foldl (fun v w ↦ v ++ v.map (· * w)) #[1]

/-- A level's query table (`queryTable`): entry `i < 2^m` is `Σ_q w_q·X_i(x_q)`, the tensor
products of `(1, Ŵ_c(x_q))`, `c < m`, summed with the weights. -/
def queryTableA (m : Nat) (queries : List Nat) (queryWeights : List E) : Array E :=
  (List.zip queryWeights queries).foldl (fun acc wq ↦
      let t := tensorA ((List.range m).map fun c ↦ hatAt c wq.2)
      Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc t)
    (Array.replicate (2 ^ m) 0)

/-! ## The starting claim -/

/-- The cube point of `y` on `m` coordinates, bit `0` first (`boolPoint`). -/
def cubePoint (m y : Nat) : List E := (List.range m).map fun i ↦ if y.testBit i then 1 else 0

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

/-- The stack in the WHIR variable order (`stackTable`): entry `i` is the cell
`⌊i / 64⌋ + 2^(μ-6)·(i mod 64)`. -/
def stackTableA (μ : Nat) (stack : Array K) : Array E :=
  Array.ofFn (n := 2 ^ μ) fun i ↦
    ofK (stack.getD (i.val / 2 ^ 6 + 2 ^ (μ - 6) * (i.val % 2 ^ 6)) 0)

/-- `Σ_i a_i b_i` over the shorter array. -/
def dotA (a b : Array E) : E := sumRange (min a.size b.size) fun i ↦ a.getD i 0 * b.getD i 0

/-! ## The levels -/

/-- `k` rounds of the sumcheck on the product of the weight `w` and the folded polynomial `p`,
each folding both at the low coordinate; the tables left. -/
def foldRoundsA (k : Nat) (w p : Array E) : Script (Array E × Array E) :=
  (sumcheckBy prodRound prodFold (List.replicate k none) (w, p)).bind fun r ↦ .ret r.2

/-- **The WHIR levels** from a level whose weight and folded polynomial are the tables `w` and
`p`, `mu` the variables before its folds: its fold rounds; then on the final level the folded
polynomial, a grind, the queries and the tail sumcheck; on another the next level's commitment to
the folded polynomial, the out-of-domain point and value, a grind, the queries and `λ`, the
openings, and the claims glued into the weight. -/
def levelsA : Nat → List Whir.Level → Array E → Array E → Script Unit
  | _, [], _, _ => return ()
  | mu, level :: rest, w, p => do
    let (w, p) ← foldRoundsA level.fold w p
    let mu := mu - level.fold
    let depth := mu + level.logInvRate
    match rest with
    | [] => do
      Script.sendList p.toList
      Script.grindBits Whir.queryGrindingBits
      let _ ← Script.follow (sampleQueries depth level.queries)
      let _ ← Script.queryS
      (foldRoundsA mu w p).bind fun _ ↦ .ret ()
    | next :: _ => do
      Script.commitS (levelWordFast (mu - next.fold) next.fold next.logInvRate p)
      let z ← Script.sampleN mu
      let e := eqTable z
      Script.sendE (dotA p e)
      Script.grindBits Whir.queryGrindingBits
      let queries ← Script.follow (sampleQueries depth level.queries)
      let lam ← Script.sampleE
      let _ ← Script.queryS
      levelsA mu rest (glueTablesA lam w [e, queryTableA mu queries (powers lam queries.length)])
        p

/-- **The honest prover of the stacked opening** (`verifyStackedOpening`):
receive the batching challenge, then run the levels from the stack table and the weight table of
the claims. -/
def openingFast (μ R : Nat) (stack : Array K) (claims : List ClaimDesc) : Script Unit := do
  let c ← Script.sampleE
  let scales := powers c claims.length
  match Whir.ladder μ R with
  | none => return ()
  | some config => levelsA μ config (basisTableA μ scales claims) (stackTableA μ stack)

end LeanVM.Prover

end
