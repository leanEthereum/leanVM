module

public import ProverAsm.Model.Whir.StackOpen.Factors

/-!
# The opening's weight as terms, as `initial_basis` builds it

`initial_basis` (`crates/prover/pcs/src/stack_open/basis.rs`) writes the batched weight of the
stacked opening over the stack index `y = l·2^laneVars + x`, `x = h·2^lowVars + xLo`, as
`b(l, x) = Σ_t A(l, t)·K_t(x)`:

* a point claim `c` is one term, `A(l, c) = λ_c·L_c(l)` and `K_c(x) = γ_c(h)·π_c(xLo)`, the
  products of its factors on the lane bits, the block bits and the low bits; the claims whose low
  factors agree share one pattern, and with it the table of `π`;
* a ring claim is `192` terms, one per `F_2`-coordinate `w` of `E`: `Φ` is `F_2`-linear, so
  `Φ(e(x)·s(l)) = Σ_w bit_w(e(x))·Φ(basis_w·s(l))`, `A(l, first + w) = Φ(basis_w·s(l))` and
  `K_{first+w}(x) = bit_w(e_lo(xLo)·e_hi(h))`.

The model keeps the Rust's buffers: `gamma` claim after claim, the claims' and rings' lane
factors in one `lanes` buffer, `A` a row of `nTerms` per lane. A packed form of a table (`Low`'s
`F192x8` and `Weights8` vectors, `BitFold`'s tables) is held as the table it packs.
`RingWeight.apply` is `apply`'s loop over a value's set bits; `RingWeight.addChunk` is the
meaning of `RingFold::add_chunk` (`ring_switch.rs`), and `equalBlocks` reads whole blocks of
`2^10` words (`equal_blocks`, a `parallel::map_collect` over the blocks, each entry its own).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `LOW_VARS`: bits of a block's low part. -/
def lowVarsMax : Nat := 10

/-- `DEGREE_E`: the `F_2`-coordinates of `E`. -/
def degreeE : Nat := 192

/-! ## The bits of `E` -/

/-- Limb `j` of `v` (`c0`, `c1`, `c2`; `c2` from `2` on). -/
def limbAt (v : E) (j : Nat) : K := if j = 0 then v.c0 else if j = 1 then v.c1 else v.c2

/-- Bit `w` of `v` in the basis `x^i y^j`, `w = 64 j + i`. -/
def eBit (v : E) (w : Nat) : Bool := (limbAt v (w / 64)).lane.toNat.testBit (w % 64)

/-- `coordinate_basis`: the `w`-th `F_2`-coordinate basis element of `E`. -/
def coordinateBasis (w : Nat) : E :=
  ⟨if w / 64 = 0 then K.ofBits (2 ^ (w % 64)) else 0,
    if w / 64 = 1 then K.ofBits (2 ^ (w % 64)) else 0,
    if w / 64 = 2 then K.ofBits (2 ^ (w % 64)) else 0⟩

/-- `transpose_s_hat`: bit `i` of entry `w` is bit `w` of `σ[i]`. -/
def transposeSHat (sigma : Array E) : Array K :=
  Array.ofFn (n := degreeE) fun w ↦
    K.ofBits ((List.range 64).foldl (fun acc i ↦ if eBit (sigma.getD i 0) w.val then acc + 2 ^ i else acc) 0)

/-! ## Ring weights -/

/-- `RingWeight`: `Φ` by its value on each coordinate basis element, and the claim's point. -/
structure RingWeight where
  weights : Array E
  point : List E
  deriving Inhabited

/-- `RingWeight::apply`: `Φ(value)`, the weights of `value`'s set bits summed, bit `0` first. -/
def RingWeight.apply (rw : RingWeight) (value : E) : E :=
  (List.range degreeE).foldl (fun acc w ↦ if eBit value w then acc + rw.weights.getD w 0 else acc) 0

/-- `RingFold::add_chunk` (`ring_switch.rs`), by its meaning: `out[j] += Φ(eq(point, start + j))`. -/
def RingWeight.addChunk (rw : RingWeight) (start : Nat) (out : Array E) : Array E :=
  Array.ofFn (n := out.size) fun j ↦
    out[j] + rw.apply ((eqTable rw.point).getD (start + j.val) 0)

/-! ## The terms -/

/-- `StackClaim::Point`: `eq(lowPoint, ·)` on the aligned slice `[offset, offset + 2^|lowPoint|)`. -/
structure PointClaim where
  offset : Nat
  lowPoint : List E
  value : E
  deriving Inhabited

/-- `Pattern`: the claims sharing one low factor list, the table of `π` (`Low`), and the blocks
where some claim of the pattern is nonzero. -/
structure Pattern where
  factors : List Factor
  claims : List Nat
  low : Array E
  active : Array Bool
  deriving Inhabited

/-- `Ring`: the fold of a bit row against `e_lo` (`BitFold`, held as `e_lo`'s table), `e_hi` of
every block, the point, where `e` starts inside a lane block, and the first of its terms. -/
structure Ring where
  fold : Array E
  eHi : Array E
  point : List E
  xOffset : Nat
  first : Nat
  deriving Inhabited

/-- `Terms`: the factored terms of the opening's weight. -/
structure Terms where
  laneVars : Nat
  lowVars : Nat
  /-- `γ(h)` of every claim, `2^(laneVars - lowVars)` blocks each. -/
  gamma : Array E
  /-- The blocks a claim's `γ` is nonzero on, widened to whole vectors of eight. -/
  ranges : List (Nat × Nat)
  patterns : List Pattern
  rings : List Ring
  /-- Tags the stack's blocks of `2^lowVars` words that equal their predecessor, or is empty. -/
  repeats : Array Bool

/-- `InitialBasis`: the table `A`, a row of `nTerms` per lane, and the terms. -/
structure InitialBasis where
  a : Array E
  terms : Terms

/-- Blocks of a lane. -/
def Terms.nBlocks (T : Terms) : Nat := 2 ^ (T.laneVars - T.lowVars)

/-- `n_terms`: one per claim, then `192` per ring claim. -/
def Terms.nTerms (T : Terms) : Nat := T.ranges.length + degreeE * T.rings.length

/-- `gamma(c)[h]`. -/
def Terms.gammaAt (T : Terms) (c h : Nat) : E := T.gamma.getD (c * T.nBlocks + h) 0

/-- The table of `π` of claim `c`: its pattern's. -/
def Terms.lowOf (T : Terms) (c : Nat) : Array E :=
  ((T.patterns.find? fun p ↦ p.claims.contains c).map (·.low)).getD #[]

/-- **The terms' kernels** `K_t(x)`, `x < 2^laneVars`: a claim's `γ_c(h)·π_c(xLo)`, a ring
coordinate's bit of `e_lo(xLo)·e_hi(h)`. -/
def Terms.kernel (T : Terms) (t x : Nat) : E :=
  let h := x / 2 ^ T.lowVars
  let xLo := x % 2 ^ T.lowVars
  if t < T.ranges.length then
    (T.lowOf t).getD xLo 0 * T.gammaAt t h
  else
    let i := (t - T.ranges.length) / degreeE
    let w := (t - T.ranges.length) % degreeE
    match T.rings[i]? with
    | some r => if eBit (r.fold.getD xLo 0 * r.eHi.getD h 0) w then 1 else 0
    | none => 0

/-! ## `initial_basis` -/

/-- `equal_blocks`: for each block of `2^10` words of `stack`, whether it equals the one before. -/
def equalBlocks (stack : Array K) : Array Bool :=
  Array.ofFn (n := stack.size / 2 ^ lowVarsMax) fun b ↦
    0 < b.val && (List.range (2 ^ lowVarsMax)).all fun x ↦
      stack.getD (b.val * 2 ^ lowVarsMax + x) 0 == stack.getD ((b.val - 1) * 2 ^ lowVarsMax + x) 0

/-- The low, block and lane factors of a factor list. -/
def splitFactors (lowVars laneVars : Nat) (fs : List Factor) :
    List Factor × List Factor × List Factor :=
  (fs.take lowVars, (fs.drop lowVars).take (laneVars - lowVars), (fs.drop lowVars).drop (laneVars - lowVars))

/-- The state of the claims' loop: `gamma`, `lanes` and the patterns. -/
abbrev ClaimsState := Array E × Array E × List Pattern

/-- One claim of `initial_basis`'s claims' loop: its `γ` and its lane weights `λ·L` appended, and
the claim added to the pattern of its low factors, a new one if none has them. -/
def claimStep (logN laneVars lowVars : Nat) (st : ClaimsState) (cl : (PointClaim × E) × Nat) :
    ClaimsState :=
  let (gamma, lanes, patterns) := st
  let ((claim, lambda), c) := cl
  let (low, mid, lane) := splitFactors lowVars laneVars (pointFactors claim.lowPoint claim.offset logN)
  let gamma := extendTable gamma mid
  let start0 := lanes.size
  let lanes := (extendTable lanes lane).mapIdx fun i l ↦ if start0 ≤ i then l * lambda else l
  let patterns := match patterns.findIdx? (·.factors == low) with
    | some k => patterns.mapIdx fun j p ↦ if j = k then { p with claims := p.claims ++ [c] } else p
    | none => patterns ++ [{ factors := low, claims := [c], low := table low, active := #[] }]
  (gamma, lanes, patterns)

/-- A claim's range: the blocks from the first nonzero `γ` rounded down to a multiple of eight to
the last one's successor rounded up, at most `nBlocks`; `(0, 0)` when `γ` is zero. -/
def rangeOf (gamma : Array E) (nBlocks c : Nat) : Nat × Nat :=
  let nonzero := fun h ↦ gamma.getD (c * nBlocks + h) 0 != 0
  let first := ((List.range nBlocks).find? nonzero).getD 0
  let last := (((List.range nBlocks).reverse.find? nonzero).map (· + 1)).getD 0
  (first / 8 * 8, min ((last + 7) / 8 * 8) nBlocks)

/-- One ring claim of `initial_basis`'s rings' loop: its `Ring`, and its lane factors appended. -/
def ringStep (logN laneVars lowVars nClaims offset : Nat) (st : List Ring × Array E)
    (rw : RingWeight × Nat) : List Ring × Array E :=
  let (rings, lanes) := st
  let (weight, i) := rw
  let (low, mid, lane) := splitFactors lowVars laneVars (pointFactors weight.point offset logN)
  let ring : Ring := {
    fold := table low
    eHi := table mid
    point := weight.point
    xOffset := offset % 2 ^ laneVars
    first := nClaims + degreeE * i }
  (rings ++ [ring],
    extendTable lanes lane)

/-- Ring `i` of row `l` of `A`: where its lane factor `s(l)` is nonzero, `Φ(basis_w·s(l))` at its
`192` terms. -/
def ringRowStep (lanes : Array E) (laneBits nClaims l : Nat) (row : Array E)
    (wri : (RingWeight × Ring) × Nat) : Array E :=
  let ((weight, ring), i) := wri
  let s := lanes.getD (((nClaims + i) <<< laneBits) + l) 0
  if s != 0 then
    (List.range degreeE).foldl (fun row w ↦
      row.setIfInBounds (ring.first + w) (weight.apply (coordinateBasis w * s))) row
  else row

/-- Row `l` of `A`: the claims' lane weights, then each ring's terms (`ringRowStep`). -/
def aRow (lanes : Array E) (laneBits nClaims nTerms : Nat) (weights : List RingWeight)
    (rings : List Ring) (l : Nat) : Array E :=
  let row := (List.range nClaims).foldl (fun row c ↦ row.setIfInBounds c (lanes.getD ((c <<< laneBits) + l) 0))
    (Array.replicate nTerms 0)
  (List.zip weights rings).zipIdx.foldl (ringRowStep lanes laneBits nClaims l) row

/-- **`initial_basis`**: the opening's weight as terms, its table `A`, a row for each of the
`2^(logN - laneVars)` lanes, and the terms. -/
def initialBasis (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim)
    (lambdas : List E) (ringOffset : Nat) (weights : List RingWeight) : InitialBasis :=
  let lowVars := min laneVars lowVarsMax
  let laneBits := logN - laneVars
  let nBlocks := 2 ^ (laneVars - lowVars)
  let cl := ((List.zip claims lambdas).zipIdx).foldl (claimStep logN laneVars lowVars) (#[], #[], [])
  let gamma := cl.1
  let ranges := (List.range claims.length).map (rangeOf gamma nBlocks)
  let patterns := cl.2.2.map fun p ↦
    { p with active := Array.ofFn (n := nBlocks) fun h ↦
        p.claims.any fun c ↦ gamma.getD (c * nBlocks + h.val) 0 != 0 }
  let rg := weights.zipIdx.foldl (ringStep logN laneVars lowVars claims.length ringOffset) ([], cl.2.1)
  let T : Terms := {
    laneVars := laneVars, lowVars := lowVars, gamma := gamma, ranges := ranges,
    patterns := patterns, rings := rg.1,
    repeats := if lowVars = lowVarsMax then equalBlocks stack else #[] }
  let a := (Array.range (2 ^ laneBits)).flatMap
    (aRow rg.2 laneBits claims.length T.nTerms weights rg.1)
  ⟨a, T⟩

end ProverAsm.Model.Whir.StackOpen

end
