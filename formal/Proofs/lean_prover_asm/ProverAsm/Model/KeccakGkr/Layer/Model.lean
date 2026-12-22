module

public import Spec.Prover.KeccakLayer

/-!
# A model of `prove_layer`

A model of `crates/prover/keccak_gkr/src/prover.rs`'s `prove_layer` with the shape of the Rust:
the same passes, loops, tasks, padding block, ternary sums, row layout (`Rows`), quads of rows
(`Quad`) and transcript moves, over the statement's field `E` (the Rust's `F192`). The transcript
is the statement's `Script`: `ProverState::add_scalars` sends its scalars (`Script.sendList`),
`add_round_poly(coeffs, eq)` sends all but coefficient `0` (`eq`) or `1` (not `eq`), and `sample`
receives a challenge (`Script.sampleE`).

What the model abstracts, each in one definition the kernels' contracts target:

- a parallel `map_reduce_with_state` is the sum over its tasks in order (its reductions `xor`
  unreduced sums, which add in `E` once reduced);
- an element in the power basis of `s` (`power.rs`'s `Element`) is its value in `E`
  (`PowerField::to_field`), and a binary polynomial that the Rust multiplies by a carry-less
  product and evaluates at `s` (`PolyEval`) is evaluated first (`polyAt`) and multiplied in `E`;
- a block's digit-bucket sums (`Groups::add_rows` and the transposes, `pack_products_buckets`'s
  task) are `blockProductSums`, a block's mixed-point sums (`SkipBlock`) are `skipBlock`, and a
  table row of a group (`RowMaps::rows`) is `groupRow`.

The pinned tier (`x86v3clmul`: AVX2 and PCLMULQDQ, no GFNI) takes `pack_products_buckets`,
`skip_clmul` and the byte maps of `table_maps`.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Constants and shapes -/

/-- `SKIP`: the variables indexing the packs of a group. -/
def skipVars : Nat := 4

/-- `GROUP`: the packs of a group, half a block position. -/
def groupPacks : Nat := 16

/-- `PACKS`: the packs of a block position. -/
def blockPacks : Nat := 32

/-- `TERNARY`: the points of `{0, 1, ∞}^SKIP`. -/
def ternaryPoints : Nat := 81

/-- `MIXED`: the points of `{0, 1, ∞}^SKIP` with a coordinate at infinity. -/
def mixedCount : Nat := 65

/-- `witness.rs`'s `Shape`: `log2` of the instances and the rounds between committed states. -/
structure Shape where
  nLog : Nat
  depth : Nat

/-- `Shape::n_blocks`: blocks of `512` instances. -/
def Shape.nBlocks (sh : Shape) : Nat := 2 ^ sh.nLog / 512

/-- `Shape::segments`. -/
def Shape.segments (sh : Shape) : Nat := 24 / sh.depth

/-- `Shape::seg_log`. -/
def Shape.segLog (sh : Shape) : Nat := LeanVM.log2Ceil sh.segments

/-- `Shape::round`: the round whose output segment `segment` claims after `step` layers. -/
def Shape.round (sh : Shape) (segment step : Nat) : Nat := sh.depth * (segment + 1) - step

/-- What `prove_layer` reads of a `Witness`: its shape, the blocks written, and `Witness::layer`,
block `g` of the state round `r` applies χ to (a padding block for `g ≥ written`), sliced: word
`8j + k` holds bit position `j` of the block's instances `64k .. 64k + 63`. -/
structure LayerWitness where
  shape : Shape
  written : Nat
  layer : Nat → Nat → Nat → Nat

/-- `Layer::rounds`: the round each segment's claim is on, at step `step`. -/
def LayerWitness.rounds (W : LayerWitness) (step : Nat) : List Nat :=
  (List.range W.shape.segments).map fun segment ↦ W.shape.round segment step

/-! ## Bits and polynomials -/

/-- `embed_portable`'s pack `q` of position `j` of a block: sixteen bits of `words(block, j)`. -/
def packOf (block : Nat → Nat) (j q : Nat) : Nat := block (8 * j + q / 4) >>> (16 * (q % 4)) % 65536

/-- `RMFE.embed` of pack `q` of position `j`. -/
def embedAt (block : Nat → Nat) (j q : Nat) : Nat := embedMask (packOf block j q)

/-- `mul_wide`, the carry-less product of two words. -/
def mulWide (a b : Nat) : Nat := clmul 64 a b

/-- `products_portable` at one pack: `ones · (a + c) + b · c` on embeddings. -/
def productOf (a b c : Nat) : Nat := mulWide kappaBits (a ^^^ c) ^^^ mulWide b c

/-- A binary polynomial at `s`: `Σ_{t < n, bit t of p} s^t`. -/
def polyAt (n p : Nat) (s : E) : E :=
  (List.range n).foldl (fun acc t ↦ if p.testBit t then acc + s ^ t else acc) 0

/-- `primitives::multilinear::interp`. -/
def interp (lo hi t : E) : E := lo + t * (lo + hi)

/-- `Σ_{i < n} f i` over the indices of a parallel loop's tasks, in order. -/
def sumTasks (n : Nat) (f : Nat → E) : E := sumRange n f

/-! ## The product polynomial -/

/-- `Layer::held`: the blocks a segment's tasks walk, the padding block once if blocks follow
the written ones. -/
def held (W : LayerWitness) : Nat :=
  W.written + if W.written < W.shape.nBlocks then 1 else 0

/-- `Layer::task_weights`: task `held·segment + g`'s weight in `eq` (a table over the blocks
then the segment), the padding block's the sum over the blocks it stands for. -/
def taskWeights (W : LayerWitness) (nSegments : Nat) (eq : Array E) : Array E :=
  let nb := W.shape.nBlocks
  Array.ofFn (n := nSegments * held W) fun task ↦
    let segment := task.val / held W
    let g := task.val % held W
    if g < W.written then eq.getD (nb * segment + g) 0
    else sumRange (nb - g) fun k ↦ eq.getD (nb * segment + g + k) 0

/-- The task of `pack_products_buckets` on one block: for pack `q` and product bit `c`,
`Σ_j w_j·[bit c of χ's product at j, pack q]`. -/
def blockProductSums (w : Array E) (block : Nat → Nat) (q c : Nat) : E :=
  sumRange keccakBits fun j ↦
    if (productOf (embedAt block j q) (embedAt block (keccakAlong j 1) q)
        (embedAt block (keccakAlong j 2) q)).testBit c then w.getD j 0 else 0

/-- `Layer::pack_products`: per pack `q` of a block, the `47` coefficients of
`Σ_{segments, blocks} eq(point[5..], block)·Σ_j w_j·χ's product`. -/
def packProducts (W : LayerWitness) (step : Nat) (claim : KeccakClaim) : Array (Array E) :=
  let rounds := W.rounds step
  let weights := taskWeights W rounds.length (eqTable (claim.point.drop (skipVars + 1)))
  let w := claim.weights.toArray
  Array.ofFn (n := blockPacks) fun q ↦ Array.ofFn (n := productBits) fun c ↦
    sumTasks (rounds.length * held W) fun task ↦
      let segment := task / held W
      let g := task % held W
      weights.getD task 0 *
        blockProductSums w (W.layer (rounds.getD segment 0) g) q.val c.val

/-- The product polynomial: `Σ_q eq(point[..5], q)·per_pack[q]`. -/
def productCoeffs (claim : KeccakClaim) (perPack : Array (Array E)) : List E :=
  let packWeights := eqTable (claim.point.take (skipVars + 1))
  (List.range productBits).map fun c ↦
    sumRange blockPacks fun q ↦ packWeights.getD q 0 * (perPack.getD q #[]).getD c 0

/-- `protocol::mu_at`: each unit vector's embedding at `s`. -/
def muAt (s : E) : List E :=
  let pw := powers s embedBits
  rmfeEmbed.map fun e ↦
    sumE (((List.range embedBits).filter fun b ↦ e.testBit b).map fun b ↦ pw.getD b 0)

/-! ## The bit-level rounds -/

/-- `ternary`: the pattern index of a binary assignment of the `SKIP` variables. -/
def ternary (b : Nat) : Nat :=
  (List.range skipVars).foldl (fun acc k ↦ acc + (b >>> k % 2) * 3 ^ k) 0

/-- `kernels::HIGH`: the points of `{0, 1, ∞}^2` of the high two variables, `∞` as `2`. -/
def highPoints : List (Nat × Nat) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (2, 2)]

/-- `kernels::LOW_MIXED`: the mixed points of the low two variables. -/
def lowMixed : List (Nat × Nat) := [(2, 0), (2, 1), (0, 2), (1, 2)]

/-- `kernels::mixed_points`: the ternary index of each output of `extendGroup`. -/
def mixedPoints : Array Nat :=
  let index (lo hi : Nat × Nat) : Nat := lo.1 + 3 * lo.2 + 9 * hi.1 + 27 * hi.2
  Array.ofFn (n := mixedCount) fun i ↦
    if i.val < 20 then
      index ((i.val % 4) &&& 1, (i.val % 4) >>> 1) (highPoints.getD (4 + i.val / 4) (0, 0))
    else if i.val < 56 then
      index (lowMixed.getD ((i.val - 20) % 4) (0, 0)) (highPoints.getD ((i.val - 20) / 4) (0, 0))
    else index (2, 2) (highPoints.getD (i.val - 56) (0, 0))

/-- `kernels::extend_group`: a group's sixteen values extended to the mixed points, along each
variable the value at infinity the sum of the other two. -/
def extendGroup (v : Nat → Nat) : Array Nat :=
  let q (k l : Nat) : Nat := v (4 * k + l)
  let w4 (l : Nat) : Nat := q 0 l ^^^ q 1 l
  let w5 (l : Nat) : Nat := q 2 l ^^^ q 3 l
  let wv (k l : Nat) : Nat :=
    match k with
    | 0 => q 0 l | 1 => q 1 l | 2 => q 2 l | 3 => q 3 l | 4 => w4 l | 5 => w5 l
    | 6 => q 0 l ^^^ q 2 l | 7 => q 1 l ^^^ q 3 l | _ => w4 l ^^^ w5 l
  Array.ofFn (n := mixedCount) fun i ↦
    if i.val < 20 then wv (4 + i.val / 4) (i.val % 4)
    else if i.val < 56 then
      let k := (i.val - 20) / 4
      match (i.val - 20) % 4 with
      | 0 => wv k 0 ^^^ wv k 1 | 1 => wv k 2 ^^^ wv k 3 | 2 => wv k 0 ^^^ wv k 2
      | _ => wv k 1 ^^^ wv k 3
    else
      let k := i.val - 56
      wv k 0 ^^^ wv k 1 ^^^ wv k 2 ^^^ wv k 3

/-- `SkipBlock::run` then `get(slot(half, i))`, at `s`: `Σ_j w_j·u_{j+1}·u_{j+2}` at mixed point
`i` of group `half`, `u` the extended embeddings. -/
def skipBlock (w : Array E) (s : E) (block : Nat → Nat) (half i : Nat) : E :=
  let ext (j : Nat) : Nat := (extendGroup fun q ↦ embedAt block j (groupPacks * half + q)).getD i 0
  sumRange keccakBits fun j ↦
    w.getD j 0 * polyAt embedBits (ext (keccakAlong j 1)) s *
      polyAt embedBits (ext (keccakAlong j 2)) s

/-- `Layer::skip_sums`'s mixed points: per mixed point `i`, the written blocks' sums at
`eq(point[SKIP..], group)`; the padding block's vanish. -/
def mixedSums (W : LayerWitness) (step : Nat) (claim : KeccakClaim) (s : E) : Array E :=
  let rounds := W.rounds step
  let groups := eqTable (claim.point.drop skipVars)
  let nb := W.shape.nBlocks
  let w := claim.weights.toArray
  Array.ofFn (n := mixedCount) fun i ↦
    sumTasks (rounds.length * W.written) fun task ↦
      let segment := task / W.written
      let g := task % W.written
      let row := g + nb * segment
      let block := W.layer (rounds.getD segment 0) g
      sumRange 2 fun half ↦ skipBlock w s block half i.val * groups.getD (2 * row + half) 0

/-- `Layer::skip_sums`: the summand at every point of `{0, 1, ∞}^SKIP`, summed over the groups at
`eq(point[SKIP..], group)`: the packs' own sums `binary` at the binary points, the mixed sums
elsewhere. -/
def skipSums (W : LayerWitness) (step : Nat) (claim : KeccakClaim) (s : E)
    (binary : Array E) : Array E :=
  let mixed := mixedSums W step claim s
  let fromMixed := (List.range mixedCount).foldl
    (fun (acc : Array E) i ↦ acc.setIfInBounds (mixedPoints.getD i 0) (mixed.getD i 0))
    (Array.replicate ternaryPoints 0)
  (List.range groupPacks).foldl
    (fun (acc : Array E) q ↦ acc.setIfInBounds (ternary q) (binary.getD q 0)) fromMixed

/-- A bit-level round's coefficients from the ternary sums: the values at `0`, `1` and infinity
summed at `eq(later, b)` over the later bit-level variables `b`. -/
def skipRound (later : List E) (sums : Array E) : List E :=
  let eq := eqTable later
  let h (d : Nat) : E := sumRange eq.size fun b ↦ eq.getD b 0 * sums.getD (d + 3 * ternary b) 0
  [h 0, h 0 + h 1 + h 2, h 2]

/-- The ternary sums with their lowest variable bound at `c`: a quadratic from its values at
`0`, `1` and infinity. -/
def skipFold (sums : Array E) (c : E) : Array E :=
  Array.ofFn (n := sums.size / 3) fun k ↦
    let v0 := sums.getD (3 * k.val) 0
    let v1 := sums.getD (3 * k.val + 1) 0
    let v2 := sums.getD (3 * k.val + 2) 0
    v0 + c * (v0 + v1) + (c * c + c) * v2

/-- `bind`: send a round in equality mode, receive its challenge; the new claim value is the
round polynomial at it. -/
def bindRound (coeffs : List E) : Script (E × E) :=
  (Script.sendList (coeffs.drop 1)).bind fun _ ↦
  Script.sampleE.bind fun c ↦ Script.ret (c, polyEval coeffs c)

/-- The bit-level rounds: per variable `i < SKIP`, its round from the ternary sums, then the
sums folded at its challenge; the claim value and the challenges carried along. -/
def skipRounds (point : List E) : List Nat → Array E × E × List E →
    Script (Array E × E × List E)
  | [], st => .ret st
  | i :: is, (sums, _, pt) =>
    (bindRound (skipRound ((point.take skipVars).drop (i + 1)) sums)).bind fun (c, value') ↦
      skipRounds point is (skipFold sums c, value', pt ++ [c])

/-! ## The table and its passes -/

/-- A table row: entry `j` the value of bit position `j` (`3·BITS` words in the power basis). -/
abbrev Row := Array E

/-- `table`'s row of group `half` of a block: per position, `Σ_q fold[q]·emb(pack q)` at `s`
(`RowMaps::rows`, or `fold_groups` then `reduce_row`). -/
def groupRow (s : E) (fold : Array E) (block : Nat → Nat) (half : Nat) : Row :=
  Array.ofFn (n := keccakBits) fun j ↦
    sumRange groupPacks fun q ↦
      fold.getD q 0 * polyAt embedBits (embedAt block j.val (groupPacks * half + q)) s

/-- `Rows`: per segment, the first `live` of `m` rows, then the padding row every later one
equals. -/
structure Rows where
  m : Nat
  live : Nat
  segments : Nat

/-- `Rows::len`. -/
def Rows.len (r : Rows) : Nat := r.segments * r.live

/-- `Rows::next`: the layout once the next variable is bound. -/
def Rows.next (r : Rows) : Rows :=
  if r.m = 2 then ⟨r.segments, r.segments, 1⟩ else ⟨r.m / 2, (r.live + 1) / 2, r.segments⟩

/-- `Rows::row`: row `r` of `segment`. -/
def Rows.row (rows : Rows) (table pads : Array Row) (segment r : Nat) : Row :=
  if r < rows.live then table.getD (rows.live * segment + r) #[] else pads.getD segment #[]

/-- What a round needs of the claim (`Round`): the position weights, `κ` and each position's
constant `κ·(w_j + w_{j+2})`. -/
structure RoundData where
  weights : Array E
  kappa : E

/-- `Round::constant` at position `j`. -/
def RoundData.constant (rd : RoundData) (j : Nat) : E :=
  rd.kappa * (rd.weights.getD j 0 + rd.weights.getD (keccakAlong j 2) 0)

/-- `PowerField::quad_sums` on a quad of rows `t`, in its order: `F(t0)`, `Q(t0 + t1)`, `F(t2)`,
`Q(t2 + t3)`, `F(t1)`, `Q(t0 + t2)`, `Q(t1 + t3)`, `Q(t0 + t1 + t2 + t3)`, with
`F(t) = Σ_j (w_j·t[j+1] + c_j)·t[j+2]` and `Q` the same without `c`. -/
def quadSums (rd : RoundData) (t : Fin 4 → Row) : Fin 8 → E := fun k ↦
  sumRange keccakBits fun j ↦
    let b (i : Fin 4) : E := rd.weights.getD j 0 * (t i).getD (keccakAlong j 1) 0
    let y (i : Fin 4) : E := (t i).getD (keccakAlong j 2) 0
    let c := rd.constant j
    match k with
    | 0 => (b 0 + c) * y 0
    | 1 => (b 0 + b 1) * (y 0 + y 1)
    | 2 => (b 2 + c) * y 2
    | 3 => (b 2 + b 3) * (y 2 + y 3)
    | 4 => (b 1 + c) * y 1
    | 5 => (b 0 + b 2) * (y 0 + y 2)
    | 6 => (b 1 + b 3) * (y 1 + y 3)
    | 7 => (b 0 + b 2 + (b 1 + b 3)) * (y 0 + y 2 + (y 1 + y 3))

/-- `Sums`: the eight sums a pass accumulates. -/
abbrev Sums := Fin 8 → E

/-- `Round::add`: a quad's sums at the weight `eq`. -/
def addQuad (rd : RoundData) (sums : Sums) (t : Fin 4 → Row) (eq : E) : Sums :=
  fun k ↦ sums k + eq * quadSums rd t k

/-- `Quad`: `F(R0)`, `F(R1)`, `Q(R0 + R1)`, `Q(R0 + R2)`, `Q(R1 + R3)`, `Q(R0 + R1 + R2 + R3)`. -/
structure Quad where
  f0 : E
  f1 : E
  q01 : E
  q02 : E
  q13 : E
  q0123 : E

/-- `Quad::at`: the next round's values at `0` and infinity once this round binds `r`. -/
def Quad.at (q : Quad) (r : E) : E × E :=
  let r2 := r * r
  (q.f0 + r * (q.f0 + q.f1 + q.q01) + r2 * q.q01,
    q.q02 + r * (q.q02 + q.q13 + q.q0123) + r2 * q.q0123)

/-- What a pass gives: the next round's values at `0` and infinity, and the round after's quad
when rows come in quads. -/
abbrev PassValues := (E × E) × Option Quad

/-- `Round::pass`'s sums over the quads of rows of the table laid out as `to`, row `r` of
`segment` being `write segment r`, the last quad of a segment's written rows filled with its
padding row, and the groups of padding rows alone at the sum of their weights. -/
def passSums (rd : RoundData) (to : Rows) (pads : Array Row) (point : List E)
    (write : Nat → Nat → Row) : Sums :=
  let group := min to.m 4
  let eq := eqTable (if group = 4 then point.drop 1 else point)
  let tasks := (to.live + group - 1) / group
  let groups := to.m / group
  let sums : Sums := (List.range (to.segments * tasks)).foldl (fun sums task ↦
      let segment := task / tasks
      let t := task % tasks
      let n := min (to.live - group * t) group
      let row (k : Fin 4) : Row :=
        if k.val % group < n then write segment (group * t + k.val % group)
        else pads.getD segment #[]
      addQuad rd sums row (eq.getD (groups * segment + t) 0))
    fun _ ↦ 0
  if tasks < groups then
    (List.range to.segments).foldl (fun sums segment ↦
      addQuad rd sums (fun _ ↦ pads.getD segment #[])
        (sumRange (groups - tasks) fun k ↦ eq.getD (groups * segment + tasks + k) 0))
      sums
  else sums

/-- `Round::pass`: the table laid out as `to`, row `r` of `segment` being `write segment r`, and
the next round's values from `passSums`, with the round after's quad when rows come in quads.
`point` is the claim's coordinates after the variable the next round binds. -/
def pass (rd : RoundData) (to : Rows) (pads : Array Row) (point : List E)
    (write : Nat → Nat → Row) : Array Row × PassValues :=
  let table : Array Row := Array.ofFn (n := to.len) fun idx ↦
    write (idx.val / to.live) (idx.val % to.live)
  let sums := passSums rd to pads point write
  if min to.m 4 < 4 then (table, ((sums 0, sums 1), none))
  else (table, ((interp (sums 0) (sums 2) (point.headD 0), interp (sums 1) (sums 3) (point.headD 0)),
    some ⟨sums 0, sums 4, sums 1, sums 5, sums 6, sums 7⟩))

/-- `Round::fold`: bind the variables at `challenges` on the rows of `src`, laid out as `from`,
and `pass` over what that writes: a row written is the rows it folds from at the weights
`eq(challenges)`. -/
def foldPass (rd : RoundData) (src : Array Row) (from_ : Rows) (pads : Array Row)
    (challenges point : List E) : Array Row × PassValues × Rows :=
  let to := challenges.foldl (fun layout _ ↦ layout.next) from_
  let eq := eqTable challenges
  let write (segment r : Nat) : Row :=
    let v := to.m * segment + r
    let row (b : Nat) : Row :=
      let u := eq.size * v + b
      from_.row src pads (u / from_.m) (u % from_.m)
    let lo := row 0
    Array.ofFn (n := keccakBits) fun j ↦
      lo.getD j.val 0 + sumRange (eq.size - 1) fun b ↦
        eq.getD (b + 1) 0 * (lo.getD j.val 0 + (row (b + 1)).getD j.val 0)
  let r := pass rd to pads point write
  (r.1, r.2, to)

/-- `Round::value_at_one`: the round's value at `1` on `table`, laid out as `rows`: each pair's
second row at `eq(point)`. -/
def valueAtOne (rd : RoundData) (table : Array Row) (rows : Rows) (pads : Array Row)
    (point : List E) : E :=
  let eq := eqTable point
  sumRange eq.size fun k ↦
    let high := rows.row table pads (k / (rows.m / 2)) (2 * (k % (rows.m / 2)) + 1)
    eq.getD k 0 * quadSums rd (fun _ ↦ high) 0

/-- `round_coefficients`: a round's coefficients from its values at `0` and infinity, the claim
`value = (1 + r)·h(0) + r·h(1)` giving the linear one. -/
def roundCoefficients (zero infinity value r : E) : List E :=
  [zero, (value + zero) * r⁻¹ + infinity, infinity]

/-- `Layer::table`: the padding rows, then the first pass, writing a block's two group rows at
the bit-level challenges `challenges`. -/
def tablePass (W : LayerWitness) (rounds : List Nat) (rd : RoundData) (s : E)
    (challenges point : List E) (layout : Rows) (padsIn : Array Row) :
    Array Row × Array Row × PassValues :=
  let fold := eqTable challenges
  let written := W.written
  let pads : Array Row := Array.ofFn (n := 2 ^ W.shape.segLog) fun m ↦
    if m.val < rounds.length then
      if written < W.shape.nBlocks then groupRow s fold (W.layer (rounds.getD m.val 0) written) 0
      else padsIn.getD m.val #[]
    else Array.replicate keccakBits 0
  let to : Rows := { layout with segments := rounds.length }
  let write (segment r : Nat) : Row :=
    groupRow s fold (W.layer (rounds.getD segment 0) (r / 2)) (r % 2)
  let r := pass rd to pads point write
  (r.1, pads, r.2)

/-- The state of the rounds on the table (`prove_layer`'s tail loop). -/
structure TailState where
  values : E × E
  quad : Option Quad
  value : E
  point : List E
  /-- The challenges bound since the table was last written. -/
  bound : List E
  layout : Rows
  src : Array Row

/-- The rounds on the table, one per remaining coordinate `r` of the claim's point (`rest` the
coordinates after it): the round's coefficients, its challenge, then the next round's values,
from the quad when the next coordinate is not zero, else from a fold and a pass. -/
def tailRounds (rd : RoundData) (pads : Array Row) : List E → TailState → Script TailState
  | [], st => .ret st
  | r :: rest, st =>
    let c := roundCoefficients st.values.1 st.values.2 st.value r
    let coeffs := if r = 0 then
        [c.getD 0 0, st.values.1 + st.values.2 + valueAtOne rd st.src st.layout pads rest,
          c.getD 2 0]
      else c
    (bindRound coeffs).bind fun (ch, value) ↦
    let bound := st.bound ++ [ch]
    match st.quad with
    | some q =>
      if rest.headD 0 = 0 then
        let f := foldPass rd st.src st.layout pads bound (rest.drop 1)
        tailRounds rd pads rest ⟨f.2.1.1, f.2.1.2, value, st.point ++ [ch], [], f.2.2, f.1⟩
      else
        tailRounds rd pads rest ⟨q.at ch, none, value, st.point ++ [ch], bound, st.layout, st.src⟩
    | none =>
      let f := foldPass rd st.src st.layout pads bound (rest.drop 1)
      tailRounds rd pads rest ⟨f.2.1.1, f.2.1.2, value, st.point ++ [ch], [], f.2.2, f.1⟩

/-! ## The bit positions -/

/-- An entry of the position rounds' tables: `w, t0, t1, t2` at a position. -/
structure LocalEntry where
  w : E
  t0 : E
  t1 : E
  t2 : E

/-- `local_round`'s contribution of a pair of entries: with each table a line `l + X·d` between
them and `a = κ·t0 + (κ + t1)·t2` on the lines, the coefficients of `w·a`. -/
def localPair (kappa : E) (lo hi : LocalEntry) : List E :=
  let w := (lo.w, lo.w + hi.w)
  let t0 := (lo.t0, lo.t0 + hi.t0)
  let t1 := (lo.t1, lo.t1 + hi.t1)
  let t2 := (lo.t2, lo.t2 + hi.t2)
  let u := (kappa + t1.1, t1.2)
  let a0 := kappa * t0.1 + u.1 * t2.1
  let a1 := kappa * t0.2 + u.1 * t2.2 + u.2 * t2.1
  let a2 := u.2 * t2.2
  [w.1 * a0, w.1 * a1 + w.2 * a0, w.1 * a2 + w.2 * a1, w.2 * a2]

/-- `local_round`: the coefficients of `Σ_j w·(κ·t0 + (κ + t1)·t2)` in the variable being bound,
summed over the pairs of entries into four accumulators. -/
def localRound (tables : Array LocalEntry) (kappa : E) : List E :=
  sumCoeffs 4 (tables.size / 2) fun p ↦
    localPair kappa (tables.getD (2 * p) ⟨0, 0, 0, 0⟩) (tables.getD (2 * p + 1) ⟨0, 0, 0, 0⟩)

/-- The tables padded to an even length, as the loop pushes a zero entry. -/
def localPad (tables : Array LocalEntry) : Array LocalEntry :=
  if tables.size % 2 = 1 then tables.push ⟨0, 0, 0, 0⟩ else tables

/-- The position tables with their low variable bound at `c`, padded to an even length first. -/
def localFold (tables : Array LocalEntry) (c : E) : Array LocalEntry :=
  let t := localPad tables
  Array.ofFn (n := t.size / 2) fun p ↦
    let lo := t.getD (2 * p.val) ⟨0, 0, 0, 0⟩
    let hi := t.getD (2 * p.val + 1) ⟨0, 0, 0, 0⟩
    ⟨interp lo.w hi.w c, interp lo.t0 hi.t0 c, interp lo.t1 hi.t1 c, interp lo.t2 hi.t2 c⟩

/-- The `LOCAL_BITS` position rounds: per round, the coefficients sent in plain mode, the
challenge, the fold. -/
def localRounds (kappa : E) : Nat → Array LocalEntry → List E → Script (Array LocalEntry × List E)
  | 0, tables, acc => .ret (tables, acc)
  | n + 1, tables, acc =>
    let coeffs := localRound (localPad tables) kappa
    (Script.sendList (coeffs.headD 0 :: coeffs.drop 2)).bind fun _ ↦
    Script.sampleE.bind fun c ↦
    localRounds kappa n (localFold tables c) (acc ++ [c])

/-- `protocol::chi_weights`: `out[j] += eq[j]`, `out[j+1] += β·eq[j]`, `out[j+2] += β²·eq[j]`. -/
def chiWeights (eq : Array E) (beta : E) : Array E :=
  (List.range keccakBits).foldl (fun (out : Array E) j ↦
    let e := eq.getD j 0
    let out := out.modify j (· + e)
    let out := out.modify (keccakAlong j 1) (· + beta * e)
    out.modify (keccakAlong j 2) (· + beta * beta * e))
    (Array.replicate keccakBits 0)

/-- `linear_transpose`'s `g`: the weight each position of θ's output carries. -/
def transposeG (w : Array E) : Array E :=
  Array.ofFn (n := keccakBits) fun j ↦
    let lane := j.val / 64
    let z := j.val % 64
    w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0

/-- `linear_transpose`'s column sums, each position's weight added to its column and slice. -/
def columnSums (g : Array E) : Array E :=
  (List.range keccakBits).foldl (fun (c : Array E) j ↦
    c.modify (64 * (j / 64 % 5) + j % 64) (· + g.getD j 0)) (Array.replicate 320 0)

/-- `verifier::keccak::linear_transpose`. -/
def linearTranspose (w : Array E) : List E :=
  let g := transposeG w
  let columns := columnSums g
  (List.range keccakBits).map fun j ↦
    let x := j / 64 % 5
    let z := j % 64
    g.getD j 0 + columns.getD (64 * ((x + 1) % 5) + z) 0 +
      columns.getD (64 * ((x + 4) % 5) + (z + 1) % 64) 0

/-! ## `prove_layer` -/

/-- The binary points' sums of the bit-level rounds: pack `q`'s product polynomial at `s`, over
both groups of the block at `eq(point[SKIP], ·)`. -/
def binarySums (claim : KeccakClaim) (perPack : Array (Array E)) (s : E) : Array E :=
  let half := claim.point.getD skipVars 0
  Array.ofFn (n := groupPacks) fun q ↦
    (1 + half) * polyEval (perPack.getD q.val #[]).toList s +
      half * polyEval (perPack.getD (groupPacks + q.val) #[]).toList s

/-- `prove_layer`'s rounds over the packs and segments, from `s` and the claim's value at `s`:
the bit-level rounds on ternary sums, then the rounds on the table in the power basis of `s`. It
returns the challenges and the table's last row in the standard basis (`t0`). -/
def packPhase (W : LayerWitness) (padsIn : Array Row) (step : Nat) (claim : KeccakClaim)
    (perPack : Array (Array E)) (s value : E) : Script (List E × Row) :=
  let rounds := W.rounds step
  let sums := skipSums W step claim s (binarySums claim perPack s)
  (skipRounds claim.point (List.range skipVars) (sums, value, [])).bind fun (_, value, point) ↦
  let rd : RoundData := ⟨claim.weights.toArray, sumE (muAt s)⟩
  let layout : Rows := ⟨2 * W.shape.nBlocks, 2 * W.written, 2 ^ W.shape.segLog⟩
  let tb := tablePass W rounds rd s point (claim.point.drop (skipVars + 1)) layout padsIn
  (tailRounds rd tb.2.1 (claim.point.drop skipVars)
      ⟨tb.2.2.1, tb.2.2.2, value, point, [], layout, tb.1⟩).bind fun st ↦
  Script.ret (st.point, Array.ofFn (n := keccakBits) fun j ↦ (st.src.getD 0 #[]).getD j.val 0)

/-- `prove_layer`'s position rounds from the table's last row `row`, then `t`, `β` and the next
claim. -/
def finishLayer (claim : KeccakClaim) (s : E) (point : List E) (row : Row) : Script KeccakClaim :=
  let tables : Array LocalEntry := Array.ofFn (n := keccakBits) fun j ↦
    ⟨claim.weights.getD j.val 0, row.getD j.val 0, row.getD (keccakAlong j.val 1) 0,
      row.getD (keccakAlong j.val 2) 0⟩
  (localRounds (sumE (muAt s)) keccakLocalBits tables []).bind fun (tables, localPt) ↦
  let e := tables.getD 0 ⟨0, 0, 0, 0⟩
  (Script.sendList [e.t0, e.t1, e.t2]).bind fun _ ↦
  Script.sampleE.bind fun beta ↦
  Script.ret ⟨e.t0 + beta * (e.t1 + beta * e.t2), muAt s, point,
    linearTranspose (chiWeights (eqTable localPt) beta)⟩

/-- **`prove_layer`**: the product polynomial, `s`, the rounds over the packs and segments
(`packPhase`), the position rounds, `t`, `β` and the next claim (`finishLayer`). `padsIn` is the
scratch's padding rows from the layer before, which a layer without a padding block never
reads. -/
def proveLayer (W : LayerWitness) (padsIn : Array Row) (step : Nat) (claim : KeccakClaim) :
    Script KeccakClaim :=
  let perPack := packProducts W step claim
  let product := productCoeffs claim perPack
  (Script.sendList product).bind fun _ ↦
  Script.sampleE.bind fun t ↦
  let s := keccakLayerPoint t
  (packPhase W padsIn step claim perPack s (polyEval product s)).bind fun (point, row) ↦
  finishLayer claim s point row

end

end ProverAsm.Model.KeccakGkr.Layer
