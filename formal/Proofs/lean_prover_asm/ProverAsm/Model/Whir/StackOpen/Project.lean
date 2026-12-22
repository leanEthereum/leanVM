module

public import ProverAsm.Model.Whir.StackOpen.Terms

/-!
# The projection of the stack's lanes onto the terms

`Terms::project` (`crates/prover/pcs/src/stack_open/basis.rs`): `P(l, t) = Σ_x lane(l, x)·K_t(x)`
of every lane of the stack, a row of `nTerms` each. The lane's blocks are cut into ranges, one
`Projection` per lane and range; the number of ranges depends on the thread count, a parameter
(`parallel::map_collect` over the tasks: each task writes its own row, read only after all
finish, so the tasks run as the sequential loop over them in order). A `Projection` sweeps its
blocks `SWEEP` at a time: per pattern, the dot of each active block with `π` (`Low::dot`), shared
across a run of equal blocks; per ring, the fold of the block's bit rows against `e_lo`
(`bit_transpose_64bytes` then `BitFold::fold_columns`), shared across a run of equal blocks and
weighted by the run's mass, the sum of its `e_hi`, which `flush` adds into the ring's `σ` when
the run ends. `finish` sums each claim's `γ_c(h)·Q(h)` over its range, eight at a time, and
writes each ring's `σ` transposed (`transpose_s_hat`) into its `192` terms.

The model holds `Low::dot`, the bit-row fold and `transpose_s_hat` by their meanings
(`lowDot`, `rowFold`, `transposeSHat`), and the transposed block (`cols`) as the block's words.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `SWEEP`: blocks a projection sweeps at a time. -/
def sweep : Nat := 32

/-- `ROWS`: the bit rows of a block of words. -/
def rows : Nat := 64

/-- `Low::dot`: `Σ_x block[x]·π(x)`. -/
def lowDot (low : Array E) (block : Array K) : E :=
  sumRange block.size fun x ↦ ofK (block.getD x 0) * low.getD x 0

/-- The fold of a block's bit rows against `e_lo` (`BitFold::fold_columns` on the block's
transpose): row `r` is `Σ_x bit_r(block[x])·e_lo(x)`. -/
def rowFold (eLo : Array E) (block : Array K) : Array E :=
  Array.ofFn (n := rows) fun r ↦
    sumRange block.size fun x ↦ if (block.getD x 0).lane.toNat.testBit r.val then eLo.getD x 0 else 0

/-- `Projection`: the range's blocks, each pattern's dot with every block of the range, the rings'
`σ`s, and the pending dots, folds and masses. -/
structure Projection where
  start : Nat
  len : Nat
  q : Array E
  sigmas : Array E
  dots : Array (Option E)
  folds : Array (Option (Array E))
  masses : Array E

/-- `Projection::new`. -/
def Projection.new (T : Terms) (start len : Nat) : Projection where
  start := start
  len := len
  q := Array.replicate (len * T.patterns.length) 0
  sigmas := Array.replicate (rows * T.rings.length) 0
  dots := Array.replicate T.patterns.length none
  folds := Array.replicate T.rings.length none
  masses := Array.replicate T.rings.length 0

/-- `flush`: each ring's pending fold, weighted by its mass, added into its `σ`; the folds taken,
the masses zeroed. -/
def Projection.flush (P : Projection) : Projection :=
  let sigmas := (List.range P.folds.size).foldl (fun sigmas k ↦
    match P.folds.getD k none with
    | some folded =>
      let mass := P.masses.getD k 0
      (List.range rows).foldl (fun sigmas r ↦
        sigmas.modify (k * rows + r) (· + folded.getD r 0 * mass)) sigmas
    | none => sigmas) P.sigmas
  { P with sigmas, folds := P.folds.map fun _ ↦ none, masses := P.masses.map fun _ ↦ 0 }

/-- Block `h` of the range's words. -/
def blockOf (lowVars : Nat) (words : Array K) (h : Nat) : Array K :=
  words.extract (h * 2 ^ lowVars) ((h + 1) * 2 ^ lowVars)

/-- Pattern `p` at block `h`: a block that is no repeat drops the pending dot; an active block
takes the pending dot, computed if there is none. -/
def Projection.patStep (T : Terms) (words : Array K) (isRepeat : Nat → Bool) (pattern : Pattern)
    (p : Nat) (P : Projection) (h : Nat) : Projection :=
  let dots := if isRepeat h then P.dots else P.dots.set! p none
  if pattern.active.getD (P.start + h) false then
    let d := (dots.getD p none).getD (lowDot pattern.low (blockOf T.lowVars words h))
    { P with dots := dots.set! p (some d), q := P.q.set! (p * P.len + h) d }
  else { P with dots }

/-- A pattern's pass over the blocks `first..last` of a sweep. -/
def Projection.patternPass (T : Terms) (words : Array K) (isRepeat : Nat → Bool) (first last : Nat)
    (P : Projection) (pp : Pattern × Nat) : Projection :=
  (List.range' first (last - first)).foldl (Projection.patStep T words isRepeat pp.1 pp.2) P

/-- A ring at block `h`: skipped where `e_hi` is zero; otherwise its mass grows by `e_hi`, and a
ring with no pending fold folds the block, transposed once per block (`cols`, `transposed`). -/
def Projection.ringAt (block : Array K) (h : Nat)
    (st : Projection × Option (Array K)) (rk : Ring × Nat) : Projection × Option (Array K) :=
  let (P, cols) := st
  let (ring, k) := rk
  let eHi := ring.eHi.getD (P.start + h) 0
  if eHi == 0 then (P, cols) else
    let P := { P with masses := P.masses.modify k (· + eHi) }
    match P.folds.getD k none with
    | some _ => (P, cols)
    | none =>
      let cols := cols.getD block
      ({ P with folds := P.folds.set! k (some (rowFold ring.fold cols)) }, some cols)

/-- The rings at block `h`: a block that is no repeat flushes the pending folds first. -/
def Projection.ringBlock (T : Terms) (words : Array K) (isRepeat : Nat → Bool) (P : Projection)
    (h : Nat) : Projection :=
  let P := if isRepeat h then P else P.flush
  (T.rings.zipIdx.foldl (Projection.ringAt (blockOf T.lowVars words h) h) (P, none)).1

/-- The rings' pass over the blocks `first..last` of a sweep. -/
def Projection.ringPass (T : Terms) (words : Array K) (isRepeat : Nat → Bool) (first last : Nat)
    (P : Projection) : Projection :=
  (List.range' first (last - first)).foldl (Projection.ringBlock T words isRepeat) P

/-- Sweep `s`: the patterns' passes over its blocks, then the rings'. -/
def Projection.sweepStep (T : Terms) (words : Array K) (isRepeat : Nat → Bool) (n : Nat)
    (P : Projection) (s : Nat) : Projection :=
  let first := s * sweep
  let last := min (first + sweep) n
  let P := T.patterns.zipIdx.foldl (Projection.patternPass T words isRepeat first last) P
  Projection.ringPass T words isRepeat first last P

/-- `sweep`: the blocks `SWEEP` at a time. -/
def Projection.feed (T : Terms) (words : Array K) (repeats : Array Bool) (P : Projection) :
    Projection :=
  let n := words.size / 2 ^ T.lowVars
  (List.range ((n + sweep - 1) / sweep)).foldl
    (Projection.sweepStep T words (fun h ↦ repeats.getD h false) n) P

/-- A claim's sum over the blocks `range` of its `γ` against the pattern's dots `q`, eight at a
time, then the rest. -/
def rangeSum (gamma q : Array E) : E :=
  let n8 := gamma.size / 8
  let sum := sumRange n8 fun k ↦ sumRange 8 fun j ↦ gamma.getD (8 * k + j) 0 * q.getD (8 * k + j) 0
  (List.range' (8 * n8) (gamma.size - 8 * n8)).foldl (fun acc i ↦ acc + gamma.getD i 0 * q.getD i 0) sum

/-- `finish`: flush, then each claim's `Σ_h γ_c(h)·Q(h)` over its range inside the projection's,
then each ring's `σ` transposed, added to `row`. -/
def Projection.finish (T : Terms) (P : Projection) (row : Array E) : Array E :=
  let P := P.flush
  let mine := (P.start, P.start + P.len)
  let row := T.patterns.zipIdx.foldl (fun row pp ↦
    let (pattern, p) := pp
    pattern.claims.foldl (fun row c ↦
      let rc := T.ranges.getD c (0, 0)
      let lo := max rc.1 mine.1
      let hi := min rc.2 mine.2
      if lo < hi then
        let gamma := (T.gamma.extract (c * T.nBlocks) ((c + 1) * T.nBlocks)).extract lo hi
        let q := P.q.extract (p * P.len + (lo - mine.1)) (p * P.len + (hi - mine.1))
        row.modify c (· + rangeSum gamma q)
      else row) row) row
  T.rings.zipIdx.foldl (fun row rk ↦
    let (ring, k) := rk
    let ks := transposeSHat (P.sigmas.extract (k * rows) ((k + 1) * rows))
    (List.range degreeE).foldl (fun row w ↦ row.modify (ring.first + w) (· + ofK (ks.getD w 0))) row) row

/-- `Terms::project`: `P(l, ·)` of every lane of `stack`, a row of `nTerms` each, the lane's
blocks in ranges of `per`, which depends on the thread count `threads`. -/
def Terms.project (T : Terms) (threads : Nat) (stack : Array K) : Array E :=
  let nT := T.nTerms
  let laneBlock := 2 ^ T.laneVars
  let nLanes := stack.size / laneBlock
  let nBlocks := T.nBlocks
  let want := (8 * threads + max nLanes 1 - 1) / max nLanes 1
  let per := max (nBlocks / want.nextPowerOfTwo) (min sweep nBlocks)
  let nRanges := (nBlocks + per - 1) / per
  let parts := (List.range (nLanes * nRanges)).map fun t ↦
    let lane := t / nRanges
    let k := t % nRanges
    let bStart := k * per
    let bEnd := min ((k + 1) * per) nBlocks
    let words := stack.extract (lane * laneBlock + (bStart <<< T.lowVars))
      (lane * laneBlock + (bEnd <<< T.lowVars))
    let repeats := if lane * nBlocks + bEnd ≤ T.repeats.size then
      T.repeats.extract (lane * nBlocks + bStart) (lane * nBlocks + bEnd) else #[]
    let P := (Projection.new T bStart (bEnd - bStart)).feed T words repeats
    P.finish T (Array.replicate nT 0)
  parts.zipIdx.foldl (fun rowsAcc pt ↦
    let (part, t) := pt
    (List.range nT).foldl (fun rowsAcc j ↦
      rowsAcc.modify (t / nRanges * nT + j) (· + part.getD j 0)) rowsAcc)
    (Array.replicate (nLanes * nT) 0)

end ProverAsm.Model.Whir.StackOpen

end
