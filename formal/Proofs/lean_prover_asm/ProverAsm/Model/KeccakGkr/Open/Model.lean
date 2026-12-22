module

public import Spec.Prover.Keccak

/-!
# The Keccak GKR opening, as the Rust computes it

A model of `crates/prover/keccak_gkr/src/open.rs` with the Rust's loops, buffers and layouts:

- a `Vec<[T; K]>` is its flat buffer, entry `[i][k]` at `K·i + k`;
- a parallel loop (`parallel::for_each`, `chunks_mut`, `fold_reduce`, `map_reduce_chunks_mut`) is
  the sequential loop over its chunks in order, which the pool's contract gives;
- an `F192Unreduced` accumulator is its reduced value, a sum of products in `E`;
- the prover state's moves (`ProverState::{sample, sample_vec, add_scalar, add_scalars,
  add_round_poly}`) are `Script` moves (`Ps`);
- a kernel with several targets (`byte_columns`, `BitFold`, `bit_transpose_64bytes`, `eq_table`) is
  its portable reference, against which each target's code is proved.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier
open LeanVM.Semantics LeanVM

@[expose] public section

/-! ## The prover state -/

namespace Ps

/-- `ProverState::sample`. -/
def sample : Script E := Script.sampleE

/-- `ProverState::sample_vec`. -/
def sampleVec (n : Nat) : Script (List E) := Script.sampleN n

/-- `ProverState::add_scalar`. -/
def addScalar (x : E) : Script Unit := Script.sendE x

/-- `ProverState::add_scalars`. -/
def addScalars (xs : List E) : Script Unit := Script.sendList xs

/-- `ProverState::add_round_poly`: every coefficient but the linear one (`eq` false) or the
constant one (`eq` true). -/
def addRoundPoly (coeffs : List E) (eq : Bool) : Script Unit :=
  Script.sendList (coeffs.eraseIdx (if eq then 0 else 1))

end Ps

/-! ## The shape -/

/-- `witness::Shape`: `2^nLog` instances, a committed state every `depth` rounds. -/
structure Shape where
  nLog : Nat
  depth : Nat

namespace Shape

variable (sh : Shape)

/-- `Shape::n`. -/
def n : Nat := 2 ^ sh.nLog
/-- `Shape::n_blocks`, blocks of `512` instances. -/
def nBlocks : Nat := sh.n / 512
/-- `Shape::segments`. -/
def segments : Nat := 24 / sh.depth
/-- `Shape::seg_log` (`next_power_of_two().ilog2()`). -/
def segLog : Nat := log2Ceil sh.segments
/-- `Shape::pack_vars`. -/
def packVars : Nat := sh.nLog - 4
/-- `Shape::slots`. -/
def slots : Nat := 25 * sh.segments
/-- `Shape::slot_log`. -/
def slotLog : Nat := log2Ceil sh.slots

end Shape

/-! ## Weights and byte tables -/

/-- `multilinear::interp`. -/
def interp (lo hi t : E) : E := lo + t * (lo + hi)

/-- `slot_weights`: bit `z` of slot `25·(first + segment) + l` weighs
`eq(segments)[segment]·weights[64 l + z]` at `64·slot + z`, for the first `count` segments. -/
def slotWeights (sh : Shape) (claim : KeccakClaim) (first count : Nat) : Array E :=
  let segments := eqTable (claim.point.drop sh.packVars)
  (List.range count).foldl (fun out segment ↦
    let base := 64 * 25 * (first + segment)
    (List.range 1600).foldl (fun out j ↦
      out.setIfInBounds (base + j) (segments.getD segment 0 * claim.weights.getD j 0)) out)
    (Array.replicate (64 * 2 ^ sh.slotLog) 0)

/-- `BitFold`: a row's bit weights as one subset-sum table per byte (`lookup_tables`). -/
structure BitFold where
  tables : Array (Array E)

/-- `BitFold::new`. -/
def BitFold.new (w : Array E) : BitFold :=
  ⟨Array.ofFn (n := w.size / 8) fun j ↦ byteSums fun t ↦ w.getD (8 * j.val + t) 0⟩

/-- `BitFold::fold_columns`: row `p` is `Σ_j table_j[cols[j][p]]`. -/
def BitFold.foldColumns (f : BitFold) (cols : Array (Array UInt8)) : Array E :=
  Array.ofFn (n := 64) fun p ↦ (List.range cols.size).foldl (fun acc j ↦
    acc + (f.tables.getD j #[]).getD ((cols.getD j #[]).getD p.val 0).toNat 0) 0

/-! ## Step sums -/

/-- `STEP`: row `q` of a block's byte columns is step `stepOf q` of the block. -/
def stepOf (q : Nat) : Nat := 4 * (q % 16) + 2 * (q / 16 % 2) + q / 32

/-- `byte_columns` (portable form): `cols[b][q]` is byte `b` of the word of step `stepOf q`. -/
def byteColumns (words : Nat → K) : Array (Array UInt8) :=
  Array.ofFn (n := 8) fun b ↦ Array.ofFn (n := 64) fun q ↦
    ((words (stepOf q.val)).lane >>> (8 * b.val).toUInt64).toUInt8

/-- `fold_group::<chunks>`: the byte columns of the slots `slots` over the `64` steps from `start`,
`8` columns a slot, folded; entry `q` is step `stepOf q`. -/
def foldGroup (chunks : Nat) (fold : BitFold) (committed : Array K) (n : Nat) (slots : List Nat)
    (start : Nat) : Array E :=
  let cols := Array.ofFn (n := chunks) fun jj ↦
    if jj.val / 8 < slots.length then
      (byteColumns fun s ↦ committed.getD (slots.getD (jj.val / 8) 0 * n + start + s) 0).getD
        (jj.val % 8) #[]
    else Array.replicate 64 0
  fold.foldColumns cols

/-- The column count `fold_group` is called with for a group of `len` slots. -/
def groupChunks : Nat → Nat
  | 1 => 8
  | 2 => 16
  | 4 => 32
  | _ => 64

/-- A table's weighted slots split into groups: `GROUP = 8` at a time, then the powers of two
below. -/
def splitGroups : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, rest@(_ :: _) =>
    let size := min 8 (2 ^ Nat.log2 rest.length)
    rest.take size :: splitGroups fuel (rest.drop size)

/-- The slots of a weight table with a nonzero weight. -/
def weightedSlots (w : Array E) : List Nat :=
  (List.range (w.size / 64)).filter fun slot ↦ (List.range 64).any fun z ↦ w.getD (64 * slot + z) 0 != 0

/-- `step_sums`'s `groups`: each table's weighted slots in groups, with the table's index. -/
def stepGroups (weights : List (Array E)) : List (Nat × List Nat) :=
  (List.range weights.length).flatMap fun k ↦
    let slots := weightedSlots (weights.getD k #[])
    (splitGroups slots.length slots).map fun g ↦ (k, g)

/-- `step_sums`'s `row` of a group: the `64` weights of each of its slots in `w`. -/
def groupRow (w : Array E) (slots : List Nat) : Array E :=
  (slots.flatMap fun slot ↦ (List.range 64).map fun z ↦ w.getD (64 * slot + z) 0).toArray

/-- `step_sums`: each step's sums of the committed block's bits under each table of `weights`,
flat (`K·step + k`). The weighted slots of a table fold in groups, a row per step, by chunks of
`512` steps and blocks of `64`. -/
def stepSums (sh : Shape) (committed : Array K) (weights : List (Array E)) : Array E :=
  let n := sh.n
  let K := weights.length
  let groups := stepGroups weights
  let folds : List BitFold := groups.map fun g ↦ BitFold.new (groupRow (weights.getD g.1 #[]) g.2)
  let chunk := min 512 n
  (List.range (n / chunk)).foldl (fun out c ↦
    (groups.zip folds).foldl (fun out gf ↦
      (List.range (chunk / 64)).foldl (fun out block ↦
        let start := c * 512 + block * 64
        let folded := foldGroup (groupChunks gf.1.2.length) gf.2 committed n gf.1.2 start
        (List.range 64).foldl (fun out q ↦
          out.modify (K * (c * chunk + block * 64 + stepOf q) + gf.1.1)
            (· + folded.getD q 0)) out) out) out)
    (Array.replicate (n * K) 0)

/-- `AtInstance`: per step, the committed outputs' part of the first claim and the caller's claim
on the block (`sums`, flat, `2` a step), with their weights. -/
structure AtInstance where
  sums : Array E
  committedWeights : Array E
  blockWeights : Array E

/-- `AtInstance::new`. -/
def AtInstance.new (sh : Shape) (committed : Array K) (first : KeccakClaim)
    (blockWeights : Array E) : AtInstance :=
  let committedWeights := slotWeights sh first 1 (sh.segments - 1)
  ⟨stepSums sh committed [committedWeights, blockWeights], committedWeights, blockWeights⟩

/-- `AtInstance::value`: `Σ_t eq[t]·sums[t][0]`, by chunks of `512` steps. -/
def AtInstance.value (a : AtInstance) (eq : Array E) : E :=
  let n := a.sums.size / 2
  let chunk := min 512 n
  (List.range (n / chunk)).foldl (fun acc c ↦ (List.range chunk).foldl (fun acc i ↦
    acc + eq.getD (c * chunk + i) 0 * a.sums.getD (2 * (c * chunk + i)) 0) acc) 0

/-! ## The step sumcheck -/

/-- `rows_and_sums`: the `n` rows `row` gives (flat, `4` a row), and the next round's values at `0`
and infinity, `Σ a_0 b_0 + a_1 b_1` over the pairs' first rows and their sums, by chunks of
`1024` rows. -/
def rowsAndSums (n : Nat) (row : Nat → Vector E 4) : Array E × E × E :=
  let rows := Array.ofFn (n := 4 * n) fun i ↦ (row (i.val / 4)).toArray.getD (i.val % 4) 0
  let sums := (List.range ((n + 1023) / 1024)).foldl (fun acc c ↦
    let first := c * 1024
    (List.range (min 1024 (n - first) / 2)).foldl (fun (acc : E × E) p ↦
      let a := row (first + 2 * p)
      let b := row (first + 2 * p + 1)
      (acc.1 + (a[0] * a[2] + a[1] * a[3]),
        acc.2 + ((a[0] + b[0]) * (a[2] + b[2]) + (a[1] + b[1]) * (a[3] + b[3])))) acc) (0, 0)
  (rows, sums)

/-- `step_sumcheck`'s loop, while more than one row is left. -/
def stepSumcheckGo : Nat → Array E → E × E → List E → Script ((E × E) × List E)
  | 0, rows, _, point => .ret ((rows.getD 0 0, rows.getD 1 0), point)
  | fuel + 1, rows, sums, point =>
    if 1 < rows.size / 4 then
      (Ps.addRoundPoly [sums.1, 0, sums.2] false).bind fun _ ↦ Ps.sample.bind fun c ↦
      let next := rowsAndSums (rows.size / 4 / 2) fun j ↦ Vector.ofFn fun k ↦
        interp (rows.getD (4 * (2 * j) + k.val) 0) (rows.getD (4 * (2 * j + 1) + k.val) 0) c
      stepSumcheckGo fuel next.1 next.2 (point ++ [c])
    else .ret ((rows.getD 0 0, rows.getD 1 0), point)

/-- `step_sumcheck`: the sumcheck over the step of the `n` rows `[a_0, a_1, b_0, b_1]`, binding
`Σ a_0 b_0 + a_1 b_1` from the low variable up; the `a` of the row left, and the point. -/
def stepSumcheck (n : Nat) (row : Nat → Vector E 4) : Script ((E × E) × List E) :=
  let first := rowsAndSums n row
  stepSumcheckGo n first.1 first.2 []

/-! ## The slot sumcheck -/

/-- `slot_sumcheck`'s fold: slots `2i, 2i + 1` (`64` entries each) become slot `i`. -/
def foldSlots (table : Array E) (c : E) : Array E :=
  Array.ofFn (n := table.size / 128 * 64) fun i ↦
    interp (table.getD (128 * (i.val / 64) + i.val % 64) 0)
      (table.getD (128 * (i.val / 64) + 64 + i.val % 64) 0) c

/-- A slot round's values at `0` and infinity. -/
def slotRoundSums (a b : Array E) : E × E :=
  (List.range (a.size / 128)).foldl (fun acc i ↦ (List.range 64).foldl (fun (acc : E × E) z ↦
    (acc.1 + a.getD (128 * i + z) 0 * b.getD (128 * i + z) 0,
      acc.2 + (a.getD (128 * i + z) 0 + a.getD (128 * i + 64 + z) 0) *
        (b.getD (128 * i + z) 0 + b.getD (128 * i + 64 + z) 0))) acc) (0, 0)

/-- `slot_sumcheck`'s loop, while more than one slot is left. -/
def slotSumcheckGo : Nat → Array E → Array E → List E → Script (Array E × List E)
  | 0, a, _, point => .ret (a, point)
  | fuel + 1, a, b, point =>
    if 64 < a.size then
      let s := slotRoundSums a b
      (Ps.addRoundPoly [s.1, 0, s.2] false).bind fun _ ↦ Ps.sample.bind fun c ↦
      slotSumcheckGo fuel (foldSlots a c) (foldSlots b c) (point ++ [c])
    else .ret (a, point)

/-- `slot_sumcheck`: the sumcheck over the slot of `Σ a b`, `64` entries a slot; the `64` entries of
`a` left, and the point. -/
def slotSumcheck (a b : Array E) : Script (Array E × List E) := slotSumcheckGo a.size a b []

/-! ## The slot slices -/

/-- `le_bytes`: byte `b` of word `x` at `8x + b`. -/
def leBytes (words : Nat → UInt64) : Array UInt8 :=
  Array.ofFn (n := 64) fun i ↦ (words (i.val / 8) >>> (8 * (i.val % 8)).toUInt64).toUInt8

/-- `bit_transpose_64bytes` (portable form): bit `x` of output byte `o` is bit `o % 8` of input
byte `8x + o / 8`. -/
def bitTranspose64Bytes (input : Array UInt8) : Array UInt8 :=
  Array.ofFn (n := 64) fun o ↦
    UInt8.ofNat (packBits (fun x ↦ (input.getD (8 * x + o.val / 8) 0).toNat.testBit (o.val % 8)) 8)

/-- `slot_slices`: entry `64·slot + z` is `Σ_step eq(point, step)·[bit z of committed[slot·n +
step]]`, the `eq` table split at the low `8` step variables; a task per chunk of `256` steps and
slot, its bits transposed `8` steps at a time and folded by the low table. -/
def slotSlices (sh : Shape) (committed : Array K) (point : List E) : Array E :=
  let n := sh.n
  let slots := 2 ^ sh.slotLog
  let fold := BitFold.new (eqTable (point.take 8))
  let high := eqTable (point.drop 8)
  (List.range ((n >>> 8) * slots)).foldl (fun acc task ↦
    let chunk := task / slots
    let slot := task % slots
    let base := slot * n + chunk * 256
    let cols := Array.ofFn (n := 32) fun g ↦
      bitTranspose64Bytes (leBytes fun x ↦ (committed.getD (base + 8 * g.val + x) 0).lane)
    let sums := fold.foldColumns cols
    (List.range 64).foldl (fun acc z ↦
      acc.modify (64 * slot + z) (· + high.getD chunk 0 * sums.getD z 0)) acc)
    (Array.replicate (slots * 64) 0)

/-! ## The opening -/

/-- `Opening`: the point, step then slot, and the `64` slices there, sent. -/
structure Opening where
  point : List E
  slices : List E

/-- **`open::open`**: the claim on the inputs `claim`, with the two at the instance point
(`atInstance`, whose `eq` table is `eq`), batched by the powers of `gamma`: a sumcheck over the
step, then over the slot of the slices there, the slices sent. -/
def «open» (sh : Shape) (committed : Array K) (claim : KeccakClaim) (eq : Array E)
    (atInstance : AtInstance) : Script Opening :=
  Ps.sample.bind fun gamma ↦
  let inputs := slotWeights sh claim 0 sh.segments
  let inputSums := stepSums sh committed [inputs]
  let pack := eqTable (claim.point.take sh.packVars)
  let row (t : Nat) : Vector E 4 :=
    #v[claim.mu.getD (t % 16) 0 * pack.getD (t / 16) 0, eq.getD t 0, inputSums.getD t 0,
      gamma * (atInstance.sums.getD (2 * t) 0 + gamma * atInstance.sums.getD (2 * t + 1) 0)]
  (stepSumcheck sh.n row).bind fun st ↦
  let slices := slotSlices sh committed st.2
  let weights := Array.ofFn (n := inputs.size) fun k ↦
    st.1.1 * inputs.getD k.val 0 + st.1.2 * gamma *
      (atInstance.committedWeights.getD k.val 0 + gamma * atInstance.blockWeights.getD k.val 0)
  (slotSumcheck slices weights).bind fun sl ↦
  (Ps.addScalars sl.1.toList).bind fun _ ↦
  .ret ⟨st.2 ++ sl.2, sl.1.toList⟩

end

end ProverAsm.Model.KeccakGkr
