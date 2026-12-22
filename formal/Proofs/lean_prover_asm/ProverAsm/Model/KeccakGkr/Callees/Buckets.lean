module

public import ProverAsm.Model.KeccakGkr.Callees.Basic
public import ProverAsm.Model.KeccakGkr.Witness.Basic

/-!
# `pack_products_buckets`

`Layer::pack_products_buckets` (`prover.rs:297`), the pinned tier's `pack_products`, sums a block's
χ products against the position weights bit by bit. Per position `j` its products are packed into
a payload of `48·32` bits, pack `q`'s product at bits `48q ..` (`Part::pack`, `partPack`). The
positions are sorted into buckets by each byte (digit) of their weights (`Groups::new`, `startsOf`
and `orderOf`, a counting sort), and `Groups::add_rows` sums the payloads into `192` rows, row
`8d + i` the payloads whose weight has bit `i` of digit `d` set: each bucket summed once
(`bucketW`), into the sums of its value's low nibble and of its high one (`lowHighW`), each nibble
array folded bit by bit into four rows (`nibbleRowsW`). Transposed by 64-bit squares
(`witness::transpose64`), payload bit `n` across the rows is the field element
`Σ_{j : bit n of payload j} w_j` (`elemW`), which the task's weight multiplies, unreduced, into
sum `n`; the sums are reduced once at the end.

A task's payloads are written as the Rust writes them (`payloadsLoop`): for each row `r` and slice
`z`, the five positions `row_positions(r, z)`, each position `js[x]` getting the packs of the
products of the three positions `js[x]`, `js[x + 1]`, `js[x + 2]`; each position is written once,
whatever the array held before (`payloadsLoop_eq`: it is `payloadW`). The transposes' loop is the
Rust's (`sumsLoop`): for each payload word `m` the three columns transposed, then the sums
`64m ..` gaining the weight times the element of each column bit (`sumsLoop_eq`: it is `addTask`,
each sum gaining its term once).

What the model abstracts: the payload array is one part (`PART = PACKS`); the parallel tasks'
`xor` reduction is a loop.

`blockSum_eq`: a block's sum is `Layer.blockProductSums`; `packProductsW_eq`: the sums are
`Layer.packProducts`.
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.FieldE (F192 F192.toE F192Unreduced mulUnreduced)
open ProverAsm.Model.KeccakGkr.Layer (LayerWitness skipVars)

@[expose] public section

/-! ## The model -/

/-- The layer's blocks as `u64` words. -/
def blocksOf (W : LayerWitness) : ℕ → ℕ → ℕ → BitVec 64 := fun r g k ↦ BitVec.ofNat 64 (W.layer r g k)

/-- `Part`: payload words, bit `n` of a payload at bit `n % 64` of word `n / 64`. -/
abbrev Part := ℕ → ℕ

def partZero : Part := fun _ ↦ 0

/-- `Part::add`. -/
def partAdd (a b : Part) : Part := fun i ↦ a i ^^^ b i

/-- `Part::pack`: product `q` at bits `48q ..`, four products to three words. -/
def partPack (p : ℕ → ℕ) : Part := fun i ↦
  let k := i / 3
  if i % 3 = 0 then (p (4 * k) ||| p (4 * k + 1) <<< 48) % 2 ^ 64
  else if i % 3 = 1 then (p (4 * k + 1) >>> 16 ||| p (4 * k + 2) <<< 32) % 2 ^ 64
  else (p (4 * k + 2) >>> 32 ||| p (4 * k + 3) <<< 16) % 2 ^ 64

/-- A block position's payload: its packs' χ products (`products` on `embed`'s packs). -/
def payloadW (B : ℕ → BitVec 64) (j : ℕ) : Part :=
  partPack fun q ↦ (products (embedR (words B j)) (embedR (words B (keccakAlong j 1)))
    (embedR (words B (keccakAlong j 2))) q).toNat

/-- The step of `pack_products_buckets`' position loop at `x` of row `r`, slice `z`: position
`js[x]` takes the packs of the products of `e[x]`, `e[x + 1]`, `e[x + 2]`. -/
def payloadStep (B : ℕ → BitVec 64) (r z : ℕ) (pl : ℕ → Part) (x : ℕ) : ℕ → Part :=
  let e := fun x ↦ embedR (words B (rowPositions r z x))
  Function.update pl (rowPositions r z x)
    (partPack fun q ↦ (products (e x) (e ((x + 1) % 5)) (e ((x + 2) % 5)) q).toNat)

/-- **The payloads as the Rust writes them**: over the rows, the slices and the five positions of
each, into an array that held `init`. -/
def payloadsLoop (B : ℕ → BitVec 64) (init : ℕ → Part) : ℕ → Part :=
  (List.range 5).foldl (fun pl r ↦
    (List.range 64).foldl (fun pl z ↦ (List.range 5).foldl (payloadStep B r z) pl) pl) init

/-- `digit(weight, d)`: byte `d` of a weight's limbs. -/
def digitOf (w : E) (d : ℕ) : ℕ := ((limbsOf w (d / 8)).toNat >>> (8 * (d % 8))) % 256

/-- `Groups::new`'s `starts` for the digits `ds`: the counts at `v + 1`, then their prefix sums. -/
def startsOf (ds : ℕ → ℕ) : ℕ → ℕ :=
  (List.range 256).foldl (fun st v ↦ Function.update st (v + 1) (st (v + 1) + st v))
    ((List.range keccakBits).foldl
      (fun st p ↦ Function.update st (ds p + 1) (st (ds p + 1) + 1)) fun _ ↦ 0)

/-- `Groups::new`'s `order` for the digits `ds`: each position at the next slot of its digit. -/
def orderOf (ds : ℕ → ℕ) : ℕ → ℕ :=
  ((List.range keccakBits).foldl (fun (st : (ℕ → ℕ) × (ℕ → ℕ)) p ↦
      (Function.update st.1 (st.2 (ds p)) p, Function.update st.2 (ds p) (st.2 (ds p) + 1)))
    (fun _ ↦ 0, startsOf ds)).1

/-- A bucket's sum: the payloads at `order[starts[v] .. starts[v + 1]]`. -/
def bucketW (pl : ℕ → Part) (ord st : ℕ → ℕ) (v : ℕ) : Part :=
  (List.range (st (v + 1) - st v)).foldl (fun acc i ↦ partAdd acc (pl (ord (st v + i)))) partZero

/-- `add_rows`' step at value `16h + l`: the bucket added to `low[l]` and to high nibble `h`'s sum. -/
def lowStep (pl : ℕ → Part) (ord st : ℕ → ℕ) (h : ℕ) (ln : (ℕ → Part) × Part) (l : ℕ) :
    (ℕ → Part) × Part :=
  let acc := bucketW pl ord st (16 * h + l)
  (Function.update ln.1 l (partAdd (ln.1 l) acc), partAdd ln.2 acc)

/-- `add_rows`' high nibble `h`: its sixteen buckets, then `high[h]`. -/
def highStep (pl : ℕ → Part) (ord st : ℕ → ℕ) (lh : (ℕ → Part) × (ℕ → Part)) (h : ℕ) :
    (ℕ → Part) × (ℕ → Part) :=
  let r := (List.range 16).foldl (lowStep pl ord st h) (lh.1, partZero)
  (r.1, Function.update lh.2 h r.2)

/-- `add_rows`' nibble sums of a digit: `low[l]` sums the buckets of low nibble `l`, `high[h]`
those of high nibble `h`. -/
def lowHighW (pl : ℕ → Part) (ord st : ℕ → ℕ) : (ℕ → Part) × (ℕ → Part) :=
  (List.range 16).foldl (highStep pl ord st) (fun _ ↦ partZero, fun _ ↦ partZero)

/-- `add_rows`' fold of a nibble array: row `i` (from `3` down) sums the upper half of the first
`2^(i+1)` sums, which then folds into the lower half. -/
def nibbleRowsW (sums : ℕ → Part) : ℕ → Part :=
  ([3, 2, 1, 0].foldl (fun (st : (ℕ → Part) × (ℕ → Part)) i ↦
      let acc := (List.range (2 ^ i)).foldl (fun acc x ↦ partAdd acc (st.1 (2 ^ i + x))) partZero
      (fun x ↦ if x < 2 ^ i then partAdd (st.1 x) (st.1 (2 ^ i + x)) else st.1 x,
        Function.update st.2 i acc)) (sums, fun _ ↦ partZero)).2

/-- **`Groups::add_rows`**: row `8d + i` from digit `d`'s nibble sums. -/
def rowsW (w : ℕ → E) (pl : ℕ → Part) (r : ℕ) : Part :=
  let ds := fun p ↦ digitOf (w p) (r / 8)
  let lh := lowHighW pl (orderOf ds) (startsOf ds)
  if r % 8 < 4 then nibbleRowsW lh.1 (r % 8) else nibbleRowsW lh.2 (r % 8 - 4)

/-- The transposes' element at payload word `m`, bit `t`: limb `k`'s bit `b` is bit `t` of word
`m` of row `64k + b`. -/
def elemW (rows : ℕ → Part) (m t : ℕ) : F192 :=
  let col (k : ℕ) := (Witness.transpose64 (fun b ↦ UInt64.ofNat (rows (64 * k + b) m)) t).toBitVec
  ⟨col 0, col 1, col 2⟩

/-- The transposes' loop's step at payload word `m`, bit `t`: the sum `64m + t` gains the weight
times `F192::new(columns[0][t], columns[1][t], columns[2][t])`, `columns[k]` the transpose of
word `m` of rows `64k ..`. -/
def sumStep (weight : E) (rows : ℕ → Part) (m : ℕ) (sums : ℕ → F192Unreduced) (t : ℕ) :
    ℕ → F192Unreduced :=
  let col (k : ℕ) := Witness.transpose64 (fun b ↦ UInt64.ofNat (rows (64 * k + b) m))
  Function.update sums (64 * m + t) ((sums (64 * m + t)).xor
    (mulUnreduced (toF weight) ⟨(col 0 t).toBitVec, (col 1 t).toBitVec, (col 2 t).toBitVec⟩))

/-- **The transposes' loop**: over the payload words, over the sixty-four sums of each. -/
def sumsLoop (sums : ℕ → F192Unreduced) (weight : E) (rows : ℕ → Part) : ℕ → F192Unreduced :=
  (List.range 24).foldl (fun sums m ↦ (List.range 64).foldl (sumStep weight rows m) sums) sums

/-- A task's sums added in: sum `64m + t` gains the task's weight times `elemW rows m t`. -/
def addTask (sums : ℕ → F192Unreduced) (weight : E) (rows : ℕ → Part) : ℕ → F192Unreduced :=
  fun n ↦ if n < 64 * 24 then (sums n).xor (mulUnreduced (toF weight) (elemW rows (n / 64) (n % 64)))
    else sums n

/-- **`pack_products_buckets`**: the tasks' sums, reduced. -/
def packProductsW (W : LayerWitness) (step : ℕ) (claim : KeccakClaim) : Array (Array E) :=
  let rounds := W.rounds step
  let weights := Layer.taskWeights W rounds.length (eqTable (claim.point.drop (skipVars + 1)))
  let w := fun j ↦ claim.weights.toArray.getD j 0
  let sums := (List.range (rounds.length * Layer.held W)).foldl (fun sums task ↦
      let B := blocksOf W (rounds.getD (task / Layer.held W) 0) (task % Layer.held W)
      sumsLoop sums (weights.getD task 0) (rowsW w (payloadsLoop B fun _ ↦ partZero)))
    fun _ ↦ ⟨0, 0, 0⟩
  Array.ofFn (n := Layer.blockPacks) fun q ↦ Array.ofFn (n := productBits) fun c ↦
    (sums (48 * q.val + c.val)).reduce.toE

end

end ProverAsm.Model.KeccakGkr.Callees
