module

public import ProverAsm.Model.KeccakGkr.Clmul.Vector

/-!
# The bit-level rounds' sums on `ymm` registers: the model

`skip_clmul::SkipBlock` (`skip_clmul.rs:87`), the tier's `kernels::SkipBlock`: per slot of a block
position's two groups, the sum over the block's rows and slices of
`Σ_x w[x]·e[x + 1]·e[x + 2]`, the values `e` extended from a group's sixteen packs to the mixed
points of `{0, 1, ∞}^4`, the weights `w` binary polynomials of three words.

The model `SkipBlock` follows the Rust: four slices a register (`L = 4`), the row's packs staged
by slice (`packs`), the two cofactors `w[0]·e[1] + w[1]·e[3]` and `w[2]·e[3] + w[3]·e[0]` on the
group's packs (`cofactor`), extended like the values (`extendGroup`), and the sums kept unreduced
by slot and word offset (`acc`), carried into words at the end (`SkipBlock.get`). Loops that
accumulate are folds over `List.range`, in the Rust's order; a loop that overwrites a whole
buffer is the buffer as a function (`std::array::from_fn`).

`skipRef` is the scalar reference, `kernels::skip_block_portable` (`kernels.rs:242`), per slot:
`extend` (`kernels.rs:141`, `extendSlot`) of each position's embedded packs, then
`skip_row_portable` (`kernels.rs:188`) and `SkipAcc::get`. `SkipEquiv` proves the two equal.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-! ## The extension of a group -/

/-- Lane `l` of vector `k` of the nine of `extend_group`, on a group's sixteen values `v`, four
vectors of four (`v (4k + l)`): the four, then their sums `q0 + q1`, `q2 + q3`, `q0 + q2`,
`q1 + q3`, `(q0 + q1) + (q2 + q3)`; `op` is the addition. -/
def wv {α : Type} (op : α → α → α) (v : ℕ → α) (k l : ℕ) : α :=
  let q := fun k ↦ v (4 * k + l)
  if k < 4 then q k
  else if k = 4 then op (q 0) (q 1)
  else if k = 5 then op (q 2) (q 3)
  else if k = 6 then op (q 0) (q 2)
  else if k = 7 then op (q 1) (q 3)
  else op (op (q 0) (q 1)) (op (q 2) (q 3))

/-- The low mixed points of vector `k`, lane `l`: `w0 + w1`, `w2 + w3`, `w0 + w2`, `w1 + w3`. -/
def wlow {α : Type} (op : α → α → α) (v : ℕ → α) (k l : ℕ) : α :=
  let w := wv op v k
  if l = 0 then op (w 0) (w 1)
  else if l = 1 then op (w 2) (w 3)
  else if l = 2 then op (w 0) (w 2)
  else op (w 1) (w 3)

/-- **`kernels::extend_group`** (`kernels.rs:113`), output `i < 65`: the new vectors' binary points
(`i < 20`), every vector's four low mixed points (`i < 56`), then every vector's lane sum. -/
def extendAt {α : Type} (op : α → α → α) (v : ℕ → α) (i : ℕ) : α :=
  if i < 20 then wv op v (4 + i / 4) (i % 4)
  else if i < 56 then wlow op v ((i - 20) / 4) ((i - 20) % 4)
  else op (wlow op v (i - 56) 0) (wlow op v (i - 56) 1)

/-- **`skip_clmul::extend_group`** (`skip_clmul.rs:41`) on the groups `v f` of registers: the
outputs in the order the Rust passes them to `output`, each with every group's register. -/
def extendGroup (v : ℕ → ℕ → Ymm) : List (ℕ × (ℕ → Ymm)) :=
  (List.range 9).flatMap fun k ↦
    ((if 4 ≤ k then (List.range 4).map fun l ↦ (4 * (k - 4) + l, fun f ↦ wv Ymm.xor (v f) k l)
      else []) ++
      (List.range 4).map fun l ↦ (20 + 4 * k + l, fun f ↦ wlow Ymm.xor (v f) k l)) ++
      [(56 + k, fun f ↦ Ymm.xor (wlow Ymm.xor (v f) k 0) (wlow Ymm.xor (v f) k 1))]

/-- `kernels::slot`: the slot of output `i` of group `half`. -/
def slot (half i : ℕ) : ℕ := if i < 64 then 64 * half + i else 128 + half

/-! ## The cofactors -/

/-- **`skip_clmul::cofactor`** (`skip_clmul.rs:72`): `wa·a + wb·b` on four slices, the weights of
three words, the result of four words, a register per word. -/
def cofactor (a : Ymm) (wa : ℕ → Ymm) (b : Ymm) (wb : ℕ → Ymm) : ℕ → Ymm :=
  let parts := fun k ↦
    ((Ymm.clmul 0x00 a (wa k)).xor (Ymm.clmul 0x00 b (wb k)),
      (Ymm.clmul 0x11 a (wa k)).xor (Ymm.clmul 0x11 b (wb k)))
  let low := fun k ↦ Ymm.unpacklo (parts k).1 (parts k).2
  let high := fun k ↦ Ymm.unpacklo (Ymm.high (parts k).1) (Ymm.high (parts k).2)
  fun n ↦ if n = 0 then low 0
    else if n = 1 then (high 0).xor (low 1)
    else if n = 2 then (high 1).xor (low 2)
    else high 2

/-! ## The block -/

/-- `primitives::hash::positions::row_positions`: position `x` of row `r`, slice `z`. -/
def rowPositions (r z x : ℕ) : ℕ := 64 * (x + 5 * r) + z

/-- `witness::words`: the eight words of position `j` of a block. -/
def words (block : ℕ → BitVec 64) (j : ℕ) : ℕ → BitVec 64 := fun t ↦ block (8 * j + t)

/-- **`skip_clmul::SkipBlock`**'s state (`skip_clmul.rs:87`), its arrays as functions of their
indices. -/
structure SkipBlock where
  /-- `acc[slot][k]`: per slot (`< 130`) and word offset (`< 4`), the sum of the products. -/
  acc : ℕ → ℕ → Ymm
  /-- `packs[x][p][s]`: position `x < 5` of the row, pack `p < 32`, slice `s < 4`. -/
  packs : ℕ → ℕ → ℕ → BitVec 64
  /-- `cofactors[c][k][q]`: cofactor `c < 2`, word `k < 4`, pack `q < 16` of the group. -/
  cofactors : ℕ → ℕ → ℕ → Ymm
  /-- `factors[i]`: the factors `e[2]`, `e[4]` at output `i < 65` of the extension. -/
  factors : ℕ → Ymm × Ymm
  /-- `weights[k][j]`: word `k < 3` of the weight of position `j`. -/
  weights : ℕ → Array (BitVec 64)

namespace SkipBlock

/-- **`SkipBlock::new`** (`skip_clmul.rs:102`) at the position weights `ws`, word `k` of weight `j`
at `ws[j] k`: the weights by word, the rest zero. -/
def new (ws : Array (ℕ → BitVec 64)) : SkipBlock where
  acc := fun _ _ ↦ Ymm.zero
  packs := fun _ _ _ ↦ 0#64
  cofactors := fun _ _ _ ↦ Ymm.zero
  factors := fun _ ↦ (Ymm.zero, Ymm.zero)
  weights := fun k ↦ (ws.extract 0 1600).map fun w ↦ w k

/-- The first pass of `run_group` over the extension of `e[0], e[1], e[2], e[4]`, at output `i`
with the registers `v`: keep `e[2]`, `e[4]` as the factors, and add `w[4]·e[0]·e[1]`. -/
def firstOutput (half : ℕ) (w : ℕ → ℕ → Ymm) (st : (ℕ → ℕ → Ymm) × (ℕ → Ymm × Ymm))
    (o : ℕ × (ℕ → Ymm)) : (ℕ → ℕ → Ymm) × (ℕ → Ymm × Ymm) :=
  let (acc, factors) := st
  let (i, v) := o
  let factors := Function.update factors i (v 2, v 3)
  let products := Ymm.unpacklo (Ymm.clmul 0x00 (v 0) (v 1)) (Ymm.clmul 0x11 (v 0) (v 1))
  let row := acc (slot half i)
  (Function.update acc (slot half i) fun k ↦
    if k < 3 then ((row k).xor (Ymm.clmul 0x00 products (w 4 k))).xor
      (Ymm.clmul 0x11 products (w 4 k))
    else row k, factors)

/-- The second pass of `run_group` over word `k` of the cofactors' extension, at output `i` with
the registers `v`: add `e[2]·a + e[4]·b` at word `k`. -/
def secondOutput (half k : ℕ) (factors : ℕ → Ymm × Ymm) (acc : ℕ → ℕ → Ymm)
    (o : ℕ × (ℕ → Ymm)) : ℕ → ℕ → Ymm :=
  let (i, v) := o
  let (e2, e4) := factors i
  let row := acc (slot half i)
  Function.update acc (slot half i) <| Function.update row k <|
    ((row k).xor ((Ymm.clmul 0x00 e2 (v 0)).xor (Ymm.clmul 0x11 e2 (v 0)))).xor
      ((Ymm.clmul 0x00 e4 (v 1)).xor (Ymm.clmul 0x11 e4 (v 1)))

/-- **`SkipBlock::run_group`** (`skip_clmul.rs:136`): group `half` of the staged packs at the row's
weights `w` (`w x k`, word `k` of position `x`'s weights on the four slices). -/
def runGroup (sb : SkipBlock) (half : ℕ) (w : ℕ → ℕ → Ymm) : SkipBlock :=
  -- `e[x][q] = load(&packs[x][GROUP * half + q])`
  let e : ℕ → ℕ → Ymm := fun x q s ↦ sb.packs x (16 * half + q) s
  let cofactors := (List.range 16).foldl (fun cof q ↦
    let values : ℕ → ℕ → Ymm := fun c ↦
      if c = 0 then cofactor (e 1 q) (w 0) (e 3 q) (w 1) else cofactor (e 3 q) (w 2) (e 0 q) (w 3)
    fun c k q' ↦ if c < 2 ∧ k < 4 ∧ q' = q then values c k else cof c k q') sb.cofactors
  let st := (extendGroup fun f ↦ e ([0, 1, 2, 4].getD f 0)).foldl (firstOutput half w)
    (sb.acc, sb.factors)
  let acc := (List.range 4).foldl (fun acc k ↦
    (extendGroup fun c ↦ cofactors c k).foldl (secondOutput half k st.2) acc) st.1
  { sb with acc, cofactors, factors := st.2 }

/-- One slice group of `SkipBlock::run`'s inner loop (`skip_clmul.rs:116`): row `r`, slices
`4 zs .. 4 zs + 3`. Stage the packs of the row's five positions, `L` slices each, transposed (a
pack's slices side by side), load the weights, and run both groups. The packs of position `j` are
`embed (words block j)` (`kernels::embed`, `u32` packs). -/
def runSlices (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64) (r : ℕ)
    (sb : SkipBlock) (zs : ℕ) : SkipBlock :=
  let z := 4 * zs
  let sb := { sb with
    packs := fun x p s ↦ (embed (words block (rowPositions r z x + s)) p).setWidth 64 }
  let w : ℕ → ℕ → Ymm := fun x k ↦ Ymm.load (fun t ↦ (sb.weights k).getD t 0#64) (rowPositions r z x)
  (List.range 2).foldl (fun sb half ↦ runGroup sb half w) sb

/-- One row of `SkipBlock::run`: its sixteen slice groups. -/
def runRow (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64) (sb : SkipBlock)
    (r : ℕ) : SkipBlock :=
  (List.range 16).foldl (runSlices embed block r) sb

/-- **`SkipBlock::run`** (`skip_clmul.rs:113`) on a block: the sums cleared, then the five rows. -/
def run (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64) (sb : SkipBlock) :
    SkipBlock :=
  (List.range 5).foldl (runRow embed block) { sb with acc := fun _ _ ↦ Ymm.zero }

/-- **`SkipBlock::get`** (`skip_clmul.rs:176`): the sum at slot `i`, its four words. -/
def get (sb : SkipBlock) (i : ℕ) : Fin 4 → BitVec 64 :=
  fun t ↦ carry 4 (fun k ↦ Ymm.sum (sb.acc i k)) t

end SkipBlock

/-! ## The scalar reference -/

/-- `kernels::extend` (`kernels.rs:141`) at slot `p`: output `i` of group `half` at
`slot half i`, the padding slots zero. -/
def extendSlot (packs : ℕ → BitVec 32) (p : ℕ) : BitVec 32 :=
  if p < 64 then extendAt (· ^^^ ·) packs p
  else if p < 128 then extendAt (· ^^^ ·) (fun q ↦ packs (16 + q)) (p - 64)
  else if p = 128 then extendAt (· ^^^ ·) packs 64
  else if p = 129 then extendAt (· ^^^ ·) (fun q ↦ packs (16 + q)) 64
  else 0#32

/-- `skip_block_portable`'s partial sum of word `k` of the weights at slot `p`:
`Σ_{r, z, x} (e[x + 1]·e[x + 2] as u64) · w[x]_k` over the rows and slices
(`skip_row_portable`, `kernels.rs:188`), a 128-bit product each. -/
def skipPartial (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (ws : ℕ → ℕ → BitVec 64) (p k : ℕ) : BitVec 128 :=
  (List.range 5).foldl (fun a r ↦ (List.range 64).foldl (fun a z ↦
    (List.range 5).foldl (fun a x ↦
      let e := fun y ↦ extendSlot (embed (words block (rowPositions r z y))) p
      let product := lo (BitVec.clmul ((e ((x + 1) % 5)).setWidth 64) ((e ((x + 2) % 5)).setWidth 64))
      a ^^^ BitVec.clmul product (ws (rowPositions r z x) k)) a) a) 0#128

/-- **`skip_block_portable`** (`kernels.rs:242`) at slot `p`, the position weights `ws j k`: the
three partial sums carried into words (`SkipAcc::get`). -/
def skipRef (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (ws : ℕ → ℕ → BitVec 64) (p : ℕ) : Fin 4 → BitVec 64 :=
  fun t ↦ carry 3 (skipPartial embed block ws p) t

end

end ProverAsm.Model.KeccakGkr.Clmul
