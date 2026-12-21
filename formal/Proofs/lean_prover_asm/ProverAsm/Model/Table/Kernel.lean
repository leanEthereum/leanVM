module

public import ProverAsm.Model.Table.Form

/-!
# A table's state and messages, as the Rust computes them

The kernels of `table_sumcheck.rs` on eight-lane vectors: `F192x8` and `F64x8` are their lanes
(`Vec8`, `K8`; in the AVX2 tier two `F192x4` halves, lanes `0..4` and `4..8`), and `Prod8`, an
unreduced lane-wise accumulator, is its lanes' values (`Vec8`): `^` adds lane-wise,
`reduce_lanes` is the identity on values and `reduce` sums the lanes.

A table's state (`State`) is its vectors by index: per block of eight rows its `width` columns
side by side, `state[b·width + c]` lane `l` the row `8b + l`, the blocks below the round's `half`
first. Below eight rows a vector per column holds all of them. A kernel's result is its value at
each index of the state it writes, the writes of distinct blocks being disjoint; past the length
the Rust truncates to, the model keeps the old vectors, which nothing reads.

`expand` builds a table's state from its `K` columns in its first active round with both endpoints
of its message, `foldAndMessage` folds it and builds the next round's message, below sixteen rows
per half through `foldSmall` and `messageSmall`.

Parallel sites, each modeled as the sequential loop over its tasks in order (the pool's contract):
- `expand`'s `map_reduce_chunks_mut`: task `t` writes the state's blocks `16t, …, 16t + 15` of both
  halves (disjoint across tasks) and reads its own scratch `vals`, written before it is read; the
  tasks' three accumulators combine by XOR.
- `foldAndMessage`'s `map_reduce_chunks_mut`: task `t` writes blocks `32t, …, 32t + 31` of the two
  lower quarters, reading the same blocks of the two upper ones, which no task writes; the two
  accumulators combine by XOR.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover

/-- `F192x8` (and `Prod8`'s values): eight lanes. -/
abbrev Vec8 := Fin 8 → E

/-- `F64x8`: eight lanes. -/
abbrev K8 := Fin 8 → K

/-- A table's state: its vectors by index. -/
abbrev State := Nat → Vec8

/-- `F192x8::splat(0)`, `Prod8::ZERO`. -/
def zero8 : Vec8 := fun _ ↦ 0

/-- Lane `i` of a vector, `0` past the eighth (which the Rust never reads). -/
def lane (v : Vec8) (i : Nat) : E := if h : i < 8 then v ⟨i, h⟩ else 0

/-- `Prod8::reduce`: the sum of the lanes. -/
def reduce (v : Vec8) : E := (List.finRange 8).foldl (fun acc l ↦ acc + v l) 0

/-- `load_k`: the eight values from row `i`. -/
def loadK (col : Array K) (i : Nat) : K8 := fun l ↦ col.getD (i + l.val) 0

/-- `load_e`: the eight values from row `i`. -/
def loadE (col : Array E) (i : Nat) : Vec8 := fun l ↦ col.getD (i + l.val) 0

/-- `TASK_BLOCKS`: blocks of eight rows per task of `expand`. -/
def taskBlocks : Nat := 16

/-- `FOLD_BLOCKS`: blocks per quarter per task of `foldAndMessage`. -/
def foldBlocks : Nat := 32

/-- `task_blocks(t, n, per)`: the blocks task `t` covers. -/
def taskRange (t n per : Nat) : List Nat := List.range' (t * per) (min ((t + 1) * per) n - t * per)

/-- The tasks of `n` blocks, `per` a task: `n.div_ceil(per)` chunks. -/
def taskCount (n per : Nat) : Nat := (n + per - 1) / per

/-- The `dot` of `expand`: a linear form's mixed products, accumulated, then reduced lane-wise. -/
def dotK (terms : Lin) (vals : Nat → K8) : Vec8 := fun l ↦
  terms.foldl (fun acc (c, w) ↦ acc + w * ofK (vals c l)) 0

/-- `entries`: a block's `width` state columns from its `K` values `vals` by column: `lin`, then
`left_g` lifted and `right_g` per group. -/
def entries (s : Summand) (vals : Nat → K8) (j : Nat) : Vec8 :=
  if j = 0 then dotK s.lin vals
  else
    let g := s.groups.getD ((j - 1) / 2) default
    if (j - 1) % 2 = 0 then fun l ↦ ofK (vals g.1 l) else dotK g.2 vals

/-- `block_message`: a block's terms added to the message `acc`, `lo` and `hi` its `width` state
columns in the two halves, `eq` its rows' weights. -/
def blockMessage (width : Nat) (lo hi : Nat → Vec8) (eq : Vec8) (atOne : Bool) (acc : Vec8 × Vec8) :
    Vec8 × Vec8 :=
  let en := if atOne then hi else lo
  let (endpoint, slope) := (List.range ((width - 1) / 2)).foldl (fun (endpoint, slope) i ↦
    let g := 1 + 2 * i
    (fun l ↦ endpoint l + en g l * en (g + 1) l,
      fun l ↦ slope l + (lo g l + hi g l) * (lo (g + 1) l + hi (g + 1) l))) (zero8, zero8)
  (fun l ↦ acc.1 l + (endpoint l + en 0 l) * eq l, fun l ↦ acc.2 l + slope l * eq l)

/-- `finish`: the message from its accumulators, the constant entering the endpoint once. -/
def finish (acc : Vec8 × Vec8) (constant : E) : E × E := (reduce acc.1 + constant, reduce acc.2)

/-- `message_small`: below eight rows per half, each half moved into the low lanes, the rest zero,
makes one block. -/
def messageSmall (s : Summand) (state : State) (eqr : Array E) (half : Nat) (atOne : Bool) :
    E × E :=
  let pad := fun (row : Nat → E) (l : Fin 8) ↦ if l.val < half then row l.val else 0
  let lo := fun c ↦ pad fun i ↦ lane (state c) i
  let hi := fun c ↦ pad fun i ↦ lane (state c) (half + i)
  finish (blockMessage s.width lo hi (pad fun i ↦ eqr.getD i 0) atOne (zero8, zero8)) s.constant

/-- `expand` below eight rows per half: every column padded to one vector, the state one vector
per column, and both endpoints by `message_small`. -/
def expandSmall (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) :
    State × E × E × E :=
  let vals := fun c ↦ fun l : Fin 8 ↦ (cols.getD c #[]).getD l.val 0
  let state := entries s vals
  let m0 := messageSmall s state eqr half false
  let m1 := messageSmall s state eqr half true
  (state, m0.1, m1.1, m0.2)

/-- The scratch `vals` of `expand`'s task as a block reads it, its rows from `row`: a used column's
eight values, an unused column the zero it was filled with. -/
def scratch (s : Summand) (cols : List (Array K)) (row : Nat) (c : Nat) : K8 :=
  if c ∈ s.used then loadK (cols.getD c #[]) row else fun _ ↦ 0

/-- One block's terms of `expand`'s message, `b` the block: `[p(0), p(1), quadratic]` from the
lower and upper rows' state columns and `K` values. -/
def expandBlock (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) (b : Nat)
    (acc : Vec8 × Vec8 × Vec8) : Vec8 × Vec8 × Vec8 :=
  let loK := scratch s cols (8 * b)
  let hiK := scratch s cols (8 * b + half)
  let lo := entries s loK
  let hi := entries s hiK
  let (p0, p1, slope) := (s.groups.zipIdx).foldl (fun (p0, p1, slope) (g, i) ↦
    (fun l ↦ p0 l + lo (2 + 2 * i) l * ofK (loK g.1 l),
      fun l ↦ p1 l + hi (2 + 2 * i) l * ofK (hiK g.1 l),
      fun l ↦ slope l + (lo (2 + 2 * i) l + hi (2 + 2 * i) l) * ofK (loK g.1 l + hiK g.1 l)))
    (zero8, zero8, zero8)
  let eq := loadE eqr (8 * b)
  (fun l ↦ acc.1 l + (p0 l + lo 0 l) * eq l, fun l ↦ acc.2.1 l + (p1 l + hi 0 l) * eq l,
    fun l ↦ acc.2.2 l + slope l * eq l)

/-- `expand` from eight rows per half: the state, lower blocks then upper ones, and the message's
three accumulators over the tasks in order, reduced. -/
def expandLarge (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) :
    State × E × E × E :=
  let blocks := half / 8
  let w := s.width
  let state : State := fun v ↦
    if v < blocks * w then entries s (scratch s cols (8 * (v / w))) (v % w)
    else entries s (scratch s cols (8 * (v / w - blocks) + half)) (v % w)
  let acc := (List.range (taskCount blocks taskBlocks)).foldl (fun acc t ↦
    (taskRange t blocks taskBlocks).foldl (fun acc b ↦ expandBlock s cols eqr half b acc) acc)
    (zero8, zero8, zero8)
  (state, reduce acc.1 + s.constant, reduce acc.2.1 + s.constant, reduce acc.2.2)

/-- `expand`: a table's state over all its rows from its `K` columns, and its message with both
endpoints `(state, p(0), p(1), quadratic)`. -/
def expand (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) :
    State × E × E × E :=
  if half < 8 then expandSmall s cols eqr half else expandLarge s cols eqr half

/-- `fold_small`: at eight rows per half the halves are one block each, the lower folded with the
upper; below, each vector's lower lanes folded with its upper ones by `interp`. -/
def foldSmall (width : Nat) (state : State) (r : E) (half : Nat) : State :=
  if half = 8 then fun v ↦ if v < width then fun l ↦ state v l + (state v l + state (v + width) l) * r
    else state v
  else fun v ↦ fun l ↦
    if l.val < half then lane (state v) l.val + r * (lane (state v) l.val + lane (state v) (l.val + half))
    else state v l

/-- One block of `fold_and_message`'s task: block `k` of the two lower quarters folded with the
same block of the upper ones, and its terms of the next round's message. -/
def foldBlock (s : Summand) (state : State) (r : E) (blocks : Nat) (eqr : Array E) (atOne : Bool)
    (k : Nat) (acc : Vec8 × Vec8) : Vec8 × Vec8 :=
  let w := s.width
  let fold := fun (v : Nat) (l : Fin 8) ↦ state v l + (state v l + state (v + 2 * blocks * w) l) * r
  blockMessage w (fun c ↦ fold (k * w + c)) (fun c ↦ fold ((blocks + k) * w + c)) (loadE eqr (8 * k))
    atOne acc

/-- `fold_and_message`: the state folded by `r`, `v ↦ v + (v + u)·r` against the row `half`
above, and the next round's message against its `eqr` and `atOne`. -/
def foldAndMessage (s : Summand) (state : State) (r : E) (half : Nat) (eqr : Array E)
    (atOne : Bool) : State × E × E :=
  if half < 16 then
    let st := foldSmall s.width state r half
    (st, messageSmall s st eqr (half / 2) atOne)
  else
    let blocks := half / 16
    let w := s.width
    let st : State := fun v ↦
      if v < 2 * blocks * w then fun l ↦ state v l + (state v l + state (v + 2 * blocks * w) l) * r
      else state v
    let acc := (List.range (taskCount blocks foldBlocks)).foldl (fun acc t ↦
      (taskRange t blocks foldBlocks).foldl (fun acc k ↦ foldBlock s state r blocks eqr atOne k acc)
        acc) (zero8, zero8)
    (st, finish acc s.constant)

end ProverAsm.Model.Table

end
