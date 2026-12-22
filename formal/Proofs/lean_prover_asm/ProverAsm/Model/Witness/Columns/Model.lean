module

public import Spec.Prover.Columns

/-!
# The witness build, as the Rust builds

`cpu::layout::build` (`crates/prover/lean_vm_core/src/cpu/layout.rs`, inlined into
`cpu::prove_execution`), `witness::{alloc_stack, split_stack}` (`witness.rs`) and
`Witness::columns`: the stacked witness `q`, allocated uninitialized at its committed length, carved
into one window per placed column (`split_stack`, which zeroes the tail past the placed columns),
the `KECCAK` output and input words' private buffers, `q_keccak`'s window split into the committed
states and the spare slots the first `KECCAK` columns ride, the committed states written
(`keccak::Blocks::place`), every table's columns written through its windows
(`tables::fill_table`), the memory image's four columns in one pass (cell by cell below a block,
else a block of cells at a time, a cache line of each column at a time), the bytecode counters,
and every slot then read as initialized (`assume_init_vec`).

The model keeps each buffer's slots as `Option K`, `none` while unwritten (`MaybeUninit`), and a
window as its buffer, its first slot and its length (`Win`). A failed `assert!` or a failed
`assume_init` (a slot left unwritten) is `none`.

Two pieces belong to other components and are inputs here: a table's columns (`tables.rs`, the
`fill` argument: column `i` of table `t`, which `fill_table` writes through its window) and the
contract of `keccak_gkr::Witness::write_committed`, stated as the values `place` writes
(`stateSlotsAt`). The powers `gpow = g_powers(span)` are `g^i` (`gPowers`).

Parallel sites, each modeled as the sequential loop over its chunks in order:
- `split_stack`'s `parallel::chunks_mut(rest, FILL_CHUNK, ..)` zeroes disjoint chunks of the tail;
- the memory image's `parallel::for_each_chunk(cells / BLOCK, ..)`: chunk `[first, end)` of blocks
  writes cells `first·BLOCK .. end·BLOCK` of the four columns through raw pointers (`SendPtr`),
  disjoint across chunks; its chunk size is the parameter `chunk` (a thread-count choice);
- `parallel::fill` of the bytecode counters writes each slot once.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The run's data -/

/-- `PAGE_LOG`: a memory page holds `2^16` cells. -/
abbrev pageLog : Nat := 16

/-- `Cell`: a memory cell's word and how many times the run read it (its count column holds
`g^count`). The write state is not read here. -/
structure Cell where
  word : E
  count : Nat

/-- `Cell::UNWRITTEN`. -/
def Cell.unwritten : Cell := ⟨⟨0, 0, 0⟩, 0⟩

/-- `Memory`: `len` cells (a power of two), in pages of `2^pageLog`; the cells past the last page
are unwritten. -/
structure Memory where
  pages : Array (Array Cell)
  len : Nat

/-- `Memory::page(p)`. -/
def Memory.page (m : Memory) (p : Nat) : Option (Array Cell) := m.pages[p]?

/-- Cell `i` of a page (`page.map_or(&Cell::UNWRITTEN, |p| &p[i & (PAGE - 1)])`). -/
def cellIn (page : Option (Array Cell)) (i : Nat) : Cell :=
  match page with
  | some p => p.getD (i &&& (2 ^ pageLog - 1)) Cell.unwritten
  | none => Cell.unwritten

/-- `Memory::cell(i)`: cell `i`, through its page. -/
def Memory.cell (m : Memory) (i : Nat) : Cell := cellIn (m.page (i >>> pageLog)) i

/-- `values(page, i)`: cell `i`'s three limbs and its count, `gpow[count]`. -/
def cellValues (gpow : Array K) (page : Option (Array Cell)) (i : Nat) : Vector K 4 :=
  let cell := cellIn page i
  #v[cell.word.limb 0, cell.word.limb 1, cell.word.limb 2, gpow.getD cell.count 0]

/-- `primitives::field::g_powers(n)`: `g^0, …, g^(n-1)`. -/
def gPowers (n : Nat) : Array K := Array.ofFn (n := n) fun i ↦ g ^ i.val

/-- What `build` reads of an `Execution` and its `keccak::Blocks`. -/
structure Run where
  /-- `exec.mem`. -/
  mem : Memory
  /-- `exec.mem_used`. -/
  memUsed : Nat
  /-- `program.prog.len()`. -/
  bytecodeSize : Nat
  /-- `tr.counts`. -/
  counts : Nat
  /-- `tr.bytecode_count`: each bytecode slot's execution count. -/
  bytecodeCount : Array Nat
  /-- `tr.keccak.len()`: the `KECCAK` rows. -/
  keccakRows : Nat
  /-- `keccak_blocks.0`: the input lanes of each `KECCAK` step. -/
  blocks : Array KeccakState

/-- `span`: the powers of `g` `build` tabulates, enough for every frame, offset and count. -/
def Run.span (r : Run) : Nat := max (max r.memUsed r.bytecodeSize) r.counts

/-- What `build` reads of the prover's `Layout`: the columns' placements (`None` for a column with
no block of its own), the stack's shape (`mu`, `n_lanes`) and the tables' log-heights. -/
structure StackLayout where
  placements : List (Option Placement)
  mu : Nat
  nLanes : Nat
  taus : List Nat

/-- The placements `layout_of` gives (`stacked_placements`): the verifier layout's, but `none` for
a column `q_keccak` carries (`keccakSlot`), which has no block of its own. -/
def stackedPlacements (L : Layout) : List (Option Placement) :=
  L.placements.zipIdx.map fun (p, c) ↦ if (keccakSlot c).isSome then none else p

/-- The prover's layout of the verifier's layout `L`. -/
def StackLayout.ofLayout (L : Layout) : StackLayout :=
  ⟨stackedPlacements L, L.stackLog, L.stackLanes, L.tableLogHeights⟩

/-! ## Buffers and windows -/

/-- A buffer: the stack `q`, an output word's (`words[w]`) or an input word's (`inputs[v]`). -/
inductive Buf where
  | stack
  | word (w : Nat)
  | input (v : Nat)
  deriving DecidableEq

/-- A window (`&mut [MaybeUninit<F64>]`): its buffer, its first slot and its length. -/
structure Win where
  buf : Buf
  off : Nat
  len : Nat

/-- The empty window (`&mut []`). -/
def Win.empty : Win := ⟨.stack, 0, 0⟩

/-- The buffers, `none` while a slot is unwritten. -/
structure Bufs where
  q : Array (Option K)
  words : Array (Array (Option K))
  inputs : Array (Array (Option K))

/-- Write `v` at slot `j` of the window `w`. -/
def Bufs.write (b : Bufs) (w : Win) (j : Nat) (v : K) : Bufs :=
  match w.buf with
  | .stack => { b with q := b.q.set! (w.off + j) (some v) }
  | .word k => { b with words := b.words.modify k (·.set! (w.off + j) (some v)) }
  | .input k => { b with inputs := b.inputs.modify k (·.set! (w.off + j) (some v)) }

/-- Write `val j` at slots `j < n` of the window `w`, in order. -/
def Bufs.writeRun (b : Bufs) (w : Win) (n : Nat) (val : Nat → K) : Bufs :=
  Nat.fold n (fun j _ b ↦ b.write w j (val j)) b

/-! ## `split_stack` -/

/-- `crate::pcs::LOG_BATCH` (`INITIAL_FOLDING_FACTOR`). -/
abbrev logBatch : Nat := Whir.initialFold

/-- `StackShape::committed_len`: `n_lanes << (mu - LOG_BATCH)`, which asserts `mu ≥ LOG_BATCH`. -/
def committedLen (mu nLanes : Nat) : Option Nat :=
  if logBatch ≤ mu then some (nLanes <<< (mu - logBatch)) else none

/-- `FILL_CHUNK`. -/
abbrev fillChunk : Nat := 2 ^ 16

/-- `split_stack`'s `order`: the placed columns with their placements, sorted by index
(`sort_unstable_by_key`; when the indices tile they are distinct, and every sort gives this
order). -/
def placedOrder (pl : List (Option Placement)) : List (Nat × Placement) :=
  (pl.zipIdx.filterMap fun (p?, i) ↦ p?.map (i, ·)).mergeSort
    fun a b ↦ decide (a.2.index ≤ b.2.index)

/-- `split_stack`'s loop: column `i` at placement `p` asserts `p.index = placed` and takes the
next `2^p.variables` slots (`split_at_mut`, which asserts they are there). -/
def carve (qLen : Nat) : List (Nat × Placement) → Array Win → Nat → Option (Array Win × Nat)
  | [], wins, placed => some (wins, placed)
  | (i, p) :: rest, wins, placed =>
    if p.index = placed ∧ placed + 2 ^ p.variableCount ≤ qLen then
      carve qLen rest (wins.set! i ⟨.stack, placed, 2 ^ p.variableCount⟩)
        (placed + 2 ^ p.variableCount)
    else none

/-- Chunk `c` of the `n` slots of the stack from `start`, zeroed (`pad.fill(0)`). -/
def zeroChunk (start n c : Nat) (b : Bufs) : Bufs :=
  let len := min fillChunk (n - c * fillChunk)
  b.writeRun ⟨.stack, start + c * fillChunk, len⟩ len fun _ ↦ 0

/-- `parallel::chunks_mut(rest, FILL_CHUNK, |_, pad| pad.fill(0))`: the stack's slots from `start`
zeroed, `FILL_CHUNK` at a time. -/
def zeroTail (b : Bufs) (start : Nat) : Bufs :=
  let n := b.q.size - start
  Nat.fold ((n + fillChunk - 1) / fillChunk) (fun c _ b ↦ zeroChunk start n c b) b

/-- `split_stack(q, placements)`: one window per column (empty for an unplaced one), the stack's
tail past the placed columns zeroed. -/
def splitStack (b : Bufs) (pl : List (Option Placement)) : Option (Bufs × Array Win) :=
  match carve b.q.size (placedOrder pl) (Array.replicate pl.length Win.empty) 0 with
  | some (wins, placed) => some (zeroTail b placed, wins)
  | none => none

/-! ## `q_keccak` -/

/-- The `KECCAK` table's first global column. -/
abbrev keccakBase : Nat := globalColumnBases.getD opKeccak 0

/-- `spare_local(k)`: the local `KECCAK` column riding spare slot `k`. -/
def spareLocal (k : Nat) : Nat := if k < keccakIn then k else keccakCnt + (k - keccakIn)

/-- `keccak_gkr::Shape::new(n, KECCAK_DEPTH).n_log()`: the steps the reduction proves for `n`
executed ones, at least a block of `2^keccakMinStepsLog`, rounded up to a power of two. -/
def nStepsLog (n : Nat) : Nat :=
  log2Ceil (if n < 2 ^ keccakMinStepsLog then 2 ^ keccakMinStepsLog else n)

/-- The contract of `Witness::write_committed` for step `x` of `blocks` (the zero state past
them): slot `l < 25` holds its input's lane `l`, slot `25 + l` lane `l` of its state after
`KECCAK_DEPTH` rounds. -/
def stateSlotsAt (blocks : Array KeccakState) (x : Nat) : Vector K qkeccakSlots :=
  let s := blocks.getD x zeroState
  let m := roundsOf 0 keccakDepth s
  Vector.ofFn fun k : Fin qkeccakSlots ↦ if k.val < 25 then laneK s k.val else laneK m (k.val - 25)

/-- Step `x`'s slots written, slot `k` at `k·n + x` of `w`. -/
def placeStep (w : Win) (n : Nat) (v : Vector K qkeccakSlots) (x : Nat) (b : Bufs) : Bufs :=
  Nat.fold qkeccakSlots (fun k hk b ↦ b.write w (k * n + x) v[k]) b

/-- `keccak::Blocks::place(rows, states)`: asserts one block per row and the window `w` the states'
size, then writes slot `k` of step `x` at `k·n + x`, `n` the padded steps. -/
def place (b : Bufs) (w : Win) (blocks : Array KeccakState) (rows : Nat) : Option Bufs :=
  let n := 2 ^ nStepsLog rows
  if blocks.size = rows ∧ w.len = qkeccakSlots * n then
    some (Nat.fold n (fun x _ b ↦ placeStep w n (stateSlotsAt blocks x) x b) b)
  else none

/-! ## The fills -/

/-- Local column `i` of table `t` written through its window. -/
def fillColumn (wins : Array Win) (fill : Nat → Nat → Array K) (t i : Nat) (b : Bufs) : Bufs :=
  let w := wins.getD (globalColumnBases.getD t 0 + i) Win.empty
  let col := fill t i
  b.writeRun w w.len fun j ↦ col.getD j 0

/-- `tables::fill_table(table t)`: its columns written through their windows. -/
def fillTable (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) (b : Bufs) : Bufs :=
  Nat.fold (tableWidths.getD t 0) (fun i _ b ↦ fillColumn wins fill t i b) b

/-- `tables::fill_table` for every table in order: local column `i` of table `t`, `fill t i`,
written through its window. -/
def fillTables (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) : Bufs :=
  Nat.fold 6 (fun t _ b ↦ fillTable wins fill t b) b

/-- `LINE`: the cells of a cache line. -/
abbrev line : Nat := 8

/-- `BLOCK`: the cells of a block. -/
abbrev block : Nat := 2 ^ 10

/-- Cell `i`'s four values written at slot `i` of the windows of columns `0 … 3`. -/
def writeCell (b : Bufs) (wins : Array Win) (gpow : Array K) (page : Option (Array Cell))
    (i : Nat) : Bufs :=
  Nat.fold 4 (fun c hc b ↦ b.write (wins.getD c Win.empty) i (cellValues gpow page i)[c]) b

/-- A memory smaller than a block, cell by cell, every cell read through page `0`. -/
def fillMemorySmall (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory) : Bufs :=
  let page := mem.page 0
  Nat.fold mem.len (fun i _ b ↦ writeCell b wins gpow page i) b

/-- A cache line's values from `pos`, gathered per column (`buf`). -/
def lineValues (gpow : Array K) (page : Option (Array Cell)) (pos : Nat) : Vector (Vector K line) 4 :=
  Vector.ofFn fun c ↦ Vector.ofFn fun j ↦ (cellValues gpow page (pos + j.val))[c]

/-- A cache line's values copied to the four columns (`Stream::copy_uninit`). -/
def fillLine (wins : Array Win) (buf : Vector (Vector K line) 4) (pos : Nat) (b : Bufs) : Bufs :=
  Nat.fold 4 (fun c hc b ↦
    Nat.fold line (fun j hj b ↦ b.write (wins.getD c Win.empty) (pos + j) buf[c][j]) b) b

/-- Block `blk` of the memory: its page read once, then each cache line's values gathered per
column (`buf`) and copied to the four columns (`Stream::copy_uninit`). -/
def fillBlock (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory) (blk : Nat) : Bufs :=
  let start := blk * block
  Nat.fold (block / line) (fun l _ b ↦ fillLine wins (lineValues gpow (mem.page (start >>> pageLog))
    (start + l * line)) (start + l * line) b) b

/-- Chunk `k` of the `n` blocks: blocks `k·chunk` up to `(k + 1)·chunk`, in order. -/
def fillBlocks (chunk n : Nat) (wins : Array Win) (gpow : Array K) (mem : Memory) (k : Nat)
    (b : Bufs) : Bufs :=
  Nat.fold (min chunk (n - k * chunk)) (fun d _ b ↦ fillBlock b wins gpow mem (k * chunk + d)) b

/-- `parallel::for_each_chunk(cells / BLOCK, ..)` at chunks of `chunk` blocks: chunk `k` the
blocks `k·chunk` up to `(k + 1)·chunk`, in order. -/
def fillMemoryLarge (chunk : Nat) (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory) :
    Bufs :=
  let n := mem.len / block
  Nat.fold ((n + chunk - 1) / chunk) (fun k _ b ↦ fillBlocks chunk n wins gpow mem k b) b

/-- `parallel::fill(windows[BYTECODE_FINAL_COUNTERS], |i| gpow[tr.bytecode_count[i]])`. -/
def fillBytecode (b : Bufs) (wins : Array Win) (gpow : Array K) (count : Array Nat) : Bufs :=
  let w := wins.getD 4 Win.empty
  b.writeRun w w.len fun i ↦ gpow.getD (count.getD i 0) 0

/-! ## `build` -/

/-- The prover's witness (`cpu::layout::Witness`): the stack `q`, and the `KECCAK` output and
input words' buffers (`virt`). -/
structure StackWitness where
  q : Array K
  words : Array (Array K)
  inputs : Array (Array K)

/-- The windows of the `KECCAK` output and input words, redirected to their buffers. -/
def virtualWindows (wins : Array Win) (steps : Nat) : Array Win :=
  let wins := Nat.fold keccakOutputWords (fun w _ wins ↦
    wins.set! (keccakBase + keccakOut + w) ⟨.word w, 0, steps⟩) wins
  Nat.fold keccakInputWords (fun v _ wins ↦
    wins.set! (keccakBase + keccakInw + v) ⟨.input v, 0, steps⟩) wins

/-- The spare slots of `q_keccak`'s window `qk` past the states (`chunks_exact_mut(steps)`), slot
`k` handed to its column `spare_local(k)`. -/
def spareWindows (wins : Array Win) (qk : Win) (steps : Nat) : Array Win :=
  Nat.fold ((qk.len - qkeccakSlots * steps) / steps) (fun k _ wins ↦
    wins.set! (keccakBase + spareLocal k) ⟨qk.buf, qk.off + qkeccakSlots * steps + k * steps, steps⟩)
    wins

/-- **`build`**: `chunk` is the memory fill's chunk of blocks, `fill t i` table `t`'s column `i`. -/
def build (chunk : Nat) (fill : Nat → Nat → Array K) (r : Run) (l : StackLayout) :
    Option StackWitness := do
  let steps := 2 ^ l.taus.getD opKeccak 0
  let gpow := gPowers r.span
  let qLen ← committedLen l.mu l.nLanes
  let b0 : Bufs := ⟨Array.replicate qLen none,
    Array.replicate keccakOutputWords (Array.replicate steps none),
    Array.replicate keccakInputWords (Array.replicate steps none)⟩
  let (b, wins) ← splitStack b0 l.placements
  let wins := virtualWindows wins steps
  let qk := wins.getD qkeccak Win.empty
  if qk.len < qkeccakSlots * steps then failure
  let wins := spareWindows (wins.set! qkeccak Win.empty) qk steps
  let b ← place b ⟨qk.buf, qk.off, qkeccakSlots * steps⟩ r.blocks r.keccakRows
  let b := fillTables b wins fill
  if !((List.range 4).all fun c ↦ (wins.getD c Win.empty).len == r.mem.len) then failure
  let b := if r.mem.len < block then fillMemorySmall b wins gpow r.mem
    else fillMemoryLarge chunk b wins gpow r.mem
  let b := fillBytecode b wins gpow r.bytecodeCount
  let q ← b.q.mapM id
  let words ← b.words.mapM (·.mapM id)
  let inputs ← b.inputs.mapM (·.mapM id)
  pure ⟨q, words, inputs⟩

/-! ## `Witness::columns` -/

/-- `qkeccak_slot(column)`: the spare slot whose column it is (`spare_local`), else an input
lane's slot. -/
def qkeccakSlotOf (c : Nat) : Option Nat :=
  if keccakBase ≤ c then
    let loc := c - keccakBase
    match (List.range qkeccakSpare).find? (spareLocal · = loc) with
    | some k => some (qkeccakSlots + k)
    | none => if keccakIn ≤ loc ∧ loc < keccakOut then some (loc - keccakIn) else none
  else none

/-- **`Witness::columns`**: a view per column in global order: a column `q_keccak` carries its slot
of `q_keccak`, an unplaced one nothing, a placed one its window; then the output and input words
their buffers. -/
def StackWitness.columns (w : StackWitness) (l : StackLayout) : Array (Array K) :=
  let steps := 2 ^ l.taus.getD opKeccak 0
  let qk := ((l.placements.getD qkeccak none).map (·.index)).getD 0
  let cols := (l.placements.zipIdx.map fun (p?, i) ↦
    match qkeccakSlotOf i, p? with
    | some s, _ => w.q.extract (qk + s * steps) (qk + s * steps + steps)
    | none, none => #[]
    | none, some p => w.q.extract p.index (p.index + 2 ^ p.variableCount)).toArray
  let cols := Nat.fold w.words.size (fun k _ cols ↦
    cols.set! (keccakBase + keccakOut + k) (w.words.getD k #[])) cols
  Nat.fold w.inputs.size (fun k _ cols ↦
    cols.set! (keccakBase + keccakInw + k) (w.inputs.getD k #[])) cols

end ProverAsm.Model.Witness.Columns

end
