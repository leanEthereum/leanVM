module

public import ProverAsm.Model.Bus.Leaves.Fill

/-!
# `build_leaves`, as the Rust runs it

`leaf::build_leaves(sides, cols, public)` for the three trees (push, pull, count), each side its
blocks, its layout, its fingerprint weights `w` and its `β`:

1. every block flattened into its `LeafBlock` (`push_terms` from `const_part = β`), the stacked
   bytecode's columns numbered after the committed ones; a side's leaf count `lens` the sum of its
   blocks' heights, `1` for a side without blocks;
2. the levels: the leaves (`values`), the products of four (`fours`) and of sixteen
   (`sixteens`), unwritten;
3. the blocks of height `2^CHUNKED` or more grouped by shape `(kappa, rows)` (the shapes sorted
   and deduplicated); in each group, sorted by offset, a block whose `delta` from the previous one
   has fewer terms is filled onto it as that delta;
4. the tasks: per group, its height cut into runs of `rows` rows (`TASK_LEAVES` over the group's
   size, to a power of two, clamped to `16 ..= height`); each task walks its run a `CHUNK` at a
   time and, per block of the group in order, fills the stage, forms the live tuples' products of
   four and sixteen (the rest the identity) and copies the three stages into the side's levels;
5. the serial pass: per side, the smaller blocks filled in place, the one identity leaf of a side
   without blocks, then `padded_products` of everything from the first small block (`tail`) on;
6. per side, the runs of padding leaves of the chunked blocks (`ones`), sorted by start.

The tasks run on the pool (`parallel::for_each`); the model runs them in order. Obligation of the
pool contract at this site: the tasks write disjoint slots of the levels (a block's chunks are
disjoint ranges of its side's leaves, the blocks are disjoint, and a chunk owns the tuples it
starts, its start being a multiple of sixteen), and each task's stages are its own.

The Rust's `assert!`s (the blocks tile the leaves, `padded_products`' sizes) are not modelled:
the hypotheses of the equivalence imply them.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-- `CHUNK`: rows staged at a time. -/
abbrev chunk : Nat := 2 ^ 11

/-- `TASK_LEAVES`: leaves per task. -/
abbrev taskLeaves : Nat := 2 ^ 15

/-- `CHUNKED`: the least log-height built by the tasks. -/
abbrev chunked : Nat := 4

/-- A side as `build_leaves` takes it: its blocks, layout, fingerprint weights and `β`. -/
abbrev Side := List Block × StackLayout × Array E × E

/-- `gkr::Leaves`: the leaves, the products of four and of sixteen, the runs of padding leaves
(start, end). -/
structure TreeLeaves where
  values : Array (Option E)
  fours : Array (Option E)
  sixteens : Array (Option E)
  ones : List (Nat × Nat)

/-- The three levels of every side. -/
structure Levels where
  values : Nat → Array (Option E)
  fours : Nat → Array (Option E)
  sixteens : Nat → Array (Option E)

/-- A block's `LeafBlock`: `const_part` from `β`, then `push_terms` of each coordinate at its
weight `w[i]`. -/
def leafBlock (pub side offset : Nat) (w : Array E) (beta : E) (blk : Block) : LeafBlock :=
  let tc := blk.coords.zipIdx.foldl (fun st ci ↦ pushTerms pub (w.getD ci.2 0) ci.1 st) (#[], beta)
  ⟨side, offset, blk.kappa, blk.rows, tc.2, tc.1, false⟩

/-- Every side's `LeafBlock`s, side by side, each side's in input order. -/
def leafBlocks (sides : List Side) (pub : Nat) : List LeafBlock :=
  sides.zipIdx.flatMap fun sd ↦
    sd.1.1.zipIdx.map fun bb ↦
      leafBlock pub sd.2 (sd.1.2.1.offsets.getD bb.2 0) sd.1.2.2.1 sd.1.2.2.2 bb.1

/-- `lens[side]`: the sum of the side's block heights, `1` without blocks. -/
def sideLen (sd : Side) : Nat :=
  if sd.1.isEmpty then 1 else (sd.1.map fun blk ↦ 2 ^ blk.kappa).sum

/-- `Vec::dedup`: consecutive duplicates dropped. -/
def dedupAdj : List (Nat × Nat) → List (Nat × Nat)
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)
  | l => l

/-- The shapes of the chunked blocks, sorted (`sort_unstable`) and deduplicated. -/
def shapes (blocks : List LeafBlock) : List (Nat × Nat) :=
  dedupAdj (((blocks.filter fun b ↦ chunked ≤ b.kappa).map fun b ↦ (b.kappa, b.rows)).mergeSort
    fun a b ↦ decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

/-- A shape's group: its blocks by offset, each after the first filled onto the previous one
as their `delta` when that has fewer terms. -/
def group (blocks : List LeafBlock) (shape : Nat × Nat) : List LeafBlock :=
  match (blocks.filter fun b ↦ (b.kappa, b.rows) = shape).mergeSort
      (fun a b ↦ decide (a.offset ≤ b.offset)) with
  | [] => []
  | b :: bs =>
    b :: ((b :: bs).zip bs).map fun p ↦
      let d := p.1.delta p.2
      if d.terms.size < p.2.terms.size then d else p.2

/-- A task's rows: `TASK_LEAVES` over the group's size, to a power of two, in `16 ..= height`. -/
def taskRows (groupLen kappa : Nat) : Nat :=
  min (max (Nat.nextPowerOfTwo (taskLeaves / groupLen)) 16) (2 ^ kappa)

/-- The tasks: per group `g`, its runs `(g, start, end)`. -/
def tasks (shapes : List (Nat × Nat)) (groups : List (List LeafBlock)) : List (Nat × Nat × Nat) :=
  (shapes.zip groups).zipIdx.flatMap fun sgi ↦
    let height := 2 ^ sgi.1.1.1
    let rows := taskRows sgi.1.2.length sgi.1.1.1
    (List.range' 0 ((height + rows - 1) / rows) rows).map fun z ↦ (sgi.2, z, z + rows)

/-- A task's stages (`stage`, `stage4`, `stage16`). -/
abbrev Stages := Array (Option E) × Array (Option E) × Array (Option E)

/-- `next_multiple_of(16)`. -/
def roundUp16 (n : Nat) : Nat := (n + 15) / 16 * 16

/-- One block's chunk: fill the stage at rows `z0 .. z0 + len`, the products of the live tuples,
the rest of the products the identity, then the copies into the side's levels. -/
def chunkBlock (cols : Array (Array K)) (z0 len : Nat) (st : Levels × Stages) (blk : LeafBlock) :
    Levels × Stages :=
  let (lv, s, s4, s16) := st
  let leaves := blk.fill z0 (s.extract 0 len) cols
  let live := min (roundUp16 (blk.rows - z0)) len
  let f4 := productsInto (leaves.extract 0 live) (s4.extract 0 (len / 4))
  let f16 := productsInto (f4.extract 0 (live / 4)) (s16.extract 0 (len / 16))
  let f4 := fillOnes f4 (live / 4) (len / 4)
  let f16 := fillOnes f16 (live / 16) (len / 16)
  let pos := blk.offset + z0
  let upd := fun (f : Nat → Array (Option E)) (v : Array (Option E)) ↦
    fun t ↦ if t = blk.side then v else f t
  ({ values := upd lv.values (writeAt (lv.values blk.side) pos leaves)
     fours := upd lv.fours (writeAt (lv.fours blk.side) (pos / 4) f4)
     sixteens := upd lv.sixteens (writeAt (lv.sixteens blk.side) (pos / 16) f16) },
   writeAt s 0 leaves, writeAt s4 0 f4, writeAt s16 0 f16)

/-- A task: its rows a `CHUNK` at a time, the group's blocks in order at each, on fresh stages. -/
def runTask (cols : Array (Array K)) (groups : List (List LeafBlock)) (lv : Levels)
    (task : Nat × Nat × Nat) : Levels :=
  let (g, start, stop) := task
  let len := min chunk (stop - start)
  let stages : Stages :=
    (Array.replicate chunk none, Array.replicate (chunk / 4) none, Array.replicate (chunk / 16) none)
  ((List.range' start ((stop - start + chunk - 1) / chunk) chunk).foldl (fun st z0 ↦
    (groups.getD g []).foldl (chunkBlock cols z0 len) st) (lv, stages)).1

/-- The serial pass of one side: its small blocks in place, the identity leaf of an empty side,
the padded products from `tail` on. -/
def serialSide (cols : Array (Array K)) (blocks : List LeafBlock) (empty : Bool) (len : Nat)
    (v f4 f16 : Array (Option E)) : Array (Option E) × Array (Option E) × Array (Option E) :=
  let vt := (blocks.filter fun b ↦ b.kappa < chunked).foldl (fun (vt : Array (Option E) × Nat) blk ↦
    let n := 2 ^ blk.kappa
    (writeAt vt.1 blk.offset (blk.fill 0 (vt.1.extract blk.offset (blk.offset + n)) cols),
      min vt.2 blk.offset)) (v, len)
  let v := if empty then vt.1.set! 0 (some 1) else vt.1
  let tail := vt.2
  let fours := paddedProducts (v.extract tail v.size) (f4.extract (tail / 4) f4.size)
  let sixteens := paddedProducts fours (f16.extract (tail / 16) f16.size)
  (v, writeAt f4 (tail / 4) fours, writeAt f16 (tail / 16) sixteens)

/-- A side's runs of padding leaves: its chunked blocks' rows past `rows`, by start. -/
def onesOf (blocks : List LeafBlock) : List (Nat × Nat) :=
  ((blocks.filter fun b ↦ chunked ≤ b.kappa ∧ b.rows < 2 ^ b.kappa).map fun b ↦
    (b.offset + b.rows, b.offset + 2 ^ b.kappa)).mergeSort fun a b ↦ decide (a.1 ≤ b.1)

/-- **`build_leaves(sides, cols, public)`** (`pub` the stacked bytecode's columns), side `s`'s `gkr::Leaves`. -/
def buildLeaves (sides : List Side) (cols pub : Array (Array K)) (s : Nat) : TreeLeaves :=
  let committed := cols.size
  let cols := cols ++ pub
  let blocks := leafBlocks sides committed
  let lens := fun s ↦ sideLen (sides.getD s default)
  let lv0 : Levels :=
    ⟨fun s ↦ Array.replicate (lens s) none, fun s ↦ Array.replicate ((lens s + 3) / 4) none,
      fun s ↦ Array.replicate ((lens s + 15) / 16) none⟩
  let shs := shapes blocks
  let groups := shs.map (group blocks)
  let lv := (tasks shs groups).foldl (runTask cols groups) lv0
  let mine := blocks.filter fun b ↦ b.side = s
  let r := serialSide cols mine (sides.getD s default).1.isEmpty (lens s) (lv.values s)
    (lv.fours s) (lv.sixteens s)
  ⟨r.1, r.2.1, r.2.2, onesOf mine⟩

end ProverAsm.Model.Bus.Leaves

end
