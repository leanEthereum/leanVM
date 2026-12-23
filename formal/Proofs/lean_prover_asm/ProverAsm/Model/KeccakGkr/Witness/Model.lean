module

public import ProverAsm.Model.KeccakGkr.Witness.Basic

/-!
# The witness build, as the Rust computes it

A model of `crates/prover/keccak_gkr/src/witness.rs` (and of `keccak256::positions::linear`, which
its rounds call), with the Rust's buffers, loops and layouts:

* a sliced state is a buffer of `1600 · 8` words, word `8j + w` holding position `j` of instances
  `64w ..  64w + 63` of a block of `512`;
* a committed column holds slot `s` of instance `i` at word `s · n + i`;
* an extent holds block `first + i` of round `r` at word `(r · blocks + i) · 12800`.

Each loop of the Rust is a fold of stores (`upd`) over its range, each copy (`copy_uninit`,
`write_copy_of_slice`) a fold of stores over the words it copies. A parallel loop
(`parallel::for_each`) is the sequential loop over its tasks in order: the module `Footprint`
proves that its tasks write disjoint words, so that any order gives the same memory. Fresh allocations (`uninit_vec`, `filled_vec`) start from an arbitrary buffer `fresh`.

The numbers are the Rust's constants: `BLOCK = 512`, `BLOCK_WORDS = 8`, `BITS = 1600`,
`BLOCK_LEN = 12800`, `ROUNDS = 24`, `STATE_LANES = 25`.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The shape and the extents -/

/-- `Shape` (`witness.rs:31`): `2^nLog` instances, a state committed every `depth` rounds. -/
structure Shape where
  nLog : Nat
  depth : Nat

namespace Shape

/-- `Shape::n`: the instances. -/
def n (s : Shape) : Nat := 2 ^ s.nLog

/-- `Shape::n_blocks`. -/
def nBlocks (s : Shape) : Nat := s.n / 512

/-- `Shape::segments`. -/
def segments (s : Shape) : Nat := 24 / s.depth

/-- `Shape::slots`: the committed lanes per instance. -/
def slots (s : Shape) : Nat := 25 * s.segments

/-- What `Shape::new` checks (`witness.rs:39`): at least one block of instances, and a depth
dividing the round count. -/
structure Valid (s : Shape) : Prop where
  nLog_ge : 9 ≤ s.nLog
  depth_pos : 0 < s.depth
  depth_dvd : s.depth ∣ 24

end Shape

/-- `Slot` (`witness.rs:115`): where one block of an extent goes, its round `r` at
`base + r · stride`. -/
structure Slot where
  base : Nat
  stride : Nat

/-- `Extent` (`witness.rs:107`): blocks `first .. first + blocks`, round after round. -/
structure Extent where
  first : Nat
  blocks : Nat
  words : Buf

namespace Extent

/-- `Extent::new`: no word written yet. -/
def new (first blocks : Nat) (fresh : Buf) : Extent := ⟨first, blocks, fresh⟩

/-- `Extent::slot`. -/
def slot (e : Extent) (g : Nat) : Slot := ⟨(g - e.first) * 12800, e.blocks * 12800⟩

/-- `Extent::round`: block `g` of round `round`. -/
def round (e : Extent) (round g : Nat) : Buf :=
  fun k ↦ e.words ((round * e.blocks + g - e.first) * 12800 + k)

end Extent

/-! ## One block -/

/-- Lane `lane` of instance `k` of a block's inputs, `0` past them (`inputs.get(k).map_or`). -/
def inputLane (inputs : Array KeccakState) (k lane : Nat) : UInt64 :=
  (inputs[k]?.map fun x ↦ Keccak.lane x lane).getD 0

/-- The input state, sliced (`block`'s first loop, `witness.rs:240`). -/
def sliceIn (inputs : Array KeccakState) : Buf :=
  (List.range 25).foldl (fun st lane ↦ (List.range 8).foldl (fun st w ↦
    let rows := transpose64 fun i ↦ inputLane inputs (64 * w + i) lane
    (List.range 64).foldl (fun st z ↦ upd st (8 * (64 * lane + z) + w) (rows z)) st) st)
    (fun _ ↦ 0)

/-- `block`'s closure `lanes` (`witness.rs:241`): the committed lanes of the state `st` as segment
`m`'s, through `commit(25m + lane, w, rows)`. -/
def lanesOut (commit : Nat → Nat → Buf → Mem → Mem) (m : Nat) (st : Buf) (s : Mem) : Mem :=
  (List.range 25).foldl (fun s lane ↦ (List.range 8).foldl (fun s w ↦
    commit (25 * m + lane) w (transpose64 fun z ↦ st (8 * (64 * lane + z) + w)) s) s) s

/-- `keccak256::positions::linear` (`positions.rs:25`): `π(ρ(θ(a)))` over any XOR group, into
`out`. -/
def linear {T : Type} (xor : T → T → T) (zero : T) (a out : Nat → T) : Nat → T :=
  let c := (List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
    upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦ xor acc (a (64 * (x + 5 * y) + z)))
      (a (64 * x + z)))) c) (fun _ ↦ zero)
  let d := (List.range 5).foldl (fun d x ↦ (List.range 64).foldl (fun d z ↦
    upd d (64 * x + z) (xor (c (64 * ((x + 4) % 5) + z)) (c (64 * ((x + 1) % 5) + (z + 63) % 64))))
      d) (fun _ ↦ zero)
  (List.range 25).foldl (fun out lane ↦ (List.range 64).foldl (fun out z ↦
    upd out (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64)
      (xor (a (64 * lane + z)) (d (64 * (lane % 5) + z)))) out) out

/-- A `Word` (`[u64; BLOCK_WORDS]`): word `w < 8`. -/
abbrev Word := Nat → UInt64

/-- `witness::xor` on words. -/
def xorW (a b : Word) : Word := fun w ↦ a w ^^^ b w

/-- The words of position `j` of a sliced state. -/
def words (st : Buf) (j : Nat) : Word := fun w ↦ st (8 * j + w)

/-- `linear(&state, &mut u, xor)` on the flat buffers. -/
def linearB (st u : Buf) : Buf :=
  let r := linear xorW (fun _ ↦ 0) (words st) (words u)
  fun k ↦ r (k / 8) (k % 8)

/-- `block`'s χ (`witness.rs:268`): lane by lane, word by word over the lane's `512` words. -/
def chi (u st : Buf) : Buf :=
  (List.range 25).foldl (fun st lane ↦
    let a := 64 * lane
    let b := keccakAlong (64 * lane) 1
    let c := keccakAlong (64 * lane) 2
    (List.range 512).foldl (fun st k ↦
      upd st (8 * a + k) (u (8 * a + k) ^^^ (~~~ u (8 * b + k) &&& u (8 * c + k)))) st) st

/-- `RC[round - 1] >> z & 1 == 1`. -/
def rcBit (round z : Nat) : Bool := (keccakRC.getD (round - 1) 0 >>> z.toUInt64) &&& 1 == 1

/-- `block`'s ι (`witness.rs:278`): the words of each position `z` whose round-constant bit is
set, inverted. -/
def iota (round : Nat) (st : Buf) : Buf :=
  ((List.range 64).filter (rcBit round)).foldl
    (fun st z ↦ fun k ↦ if k / 8 = z then ~~~ st k else st k) st

/-- `block`'s closure `store` (`witness.rs:256`): the round's `12800` words copied into the
slot, if there is one. -/
def store (slot : Option Slot) (round : Nat) (words : Buf) (s : Mem) : Mem :=
  match slot with
  | some sl =>
    ⟨s.col, (List.range 12800).foldl (fun e k ↦ upd e (sl.base + round * sl.stride + k) (words k))
      s.ext⟩
  | none => s

/-- **`block`** (`witness.rs:220`): run one block of instances, padded with all-zero inputs; store
its input state and the state each round applies χ to into `slot`, if there is one, and commit
the states the segments start from. -/
def block (depth : Nat) (inputs : Array KeccakState) (slot : Option Slot)
    (commit : Nat → Nat → Buf → Mem → Mem) (s : Mem) : Mem :=
  let last := if slot.isSome then 24 else 24 - depth
  let st := sliceIn inputs
  let s := store slot 0 st s
  let s := lanesOut commit 0 st s
  ((List.range' 1 last).foldl (fun (acc : Buf × Buf × Mem) round ↦
    let u := linearB acc.1 acc.2.1
    let s := store slot round u acc.2.2
    let st := iota round (chi u acc.1)
    let s := if round % depth = 0 ∧ round < 24 then lanesOut commit (round / depth) st s else s
    (st, u, s)) (st, fun _ ↦ 0, s)).2.2

/-- `block_lanes_into` (`witness.rs:292`): `block`'s committed lanes into `col` (slot `s` at
`512 s`, a word per instance), its rounds into `ext` at `slot`. -/
def blockLanesInto (depth : Nat) (inputs : Array KeccakState) (slot : Option Slot) (s : Mem) :
    Mem :=
  block depth inputs slot (fun sl w rows s ↦
    ⟨(List.range 64).foldl (fun c k ↦ upd c (sl * 512 + 64 * w + k) (rows k)) s.col, s.ext⟩) s

/-- `padding` (`witness.rs:313`): with blocks after the first `written`, the padding block's
one-block extent and its lanes. -/
def padding (shape : Shape) (written : Nat) (fresh : Buf) : Option (Extent × Buf) :=
  if written < shape.nBlocks then
    let e := Extent.new written 1 fresh
    let m := blockLanesInto shape.depth #[] (some (e.slot written)) ⟨fresh, e.words⟩
    some ({ e with words := m.ext }, m.col)
  else none

/-! ## The committed column -/

/-- `Column::new` (`witness.rs:335`): the words past the states', up to the slice's length `len`,
zeroed. -/
def colNew (shape : Shape) (len : Nat) (committed : Buf) : Buf :=
  fun i ↦ if shape.slots * shape.n ≤ i ∧ i < len then 0 else committed i

/-- `Column::write` (`witness.rs:351`): `len` words, instances `off ..` of block `g` in slot
`slot`. -/
def colWrite (n slot g off len : Nat) (src : Buf) (col : Buf) : Buf :=
  (List.range len).foldl (fun col k ↦ upd col (slot * n + g * 512 + off + k) (src k)) col

/-- `Column::write_block` (`witness.rs:360`): block `g` of every slot, from a block's lanes. -/
def colWriteBlock (n slots g : Nat) (lanes : Buf) (col : Buf) : Buf :=
  (List.range slots).foldl (fun col slot ↦ colWrite n slot g 0 512 (fun k ↦ lanes (slot * 512 + k))
    col) col

/-- The task `g` of `run`'s parallel loop (`witness.rs:384`): block `g` run into the column and
its slot, or, past the inputs, the padding block's lanes written into the column.
`padding.expect` holds for every caller: `generate` and `write_committed` pass the padding when
blocks follow the inputs. -/
def runChunk (shape : Shape) (inputs : Array KeccakState) (written : Nat)
    (extent : Option Extent) (padding : Option Buf) (g : Nat) (m : Mem) : Mem :=
  if g < written then
    block shape.depth (inputs.extract (g * 512) (min ((g + 1) * 512) inputs.size))
      (extent.map (·.slot g))
      (fun slot w rows m ↦ ⟨colWrite shape.n slot g (64 * w) 64 rows m.col, m.ext⟩) m
  else ⟨colWriteBlock shape.n shape.slots g (padding.getD fun _ ↦ 0) m.col, m.ext⟩

/-- **`run`** (`witness.rs:373`): every block, into the committed column and, with an extent, its
rounds into the extent. The parallel loop over the blocks runs in order. -/
def run (shape : Shape) (inputs : Array KeccakState) (committed : Buf) (len : Nat)
    (extent : Option Extent) (padding : Option Buf) : Buf × Option Extent :=
  let col := colNew shape len committed
  let written := (inputs.size + 511) / 512
  let m := (List.range shape.nBlocks).foldl
    (fun m g ↦ runChunk shape inputs written extent padding g m)
    ⟨col, (extent.map (·.words)).getD fun _ ↦ 0⟩
  (m.col, extent.map fun e ↦ { e with words := m.ext })

/-! ## The witness -/

/-- `Witness` (`witness.rs:158`). -/
structure WitnessM where
  shape : Shape
  extents : List Extent
  written : Nat
  padding : Option Extent

/-- **`Witness::generate`** (`witness.rs:410`): the witness, and the committed column. -/
def generate (shape : Shape) (inputs : Array KeccakState) (committed : Buf) (len : Nat)
    (fresh : Buf) : WitnessM × Buf :=
  let written := (inputs.size + 511) / 512
  let pad := padding shape written fresh
  let extent := Extent.new 0 written fresh
  let r := run shape inputs committed len (some extent) (pad.map (·.2))
  (⟨shape, [r.2.getD extent], written, pad.map (·.1)⟩, r.1)

/-- `Witness::write_committed` (`witness.rs:427`): the committed column alone. -/
def writeCommitted (shape : Shape) (inputs : Array KeccakState) (committed : Buf) (len : Nat)
    (fresh : Buf) : Buf :=
  let written := (inputs.size + 511) / 512
  let pad := if written < shape.nBlocks then
    some (blockLanesInto shape.depth #[] none ⟨fresh, fresh⟩).col else none
  (run shape inputs committed len none pad).1

/-- The inputs of block `g` that `Witness::from_committed` reads from the committed column: lane
`lane` of instance `i` at word `lane · n + 512 g + i`. -/
def committedInputs (n g : Nat) (committed : Buf) : Array KeccakState :=
  Array.ofFn (n := 512) fun i ↦ Vector.ofFn fun lane : Fin 25 ↦ committed (lane * n + g * 512 + i)

/-- The task `g` of `from_committed`'s parallel loop (`witness.rs:443`): block `g` rerun from its
committed inputs into its slot, nothing committed. -/
def fromCommittedChunk (shape : Shape) (committed : Buf) (extent : Extent) (g : Nat) (m : Mem) :
    Mem :=
  block shape.depth (committedInputs shape.n g committed) (some (extent.slot g))
    (fun _ _ _ m ↦ m) m

/-- **`Witness::from_committed`** (`witness.rs:437`): the witness of the first `instances`
instances, rebuilt from the committed column. -/
def fromCommitted (shape : Shape) (instances : Nat) (committed : Buf) (fresh : Buf) : WitnessM :=
  let written := (instances + 511) / 512
  let extent := Extent.new 0 written fresh
  let m := (List.range written).foldl (fun m g ↦ fromCommittedChunk shape committed extent g m)
    ⟨fresh, extent.words⟩
  ⟨shape, [{ extent with words := m.ext }], written, (padding shape written fresh).map (·.1)⟩

/-- `Witness::layer` (`witness.rs:497`): block `g` of the state round `round` applies χ to, or of
the input state for `round = 0`, sliced. -/
def WitnessM.layer (W : WitnessM) (round g : Nat) : Buf :=
  if W.written ≤ g then
    match W.padding with
    | some p => p.round round p.first
    | none => fun _ ↦ 0
  else
    match W.extents.find? (fun e ↦ decide (g < e.first + e.blocks)) with
    | some e => e.round round g
    | none => fun _ ↦ 0

/-- The instances' mask of pack `q` of a word: its bits `16q .. 16q + 15`, as `embed` reads
them. -/
def packOf (x : UInt64) (q : Nat) : Nat := x.toNat / 2 ^ (16 * q) % 2 ^ 16

end

end ProverAsm.Model.KeccakGkr.Witness
