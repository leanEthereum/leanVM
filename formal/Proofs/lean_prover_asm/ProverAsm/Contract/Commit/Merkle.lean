module

public import ProverAsm.Model.Merkle.Complete.Stage
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The Merkle builder's machine-code contracts, on the model

The contracts of `MerkleBuilder::{new, absorb, complete, finish}` (`crates/prover/pcs/src/merkle.rs`) in the
pinned `x86v3clmul` tier, stated on the Rust-shaped model (`ProverAsm.Model.Merkle.Builder`): each leaves the
builder in memory in the state the model's step gives, over Keccak-f[1600]. They are the steps that
`whir::commit_keeping`'s contract (`ProverAsm.Statement.Commit.X64.CommitSpec`) composes: the model's
`absorbAll_finish` takes every order of whole absorbs to `buildTreeM`'s tree.

`BuilderAt d p lanes st`: the 328 bytes of a `MerkleBuilder` at `p` hold the model's state `st` (offsets from
`MerkleBuilder::new`'s stores and `finish`'s loads):

| bytes | field | holds |
| --- | --- | --- |
| `0..224` | `leaves`, a `LeafHasher` | its tag (`0` `Direct`, `1` `Staged`), `row_bytes` at `8`, then `Direct`'s zero-prefix state at `16`, or `Staged`'s `image` at `16` and the state at `24` |
| `224..264` | `nodes.tree`, `nodes.base` | a `Vec<MaybeUninit<Hash>>` (capacity, buffer, length `(2N >> cut) - 1`), its buffer again |
| `256`, `264` | `nodes.num_leaves`, `nodes.cut` | |
| `272..288` | `progress.units` | a `Box<[Box<[AtomicUsize]>]>`, one counter per unit of each level |
| `288..312` | `progress.blocks` | a `OnceLock<Box<[AtomicBool]>>`: the flags' buffer and length, its `Once` word at `304` |
| `312`, `320` | `progress.num_leaves`, `cut` | |

A written node of level `j ≥ cut` holds its digest at its index in the flat tree; an unwritten one any bytes,
which `absorb` and `complete` leave as they were (`BuilderWrites`: they write only the written nodes' slots,
the counters and, `absorb`, the `OnceLock` and the block's flag).
The block flags, which the model does not hold, are stated apart from `BuilderAt` (`FlagsAt`): a flag is set
for exactly the blocks absorbed, and the model's store is the `Stage` of those blocks, so `finish`'s check that
every flag is set gives the model's `finish` a tree. `absorb` and `finish` panic (a stop entry) on the runs
the model does not cover. The batch width `lanes` is the tier's `lanes()`.
-/

@[expose] public section

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle

/-! ## Labels -/

/-- `MerkleBuilder::new`. -/
def newLabel : Label := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2_13MerkleBuilder3new"

/-- `MerkleBuilder::absorb`. -/
def absorbLabel : Label := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2_13MerkleBuilder6absorb"

/-- `MerkleBuilder::complete`. -/
def completeLabel : Label := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2_13MerkleBuilder8complete"

/-- `MerkleBuilder::finish`. -/
def finishLabel : Label := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2_13MerkleBuilder6finish"

/-! ## The builder in memory -/

/-- Bytes of a `MerkleBuilder`. -/
abbrev builderBytes : Nat := 328

/-- The 200 bytes of a Keccak state's lanes. -/
def stateBytes (s : KeccakState) : List UInt8 := s.toList.flatMap wordBytes

/-- **The `LeafHasher` at `p`** of the model's `h`: `Direct` when the image is the row, else `Staged`. -/
def LeafHasherAt (d : DataMem) (p : BitVec 64) (h : LeafHasher) : Prop :=
  let state := stateBytes (zeroPrefix keccakF1600 h.zeroBlocks)
  UsizeAt d (off p 8) h.rowBytes ∧
    if h.image = h.rowBytes then UsizeAt d p 0 ∧ BytesAt d (off p 16) state
    else UsizeAt d p 1 ∧ UsizeAt d (off p 16) h.image ∧ BytesAt d (off p 24) state

/-- The units of `level`'s nodes: `ceil(width / UNIT)`. -/
def unitCount (st : Builder) (level : Nat) : Nat := (st.width level + unitNodes - 1) / unitNodes

/-- The regions a builder at `p` owns: itself, its nodes' buffer `np`, its counters' outer box `up` and each
level's box `ups`, and its flags' buffer `fp` once initialized. -/
def builderRegions (p np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat))
    (st : Builder) : List (BitVec 64 × Nat) :=
  (p, builderBytes) :: (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) :: (up, 16 * ups.length) ::
    ((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ fp.toList

/-- **The `MerkleBuilder` at `p` holds the model's state `st`**, with the batch width `lanes`: its nodes'
buffer at `np`, its counters at `up` and `ups`, its flags at `fp` if initialized (the `Once` word `0`) or none
(`3`). -/
def BuilderAt (d : DataMem) (p : BitVec 64) (lanes : Nat) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) : Prop :=
  let N := st.numLeaves
  let len := (2 * N) >>> st.cut - 1
  st.lanes = lanes ∧ (∃ k, N = 2 ^ k ∧ k ≤ 62) ∧ st.cut ≤ Nat.log2 N ∧
    LeafHasherAt d p st.leaves ∧
    VecAt d (off p 224) np len ∧ UsizeAt d (off p 248) np.toNat ∧ UsizeAt d (off p 256) N ∧
    UsizeAt d (off p 264) st.cut ∧ UsizeAt d (off p 312) N ∧ UsizeAt d (off p 320) st.cut ∧
    NoWrap np (32 * len) ∧ Mapped d np (32 * len) ∧
    (∀ j i v, st.cut ≤ j → j ≤ Nat.log2 N → i < st.width j → st.nodes j i = some v →
      BytesAt d (off np (32 * (flatStart N j - flatStart N st.cut + i))) (digestBytes v)) ∧
    UsizeAt d (off p 272) up.toNat ∧ UsizeAt d (off p 280) ups.length ∧ ups.length = Nat.log2 N + 1 ∧
    (∀ j (h : j < ups.length), UsizeAt d (off up (16 * j)) ups[j].toNat ∧
      UsizeAt d (off up (16 * j + 8)) (unitCount st j) ∧
      ∀ u < unitCount st j, UsizeAt d (off ups[j] (8 * u)) (st.units j u)) ∧
    match fp with
    | none => ProverAsm.Runtime.WordAt d (off p 304) 4 3
    | some (fp, n) => ProverAsm.Runtime.WordAt d (off p 304) 4 0 ∧ UsizeAt d (off p 288) fp.toNat ∧
        UsizeAt d (off p 296) n ∧ Mapped d fp n

/-- The bytes of the slots of the nodes the model's `st` holds, from the cut up, in the nodes' buffer at `np`. -/
def NodeSlots (np : BitVec 64) (st : Builder) (q : BitVec 64) : Prop :=
  ∃ j i, st.cut ≤ j ∧ j ≤ Nat.log2 st.numLeaves ∧ i < st.width j ∧ (st.nodes j i).isSome ∧
    InRange (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i))) 32 q

/-- The bytes of the builder's buffers that `absorb` and `complete` may write when they leave the builder in
state `st`: the slots of its written nodes and the counters (the outer box and each level's). An unwritten
node's slot keeps its bytes. -/
def BuilderWrites (p np up : BitVec 64) (ups : List (BitVec 64)) (st : Builder) (q : BitVec 64) : Prop :=
  NodeSlots np st q ∨ InRegions (builderRegions p np up ups none st).tail.tail q

/-- **The block flags `fp` are the blocks `done`** (`Progress::blocks`, set by `Progress::claim`). Before the
first absorb the flags are not initialized, no block is done and every unit's count is `0`. After it, `fp` is
`n` flags for blocks of `2^b` leaves (the first block's size, which `claim` asserts of every other), flag `g`
the byte `1` if block `g` is done and `0` if not, and the model's store is what absorbing the done blocks
leaves (`Stage`, the done blocks' groups of `2^(b - cut)` nodes at the cut arrived, and only those). The cut
is at most `8` (`new` sets `0` or `CUT`), and a cut tree's block holds whole leaf groups (`b ≥ cut`). -/
def FlagsAt (d : DataMem) (st : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) : Prop :=
  st.cut ≤ 8 ∧
    match fp with
    | none => (∀ g, done g = false) ∧ ∀ j u, st.units j u = 0
    | some (f, n) => ∃ b, n * 2 ^ b = st.numLeaves ∧ st.cut ≤ b ∧
        (∀ g < n, d.get? (off f g) = some (if done g then 1 else 0)) ∧ (∀ g, n ≤ g → done g = false) ∧
        Builder.Stage st.numLeaves st.lanes 64 st.cut (2 ^ (b - st.cut)) done st

/-- **The leaf hasher `LeafHasher::new` builds**: a row and an image of at least a byte (`new` asserts
`0 < data_bytes ≤ row_bytes` and the image holds the data), and a `Staged` image within the staging tile
(`new`'s assertion), its tile's rows in 64 bits (`LeafHasher::hash` chunks the rows by up to
`STAGE_TILE_BYTES` rows). -/
def LeafOk (h : LeafHasher) : Prop :=
  0 < h.rowBytes ∧ 0 < h.image ∧
    (h.image ≠ h.rowBytes → h.image ≤ ProverAsm.Statement.Keccak.stageTileBytes ∧
      ProverAsm.Statement.Keccak.stageTileBytes * h.rowBytes < 2 ^ 64)

/-- The rows of `xs`, `rowBytes` bytes each. -/
def rowsOf (rowBytes : Nat) (xs : List K) : List (List UInt8) :=
  let bytes := xs.flatMap K.toBytes
  (List.range (bytes.length / rowBytes)).map fun i ↦ (bytes.drop (i * rowBytes)).take rowBytes

/-! ## `MerkleBuilder::new(num_leaves, row_words, data_words, leaf_words) -> Self` -/

/-- `new`'s entry state: the runtime at `σ`; the direction flag clear and RSP 8 above a multiple of 16 (the
System V ABI: the code moves 16 aligned bytes to its frame, and `keccak_f` needs the flag clear); the result's
328 bytes at RDI; `num_leaves`, `row_words`, `data_words`, `leaf_words` in RSI, RDX, RCX, R8, each word count's
bytes below `2^64` (the code multiplies by 8 in 64 bits: `row_words = 2^61 + 1` would pass the asserts and store
`row_bytes = 8`); `keccak_f`'s round constants in place, apart from the result, off the stack and none of the
runtime's. -/
def NewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (numLeaves rowWords dataWords leafWords : Nat)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ Mapped m.dmem (reg m .rdi) builderBytes ∧
    ProverAsm.Statement.TablesAt m S ProverAsm.Statement.Keccak.keccakFTables ∧
    Regions σ m S ((reg m .rdi, builderBytes) ::
      ProverAsm.Statement.tableRegions ProverAsm.Statement.Keccak.keccakFTables) ∧
    (reg m .rsi).toNat = numLeaves ∧ (reg m .rdx).toNat = rowWords ∧ (reg m .rcx).toNat = dataWords ∧
    (reg m .r8).toNat = leafWords ∧ 8 * rowWords < 2 ^ 64 ∧ 8 * dataWords < 2 ^ 64 ∧ 8 * leafWords < 2 ^ 64

/-- `new`'s return: the builder of `Builder.new` at the result, its buffers fresh heap blocks; the direction
flag clear; the result written, not given to the runtime (`NoGift`); every block live after the call that was
not before it fresh (`Fresh`); the builder and its buffers pairwise apart; the hole left alone (`HoleKept`). -/
def NewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lanes numLeaves rowWords dataWords leafWords : Nat)
    (m m' : MachineData) : Prop :=
  let st := Builder.new numLeaves rowWords dataWords leafWords lanes
  ∃ σ' np up ups, RtPost rt S σ σ' (InRange (reg m .rdi) builderBytes) m m' ∧ NoGift σ σ' m ∧
    KeepsLive σ σ' ∧ (∀ b ∈ σ'.live, b ∉ σ.live → Fresh S σ σ' m m' b.1 b.2) ∧ m'.df = false ∧
    BuilderAt m'.dmem (reg m .rdi) lanes st np up ups none ∧
    (∀ r ∈ (builderRegions (reg m .rdi) np up ups none st).tail, 0 < r.2 → Fresh S σ σ' m m' r.1 r.2) ∧
    (builderRegions (reg m .rdi) np up ups none st).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    HoleKept m m'

/-- **`new`'s contract.** -/
def NewSpec [Host] (rt : Runtime) (S lanes : Nat) : Prop :=
  ∀ σ numLeaves rowWords dataWords leafWords, SpecOrStop (Kraken.label! newLabel)
    (NewPre rt S σ numLeaves rowWords dataWords leafWords)
    (NewPost rt S σ lanes numLeaves rowWords dataWords leafWords)

/-! ## `MerkleBuilder::absorb(&self, first_leaf, rows)` -/

/-- `ZERO_STATE`, the zero Keccak state whose address `absorb` hands `hash_many_from_state_uninit` for the climb to
the cut: 200 zero bytes. -/
def zeroStateTable : Label × List UInt8 := (".Lanon.8452a034753561ef8dfe2924a1481160.226", List.replicate 200 0)

/-- The read-only data `absorb` and its callees read: `hash_many_from_state_uninit`'s tables and `ZERO_STATE`. -/
def absorbTables : List (Label × List UInt8) := zeroStateTable :: ProverAsm.Statement.Keccak.hashManyTables

/-- The nodes' buffer of the builder `st` below `2^63` bytes, a `Vec`'s bound (`isize::MAX`): the uncut tree's
leaves are hashed into it. A live heap block's bound (`LiveMapped`) for a caller that holds the runtime. -/
def NodesBound (st : Builder) : Prop := 32 * ((2 * st.numLeaves) >>> st.cut - 1) < 2 ^ 63

/-- **What `Once::call` asks of the GOT slot of `__errno_location`** (the last two clauses of `OncePre`), at a function
with `S` bytes of stack that calls it on the `Once` word at `w`: the slot in place off the stack (`OnceErrnoSlot`) and
apart from the word. The image's GOT gives it: `RtPre` does not speak of this slot. -/
def OnceErrnoOk [Kraken.Labels] (S : Nat) (m : MachineData) (w : BitVec 64) : Prop :=
  OnceErrnoSlot S m ∧ Apart w 4 (gotAddr "__errno_location") 8

/-- `absorb`'s entry state: the runtime at `σ`; the direction flag clear (it calls `memcpy` and the Keccak
code); RSP `8` modulo `16` (System V; `OnceLock::initialize` needs it); the builder in state `st` at RDI, its
328 bytes data memory, its flags the blocks `done`, its leaf hasher one `new` builds
(`LeafOk`), its buffers live heap blocks of the sizes `builderRegions` gives; `first_leaf` in RSI, at most the
leaf count (`absorb` checks `first_leaf + n ≤ num_leaves` with a wrapping add); the rows' words `xs` at RDX,
RCX, below `2^63` bytes (a slice's bound, `isize::MAX`); the tables of `absorbTables` in place; the `call_mut`
slot of the vtable `OnceLock::initialize` hands to `Once::call` holding its closure (`ClaimOnceVtableAt`). The
builder's regions, the rows, the tables and the slot are apart, off the stack, none of the runtime's and apart
from its GOT slots (`Regions`), which `memcpy` and `memset` are called through. The GOT slot of `__errno_location`,
which `Once::call` loads, is in place (`OnceErrnoOk`, the `Once` word at the builder's `304`) and none of the
runtime's. -/
def AbsorbPre [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m : MachineData) : Prop :=
  let rs := (reg m .rdx, 8 * xs.length) :: builderRegions (reg m .rdi) np up ups fp st
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    BuilderAt m.dmem (reg m .rdi) lanes st np up ups fp ∧ Mapped m.dmem (reg m .rdi) builderBytes ∧
    FlagsAt m.dmem st fp done ∧ LeafOk st.leaves ∧
    (∀ r ∈ (builderRegions (reg m .rdi) np up ups fp st).tail, 0 < r.2 → r ∈ σ.live) ∧
    (reg m .rsi).toNat = first ∧ first ≤ st.numLeaves ∧ (reg m .rcx).toNat = xs.length ∧
    KsAt m.dmem (reg m .rdx) xs ∧
    8 * xs.length < 2 ^ 63 ∧
    ProverAsm.Statement.TablesAt m S absorbTables ∧ ClaimOnceVtableAt m.dmem ∧
    Regions σ m S (rs ++ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) ∧
    OnceErrnoOk S m (off (reg m .rdi) 304) ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i)

/-- `absorb`'s return: the builder in the state of the model's `absorb` of the rows, its flags initialized in a
fresh heap block if they were not, the block's flag set (its rows' count `n` the block size, it is block
`first / n`); the direction flag clear; memory changed only in the builder's regions, the new flags, the
runtime's memory and the stack, and in the builder only in the slots of the nodes the model holds, the
counters, the `OnceLock` and the block's flag (`BuilderWrites`); the builder's regions written, not given to
the runtime (`NoGift`); one flag per block, `num_leaves / n`; every node written before still written
(`Grows`), so a slot `absorb` leaves holds its node. -/
def AbsorbPost [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m m' : MachineData) : Prop :=
  let rows := rowsOf st.leaves.rowBytes xs
  let st' := st.absorb keccakF1600 first rows
  ∃ σ' fp', RtPost rt S σ σ' (InRegions (builderRegions (reg m .rdi) np up ups fp st)) m m' ∧
    NoGift σ σ' m ∧ KeepsLive σ σ' ∧ m'.df = false ∧
    BuilderAt m'.dmem (reg m .rdi) lanes st' np up ups (some fp') ∧
    FlagsAt m'.dmem st' (some fp') (fun g ↦ done g || g == first / rows.length) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ σ.own q ∨ scratch m S q ∨ (m.dmem.get? q).isNone ∨
      BuilderWrites (reg m .rdi) np up ups st' q ∨ InRange (off (reg m .rdi) 288) 24 q ∨
      ∃ f n, fp = some (f, n) ∧ q = off f (first / rows.length)) ∧
    (fp = none → Fresh S σ σ' m m' fp'.1 fp'.2) ∧ (∀ f, fp = some f → fp' = f) ∧
    fp'.2 = st.numLeaves / rows.length ∧ Builder.Grows st st'

/-- **`absorb`'s contract.** -/
def AbsorbSpec [Host] (rt : Runtime) (S lanes : Nat) : Prop :=
  ∀ σ st np up ups fp done first xs, SpecOrStop (Kraken.label! absorbLabel)
    (AbsorbPre rt S lanes σ st np up ups fp done first xs) (AbsorbPost rt S lanes σ st np up ups fp done first xs)

/-! ## `OnceLock<Box<[AtomicBool]>>::initialize` with `Progress::claim`'s closure -/

/-- `OnceLock::<Box<[AtomicBool]>>::initialize::<get_or_init<Progress::claim::{closure#0}>>`, which `absorb`
calls the first time (`claim`'s `get_or_init`). -/
def onceInitLabel : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSINtNtNtCskADBYZwJmSU_4core4sync6atomic6AtomicbEEE10initializeNCINvB2_11get_or_initNCNvMs0_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2V_8Progress5claim0E0zEB2X_"

/-- **The `OnceLock<Box<[AtomicBool]>>` at `q`** (the box's pointer and length, then the `Once` word at `16`):
not initialized (`fp = none`, the word `3`) or holding the `n` flags at `f` (`fp = some (f, n)`, the word `0`).
`BuilderAt`'s last clause, at the builder's `288`. -/
def OnceLockAt (d : DataMem) (q : BitVec 64) (fp : Option (BitVec 64 × Nat)) : Prop :=
  match fp with
  | none => ProverAsm.Runtime.WordAt d (off q 16) 4 3
  | some (f, n) => ProverAsm.Runtime.WordAt d (off q 16) 4 0 ∧ UsizeAt d q f.toNat ∧ UsizeAt d (off q 8) n ∧
      Mapped d f n

/-- `initialize`'s entry state: the runtime at `σ`, the direction flag clear, RSP `8` modulo `16`; the
`OnceLock`'s 24 bytes at RDI as `fp` says (`OnceLockAt`); the `call_mut` slot of the closure's vtable, which
`Once::call` calls through, holding the closure (`ClaimOnceVtableAt`); at RSI the closure's capture, the flags'
count `n > 0`; the three off the stack, apart, none of the runtime's and apart from its GOT slots. The word is `3` or
`0`, never `1` (running): the sequential view of std's `Once::call` (`OnceCallSpec`), whose calls on one `Once`
linearize at the initializer's store of `0`, so a claim racing another thread's finds the flags initialized by
it. -/
def OnceInitPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) (fp : Option (BitVec 64 × Nat))
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    OnceLockAt m.dmem (reg m .rdi) fp ∧ ClaimOnceVtableAt m.dmem ∧
    Regions σ m S [(reg m .rdi, 24), (reg m .rsi, 8), claimOnceSlot] ∧ UsizeAt m.dmem (reg m .rsi) n ∧ 0 < n ∧
    OnceErrnoOk S m (off (reg m .rdi) 16)

/-- `initialize`'s return: the `OnceLock` initialized, with flags `fp'`: if it was not, by the closure (`n`
flags, all clear, in a fresh heap block), else the flags it held; memory changed only in the `OnceLock`, the
runtime's memory and the stack; the runtime owns none of the `OnceLock`; the hole left alone (`HoleKept`). -/
def OnceInitPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) (fp : Option (BitVec 64 × Nat))
    (m m' : MachineData) : Prop :=
  ∃ σ' fp', RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ (∀ x, InRange (reg m .rdi) 24 x → ¬ σ'.own x) ∧
    KeepsLive σ σ' ∧ m'.df = false ∧
    OnceLockAt m'.dmem (reg m .rdi) (some fp') ∧
    (fp = none → fp'.2 = n ∧ (∀ g < n, m'.dmem.get? (off fp'.1 g) = some 0) ∧ Fresh S σ σ' m m' fp'.1 n) ∧
    (∀ f, fp = some f → fp' = f) ∧ HoleKept m m'

/-- **`initialize`'s contract**: from the word `3`, `Once::call` runs the closure (`calloc` of the flags) and
completes the `Once`; from `0`, nothing. A hypothesis of `absorb`'s proof, derived from `OnceCallSpec`, `calloc`'s
contract and the closure's code. -/
def OnceInitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ n fp, SpecOrStop (Kraken.label! onceInitLabel) (OnceInitPre rt S σ n fp) (OnceInitPost rt S σ n fp)

/-! ## `MerkleBuilder::complete(&self, level, first, n)` -/

/-- `complete`'s entry state: the direction flag clear (it calls the Keccak code); the builder in state `st` at
RDI, its 328 bytes data memory, its regions apart and off the stack, its nodes' buffer a `Vec`'s size
(`NodesBound`); `level`, `first`, `n` in RSI, RDX, RCX: an aligned power-of-two group of nodes of a level the
tree keeps, every group `complete` climbs written and the counts it adds into below `2^64` (`CompleteOk`:
`complete`'s safety contract, which `absorb` meets from the units' `Stage`); the tables of `absorbTables` in
place, apart from the builder's regions, and `memcpy`'s GOT slot, which `hash_many_from_state_uninit` reads. -/
def CompletePre [Kraken.Labels] (S lanes : Nat) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (level first n : Nat) (m : MachineData) : Prop :=
  let rs := builderRegions (reg m .rdi) np up ups fp st
  StackOk m S ∧ m.df = false ∧ BuilderAt m.dmem (reg m .rdi) lanes st np up ups fp ∧
    Mapped m.dmem (reg m .rdi) builderBytes ∧ NodesBound st ∧
    (∀ r ∈ rs, OffStack m S r.1 r.2) ∧ rs.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    (reg m .rsi).toNat = level ∧ (reg m .rdx).toNat = first ∧ (reg m .rcx).toNat = n ∧
    st.cut ≤ level ∧ (∃ k, n = 2 ^ k) ∧ first % n = 0 ∧ first + n ≤ st.width level ∧
    Builder.CompleteOk keccakF1600 64 st level first n ∧
    ProverAsm.Statement.TablesAt m S absorbTables ∧ (∀ r ∈ rs, ProverAsm.Statement.ApartTables r.1 r.2 absorbTables) ∧
    GotAt m S rs ["memcpy"]

/-- `complete`'s return: the builder in the state of the model's `complete`, the direction flag clear; memory
changed only in the stack and, in the builder's buffers, the slots of the nodes the model's result holds and
the counters (`BuilderWrites`: not the flags, not an unwritten node). -/
def CompletePost (S lanes : Nat) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (level first n : Nat) (m m' : MachineData) : Prop :=
  BuilderAt m'.dmem (reg m .rdi) lanes (Builder.complete keccakF1600 64 st level first n) np up ups fp ∧
    m'.df = false ∧
    SameOutside m.dmem m'.dmem (fun p ↦ scratch m S p ∨
      BuilderWrites (reg m .rdi) np up ups (Builder.complete keccakF1600 64 st level first n) p) ∧ Saved m m'

/-- **`complete`'s contract.** -/
def CompleteSpec [Host] (S lanes : Nat) : Prop :=
  ∀ st np up ups fp level first n, SpecOrStop (Kraken.label! completeLabel)
    (CompletePre S lanes st np up ups fp level first n) (CompletePost S lanes st np up ups fp level first n)

/-! ## `MerkleBuilder::finish(self) -> CutTree` -/

/-- The nodes of the model's `CutTree` `t` from the cut up, level by level: the flat layout of its buffer. -/
def cutTreeNodes (t : CutTree) : List Digest256 :=
  (List.range (Nat.log2 t.numLeaves + 1 - t.cut)).flatMap fun l ↦
    (List.range (t.numLeaves >>> (t.cut + l))).map fun i ↦ t.node (t.cut + l) i

/-- **The model's `CutTree` `t` at `p`**, its nodes in the buffer at `np`: the nodes from the cut up, in the
flat layout, the cut, the leaf count. -/
def CutTreeModelAt (d : DataMem) (p np : BitVec 64) (t : CutTree) : Prop :=
  VecAt d p np (cutTreeNodes t).length ∧ DigestsAt d np (cutTreeNodes t) ∧ UsizeAt d (off p 24) t.cut ∧
    UsizeAt d (off p 32) t.numLeaves

/-- `finish`'s entry state: the runtime at `σ`; the direction flag clear (it calls `realloc` and `free`); the
result's 40 bytes at RDI; the builder in state `st` at RSI, its 328 bytes data memory, its buffers live heap
blocks of the sizes `builderRegions` gives, which `finish` takes, its flags some blocks done (`FlagsAt`, which
`absorb` keeps). The result and the builder's regions are apart, off the stack, none of the runtime's and apart
from its GOT slots (`Regions`), which `realloc` and `free` are called through. -/
def FinishPre [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ BuilderAt m.dmem (reg m .rsi) lanes st np up ups fp ∧
    Mapped m.dmem (reg m .rsi) builderBytes ∧ Mapped m.dmem (reg m .rdi) cutTreeBytes ∧
    Regions σ m S ((reg m .rdi, cutTreeBytes) :: builderRegions (reg m .rsi) np up ups fp st) ∧
    (∀ r ∈ (builderRegions (reg m .rsi) np up ups fp st).tail, 0 < r.2 → r ∈ σ.live) ∧
    ∃ done, FlagsAt m.dmem st fp done

/-- `finish`'s return: the model's `finish` gives a tree, and the result holds it, its nodes in a live heap
block of at least their bytes, handed out of the runtime's memory, unmapped memory or the builder's nodes'
buffer (`Handed`: `realloc` may reuse it); the caller's other blocks that are not empty stay live, and no
other block is new; the runtime owns none of the result. The builder's blocks it gives back may be gone from
memory (`RtPostRel`). -/
def FinishPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  let rs := builderRegions (reg m .rsi) np up ups fp st
  ∃ σ' t np', st.finish = some t ∧
    RtPostRel rt S σ σ' (fun p ↦ InRange (reg m .rdi) cutTreeBytes p ∨ InRegions rs.tail p) (InRegions rs.tail) m m' ∧
    ProverAsm.Statement.TranscriptTier.NotOwned σ' [(reg m .rdi, cutTreeBytes)] ∧
    CutTreeModelAt m'.dmem (reg m .rdi) np' t ∧
    ∃ n, (np', n) ∈ σ'.live ∧ 32 * (cutTreeNodes t).length ≤ n ∧
      Handed S σ σ' (InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1))) m m' np' n ∧
      (∀ b ∈ σ.live, 0 < b.2 → b ∉ rs.tail → b ∈ σ'.live) ∧ ∀ b ∈ σ'.live, b ∈ σ.live ∨ b = (np', n)

/-- **`finish`'s contract.** -/
def FinishSpec [Host] (rt : Runtime) (S lanes : Nat) : Prop :=
  ∀ σ st np up ups fp, SpecOrStop (Kraken.label! finishLabel)
    (FinishPre rt S lanes σ st np up ups fp) (FinishPost rt S σ st np up ups fp)

/-- The stacks of the builder's entry points. -/
structure Frames where
  rt : Nat
  new : Nat
  absorb : Nat
  complete : Nat
  finish : Nat

/-- **The x86-64 contracts of the Merkle builder**, on any host placing the pinned functions (`placed`) and under
the runtime's contracts (and, for `new`, `keccak_f`'s), with the tier's batch width `lanes`. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) (lanes : Nat) : Prop where
  new : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → ProverAsm.Statement.Keccak.KeccakFSpec →
    NewSpec rt F.new lanes
  absorb : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → AbsorbSpec rt F.absorb lanes
  complete : ∀ [Host], placed → CompleteSpec F.complete lanes
  finish : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → FinishSpec rt F.finish lanes

end ProverAsm.Contract.Commit.Merkle

end
