module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Sim
public import ProverAsm.Contract.Commit.Merkle

/-!
# The Merkle builder in memory

The C5 site's machine instance: where `MerkleBuilder`'s nodes, counters and claim flags are in data
memory, the site's `Same`, how memory represents the model's builder, the sink's job (`merkleJob`:
its invariant, its blocks done and fitting) and the reading of memory (`merkleView`) that
`DrainPost.ofLinearizable` takes.

The layout is the pinned `x86v3clmul` assembly's (`formal/Bridge/rustc_prover/`), from
`MerkleBuilder::new`, which stores the builder at RDI, and `MerkleBuilder::{absorb, complete}`,
which read it:

- The leaf hasher at `0..224` (`LeafHasher::row_bytes` at `+8`); `Nodes::tree`, a `Vec`, at `+224`;
  `Nodes::base` (the tree's first node) at `+248`, `Nodes::num_leaves` at `+256`, `Nodes::cut` at
  `+264` (`MerkleAt`, `BuilderAt`'s header).
- `Progress::units` (a boxed slice of boxed slices of `AtomicUsize`) at `+272` (pointer) and `+280`
  (length); level `j`'s slice at `units + 16·j` (pointer, then length), unit `u`'s counter the word at
  `8·u` in it (`lock xadd` in `complete`).
- `Progress::blocks`, a `OnceLock<Box<[AtomicBool]>>`: the flags' pointer at `+288`, their count at
  `+296`, the `Once` state at `+304` (`0` complete); `Progress::num_leaves` at `+312`, the cut as a
  word at `+320`. `absorb` claims block `first / n` by `xchgb` on its flag, after `get_or_init`
  allocates the flags (`calloc`) on the first claim: inside the dispatch, at an address that depends
  on the order of the claims.
- Node `i` of level `j ≥ cut`: 32 bytes at `base + 32·((2N >> cut) - (2N >> j) + i)` (`nodeAddr`), a
  digest's four lanes little-endian (`digestBytes`); the levels below the cut are a stack scratch of
  the absorbing task. `lanes()` is the tier's constant `4`, not a field.

**The site's `Same`** (`MerkleSame p Arena Free`): a renaming of the flags' block. Two memories are
the same outside `Arena` (the memory the allocator may hand out during the dispatch), `Free` (the
workers' scratches) and the flags' pointer at `+288`; the builder's bytes are the same but for that
pointer, which is mapped in both; and the flags' blocks correspond byte by byte when the `Once` is
complete. It is an equivalence (`MerkleSame.refl`, `.symm`, `.trans`).

**The sink's job** (`merkleJob`): `Done d f` that block `f`'s flag is set, `Fits k f words d` the
checks `absorb` makes before claiming (aligned, inside the tree, of the blocks' size, whole leaf groups
of a cut tree), `Inv` the builder's layout (`MerkleAt`), its own memory and the tables it reads mapped
and apart from `Arena`, `Free` and the flags' pointer, the tables' bytes, and the builder's regions
and the tables pairwise apart: `AbsorbPre`'s memory part but for the `OnceLock` and the flags, which
the claims write (they come from the representation, `MerkleFlagsOk` and `MerkleFlagsAt`).
`MerkleSame` keeps `Inv` (`merkle_invSame`) and the readiness of the transform's claims
(`merkle_readySame`); writes off the bytes `Inv` reads keep it (`merkle_invFrame`).

`RepMem d0 d st` (memory `d` represents the builder `st`, `d0` the memory at the dispatch's start):
each byte of a node from the cut up is its digest's where the model wrote it and `d0`'s where not;
each byte of a unit's counter is the model's count's. `RepL` adds the rest of memory, a function `Out`
of the tasks' places outside the builder, `Arena`, `Free` and the flags' pointer, the flags' bytes a
function `OutFlags` of the places, and the claims' own states representing the places (`Loc`): the
representation that `Ctx.SimulatesL` asks of each machine step, which the deep pass's machine proof
gives. Memories that represent one configuration are `MerkleSame` (`merkleSame_of_rep`), and
`merkleView` is the same on `MerkleSame` memories, so it meets `ofLinearizable`'s `habs` and `hord`
(`merkle_obligations`); `merkleAbs_node` reads a written node's digest.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Commit (UsizeAt VecAt)

@[expose] public section

/-- The offsets in `MerkleBuilder` of `Nodes::base`, `Nodes::num_leaves`, `Nodes::cut` and
`Progress::units`. -/
def mbBase : Nat := 248
def mbNumLeaves : Nat := 256
def mbCut : Nat := 264
def mbUnits : Nat := 272

/-- `UNIT`: the nodes one unit's counter counts at most. -/
def unitSize : Nat := 1024

/-- The nodes the buffer holds, from the cut up: `(2N >> cut) - 1`. -/
def nodesLen (N cut : Nat) : Nat := (2 * N) >>> cut - 1

/-- Level `j`'s counters: `ceil((N >> j) / UNIT)`. -/
def unitsOf (N j : Nat) : Nat := (N >>> j + unitSize - 1) / unitSize

/-- **The builder's layout at `p`** (`BuilderAt`'s header, `MerkleBuilder::new`'s stores): `N = 2^h`
leaves, the cut at most `log2 N`, the leaf hasher `lh`; `Nodes::tree`, a `Vec` of `nodesLen N cut`
nodes in the buffer `base`, and `base` again; the leaf count and the cut, twice; the units' slices at
`units`, `log2 N + 1` of them, level `j`'s counters from `uptr j`, `unitsOf N j` of them. -/
structure MerkleAt (d : DataMem) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (lh : LeafHasher) : Prop where
  pow : ∃ h, N = 2 ^ h ∧ h ≤ 62
  cut_le : cut ≤ Nat.log2 N
  leaves : ProverAsm.Contract.Commit.Merkle.LeafHasherAt d p lh
  vec : VecAt d (p + BitVec.ofNat 64 224) base (nodesLen N cut)
  baseAt : UsizeAt d (p + BitVec.ofNat 64 mbBase) base.toNat
  numLeaves : UsizeAt d (p + BitVec.ofNat 64 mbNumLeaves) N
  cutAt : UsizeAt d (p + BitVec.ofNat 64 mbCut) cut
  progLeaves : UsizeAt d (p + BitVec.ofNat 64 312) N
  progCut : UsizeAt d (p + BitVec.ofNat 64 320) cut
  unitsAt : UsizeAt d (p + BitVec.ofNat 64 mbUnits) units.toNat
  unitsLen : UsizeAt d (p + BitVec.ofNat 64 280) (Nat.log2 N + 1)
  levels : ∀ j ≤ Nat.log2 N, UsizeAt d (units + BitVec.ofNat 64 (16 * j)) (uptr j).toNat ∧
    UsizeAt d (units + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) (unitsOf N j)

/-- Node `i` of level `j`, from the cut up: `Nodes::level_mut`'s address. -/
def nodeAddr (base : BitVec 64) (N cut j i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (32 * ((2 * N) >>> cut - (2 * N) >>> j + i))

/-- Unit `u`'s counter of level `j`. -/
def unitAddr (uptr : Nat → BitVec 64) (j u : Nat) : BitVec 64 := uptr j + BitVec.ofNat 64 (8 * u)

/-- A digest's 32 bytes: its four lanes, little-endian. -/
def digestBytes (v : Digest256) : List UInt8 :=
  (List.range 32).map fun k ↦ UInt8.ofNat ((v.getD (k / 8) 0).toNat / 256 ^ (k % 8))

/-- A node of the tree that memory holds: from the cut up, inside its level. -/
def InTree (N cut j i : Nat) : Prop := cut ≤ j ∧ j ≤ Nat.log2 N ∧ i < N >>> j

instance (N cut j i : Nat) : Decidable (InTree N cut j i) := inferInstanceAs (Decidable (_ ∧ _))

/-- A counter that memory holds: unit `u` of level `j`. -/
def InUnits (N j u : Nat) : Prop := j ≤ Nat.log2 N ∧ u < (N >>> j + unitSize - 1) / unitSize

instance (N j u : Nat) : Decidable (InUnits N j u) := inferInstanceAs (Decidable (_ ∧ _))

/-- The builder's nodes and counters in memory. -/
def InBuilder (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (p : BitVec 64) : Prop :=
  (∃ j i, InTree N cut j i ∧ InRange (nodeAddr base N cut j i) 32 p) ∨
    ∃ j u, InUnits N j u ∧ InRange (unitAddr uptr j u) 8 p

/-! ## Addresses -/

/-- The `n` bytes from `a` hold the byte at offset `(q - a)` of `q`. -/
theorem eq_add_of_inRange {a q : BitVec 64} {n : Nat} (_ : InRange a n q) :
    q = a + BitVec.ofNat 64 (q - a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem add_ofNat_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A word's bytes equal in two memories: the word reads the same. -/
theorem wordAt_congr {a b : DataMem} {x : BitVec 64} {n v : Nat}
    (h : ∀ i < n, a.get? (x + BitVec.ofNat 64 i) = b.get? (x + BitVec.ofNat 64 i))
    (hw : WordAt a x n v) : WordAt b x n v :=
  ⟨fun i hi ↦ by rw [← h i hi]; exact hw.1 i hi, (wordOf_congr fun i hi ↦ (h i hi).symm).trans hw.2⟩

/-! ## The builder's header -/

/-- The offsets in `MerkleBuilder` of the leaf hasher's row bytes, the claim flags' pointer and
count, their `Once` state, `Progress::num_leaves` and the cut as a word; the builder's size. -/
def mbRowBytes : Nat := 8
def mbFlagsPtr : Nat := 288
def mbFlagsLen : Nat := 296
def mbOnce : Nat := 304
def mbProgLeaves : Nat := 312
def mbProgCut : Nat := 320
def mbBytes : Nat := 328

/-- The flags' pointer, the one word of the builder that names a block the dispatch allocates. -/
def PtrWord (p q : BitVec 64) : Prop := InRange (p + BitVec.ofNat 64 mbFlagsPtr) 8 q

/-- The claim flags' address and count. -/
def flagsPtr (p : BitVec 64) (d : DataMem) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (p + BitVec.ofNat 64 mbFlagsPtr) 8)

def flagsLen (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbFlagsLen) 8

/-- The flags' `Once` is complete: the flags are allocated. -/
def OnceDone (p : BitVec 64) (d : DataMem) : Prop := wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 0

/-- Byte `i < 328` of the builder is in the flags' pointer exactly when `288 ≤ i < 296`. -/
theorem ptrWord_hdr (p : BitVec 64) {i : Nat} (hi : i < mbBytes) :
    PtrWord p (p + BitVec.ofNat 64 i) ↔ mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8 := by
  simp only [PtrWord, InRange, mbFlagsPtr, mbBytes] at hi ⊢
  have hp := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The site's `Same` -/

/-- **The site's `Same`**: a renaming of the claim flags' block. The same bytes outside `Arena`,
`Free` and the flags' pointer; the builder's bytes the same but for that pointer, which is mapped in
both; the flags' blocks the same byte by byte once allocated. -/
structure MerkleSame (p : BitVec 64) (Arena Free : BitVec 64 → Prop) (a b : DataMem) : Prop where
  outside : ∀ q, ¬ Arena q → ¬ Free q → ¬ PtrWord p q → a.get? q = b.get? q
  header : ∀ i < mbBytes, ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8) →
    a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i)
  ptrMapped : ∀ i < 8, (a.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome =
    (b.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome
  flags : OnceDone p a → ∀ i < flagsLen p a,
    a.get? (flagsPtr p a + BitVec.ofNat 64 i) = b.get? (flagsPtr p b + BitVec.ofNat 64 i)

variable {p : BitVec 64} {Arena Free : BitVec 64 → Prop}

/-- A word of the builder outside the flags' pointer reads the same. -/
theorem MerkleSame.word {a b : DataMem} (h : MerkleSame p Arena Free a b) {o n : Nat}
    (ho : o + n ≤ mbBytes) (hp : o + n ≤ mbFlagsPtr ∨ mbFlagsPtr + 8 ≤ o) :
    wordOf a (p + BitVec.ofNat 64 o) n = wordOf b (p + BitVec.ofNat 64 o) n :=
  wordOf_congr fun i hi ↦ by
    rw [add_ofNat_add]
    exact h.header (o + i) (by omega) (by simp only [mbFlagsPtr] at hp ⊢; omega)

theorem MerkleSame.once_iff {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    OnceDone p a ↔ OnceDone p b := by
  simp only [OnceDone]
  rw [h.word (o := mbOnce) (n := 4) (by decide) (.inr (by decide))]

theorem MerkleSame.len_eq {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    flagsLen p a = flagsLen p b :=
  h.word (o := mbFlagsLen) (n := 8) (by decide) (.inr (by decide))

theorem MerkleSame.refl (d : DataMem) : MerkleSame p Arena Free d d :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem MerkleSame.symm {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    MerkleSame p Arena Free b a :=
  ⟨fun q h1 h2 h3 ↦ (h.outside q h1 h2 h3).symm, fun i hi hp ↦ (h.header i hi hp).symm,
    fun i hi ↦ (h.ptrMapped i hi).symm, fun ho i hi ↦
      (h.flags (h.once_iff.mpr ho) i (by rw [h.len_eq]; exact hi)).symm⟩

theorem MerkleSame.trans {a b c : DataMem} (h : MerkleSame p Arena Free a b)
    (h' : MerkleSame p Arena Free b c) : MerkleSame p Arena Free a c :=
  ⟨fun q h1 h2 h3 ↦ (h.outside q h1 h2 h3).trans (h'.outside q h1 h2 h3),
    fun i hi hp ↦ (h.header i hi hp).trans (h'.header i hi hp),
    fun i hi ↦ (h.ptrMapped i hi).trans (h'.ptrMapped i hi), fun ho i hi ↦
      (h.flags ho i hi).trans (h'.flags (h.once_iff.mp ho) i (by rw [← h.len_eq]; exact hi))⟩

/-! ## The sink's job -/

/-- `Progress::num_leaves`, the cut and the rows' bytes, as the builder holds them. -/
def mbLeaves (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbProgLeaves) 8
def mbCutW (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbProgCut) 8
def mbRows (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbRowBytes) 8

/-- The flag of the block from leaf `f`: `f / n`, `n` the blocks' size. -/
def flagIndex (p : BitVec 64) (d : DataMem) (f : Nat) : Nat := f / (mbLeaves p d / flagsLen p d)

/-- **Block `f` is done**: the flags are allocated and its flag is set. -/
def MerkleDone (p : BitVec 64) (d : DataMem) (f : Nat) : Prop :=
  OnceDone p d ∧ flagIndex p d f < flagsLen p d ∧
    (d.get? (flagsPtr p d + BitVec.ofNat 64 (flagIndex p d f))).getD 0 ≠ 0

/-- **A block of `2^k` rows from `f`, `words` words, fits**: the checks `absorb` makes before it
claims the block (`absorb_bytes`, `Progress::claim`): whole rows, aligned, inside the tree, of the
blocks' size once the flags are allocated, whole leaf groups of a cut tree. -/
def MerkleFits (p : BitVec 64) (k f words : Nat) (d : DataMem) : Prop :=
  8 * words = 2 ^ k * mbRows p d ∧ 2 ^ k ∣ f ∧ f + 2 ^ k ≤ mbLeaves p d ∧
    (OnceDone p d → flagsLen p d = mbLeaves p d / 2 ^ k) ∧ (mbCutW p d ≠ 0 → mbCutW p d ≤ k)

/-- A byte of the builder's header that `MerkleAt` reads: outside the `OnceLock` (`288..312`). -/
def HdrRead (p q : BitVec 64) : Prop :=
  ∃ i < mbBytes, ¬ (mbFlagsPtr ≤ i ∧ i < mbOnce + 8) ∧ q = p + BitVec.ofNat 64 i

/-- The bytes whose values the sink's invariant reads: the header outside the `OnceLock`, the units'
slices (pointer and length) and the tables `tabs` (address, bytes). -/
def MerkleRead (p units : BitVec 64) (N : Nat) (tabs : List (BitVec 64 × List UInt8))
    (q : BitVec 64) : Prop :=
  HdrRead p q ∨ (∃ j ≤ Nat.log2 N, InRange (units + BitVec.ofNat 64 (16 * j)) 16 q) ∨
    ∃ t ∈ tabs, InRange t.1 t.2.length q

/-- The builder's own memory: its header but the flags' pointer, its units' slices, its nodes'
buffer, its nodes and counters, and the tables `tabs`. -/
def MerkleOwn (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (tabs : List (BitVec 64 × List UInt8)) (q : BitVec 64) : Prop :=
  (InRange p mbBytes q ∧ ¬ PtrWord p q) ∨
    (∃ j ≤ Nat.log2 N, InRange (units + BitVec.ofNat 64 (16 * j)) 16 q) ∨
    InRange base (32 * nodesLen N cut) q ∨ InBuilder base uptr N cut q ∨
    ∃ t ∈ tabs, InRange t.1 t.2.length q

/-- The builder's regions and the tables (`builderRegions` without the flags, `tableRegions`): the
header, the nodes' buffer, the units' slices and each level's counters. -/
def merkleRegions (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (tabs : List (BitVec 64 × List UInt8)) : List (BitVec 64 × Nat) :=
  (p, mbBytes) :: (base, 32 * nodesLen N cut) :: (units, 16 * (Nat.log2 N + 1)) ::
    ((List.range (Nat.log2 N + 1)).map fun j ↦ (uptr j, 8 * unitsOf N j)) ++
    tabs.map fun t ↦ (t.1, t.2.length)

/-- **The sink's invariant**: the builder's own memory mapped and apart from `Arena`, `Free` and the
flags' pointer; the builder's layout (`MerkleAt`, the leaf hasher `lh`); the flags' pointer mapped;
the tables' bytes; the builder's regions and the tables not wrapping around and pairwise apart. -/
def MerkleInv (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (d : DataMem) : Prop :=
  (∀ q, MerkleOwn p base units uptr N cut tabs q →
      ¬ Arena q ∧ ¬ Free q ∧ ¬ PtrWord p q ∧ (d.get? q).isSome) ∧
    MerkleAt d p base units uptr N cut lh ∧
    (∀ i < 8, (d.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome) ∧
    (∀ t ∈ tabs, BytesAt d t.1 t.2) ∧
    (∀ r ∈ merkleRegions p base units uptr N cut tabs, NoWrap r.1 r.2) ∧
    (merkleRegions p base units uptr N cut tabs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- **The Merkle sink's job**, its effect `eff` the absorb's (the deep pass's machine proof gives
it), its `Same` the renaming of the flags' block. -/
def merkleJob (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop)
    (eff : Nat → List K → DataMem → DataMem) : SinkJob :=
  ⟨MerkleInv p base units uptr N cut lh tabs Arena Free, MerkleDone p,
    fun k f words d ↦ MerkleFits p k f words d, eff, MerkleSame p Arena Free⟩

theorem MerkleSame.leaves_eq {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    mbLeaves p a = mbLeaves p b := h.word (by decide) (.inr (by decide))

theorem MerkleSame.cut_eq {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    mbCutW p a = mbCutW p b := h.word (by decide) (.inr (by decide))

theorem MerkleSame.rows_eq {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    mbRows p a = mbRows p b := h.word (by decide) (.inl (by decide))

theorem MerkleSame.done_iff {a b : DataMem} (h : MerkleSame p Arena Free a b) (f : Nat) :
    MerkleDone p a f ↔ MerkleDone p b f := by
  have hi : flagIndex p a f = flagIndex p b f := by
    simp only [flagIndex]; rw [h.leaves_eq, h.len_eq]
  simp only [MerkleDone]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h.once_iff.mp h1, by rw [← hi, ← h.len_eq]; exact h2, ?_⟩
    rw [← hi, ← h.flags h1 _ h2]; exact h3
  · rintro ⟨h1, h2, h3⟩
    have h1' := h.once_iff.mpr h1
    have h2' : flagIndex p a f < flagsLen p a := by rw [hi, h.len_eq]; exact h2
    refine ⟨h1', h2', ?_⟩
    rw [h.flags h1' _ h2', hi]; exact h3

theorem MerkleSame.fits_iff {a b : DataMem} (h : MerkleSame p Arena Free a b) (k f words : Nat) :
    MerkleFits p k f words a ↔ MerkleFits p k f words b := by
  simp only [MerkleFits, h.rows_eq, h.leaves_eq, h.cut_eq, h.len_eq, h.once_iff]

/-- **The renaming keeps the readiness of the transform's claims** (`TransformArgs.claimReady`):
each block of the claim not done and fitting. -/
theorem merkle_readySame (base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (lh : LeafHasher) (tabs : List (BitVec 64 × List UInt8))
    (eff : Nat → List K → DataMem → DataMem) (a : TransformArgs) (k : Nat) :
    ReadySame (MerkleSame p Arena Free)
      (a.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free eff) k) := by
  intro c d d' h hr i h1 h2
  obtain ⟨hd, hf⟩ := hr i h1 h2
  exact ⟨fun h' ↦ hd ((h.done_iff _).mpr h'), (h.fits_iff _ _ _).mp hf⟩

/-! ### The invariant reads only `MerkleRead` -/

theorem bytesAt_congr {a b : DataMem} {x : BitVec 64} {bs : List UInt8}
    (h : ∀ i < bs.length, a.get? (x + BitVec.ofNat 64 i) = b.get? (x + BitVec.ofNat 64 i))
    (hb : BytesAt a x bs) : BytesAt b x bs :=
  fun i hi ↦ by rw [← h i hi]; exact hb i hi

theorem usizeAt_congr {a b : DataMem} {x : BitVec 64} {n : Nat}
    (h : ∀ i < 8, a.get? (x + BitVec.ofNat 64 i) = b.get? (x + BitVec.ofNat 64 i))
    (hu : UsizeAt a x n) : UsizeAt b x n :=
  ⟨hu.1, bytesAt_congr (fun i hi ↦ h i (by simpa [wordBytes] using hi)) hu.2⟩

theorem length_flatMap_wordBytes : ∀ l : List UInt64, (l.flatMap wordBytes).length = 8 * l.length
  | [] => rfl
  | w :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_wordBytes l]
    simp only [wordBytes, List.length_map, List.length_range, List.length_cons]
    omega

theorem stateBytes_length (s : KeccakState) :
    (ProverAsm.Contract.Commit.Merkle.stateBytes s).length = 200 := by
  rw [ProverAsm.Contract.Commit.Merkle.stateBytes, length_flatMap_wordBytes, Vector.length_toList]

/-- A leaf hasher's bytes equal in two memories: it is the same leaf hasher. -/
theorem leafHasherAt_congr {a b : DataMem} {x : BitVec 64} {lh : LeafHasher}
    (h : ∀ i < 224, a.get? (x + BitVec.ofNat 64 i) = b.get? (x + BitVec.ofNat 64 i))
    (ha : ProverAsm.Contract.Commit.Merkle.LeafHasherAt a x lh) :
    ProverAsm.Contract.Commit.Merkle.LeafHasherAt b x lh := by
  have hu : ∀ o, o + 8 ≤ 224 → ∀ {n}, UsizeAt a (x + BitVec.ofNat 64 o) n →
      UsizeAt b (x + BitVec.ofNat 64 o) n :=
    fun o ho _ ↦ usizeAt_congr fun i hi ↦ by rw [add_ofNat_add]; exact h _ (by omega)
  have hs : ∀ o, o + 200 ≤ 224 → ∀ s, BytesAt a (x + BitVec.ofNat 64 o)
      (ProverAsm.Contract.Commit.Merkle.stateBytes s) →
      BytesAt b (x + BitVec.ofNat 64 o) (ProverAsm.Contract.Commit.Merkle.stateBytes s) :=
    fun o ho s ↦ bytesAt_congr fun i hi ↦ by
      rw [stateBytes_length] at hi; rw [add_ofNat_add]; exact h _ (by omega)
  have h0 : ∀ {n}, UsizeAt a x n → UsizeAt b x n :=
    fun hx ↦ usizeAt_congr (fun i hi ↦ h i (by omega)) hx
  dsimp only [ProverAsm.Contract.Commit.Merkle.LeafHasherAt] at ha ⊢
  obtain ⟨h1, h2⟩ := ha
  refine ⟨hu 8 (by decide) h1, ?_⟩
  by_cases hc : lh.image = lh.rowBytes
  · simp only [hc, ↓reduceIte] at h2 ⊢
    exact ⟨h0 h2.1, hs 16 (by decide) _ h2.2⟩
  · simp only [hc, ↓reduceIte] at h2 ⊢
    exact ⟨h0 h2.1, hu 16 (by decide) h2.2.1, hs 24 (by decide) _ h2.2.2⟩

/-- **The builder's layout reads only `MerkleRead`**: memories equal there hold the same layout. -/
theorem MerkleAt.congr {a b : DataMem} {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)}
    (h : ∀ q, MerkleRead p units N tabs q → a.get? q = b.get? q)
    (ha : MerkleAt a p base units uptr N cut lh) : MerkleAt b p base units uptr N cut lh := by
  have hread : ∀ i, i < mbBytes → ¬ (mbFlagsPtr ≤ i ∧ i < mbOnce + 8) →
      a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i) :=
    fun i hi hn ↦ h _ (.inl ⟨i, hi, hn, rfl⟩)
  have hh : ∀ o, o + 8 ≤ 288 ∨ (312 ≤ o ∧ o + 8 ≤ 328) → ∀ {n},
      UsizeAt a (p + BitVec.ofNat 64 o) n → UsizeAt b (p + BitVec.ofNat 64 o) n :=
    fun o ho _ ↦ usizeAt_congr fun i hi ↦ by
      rw [add_ofNat_add]
      exact hread (o + i) (by unfold mbBytes; omega) (by unfold mbFlagsPtr mbOnce; omega)
  have hw0 : ∀ j ≤ Nat.log2 N, ∀ {n}, UsizeAt a (units + BitVec.ofNat 64 (16 * j)) n →
      UsizeAt b (units + BitVec.ofNat 64 (16 * j)) n :=
    fun j hj _ ↦ usizeAt_congr fun i hi ↦ h _ (.inr (.inl ⟨j, hj, inRange_add (by omega)⟩))
  have hw8 : ∀ j ≤ Nat.log2 N, ∀ {n},
      UsizeAt a (units + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) n →
      UsizeAt b (units + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) n :=
    fun j hj _ ↦ usizeAt_congr fun i hi ↦ by
      rw [add_ofNat_add]
      exact h _ (.inr (.inl ⟨j, hj, inRange_add (by omega)⟩))
  have hvec : VecAt b (p + BitVec.ofNat 64 224) base (nodesLen N cut) := by
    obtain ⟨cap, h1, h2, h3, rest⟩ := ha.vec
    simp only [ProverAsm.Statement.Commit.off, add_ofNat_add] at h2 h3
    refine ⟨cap, hh _ (by decide) h1, ?_, ?_, rest⟩
    · simp only [ProverAsm.Statement.Commit.off, add_ofNat_add]; exact hh _ (by decide) h2
    · simp only [ProverAsm.Statement.Commit.off, add_ofNat_add]; exact hh _ (by decide) h3
  exact ⟨ha.pow, ha.cut_le,
    leafHasherAt_congr (fun i hi ↦ hread i (by unfold mbBytes; omega)
      (by unfold mbFlagsPtr mbOnce; omega)) ha.leaves, hvec,
    hh _ (by decide) ha.baseAt, hh _ (by decide) ha.numLeaves, hh _ (by decide) ha.cutAt,
    hh _ (by decide) ha.progLeaves, hh _ (by decide) ha.progCut, hh _ (by decide) ha.unitsAt,
    hh _ (by decide) ha.unitsLen,
    fun j hj ↦ ⟨hw0 j hj (ha.levels j hj).1, hw8 j hj (ha.levels j hj).2⟩⟩

/-- The bytes the invariant reads are the builder's own. -/
theorem merkleRead_own {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {tabs : List (BitVec 64 × List UInt8)} {q : BitVec 64} (hq : MerkleRead p units N tabs q) :
    MerkleOwn p base units uptr N cut tabs q := by
  rcases hq with ⟨i, hi, hn, rfl⟩ | hl | ht
  · refine .inl ⟨inRange_add hi, fun hp ↦ hn ?_⟩
    have := (ptrWord_hdr p hi).mp hp
    unfold mbOnce; unfold mbFlagsPtr at this ⊢; omega
  · exact .inr (.inl hl)
  · exact .inr (.inr (.inr (.inr ht)))

/-- The builder's own bytes read the same. -/
theorem MerkleSame.own {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {a b : DataMem} (h : MerkleSame p Arena Free a b)
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free a) {q : BitVec 64}
    (hq : MerkleOwn p base units uptr N cut tabs q) : a.get? q = b.get? q := by
  obtain ⟨h1, h2, h3, -⟩ := hi.1 q hq
  exact h.outside q h1 h2 h3

/-- **The renaming keeps the sink's invariant.** -/
theorem merkle_invSame (base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (lh : LeafHasher) (tabs : List (BitVec 64 × List UInt8)) :
    InvSame (MerkleSame p Arena Free) (MerkleInv p base units uptr N cut lh tabs Arena Free) := by
  intro a b h hi
  have hagree : ∀ q, MerkleOwn p base units uptr N cut tabs q → a.get? q = b.get? q :=
    fun _ hq ↦ h.own hi hq
  obtain ⟨hown, hat, hptr, htab, hnw, hap⟩ := hi
  refine ⟨fun q hq ↦ ?_, hat.congr fun q hq ↦ hagree q (merkleRead_own hq),
    fun i hi' ↦ by rw [← h.ptrMapped i hi']; exact hptr i hi',
    fun t ht ↦ bytesAt_congr (fun i hi' ↦ hagree _ (.inr (.inr (.inr (.inr ⟨t, ht, inRange_add hi'⟩)))))
      (htab t ht), hnw, hap⟩
  obtain ⟨h1, h2, h3, h4⟩ := hown q hq
  exact ⟨h1, h2, h3, by rw [← hagree q hq]; exact h4⟩

/-- **The claims' writes keep the sink's invariant** (`InvFrame`), when no claim writes a byte the
invariant reads (`MerkleRead`: the header outside the `OnceLock`, the units' slices, the tables): a
claim may write the nodes, the counters, the `OnceLock`, `Arena` and `Free`. -/
theorem merkle_invFrame (base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (lh : LeafHasher) (tabs : List (BitVec 64 × List UInt8)) {W : Claim → BitVec 64 → Prop}
    (hW : ∀ c q, W c q → ¬ MerkleRead p units N tabs q) :
    InvFrame (MerkleInv p base units uptr N cut lh tabs Arena Free) W := by
  intro a b hi hk hs
  have hagree : ∀ q, MerkleRead p units N tabs q → a.get? q = b.get? q := fun q hq ↦
    (hs q fun ⟨c, hc⟩ ↦ hW c q hc hq).symm
  obtain ⟨hown, hat, hptr, htab, hnw, hap⟩ := hi
  refine ⟨fun q hq ↦ ?_, hat.congr hagree, fun i hi' ↦ hk _ (hptr i hi'),
    fun t ht ↦ bytesAt_congr (fun i hi' ↦ hagree _ (.inr (.inr ⟨t, ht, inRange_add hi'⟩))) (htab t ht),
    hnw, hap⟩
  obtain ⟨h1, h2, h3, h4⟩ := hown q hq
  exact ⟨h1, h2, h3, hk q h4⟩

/-- The builder's 328 bytes are mapped. -/
theorem MerkleInv.mapped_hdr {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {d : DataMem}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) : Mapped d p mbBytes := fun i hi' ↦ by
  by_cases hp : mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8
  · have := hi.2.2.1 (i - mbFlagsPtr) (by omega)
    rwa [Nat.add_sub_cancel' hp.1] at this
  · exact (hi.1 _ (.inl ⟨inRange_add hi', fun h ↦ hp ((ptrWord_hdr p hi').mp h)⟩)).2.2.2

/-- The nodes' buffer is mapped. -/
theorem MerkleInv.mapped_nodes {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {d : DataMem}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    Mapped d base (32 * nodesLen N cut) := fun _ hi' ↦
  (hi.1 _ (.inr (.inr (.inl (inRange_add hi'))))).2.2.2

/-! ## Memory represents the builder -/

/-- **Memory represents the builder** of a tree of `N` leaves cut at `cut`: from the cut up each
byte of a node is its digest's where the model wrote it and `d0`'s where not; each byte of a unit's
counter is the model's count's. -/
structure RepMem (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 d : DataMem)
    (st : Builder) : Prop where
  numLeaves_eq : st.numLeaves = N
  cut_eq : st.cut = cut
  nodes_eq : ∀ j i, InTree N cut j i → ∀ k < 32,
    d.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) =
      match st.nodes j i with
      | some v => some ((digestBytes v).getD k 0)
      | none => d0.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k)
  units_eq : ∀ j u, InUnits N j u → ∀ k < 8,
    d.get? (unitAddr uptr j u + BitVec.ofNat 64 k) = some (UInt8.ofNat (st.units j u / 256 ^ k))

/-- Two memories that represent one builder agree on its nodes and counters. -/
theorem RepMem.builder_eq {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 a b : DataMem}
    {st : Builder} (ha : RepMem base uptr N cut d0 a st) (hb : RepMem base uptr N cut d0 b st)
    {q : BitVec 64} (hq : InBuilder base uptr N cut q) : a.get? q = b.get? q := by
  rcases hq with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · rw [eq_add_of_inRange hr, ha.nodes_eq j i hin _ hr, hb.nodes_eq j i hin _ hr]
  · rw [eq_add_of_inRange hr, ha.units_eq j u hin _ hr, hb.units_eq j u hin _ hr]

/-- Memory and the claims' states represent a configuration: memory its builder; every byte outside
the builder, `Arena`, `Free` and the flags' pointer as `Out` of the tasks' places; the flags'
pointer mapped; the flags, once allocated, a block of `Arena` that does not wrap around, their bytes
`OutFlags` of the places; the claims' states its tasks' places (`Loc`); and the configuration one a
run of the absorbs' steps reaches (`Ctx.Run`, which every step keeps): it fixes the builder's lanes,
leaf hasher and written nodes, which memory alone does not. -/
def RepL {L : Type} (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8)
    (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop) (m : DataMem × (Claim → L)) (x : Conf) : Prop :=
  RepMem base uptr N cut d0 m.1 x.1 ∧
    (∀ q, ¬ InBuilder base uptr N cut q → ¬ Arena q → ¬ Free q → ¬ PtrWord p q →
      m.1.get? q = Out x.2 q) ∧
    (∀ i < 8, (m.1.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome) ∧
    (OnceDone p m.1 → NoWrap (flagsPtr p m.1) (flagsLen p m.1) ∧
      (∀ i < flagsLen p m.1, Arena (flagsPtr p m.1 + BitVec.ofNat 64 i)) ∧ ∀ i < flagsLen p m.1,
      m.1.get? (flagsPtr p m.1 + BitVec.ofNat 64 i) = OutFlags x.2 i) ∧
    Loc m.2 x.2 ∧ ∃ B0 C B φ, cx.Run x B0 C B φ

/-- **Memories that represent one configuration are the same for the site**, the builder's header
apart from `Arena` and `Free`. -/
theorem merkleSame_of_rep {L : Type} {cx : Ctx} {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {d0 : DataMem} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
    {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    (hH : ∀ i < mbBytes, ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    {a b : DataMem}
    (h : Ctx.SameConfL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) a b) :
    MerkleSame p Arena Free a b := by
  obtain ⟨la, lb, x, ⟨ha1, ha2, ha3, ha4, -⟩, ⟨hb1, hb2, hb3, hb4, -⟩⟩ := h
  have hout : ∀ q, ¬ Arena q → ¬ Free q → ¬ PtrWord p q → a.get? q = b.get? q := by
    intro q h1 h2 h3
    by_cases hq : InBuilder base uptr N cut q
    · exact ha1.builder_eq hb1 hq
    · rw [ha2 q hq h1 h2 h3, hb2 q hq h1 h2 h3]
  have hhdr : ∀ i < mbBytes, ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8) →
      a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i) := fun i hi hp ↦
    hout _ (hH i hi).1 (hH i hi).2 fun h' ↦ hp ((ptrWord_hdr p hi).mp h')
  have hw : ∀ o n, o + n ≤ mbBytes → (o + n ≤ mbFlagsPtr ∨ mbFlagsPtr + 8 ≤ o) →
      wordOf a (p + BitVec.ofNat 64 o) n = wordOf b (p + BitVec.ofNat 64 o) n :=
    fun o n ho hp ↦ wordOf_congr fun i hi ↦ by
      rw [add_ofNat_add]
      exact hhdr (o + i) (by omega) (by simp only [mbFlagsPtr] at hp ⊢; omega)
  refine ⟨hout, hhdr, fun i hi ↦ by rw [ha3 i hi, hb3 i hi], fun ho i hi ↦ ?_⟩
  have ho' : OnceDone p b := by
    simp only [OnceDone] at ho ⊢; rw [← hw mbOnce 4 (by decide) (.inr (by decide))]; exact ho
  have hl : flagsLen p a = flagsLen p b := hw mbFlagsLen 8 (by decide) (.inr (by decide))
  rw [(ha4 ho).2.2 i hi, (hb4 ho').2.2 i (by rw [← hl]; exact hi)]

/-! ## The site's view -/

/-- The reading of the builder that the site's model sees: the nodes from the cut up and the
counters of a tree of `N` leaves cut at `cut`. -/
def merkleAbs (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d : DataMem) :
    (Nat → Nat → List UInt8) × (Nat → Nat → Nat) :=
  (fun j i ↦ if InTree N cut j i then bytesOf d (nodeAddr base N cut j i) 32 else [],
    fun j u ↦ if InUnits N j u then wordOf d (unitAddr uptr j u) 8 else 0)

/-- **A written node reads as its digest.** -/
theorem merkleAbs_node {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 d : DataMem}
    {st : Builder} (h : RepMem base uptr N cut d0 d st) {j i : Nat} (hin : InTree N cut j i)
    {v : Digest256} (hv : st.nodes j i = some v) :
    (merkleAbs base uptr N cut d).1 j i = digestBytes v := by
  simp only [merkleAbs, ite_eq_left hin, bytesOf]
  refine List.ext_getElem (by simp [digestBytes]) fun k h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.length_map, List.length_range] at h1
  rw [h.nodes_eq j i hin k h1, hv]
  simp [List.getD_eq_getElem?_getD, h2]

open Classical in
/-- The site's view of memory: every byte outside `Arena`, `Free` and the flags' pointer, the
builder's bytes but that pointer, whether its bytes are mapped, and the flags' bytes once allocated.
-/
noncomputable def merkleView (p : BitVec 64) (Arena Free : BitVec 64 → Prop) (d : DataMem) :
    (BitVec 64 → Option UInt8) × List (Option UInt8) × List Bool × List (Option UInt8) :=
  (fun q ↦ if ¬ Arena q ∧ ¬ Free q ∧ ¬ PtrWord p q then d.get? q else none,
    (List.range mbBytes).map (fun i ↦
      if mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8 then none else d.get? (p + BitVec.ofNat 64 i)),
    (List.range 8).map (fun i ↦ (d.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome),
    if OnceDone p d then
      (List.range (flagsLen p d)).map fun i ↦ d.get? (flagsPtr p d + BitVec.ofNat 64 i)
    else [])

open Classical in
/-- **The view is the same on memories the site's `Same` relates.** -/
theorem merkleView_same {a b : DataMem} (h : MerkleSame p Arena Free a b) :
    merkleView p Arena Free a = merkleView p Arena Free b := by
  have h1 : (fun q ↦ if ¬ Arena q ∧ ¬ Free q ∧ ¬ PtrWord p q then a.get? q else none) =
      (fun q ↦ if ¬ Arena q ∧ ¬ Free q ∧ ¬ PtrWord p q then b.get? q else none) := by
    funext q
    by_cases hq : ¬ Arena q ∧ ¬ Free q ∧ ¬ PtrWord p q
    · rw [ite_eq_left hq, ite_eq_left hq]; exact h.outside q hq.1 hq.2.1 hq.2.2
    · rw [ite_eq_right hq, ite_eq_right hq]
  have h2 : (List.range mbBytes).map (fun i ↦
      if mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8 then none else a.get? (p + BitVec.ofNat 64 i)) =
      (List.range mbBytes).map (fun i ↦
      if mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8 then none else b.get? (p + BitVec.ofNat 64 i)) := by
    refine List.map_congr_left fun i hi ↦ ?_
    by_cases hp : mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]; exact h.header i (List.mem_range.mp hi) hp
  have h3 : (List.range 8).map (fun i ↦ (a.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome) =
      (List.range 8).map (fun i ↦ (b.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome) :=
    List.map_congr_left fun i hi ↦ h.ptrMapped i (List.mem_range.mp hi)
  have h4 : (if OnceDone p a then
      (List.range (flagsLen p a)).map fun i ↦ a.get? (flagsPtr p a + BitVec.ofNat 64 i) else []) =
      (if OnceDone p b then
      (List.range (flagsLen p b)).map fun i ↦ b.get? (flagsPtr p b + BitVec.ofNat 64 i) else []) := by
    by_cases ho : OnceDone p a
    · rw [ite_eq_left ho, ite_eq_left (h.once_iff.mp ho), ← h.len_eq]
      exact List.map_congr_left fun i hi ↦ h.flags ho i (List.mem_range.mp hi)
    · rw [ite_eq_right ho, ite_eq_right fun h' ↦ ho (h.once_iff.mpr h')]
  simp only [merkleView]
  rw [h1, h2, h3, h4]

/-- **The view sees only the represented configuration.** -/
theorem merkleView_reads {L : Type} {cx : Ctx} {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {d0 : DataMem} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
    {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    (hH : ∀ i < mbBytes, ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i)) :
    Ctx.ReadsConfL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) (merkleView p Arena Free) :=
  fun _ _ la lb x hx hy ↦ merkleView_same (merkleSame_of_rep hH ⟨la, lb, x, hx, hy⟩)

/-- **A claim holds only its own blocks, never one at its first step** (`held`, a claim's state
holding a task mid-absorb): the property of the claims' states that `SimulatesL`'s side condition
needs. -/
def MerkleHeldOk {L : Type} (first : Nat) (held : L → Nat → Prop)
    (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop) : Prop :=
  ∀ ls pcs, Loc ls pcs → ∀ c t, held (ls c) t →
    t ∈ Ctx.claimBlocks first c ∧ ∀ f rows, pcs t ≠ .start f rows

/-- A claim holds only its own blocks, in memory and claims' states that represent a
configuration. -/
theorem MerkleHeldOk.own {L : Type} {cx : Ctx} {base : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {d0 : DataMem} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
    {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    {first : Nat} {held : L → Nat → Prop} (h : MerkleHeldOk first held Loc) :
    ∀ d ls x, RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x →
      ∀ c t, held (ls c) t → t ∈ Ctx.claimBlocks first c :=
  fun _ _ _ hR c t hh ↦ (h _ _ hR.2.2.2.2.1 c t hh).1

/-- **What the C5 site's machine instance gives the pool's contract**, once each machine step of an
absorb (with the deep task's other writes) on one of its claim's own blocks simulates the model's under
the representation (`hs`, the deep pass's machine proof), the claims holding only their own blocks
(`hheld`) and none at first (`h0`): its claims are linearizable from every memory that, with the claims'
initial states, represents a dispatch's start, up to `MerkleSame` (the renaming of the flags' block);
`merkleView` is the same on memories that relation relates (`DrainPost.ofLinearizable`'s `habs`) and
after the claims of a tiling in any order (its `hord`). -/
theorem merkle_obligations {L : Type} {cx : Ctx} {base : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {d0 : DataMem} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
    {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    {cstep : Claim → Nat → DataMem × L → DataMem × L} {held : L → Nat → Prop} {first : Nat}
    (hH : ∀ i < mbBytes, ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep first)
    (hheld : MerkleHeldOk first held Loc) (l0 : Claim → L) (h0 : ∀ c t, ¬ held (l0 c) t) (T : Nat) :
    let Rep := RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc
    let eff := fun c d ↦ (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1
    Linearizable (Ctx.MPreL cx Rep l0) (MerkleSame p Arena Free) (Ctx.mStepsL cstep first) l0
        eff T ∧
      (∀ a b, MerkleSame p Arena Free a b → merkleView p Arena Free a = merkleView p Arena Free b) ∧
      ∀ c n (cs π : List Claim) d, Tiles T c n cs → π.Perm cs → Ctx.MPreL cx Rep l0 d →
        merkleView p Arena Free (runClaims eff π d) = merkleView p Arena Free (runClaims eff cs d) :=
  ⟨Ctx.linearizable_mono (Ctx.sim_linearizableL hs hheld.own l0 h0 T) fun _ _ h ↦
      merkleSame_of_rep hH h,
    fun _ _ h ↦ merkleView_same h,
    fun _ _ _ _ _ ht hp hd ↦ Ctx.sim_orderL hs hheld.own h0 (merkleView_reads hH) ht hp hd⟩

/-! ## What the instantiation of `SimulatesL` owes

The deep pass's machine proof fixes `Out`, `OutFlags`, `Loc` and `cstep` when it proves
`SimulatesL`. The sink's lemmas over `RepL` (`MerkleSiteRepL.lean`) take two properties of that
choice, which it proves of its definitions. -/

/-- The places of a dispatch's start with the blocks `done` begun (`Ctx.Run.pcs_eq`): done once begun
or past the tree's blocks, else at the first step. -/
def Ctx.pcsOf (cx : Ctx) (done : Nat → Bool) : Nat → AbsorbPc :=
  fun t ↦ if done t = true ∨ cx.G0 ≤ t then .done else .start (t * 2 ^ cx.sh.b) (cx.rows t)

/-- **`Out` reads the places only at `F`**: every byte outside `F` that `RepL` gives as `Out` of the
places is the same for all places. -/
def MerkleOutOk (F : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8) : Prop :=
  ∀ a b q, ¬ F q → Out a q = Out b q

/-- **The flags are the blocks begun**: memory that represents a dispatch's start with the blocks
`done` begun holds, once the flags are allocated (the `Once` word `0`), `n` of them (the count at
`+296`), flag `g` the byte `1` if `done g` and `0` if not; before, the `Once` word `3` and none of the
`n` blocks begun (`pcsOf` does not see `done g` for `g` past the tree's blocks). `MerkleInst.flagsOk`
proves it of the instance, `MerkleInst.flagsOk_witness` that its second branch is not vacuous. -/
def MerkleFlagsOk {L : Type} (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (d0 : DataMem) (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8) (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop)
    (n : Nat) : Prop :=
  ∀ d ls st done, RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done) →
    (OnceDone p d → WordAt d (p + BitVec.ofNat 64 mbOnce) 4 0 ∧
      WordAt d (p + BitVec.ofNat 64 mbFlagsLen) 8 n ∧
      ∀ g < n, d.get? (flagsPtr p d + BitVec.ofNat 64 g) = some (if done g then 1 else 0)) ∧
    (¬ OnceDone p d → WordAt d (p + BitVec.ofNat 64 mbOnce) 4 3 ∧ ∀ g < n, done g = false)

/-- **The flags' block is a block of the dispatch's allocator**: in memory that represents a
dispatch's start, once the flags are allocated, their block is mapped, does not wrap around and lies
inside `Arena`. -/
def MerkleFlagsAt {L : Type} (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (d0 : DataMem) (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8) (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop) :
    Prop :=
  ∀ d ls st done, RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done) →
    OnceDone p d → Mapped d (flagsPtr p d) (flagsLen p d) ∧ NoWrap (flagsPtr p d) (flagsLen p d) ∧
      ∀ i < flagsLen p d, Arena (flagsPtr p d + BitVec.ofNat 64 i)

/-! ## What the instantiation of `SimulatesL` owes

The deep pass's machine proof fixes `Out`, `OutFlags`, `Loc` and `cstep` when it proves
`SimulatesL`. The sink's lemmas over `RepL` (`MerkleSiteRepL.lean`) take two properties of that
choice, which it proves of its definitions. -/

/-- The places of a dispatch's start with the blocks `done` begun (`Ctx.Run.pcs_eq`): done once begun
or past the tree's blocks, else at the first step. -/
def Ctx.pcsOf (cx : Ctx) (done : Nat → Bool) : Nat → AbsorbPc :=
  fun t ↦ if done t = true ∨ cx.G0 ≤ t then .done else .start (t * 2 ^ cx.sh.b) (cx.rows t)

/-- **`Out` reads the places only at `F`**: every byte outside `F` that `RepL` gives as `Out` of the
places is the same for all places. -/
def MerkleOutOk (F : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8) : Prop :=
  ∀ a b q, ¬ F q → Out a q = Out b q

/-- **The flags are the blocks begun**: memory that represents a dispatch's start with the blocks
`done` begun holds, once the flags are allocated (the `Once` word `0`), `n` of them (the count at
`+296`), flag `g` the byte `1` if `done g` and `0` if not; before, the `Once` word `3` and no block
begun. -/
def MerkleFlagsOk {L : Type} (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (d0 : DataMem) (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8) (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop)
    (n : Nat) : Prop :=
  ∀ d ls st done, RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done) →
    (OnceDone p d → WordAt d (p + BitVec.ofNat 64 mbOnce) 4 0 ∧
      WordAt d (p + BitVec.ofNat 64 mbFlagsLen) 8 n ∧
      ∀ g < n, d.get? (flagsPtr p d + BitVec.ofNat 64 g) = some (if done g then 1 else 0)) ∧
    (¬ OnceDone p d → WordAt d (p + BitVec.ofNat 64 mbOnce) 4 3 ∧ ∀ g, done g = false)

/-- **The flags' block is a block of the dispatch's allocator**: in memory that represents a
dispatch's start, once the flags are allocated, their block is mapped, does not wrap around and lies
inside `Arena`. -/
def MerkleFlagsAt {L : Type} (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (d0 : DataMem) (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8) (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop) :
    Prop :=
  ∀ d ls st done, RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done) →
    OnceDone p d → Mapped d (flagsPtr p d) (flagsLen p d) ∧ NoWrap (flagsPtr p d) (flagsLen p d) ∧
      ∀ i < flagsLen p d, Arena (flagsPtr p d + BitVec.ofNat 64 i)

end

end ProverAsm.Runtime
