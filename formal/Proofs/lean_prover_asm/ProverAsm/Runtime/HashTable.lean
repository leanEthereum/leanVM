module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import ProverAsm.Model.Segments.RawTable
import ProverAsm.Heavy

/-!
# hashbrown's `RawTable`: the model, its bytes and its contracts

The pinned prover's hash maps are std's `HashMap`, hashbrown's `HashMap` over a `RawTable<T>`, `T`
the `(K, V)` entry. A `RawTable` is 32 bytes: the control pointer `ctrl`, `bucket_mask`,
`growth_left`, `items` (the pinned build's field order, from `HashMap<u64, u32, _>::insert`). Its
`bucket_mask + 1` buckets (a power of two, at least 4, or the 1 of the empty table) lie below
`ctrl`, bucket `i`'s `size` bytes at `ctrl - size·(i + 1)`; the control bytes follow `ctrl`, one per
bucket and a trailing group of 16 (`Group::WIDTH`, SSE2) that mirrors the first buckets' so that a
group load at any bucket reads 16 bytes. A control byte is `EMPTY` (`0xFF`), `DELETED` (`0x80`) or,
for a full bucket, `h2` of its entry's hash (the hash's top 7 bits). The empty table's `ctrl` is a
static group of 16 `EMPTY` bytes and owns no allocation; an allocated table's block holds its
buckets, rounded up to 16 bytes, then its control bytes (`fallible_with_capacity`).

- `RawTable K V`, `RawTable.Rep hash t m`: the table's values and the map `m : K → Option V` they
  hold under the hasher `hash`, with hashbrown's probing invariant (`reach`: each key lies in its
  probe sequence before any group with an `EMPTY` byte) and the bookkeeping `insert` and
  `reserve_rehash` keep (the mirror, the counts, `growth_left`).
- `RawTable.find`: hashbrown's `find`, on groups of 16 control bytes.
- `RawTableAt size enc d a ctrl t`: memory `d` holds `t` at `a`, each full bucket's entry as the bytes
  `enc k v` of the copy's `T`; `RawTableAtBy size E d a ctrl t`, each full bucket's entry as `E`
  says (for entries with padding the code leaves unknown), `RawTableAt` its case `bytesE enc`.
- `RehashSpecFor`, `InsertSpecFor`: the contracts of a copy of `reserve_rehash` and of
  `HashMap::insert`, over the entry's size, its predicate `E` and the hasher; the constant pools
  the copy reads (`ps`, `PoolsAt`) and its own facts (how its arguments sit in registers, what its
  hasher reads) are the `ps`, `extra` and `args` parameters.

`ProverAsm.Model.Segments.RawTable` is the `u32`-keyed, `Fold`-hashed instance this generalizes.
-/

namespace ProverAsm.Runtime.HashTable

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- hashbrown's `EMPTY` control byte. -/
def ctrlEmpty : UInt8 := 0xFF

/-- hashbrown's `DELETED` control byte. -/
def ctrlDeleted : UInt8 := 0x80

/-- hashbrown's `h2`: a hash's top 7 bits, a full bucket's control byte. -/
def h2 (h : Nat) : UInt8 := UInt8.ofNat (h / 2 ^ 57)

/-- `bucket_mask_to_capacity`: the entries a table of `mask + 1` buckets holds before it grows. -/
def capOf (mask : Nat) : Nat := if mask < 8 then mask else (mask + 1) / 8 * 7

/-- A `RawTable<(K, V)>`'s values: `mask + 1` buckets, the count of full ones (`items`),
`growth_left` (`growth`), the control bytes `ctrl j` for `j < mask + 1 + 16`, and bucket `i`'s key
and value (meaningful where bucket `i` is full). -/
structure RawTable (K V : Type) where
  mask : Nat
  items : Nat
  growth : Nat
  ctrl : Nat → UInt8
  key : Nat → K
  val : Nat → V

namespace RawTable

variable {K V : Type} [DecidableEq K] (hash : K → Nat)

/-- Bucket `i`'s control byte is a full one. -/
abbrev Full (t : RawTable K V) (i : Nat) : Prop := (t.ctrl i).toNat < 0x80

/-- The count of the buckets whose control byte is `c` (`c` a byte), or full (`c = none`). -/
def count (t : RawTable K V) (c : Option UInt8) : Nat :=
  ((List.range (t.mask + 1)).filter fun i ↦ match c with
    | none => decide (t.Full i)
    | some b => t.ctrl i == b).length

/-- Byte `j` of the group at `pos` matches `k`: it is `k`'s `h2` and its bucket holds `k`. -/
def hit (t : RawTable K V) (k : K) (pos j : Nat) : Bool :=
  t.ctrl (pos + j) == h2 (hash k) && decide (t.key ((pos + j) &&& t.mask) = k)

/-- hashbrown's probe for `k` from the group at `pos`, `stride` its triangular step so far, for at
most `fuel` groups: the first matching byte's bucket (lowest bit first); none at a group with an
`EMPTY` byte; else the next group, at `pos + stride + 16`. -/
def probe (t : RawTable K V) (k : K) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pos, stride =>
    match (List.range 16).find? (t.hit hash k pos) with
    | some j => some ((pos + j) &&& t.mask)
    | none =>
      if (List.range 16).any fun j ↦ t.ctrl (pos + j) == ctrlEmpty then none
      else t.probe k fuel ((pos + stride + 16) &&& t.mask) (stride + 16)

/-- hashbrown's `find` for `k`: the probe from its hash's group, for as many groups as buckets. -/
def find (t : RawTable K V) (k : K) : Option Nat :=
  t.probe hash k (t.mask + 1) (hash k &&& t.mask) 0

/-- The probe sequence from hash `h`: group `n`'s position. -/
def probeAt (t : RawTable K V) (h : Nat) : Nat → Nat
  | 0 => h &&& t.mask
  | n + 1 => (t.probeAt h n + 16 * n + 16) &&& t.mask

/-- The trailing group's byte `mask + 1 + j` (`j < 16`), as `set_ctrl` writes it: with 16 buckets or
more, the first group's byte `j`; with fewer, `EMPTY` up to byte 16, then the buckets' bytes
again. -/
def trail (t : RawTable K V) (j : Nat) : UInt8 :=
  if 16 ≤ t.mask + 1 then t.ctrl j
  else if t.mask + 1 + j < 16 then ctrlEmpty else t.ctrl (t.mask + 1 + j - 16)

/-- **`t` holds the map `m` under `hash`**:

- `pow2`, `small`: the buckets are a power of two, at least 4 unless the table is the empty one
  (one bucket, no entries, nothing to grow into);
- `ctrlOk`, `mirror`: each bucket's control byte is `EMPTY`, `DELETED` or full, and the trailing
  group mirrors them (`trail`);
- `full`, `h2Ok`, `uniq`: a full bucket holds a key of `m` with its value, its byte the key's `h2`,
  and no other full bucket holds that key;
- `reach`: each key of `m` lies in a group of its probe sequence, at a full byte, with no `EMPTY`
  byte in the groups before;
- `items`, `growth`: `items` counts the full buckets and `growth_left` is the capacity less the
  full and `DELETED` buckets. -/
structure Rep (t : RawTable K V) (m : K → Option V) : Prop where
  pow2 : ∃ n, t.mask + 1 = 2 ^ n
  small : t.mask = 0 ∨ 3 ≤ t.mask
  empty : t.mask = 0 → t.items = 0 ∧ t.growth = 0 ∧ ∀ j < 17, t.ctrl j = ctrlEmpty
  ctrlOk : ∀ i ≤ t.mask, t.ctrl i = ctrlEmpty ∨ t.ctrl i = ctrlDeleted ∨ t.Full i
  mirror : ∀ j < 16, t.ctrl (t.mask + 1 + j) = t.trail j
  full : ∀ i ≤ t.mask, t.Full i → m (t.key i) = some (t.val i)
  h2Ok : ∀ i ≤ t.mask, t.Full i → t.ctrl i = h2 (hash (t.key i))
  uniq : ∀ i ≤ t.mask, ∀ i' ≤ t.mask, t.Full i → t.Full i' → t.key i = t.key i' → i = i'
  reach : ∀ k v, m k = some v → ∃ n < t.mask + 1, ∃ j < 16,
    t.Full ((t.probeAt (hash k) n + j) &&& t.mask) ∧
    t.key ((t.probeAt (hash k) n + j) &&& t.mask) = k ∧
    ∀ n' < n, ∀ j' < 16, t.ctrl (t.probeAt (hash k) n' + j') ≠ ctrlEmpty
  items : t.items = t.count none
  growth : t.growth + t.items + t.count (some ctrlDeleted) = capOf t.mask

end RawTable

/-! ## Memory -/

/-- Bucket `i`'s `size` bytes, `size·(i + 1)` below the control bytes. -/
def bucketAt (ctrl : BitVec 64) (size i : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (size * (i + 1))

/-- The control bytes' offset in an allocated table's block: the buckets' bytes rounded up to 16. -/
def ctrlOff (size buckets : Nat) : Nat := (size * buckets + 15) / 16 * 16

/-- The control bytes a table of `mask + 1` buckets reads: a group load at a bucket reads up to
byte `mask + 15` (the empty table's static group is its 16 bytes). -/
def ctrlLen (mask : Nat) : Nat := mask + 16

/-- An allocated table's block: its buckets, then its control bytes; none for the empty table. -/
def block (size : Nat) (ctrl : BitVec 64) (mask : Nat) : List Region :=
  if mask = 0 then []
  else [(ctrl - BitVec.ofNat 64 (ctrlOff size (mask + 1)), ctrlOff size (mask + 1) + mask + 1 + 16)]

/-- What the table reads besides its header: its block, or the empty table's static group. -/
def regions (size : Nat) (ctrl : BitVec 64) (mask : Nat) : List Region :=
  if mask = 0 then [(ctrl, 16)] else block size ctrl mask

/-- **Memory `d` holds the `RawTable` `t` at `a`**, its control bytes at `ctrl` (16-aligned, as
SSE2's aligned group loads need), each full bucket's entry the bytes `enc k v` of the copy's `T`. -/
structure RawTableAt {K V : Type} (size : Nat) (enc : K → V → List UInt8) (d : DataMem)
    (a ctrl : BitVec 64) (t : RawTable K V) : Prop where
  ptr : WordAt d a 8 ctrl.toNat
  mask : WordAt d (a + 8#64) 8 t.mask
  growth : WordAt d (a + 16#64) 8 t.growth
  items : WordAt d (a + 24#64) 8 t.items
  align : ctrl.toNat % 16 = 0
  ctrlBytes : ∀ j < ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  elems : ∀ i ≤ t.mask, t.Full i → BytesAt d (bucketAt ctrl size i) (enc (t.key i) (t.val i))

/-- **Memory `d` holds the `RawTable` `t` at `a`**, its control bytes at `ctrl`, each full bucket's
entry as `E` says of the bucket's `size` bytes (its address, key and value): `RawTableAt` for
entries whose bytes are not all determined (padding the code leaves unknown). -/
structure RawTableAtBy {K V : Type} (size : Nat) (E : DataMem → BitVec 64 → K → V → Prop)
    (d : DataMem) (a ctrl : BitVec 64) (t : RawTable K V) : Prop where
  ptr : WordAt d a 8 ctrl.toNat
  mask : WordAt d (a + 8#64) 8 t.mask
  growth : WordAt d (a + 16#64) 8 t.growth
  items : WordAt d (a + 24#64) 8 t.items
  align : ctrl.toNat % 16 = 0
  ctrlBytes : ∀ j < ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  elems : ∀ i ≤ t.mask, t.Full i → E d (bucketAt ctrl size i) (t.key i) (t.val i)

/-- An entry given as its bytes `enc k v`. -/
def bytesE {K V : Type} (enc : K → V → List UInt8) (d : DataMem) (b : BitVec 64) (k : K) (v : V) :
    Prop :=
  BytesAt d b (enc k v)

theorem RawTableAt.toBy {K V : Type} {size : Nat} {enc : K → V → List UInt8} {d : DataMem}
    {a ctrl : BitVec 64} {t : RawTable K V} (h : RawTableAt size enc d a ctrl t) :
    RawTableAtBy size (bytesE enc) d a ctrl t :=
  ⟨h.ptr, h.mask, h.growth, h.items, h.align, h.ctrlBytes, h.elems⟩

theorem RawTableAtBy.toAt {K V : Type} {size : Nat} {enc : K → V → List UInt8} {d : DataMem}
    {a ctrl : BitVec 64} {t : RawTable K V} (h : RawTableAtBy size (bytesE enc) d a ctrl t) :
    RawTableAt size enc d a ctrl t :=
  ⟨h.ptr, h.mask, h.growth, h.items, h.align, h.ctrlBytes, h.elems⟩

/-! ## Contracts -/

/-- `hashbrown::raw::RawTableInner::fallible_with_capacity::<Global>`, `lean_vm_core`'s copy: every
`reserve_rehash` copy's new table. -/
def fallibleCapLabel : Label :=
  "_RINvMsa_NtCs3BTM885nGDo_9hashbrown3rawNtB6_13RawTableInner22fallible_with_capacityNtNtCsgFX3jaOk65H_5alloc5alloc6GlobalECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- **`fallible_with_capacity(out, size, capacity)`** (RDI, RSI, RDX; `Infallible`, the control
bytes' alignment 16 folded), its capacity at least one, `out` 32 bytes the caller's: the table at
`out` (`ctrl`, `bucket_mask`, `growth_left`, `items`) is a new one of `EMPTY` bytes, its buckets a
power of two of at least 4 holding the capacity, its block handed out by `malloc` (the runtime
owned it or it was unmapped) and now live, the runtime owning at most what it owned and what was
unmapped (not `out`); or the run stops (a size overflow's panic,
`handle_alloc_error`). -/
def FallibleCapSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! fallibleCapLabel)
    (fun m ↦ let out := reg m .rdi
      m.df = false ∧ RtPre rt S σ m ∧ Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
        (∀ p, InRange out 32 p → ¬ σ.own p ∧ ¬ scratchRet m S p) ∧ GotApart out 32 ∧
        1 ≤ (reg m .rdx).toNat)
    (fun m m' ↦ let out := reg m .rdi; let size := (reg m .rsi).toNat
      m'.df = false ∧ ∃ σ', ∃ ctrl : BitVec 64, ∃ mask : Nat,
        let blk : Region := (ctrl - BitVec.ofNat 64 (ctrlOff size (mask + 1)),
          ctrlOff size (mask + 1) + mask + 1 + 16)
        RtPost rt S σ σ' (InRange out 32) m m' ∧
        (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
        WordAt m'.dmem out 8 ctrl.toNat ∧ WordAt m'.dmem (out + 8#64) 8 mask ∧
        WordAt m'.dmem (out + 16#64) 8 (capOf mask) ∧ WordAt m'.dmem (out + 24#64) 8 0 ∧
        (∃ b, mask + 1 = 2 ^ b) ∧ 3 ≤ mask ∧ (reg m .rdx).toNat ≤ capOf mask ∧
        ctrl ≠ 0 ∧ ctrl.toNat % 16 = 0 ∧
        (∀ j < mask + 1 + 16, m'.dmem.get? (ctrl + BitVec.ofNat 64 j) = some ctrlEmpty) ∧
        Handed S σ σ' (fun _ ↦ False) m m' blk.1 blk.2 ∧ σ'.live = blk :: σ.live)

variable {K V : Type} [DecidableEq K]

/-- The constant pools `ps` (label, bytes) hold their bytes, each 16-aligned (the code reads them by
`vmovdqa`). -/
def PoolsAt [Kraken.Labels] (d : DataMem) (ps : List (Label × List UInt8)) : Prop :=
  ∀ p ∈ ps, BytesAt d (Kraken.label! p.1).toBitVec p.2 ∧ (Kraken.label! p.1).toBitVec.toNat % 16 = 0

/-- The constant pools' regions: each label's address and its byte count. -/
def poolRegions [Kraken.Labels] (ps : List (Label × List UInt8)) : List Region :=
  ps.map fun p ↦ ((Kraken.label! p.1).toBitVec, p.2.length)

/-- **A table a call may grow**, at RDI, holding `mp` under `hash`, with the runtime at `σ` and `S`
bytes of stack: the direction flag clear; the runtime's precondition; the table's bytes and its
map; its block live; the constant pools `ps` the copy reads at their labels; the header, the
stack, what the table reads and the pools pairwise apart; the header and the pools not the
runtime's, the header apart from its GOT slots; and the copy's own facts `extra`. -/
def TablePre [Kraken.Labels] (size : Nat) (E : DataMem → BitVec 64 → K → V → Prop) (hash : K → Nat)
    (ps : List (Label × List UInt8)) (extra : MachineData → Prop) (rt : Runtime) (S : Nat)
    (σ : RtState) (ctrl : BitVec 64) (t : RawTable K V) (mp : K → Option V) (m : MachineData) :
    Prop :=
  let a := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ RawTableAtBy size E m.dmem a ctrl t ∧ t.Rep hash mp ∧
    BlocksLive σ m.dmem (block size ctrl t.mask) ∧ PoolsAt m.dmem ps ∧
    Disjoint ((a, 32) :: stackRegion m S :: regions size ctrl t.mask ++ poolRegions ps) ∧
    NotOwned σ ((a, 32) :: poolRegions ps) ∧ GotApart a 32 ∧ extra m

/-- **The table at RDI, regrown or rehashed, holds `mp'`** from `m` to `m'`, with at least `add`
entries to grow into: the runtime goes to some `σ'`, memory changes only in the header and the old
block (`RtPost`), and the runtime owns at most what it owned, what was unmapped and the old
block; the header's table `t'` holds `mp'`; its block is live, the old one or one handed
out (`Moved`), and replaces the old one among the live blocks; what a next call on the table needs
again holds (the header not the runtime's, the header, the stack and the table apart); the
direction flag is clear. -/
def TablePost [Kraken.Labels] (size : Nat) (E : DataMem → BitVec 64 → K → V → Prop) (hash : K → Nat)
    (add : Nat)
    (rt : Runtime) (S : Nat) (σ : RtState) (ctrl : BitVec 64) (t : RawTable K V)
    (mp' : K → Option V) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  m'.df = false ∧ ∃ σ' ctrl', ∃ t' : RawTable K V,
    RtPost rt S σ σ' (fun p ↦ InRange a 32 p ∨ InRegions (block size ctrl t.mask) p) m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (block size ctrl t.mask) p) ∧
    RawTableAtBy size E m'.dmem a ctrl' t' ∧ t'.Rep hash mp' ∧ add ≤ t'.growth ∧
    BlocksLive σ' m'.dmem (block size ctrl' t'.mask) ∧
    σ'.live = block size ctrl' t'.mask ++ (block size ctrl t.mask).foldl List.erase σ.live ∧
    Moved S σ σ' m m' (block size ctrl t.mask) (block size ctrl' t'.mask) ∧
    NotOwned σ' [(a, 32)] ∧ Disjoint ((a, 32) :: stackRegion m S :: regions size ctrl' t'.mask)

/-- **The contract of `reserve_rehash`'s copy `sym`** (`RawTable<T>::reserve_rehash(&mut self, add,
hasher, Infallible)`, `add` folded into the copy): for entries of `size` bytes encoded by `enc`,
hashed by `hash`, the table at RDI grown or rehashed in place to hold the same map with room for
`add` more entries. If the size overflows or the allocation fails, the run reaches a stop entry. -/
def RehashSpecFor [Host] (sym : Label) (size add : Nat) (E : DataMem → BitVec 64 → K → V → Prop)
    (hash : K → Nat) (ps : List (Label × List UInt8)) (extra : MachineData → Prop) (rt : Runtime)
    (S : Nat) : Prop :=
  ∀ σ ctrl (t : RawTable K V) mp, SpecOrStop (Kraken.label! sym)
    (TablePre size E hash ps extra rt S σ ctrl t mp) (TablePost size E hash add rt S σ ctrl t mp)

/-- **The contract of `HashMap::insert`'s copy `sym`**: the key and value `args m` (as the copy
takes them) inserted into the table at RDI, the old value, if any, returned as `ret` says. -/
def InsertSpecFor [Host] (sym : Label) (size : Nat) (E : DataMem → BitVec 64 → K → V → Prop)
    (hash : K → Nat)
    (ps : List (Label × List UInt8)) (extra : MachineData → Prop) (args : MachineData → K × V)
    (ret : Option V → MachineData → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ctrl (t : RawTable K V) mp, SpecOrStop (Kraken.label! sym)
    (TablePre size E hash ps extra rt S σ ctrl t mp)
    (fun m m' ↦ TablePost size E hash 0 rt S σ ctrl t
      (fun k ↦ if k = (args m).1 then some (args m).2 else mp k) m m' ∧ ret (mp (args m).1) m')

/-! ## The `Fold`-hashed tables of `u32` keys -/

/-- A `u32` key's 4 bytes, little-endian. -/
def u32Bytes (k : UInt32) : List UInt8 := (List.range 4).map fun i ↦ UInt8.ofNat (k.toNat / 256 ^ i)

/-- `Fold`'s hash of a `u32` key (`ProverAsm.Model.Segments.foldHash`). -/
def foldHash32 (k : UInt32) : Nat := ProverAsm.Model.Segments.foldHash k.toNat

/-- An entry of 32 bytes keyed by a `u32` (at `0`): the key's bytes, then the 28 bytes of the
value's part (padding and the value, as the copy moves them whole). -/
def enc32 (k : UInt32) (v : Vector UInt8 28) : List UInt8 := u32Bytes k ++ v.toList

/-- `RawTable<(u32, Vec<u32>)>::reserve_rehash::<make_hasher<u32, Vec<u32>, Fold>>` (`Mem`'s and
`Segment`'s links), ingested as `ProverX64V3Clmul.Execute.ExecuteFoldClosure02`. -/
def linksRehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTmINtNtCsgFX3jaOk65H_5alloc3vec3VecmEEE14reserve_rehashNCINvNtB8_3map11make_hashermBR_INtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4FoldEE0EB36_"

/-- The links' `reserve_rehash` constant pool, `.LCPI275_0`: sixteen `DELETED` bytes, which its
in-place rehash ors into the control bytes (`prepare_rehash_in_place`). -/
def linksPoolLabel : Label := ".LCPI275_0"

/-- The constant pools the links' `reserve_rehash` reads. -/
def linksPools : List (Label × List UInt8) := [(linksPoolLabel, List.replicate 16 ctrlDeleted)]

/-- **The links' `reserve_rehash` contract**: one more entry, for the 32-byte entries of
`(u32, Vec<u32>)` hashed by `Fold`. -/
def LinksRehashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  RehashSpecFor (K := UInt32) (V := Vector UInt8 28) linksRehashLabel 32 1 (bytesE enc32) foldHash32
    linksPools (fun _ ↦ True) rt S

end

#guard_axioms RawTableAt.toBy
#guard_axioms RawTableAtBy.toAt

end ProverAsm.Runtime.HashTable
