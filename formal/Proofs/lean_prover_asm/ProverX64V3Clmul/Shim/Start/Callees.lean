module

public import ProverX64V3Clmul.Shim.Callees.VecWith
public import ProverX64V3Clmul.Shim.Start.Statics
public import ProverX64V3Clmul.Shim.DecodeOp.Leaf
public import ProverX64V3Clmul.DropGlue.Contract
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Model.End.Repr
public import ProverAsm.Model.Shim.Consumes
public import Bridge.ProverAsm.Statement.Tables
public import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8
public import Bridge.ProverX64V3Clmul.Code.Isa.RandomRandomState
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintInsert
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintPushMut
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintOption
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintVec
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintRHint
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut2
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec4
public import Bridge.ProverX64V3Clmul.Code.Prove.DecodeClosure7Map
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeHint
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf
public import Bridge.ProverX64V3Clmul.Code.Prove.VecWithU32

/-!
# `start`'s callees: their contracts

The contracts the walk of `leanvm_prover_pin::start` (`Shim/Start/`) takes of the functions it calls,
each a field of `StartCallees`. The ones stated elsewhere are taken by name: the pin's `finish_grow`
(`FinishGrow.FgSpec`, for the names' `Vec<&str>`, whose `vec_with` is inlined), `vec_with` for
`isa::Op` (also the witness's `Vec<(String, Vec<Vec<F192>>)>`, an identical copy the linker folded),
`isa::RHint` and `Vec<F192>` (`VecWith.VwSpec`), `decode_op` (`DecodeOp.Pre`, `DecodeOp.Final`),
`free` (`FreeSpec`). Stated here, in the style of those:

- `FromUtf8Spec`: `core::str::from_utf8`, a leaf;
- `RandomStateSpec`: `RandomState::new`'s keys (`LocalKey::with`), any two words;
- `HintsRehashSpec`, `HintsInsertSpec`: the hint map's `reserve_rehash` (the `Fallible` copy, the
  count in RSI) and `insert` (the map at RSI, a new key, room to grow into), over the bucket's bytes
  (`hintE`) and any hasher `H` of the map's two keys: the walk does not read the hash;
- `DecodeHintSpec`, `StringOfSpec`: `decode_hint` and `string_of`, their allocations answered by
  the oracle (`ProverAsm.Model.Shim.reserve`);
- `ExtendLimbsSpec`: `Vec<F192>::extend_trusted` over value triples, with room for them;
- `PushMutSpec`: `Vec<T>::push_mut` of an element of `size` bytes into a `Vec` with room;
- the drop glues of `Vec<Vec<F192>>` and the witness's `Vec`, instances of `DropGlue.GlueSpec`;
  those of `Option<Vec<RHint>>` and `Vec<RHint>`, instances of `GlueSpecJt`: `GlueSpec` with
  `drop_glue::<RHint>`'s jump table `.LJTI12_0` as a second caller object, which a `free` between
  two hints keeps (the caller's side is `rhintJt_obj`, `Shim/Start/Kit.lean`).

No contract here has a growth path: `start` reserves every `Vec` and the map exactly, so a callee's
call of `grow_one`, `do_reserve_and_handle` or `reserve_rehash` is dead under its precondition.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion BlocksLive NotOwned)
open ProverX64V3Clmul.DropGlue (GlueSpec vecFree ptrOf arrayFree vecVecFree vecVecReads VecOk)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)

@[expose] public section

/-! The read-only data (`RelJtAt`, the pools, the tables) are `Shim/Start/Statics.lean`'s. -/

/-! ## `from_utf8` -/

/-- The 24-byte result at RDI. -/
abbrev out (m : MachineData) : BitVec 64 := reg m .rdi

/-- **`from_utf8(out, ptr, len)`'s precondition** (RDI, RSI, RDX), on the bytes `bs` at RSI: three
pushes on a stack of `S` bytes; `out` data memory, not wrapping, apart from the stack; the bytes
and the width table data memory, off the stack. -/
def FromUtf8Pre [Kraken.Labels] (S : Nat) (bs : List UInt8) (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m S ∧ 24 ≤ S ∧ Mapped m.dmem (out m) 24 ∧ NoWrap (out m) 24 ∧
    Apart (out m) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    BytesAt m.dmem (reg m .rsi) bs ∧ bs.length = (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) bs.length ∧
    Apart (reg m .rsi) bs.length (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    ProverAsm.Statement.TablesAt m S [(utf8WidthLabel, utf8WidthBytes)]

/-- **`from_utf8`'s postcondition**: the callee-saved registers kept, memory changed only in `out`
and the stack; `out`'s word `0` is `0` exactly when `bs` is UTF-8, and then the `&str` `(ptr, len)`
follows it. -/
def FromUtf8Post (S : Nat) (bs : List UInt8) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
    SameOutside m.dmem m'.dmem
      (fun a ↦ InRange (out m) 24 a ∨ InRange (rspOf m - BitVec.ofNat 64 S) S a) ∧
    (fieldOf m'.dmem (out m) 0 = 0 ↔ (String.fromUTF8? ⟨bs.toArray⟩).isSome) ∧
    (fieldOf m'.dmem (out m) 0 = 0 →
      fieldOf m'.dmem (out m) 1 = (reg m .rsi).toNat ∧ fieldOf m'.dmem (out m) 2 = bs.length)

/-- **`core::str::from_utf8`'s contract.** -/
def FromUtf8Spec [Host] (S : Nat) : Prop :=
  ∀ bs, Spec (Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel) (FromUtf8Pre S bs)
    (FromUtf8Post S bs)

/-! ## `RandomState::new` -/

/-- **`RandomState::new`'s keys** (`LocalKey<Cell<(u64, u64)>>::with`): any two words in RAX and RDX
(the thread's keys, drawn once and counted up); the runtime from `σ` to some `σ'`, which writes its
own memory and the statics memory `SM` (the thread-local `KEYS`, `getrandom`'s statics) and gives
nothing, its live blocks unchanged; the read-only data `start` reads (`StartStatics`) kept. -/
def RandomStateSpec [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) : Prop :=
  ∀ σ, Spec (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel)
    (fun m ↦ m.df = false ∧ RtPre rt S σ m)
    (fun m m' ↦ m'.df = false ∧ ∃ σ', RtPost rt S σ σ' SM m m' ∧ NoGift σ σ' m ∧
      σ'.live = σ.live ∧ ∀ σs stk objs, StartStatics σs m.dmem stk objs →
        StartStatics σs m'.dmem stk objs)

/-! ## The hint map -/

open ProverAsm.Runtime.HashTable

/-- A `Vec`'s header, its words `(cap, ptr, len)`. -/
abbrev VecWords := Nat × Nat × Nat

/-- **A hint map's bucket** (32 bytes) holding the key `k` and the `Vec<RHint>` header `v`: the
`u32` key at `0`, the header's three words at `8`. -/
def hintE (d : DataMem) (b : BitVec 64) (k : UInt32) (v : VecWords) : Prop :=
  u32At d b 0 = k.toNat ∧ fieldOf d (b + 8#64) 0 = v.1 ∧ fieldOf d (b + 8#64) 1 = v.2.1 ∧
    fieldOf d (b + 8#64) 2 = v.2.2

/-- The hasher: `H k0 k1` hashes a key under `RandomState`'s keys `(k0, k1)`. -/
abbrev Hasher := BitVec 64 → BitVec 64 → UInt32 → Nat

/-- **`reserve_rehash(table, add, k0, k1, Fallible)`'s contract** (RDI, RSI, RDX, RCX, R8 `0`), the
hint map's copy, for a hasher `H`: from `TablePre` with the keys in RDX and RCX, RAX `-1` and the
table grown or rehashed to hold the same map with room for `add` more (`TablePost`); or another
RAX (`TryReserveError`), the runtime giving nothing and the table unchanged. -/
def HintsRehashSpec [Host] (H : Hasher) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k0 k1 σ ctrl (t : RawTable UInt32 VecWords) mp,
    Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintClosure0.entryLabel)
      (TablePre 32 hintE (H k0 k1) rehashPools
        (fun m ↦ reg m .rdx = k0 ∧ reg m .rcx = k1 ∧ reg m .r8 = 0#64) rt S σ ctrl t mp)
      (fun m m' ↦ (reg m' .rax = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
          TablePost 32 hintE (H k0 k1) (reg m .rsi).toNat rt S σ ctrl t mp m m') ∨
        (reg m' .rax ≠ BitVec.ofNat 64 (2 ^ 64 - 1) ∧ m'.df = false ∧ ∃ σ',
          RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live))

/-- **`insert(out, map, key, value)`'s precondition** (RDI, RSI, EDX, RCX), the hint map's copy, for
a hasher `H`: the runtime's; the map at RSI (its table, then `RandomState`'s keys `k0`, `k1` at
`32`) holding `mp`, the key absent, room to grow into; its block live; the pool; `out` (24 bytes)
and the value's header (24 bytes at RCX) data memory; the map's 48 bytes, `out`, the value, the
stack, the table and the pool pairwise apart, none the runtime's. -/
def InsertPre [Kraken.Labels] (H : Hasher) (rt : Runtime) (S : Nat) (σ : RtState) (k0 k1 : BitVec 64)
    (ctrl : BitVec 64) (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords)
    (v : VecWords) (m : MachineData) : Prop :=
  let a := reg m .rsi; let key := (reg m .rdx).toNat % 2 ^ 32
  m.df = false ∧ RtPre rt S σ m ∧ RawTableAtBy 32 hintE m.dmem a ctrl t ∧ t.Rep (H k0 k1) mp ∧
    fieldOf m.dmem a 4 = k0.toNat ∧ fieldOf m.dmem a 5 = k1.toNat ∧
    mp (UInt32.ofNat key) = none ∧ 1 ≤ t.growth ∧
    BlocksLive σ m.dmem (block 32 ctrl t.mask) ∧ PoolsAt m.dmem insertPools ∧
    fieldOf m.dmem (reg m .rcx) 0 = v.1 ∧ fieldOf m.dmem (reg m .rcx) 1 = v.2.1 ∧
    fieldOf m.dmem (reg m .rcx) 2 = v.2.2 ∧
    Disjoint ((a, 48) :: (reg m .rdi, 24) :: (reg m .rcx, 24) :: stackRegion m S ::
      regions 32 ctrl t.mask ++ poolRegions insertPools) ∧
    NotOwned σ ((a, 48) :: (reg m .rdi, 24) :: (reg m .rcx, 24) :: poolRegions insertPools) ∧
    GotApart a 48 ∧ GotApart (reg m .rdi) 24

/-- **`insert`'s postcondition**: the runtime gives nothing and keeps its blocks; memory changed in
the map's header, its table's block and `out`; the map holds `mp` with the key mapped to the value,
in the same block (no growth), one less to grow into; `out` `None` (word `0` all ones). -/
def InsertPost [Kraken.Labels] (H : Hasher) (rt : Runtime) (S : Nat) (σ : RtState) (k0 k1 : BitVec 64)
    (ctrl : BitVec 64) (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords)
    (v : VecWords) (m m' : MachineData) : Prop :=
  let a := reg m .rsi; let key := UInt32.ofNat ((reg m .rdx).toNat % 2 ^ 32)
  m'.df = false ∧ ∃ (σ' : RtState) (t' : RawTable UInt32 VecWords),
    RtPost rt S σ σ' (fun p ↦ InRange a 32 p ∨ InRange (reg m .rdi) 24 p ∨
      InRegions (block 32 ctrl t.mask) p) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    RawTableAtBy 32 hintE m'.dmem a ctrl t' ∧
    t'.Rep (H k0 k1) (fun k ↦ if k = key then some v else mp k) ∧ t'.mask = t.mask ∧
    t'.growth + 1 ≥ t.growth ∧ fieldOf m'.dmem (reg m .rdi) 0 = 2 ^ 64 - 1

/-- **The hint map's `insert`'s contract**, for a hasher `H`. -/
def HintsInsertSpec [Host] (H : Hasher) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ k0 k1 ctrl t mp v, Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintInsert.entryLabel)
    (InsertPre H rt S σ k0 k1 ctrl t mp v) (InsertPost H rt S σ k0 k1 ctrl t mp v)

/-! ## `string_of` -/

/-- **`string_of(out, ptr, len)`'s contract** (RDI, RSI, RDX) on the bytes `bs` at RSI: the frame's
precondition with `out` (24 bytes); the bytes data memory, off the stack and the runtime's memory.
After: memory changed in `out` (`RtPost`), the runtime giving nothing; `out` the status
`ALLOC_FAILED` (word `0` all ones, the `u32` `4` at `8`, the live blocks unchanged), or the `String`
of `bs`: capacity and length `len`, its bytes `bs` in a new block of `len` bytes (none, the pointer
`1`, for `len = 0`). -/
def StringOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (bs : List UInt8), Spec (Kraken.label! ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.entryLabel)
    (fun m ↦ Callees.FPre rt S σ [(.rdi, 24)] m ∧ BytesAt m.dmem (reg m .rsi) bs ∧
      bs.length = (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) bs.length ∧
      ∀ i < bs.length, ¬ σ.own (reg m .rsi + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (reg m .rsi + BitVec.ofNat 64 i))
    (fun m m' ↦ let o := reg m .rdi; let n := bs.length; let q := fieldOf m'.dmem o 1
      m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (InRange o 24) m m' ∧ NoGift σ σ' m ∧
        ((fieldOf m'.dmem o 0 = 2 ^ 64 - 1 ∧ u32At m'.dmem o 8 = ProverAsm.Model.Shim.allocFailed ∧
            σ'.live = σ.live) ∨
          (fieldOf m'.dmem o 0 = n ∧ fieldOf m'.dmem o 2 = n ∧
            ((n = 0 ∧ q = 1 ∧ σ'.live = σ.live) ∨
              (n ≠ 0 ∧ Handed S σ σ' (fun _ ↦ False) m m' (BitVec.ofNat 64 q) n ∧
                BytesAt m'.dmem (BitVec.ofNat 64 q) bs ∧ σ'.live = (BitVec.ofNat 64 q, n) :: σ.live)))))

/-! ## `decode_hint` -/

/-- **The names' `&[&str]`** at `p`: name `j`'s pointer and byte count at `16 j`, its UTF-8 bytes
there, data memory not wrapping around. -/
def NamesAt (d : DataMem) (p : BitVec 64) (names : List String) : Prop :=
  ∀ j (h : j < names.length), fieldOf d (p + BitVec.ofNat 64 (16 * j)) 1 = names[j].toUTF8.size ∧
    BytesAt d (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * j)) 0)) names[j].toUTF8.toList ∧
    NoWrap (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * j)) 0)) names[j].toUTF8.size

/-- The bytes a names' slice reads: its `16 · len` bytes and each name's. -/
def namesRegions (d : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  (p, 16 * n) :: (List.range n).map fun j ↦
    (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * j)) 0),
      fieldOf d (p + BitVec.ofNat 64 (16 * j)) 1)

/-- The 11 words of the hint record at `a`. -/
def recWords (d : DataMem) (a : BitVec 64) : List Nat := (List.range 11).map (fieldOf d a)

/-- **`Status<RHint>` at `a`** holding the result `r`: the `RHint` (`RHintAt`), or the tag `u32`
all ones and the status at `4`. -/
def StatusRHintAt (d : DataMem) (a : BitVec 64) : Except Nat RHint → Prop
  | .ok h => RHintAt d a h
  | .error s => u32At d a 0 = 2 ^ 32 - 1 ∧ u32At d a 4 = s

/-- **`vec_with::<u32>(out, n)`'s contract** (RDI, RSI), `decode_hint`'s for `AllocArm`'s sizes:
the family `VecWith.VwSpecAl` for elements of `4` bytes aligned to `4`. `VecWith.vec_with_gen`
covers this alignment, from `finish_grow`'s contract at it (`FinishGrow.FgSpecAl`). -/
abbrev VwU32Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  Callees.VecWith.VwSpecAl ProverX64V3Clmul.Prove.VecWithU32.entryLabel 4 4 rt S

/-- **`decode_hint(out, rec, names, len, arm)`'s precondition** (RDI, RSI, RDX, RCX, R8) for the
names `names` and the sizes `arms`: the frame's with `out` (40 bytes) and `arm` (16 bytes, the
`&[u64]` slice's pointer and count); the record's 88 bytes, the names' slice and bytes and the
sizes data memory, off the stack and the runtime's memory, as are the pool and the two jump tables
(`.LJTI18_0` on the kind, `.LJTI18_1` on the tag of a hint the unused words refuse), which are
placed. -/
def DecodeHintPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (names : List String)
    (arms : List Nat) (m : MachineData) : Prop :=
  let arm := reg m .r8
  Callees.FPre rt S σ [(.rdi, 40), (.r8, 16)] m ∧ (reg m .rcx).toNat = names.length ∧
    NamesAt m.dmem (reg m .rdx) names ∧ fieldOf m.dmem arm 1 = arms.length ∧
    (∀ j < arms.length, fieldOf m.dmem (BitVec.ofNat 64 (fieldOf m.dmem arm 0)) j = arms.getD j 0) ∧
    Mapped m.dmem (reg m .rsi) 88 ∧ Mapped m.dmem (reg m .rdx) (16 * names.length) ∧
    Mapped m.dmem (BitVec.ofNat 64 (fieldOf m.dmem arm 0)) (8 * arms.length) ∧
    (∀ r ∈ (reg m .rsi, 88) :: (BitVec.ofNat 64 (fieldOf m.dmem arm 0), 8 * arms.length) ::
        ((Kraken.label! ".LJTI18_0").toBitVec, 64) :: ((Kraken.label! ".LJTI18_1").toBitVec, 64) ::
        namesRegions m.dmem (reg m .rdx) names.length ++
        ProverAsm.Statement.tableRegions decodeHintPools,
      NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange (reg m .rdi) 40 (r.1 + BitVec.ofNat 64 i) ∧
        ¬ InRange arm 16 (r.1 + BitVec.ofNat 64 i)) ∧
    PoolsAt m.dmem decodeHintPools ∧ RelJtAt m.dmem ".LJTI18_0" decodeHintJt ∧
    RelJtAt m.dmem ".LJTI18_1" decodeHintErrJt

/-- **`decode_hint`'s postcondition**: memory changed in `out` and `arm` (`RtPost`), the runtime
giving nothing; for some oracle `o` the model's `decodeHint` consumes whole, its result at `out`
(`StatusRHintAt`, `Consumes`); on success the slice at `arm` advanced past the sizes used (its
pointer modulo `2^64`), the hint's blocks
(`rhintBlocks`) handed out and live, and on failure the live blocks unchanged. -/
def DecodeHintPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (names : List String)
    (arms : List Nat) (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let arm := reg m .r8
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange o 40 p ∨ InRange arm 16 p) m m' ∧
    NoGift σ σ' m ∧ ∃ (orc : List Bool) (r : Except Nat (RHint × List Nat)),
      ProverAsm.Model.Shim.Consumes
        (ProverAsm.Model.Shim.decodeHint (recWords m.dmem (reg m .rsi)) names arms) orc r ∧
      match r with
      | .error s => StatusRHintAt m'.dmem o (.error s) ∧ σ'.live = σ.live
      | .ok (h, arms') => StatusRHintAt (restrict m'.dmem ((o, 40) ::
            ProverAsm.Model.End.rhintBlocks m'.dmem o)) o (.ok h) ∧
          fieldOf m'.dmem arm 1 = arms'.length ∧
          fieldOf m'.dmem arm 0 = (fieldOf m.dmem arm 0 + 8 * (arms.length - arms'.length)) % 2 ^ 64 ∧
          (∀ b ∈ ProverAsm.Model.End.rhintBlocks m'.dmem o, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
          σ'.live = ProverAsm.Model.End.rhintBlocks m'.dmem o ++ σ.live

/-- **`decode_hint`'s contract.** -/
def DecodeHintSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ names arms, Spec (Kraken.label! ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.entryLabel)
    (DecodeHintPre rt S σ names arms) (DecodeHintPost rt S σ names arms)

/-! ## `extend_trusted` and `push_mut` -/

/-- **`Vec<F192>::extend_trusted(vec, begin, end)`'s contract** (RDI, RSI, RDX) over the value
triples `[u64; 3]` from RSI to RDX (`F192::from_limbs`, their 24 bytes as they are), the `Vec`
holding room for them: the `vec`'s 24 bytes data memory, its buffer `(ptr, 24 · cap)` live and
apart from it, the stack and the triples; the triples none of the runtime's memory nor of its GOT
slots. After: the triples' bytes copied after the `len`
elements, the length `len + n`; memory changed in the `Vec` and its buffer; no allocation. -/
def ExtendLimbsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (vs : List UInt8), Spec (Kraken.label! ProverX64V3Clmul.Prove.DecodeClosure7Map.entryLabel)
    (fun m ↦ let v := reg m .rdi; let cap := fieldOf m.dmem v 0
        let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
      Callees.FPre rt S σ [(.rdi, 24)] m ∧ BytesAt m.dmem (reg m .rsi) vs ∧
        (reg m .rdx).toNat = (reg m .rsi).toNat + vs.length ∧ vs.length % 24 = 0 ∧
        len + vs.length / 24 ≤ cap ∧ 24 * cap < 2 ^ 63 ∧ (cap ≠ 0 → (ptr, 24 * cap) ∈ σ.live) ∧
        Disjoint [(reg m .rsi, vs.length), (ptr, 24 * cap), (v, 24), stackRegion m S] ∧
        NotOwned σ [(reg m .rsi, vs.length)] ∧ GotApart (reg m .rsi) vs.length)
    (fun m m' ↦ let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
        let len := fieldOf m.dmem v 2
      m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange v 24 p ∨
          InRange (ptr + BitVec.ofNat 64 (24 * len)) vs.length p) m m' ∧ NoGift σ σ' m ∧
        σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
        fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + vs.length / 24 ∧
        BytesAt m'.dmem (ptr + BitVec.ofNat 64 (24 * len)) vs)

/-- **`Vec<T>::push_mut(vec, elem)`'s contract** (RDI, RSI) at the copy `sym`, for elements of
`size` bytes, the element's bytes `e` at RSI, the `Vec` not full: its buffer `(ptr, size · cap)`
live, apart from the `Vec`, the element and the stack; the element none of the runtime's memory nor
of its GOT slots. After: `e` at slot `len`, the length
`len + 1`; memory changed in the `Vec`'s length and that slot; no allocation. -/
def PushMutSpec [Host] (sym : Label) (size : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (e : List UInt8), Spec (Kraken.label! sym)
    (fun m ↦ let v := reg m .rdi; let cap := fieldOf m.dmem v 0
        let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
      Callees.FPre rt S σ [(.rdi, 24)] m ∧ e.length = size ∧ BytesAt m.dmem (reg m .rsi) e ∧
        len < cap ∧ size * cap < 2 ^ 63 ∧ (ptr, size * cap) ∈ σ.live ∧
        Disjoint [(reg m .rsi, size), (ptr, size * cap), (v, 24), stackRegion m S] ∧
        NotOwned σ [(reg m .rsi, size)] ∧ GotApart (reg m .rsi) size)
    (fun m m' ↦ let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
        let len := fieldOf m.dmem v 2
      m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange v 24 p ∨
          InRange (ptr + BitVec.ofNat 64 (size * len)) size p) m m' ∧ NoGift σ σ' m ∧
        σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
        fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + 1 ∧
        BytesAt m'.dmem (ptr + BitVec.ofNat 64 (size * len)) e)

/-! ## Drop glues -/

/-- What an `RHint` at `e` frees: `AllocArm`'s sizes, a witness hint's name (the `Vec` at `16`),
`Print`'s label (the `String` at `8`). -/
def rhintFree (d : DataMem) (e : BitVec 64) : List (BitVec 64) :=
  match u32At d e 0 with
  | 4 | 6 | 7 => vecFree d (e + 16#64)
  | 15 => vecFree d (e + 8#64)
  | _ => []

/-- **Every hint's tag below 16**: `drop_glue::<RHint>` indexes `.LJTI12_0` (16 entries) by the
raw `u32` tag, so a `Vec<RHint>`'s drop is stated for valid tags only. -/
def RHintTagsOk (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ j < fieldOf d a 2, u32At d (ptrOf d a 1 + BitVec.ofNat 64 (40 * j)) 0 < 16

/-- A `Vec<RHint>` at `a`: each hint's, then the buffer. -/
def rhintVecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 40 (ptrOf d a 1) (fieldOf d a 2) (rhintFree d) ++ vecFree d a

/-- What a `Vec<RHint>`'s drop reads in its blocks: the buffer's `len` hints. -/
def rhintVecReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  if fieldOf d a 2 = 0 then [] else [(ptrOf d a 1, 40 * fieldOf d a 2)]

/-- `Option<Vec<RHint>>` at `a`: `None` the capacity word all ones. -/
def optRHintVecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 2 ^ 64 - 1 then [] else rhintVecFree d a

def optRHintVecReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  if fieldOf d a 0 = 2 ^ 64 - 1 then [] else rhintVecReads d a

/-- A witness element `(String, Vec<Vec<F192>>)` at `e`: the name's, then the columns'. -/
def elemFree (d : DataMem) (e : BitVec 64) : List (BitVec 64) := vecFree d e ++ vecVecFree d (e + 24#64)

/-- The witness `Vec` at `a`: each element's, then the buffer. -/
def witnessVecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 48 (ptrOf d a 1) (fieldOf d a 2) (elemFree d) ++ vecFree d a

/-- What the witness's drop reads in its blocks: the buffer's elements, each one's columns. -/
def witnessVecReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  (if fieldOf d a 2 = 0 then [] else [(ptrOf d a 1, 48 * fieldOf d a 2)]) ++
    (List.range (fieldOf d a 2)).flatMap fun j ↦
      vecVecReads d (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64)

/-- The witness `Vec` within its capacity, each element's columns within theirs. -/
def WitnessVecOk (d : DataMem) (a : BitVec 64) : Prop :=
  VecOk d a ∧ ∀ j < fieldOf d a 2, VecOk d (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64)

variable [Host]

/-- The 64 bytes of `drop_glue::<RHint>`'s jump table `.LJTI12_0`. -/
def rhintJtRegion [Kraken.Labels] : HeapBlock := ((Kraken.label! ".LJTI12_0").toBitVec, 64)

/-- **A drop glue that also reads `.LJTI12_0`**: `GlueSpec`, the jump table among the caller's
objects (`GluePre`'s `objs`: data memory, off the stack, none of the runtime's, apart from the GOT
slots, and no byte of a freed block in it), so that a `free` between two hints keeps it. -/
def GlueSpecJt (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! entry)
    (fun m ↦ ok m.dmem (reg m .rdi) ∧ DropGlue.GluePre rt S σ [(reg m .rdi, size), rhintJtRegion]
      (free m.dmem (reg m .rdi)) (reads m.dmem (reg m .rdi)) bl m)
    (DropGlue.GluePost rt S σ bl)

/-- `drop_glue::<Option<Vec<RHint>>>`; it calls `drop_glue::<RHint>`, which reads `.LJTI12_0`. -/
def OptRHintVecDropSpec := GlueSpecJt ProverX64V3Clmul.Isa.IsaRHintOption.entryLabel 24
  (fun d a ↦ (fieldOf d a 0 ≠ 2 ^ 64 - 1 → VecOk d a ∧ RHintTagsOk d a) ∧
    RelJtAt d ".LJTI12_0" rhintDropJt)
  optRHintVecFree optRHintVecReads

/-- `drop_glue::<Vec<RHint>>`. -/
def RHintVecDropSpec := GlueSpecJt ProverX64V3Clmul.Isa.IsaRHintVec.entryLabel 24
  (fun d a ↦ VecOk d a ∧ RHintTagsOk d a ∧ RelJtAt d ".LJTI12_0" rhintDropJt) rhintVecFree
  rhintVecReads

/-- `drop_glue::<Vec<Vec<F192>>>`, the pin's copy. -/
def F192VecVecDropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264x3F192Vec.entryLabel 24
  VecOk vecVecFree vecVecReads

/-- `drop_glue::<Vec<(String, Vec<Vec<F192>>)>>`, the witness's. -/
def WitnessVecDropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264x3F192Vec4.entryLabel 24
  WitnessVecOk witnessVecFree witnessVecReads

end

end ProverX64V3Clmul.Shim.Start
