module

public import ProverX64V3Clmul.Shim.ProgramNew.Contract
public import ProverX64V3Clmul.Shim.DecodeOp.Leaf
public import ProverAsm.Runtime.HashTable
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp

/-!
# The read-only data `start`'s callees read

`leanvm_prover_pin::start` and its callees read data the linker placed: jump tables (`decode_op`'s
`.LJTI20_0`, `decode_hint`'s `.LJTI18_0`, the drops' of `RHint` `.LJTI12_0` and of the hint map
`.LJTI11_0`, `Program::new`'s `.LJTI188_0` and `.LJTI188_1`, `ProgramNew.jumpTables`), constant
pools (`reserve_rehash`'s, `insert`'s, `decode_hint`'s), `from_utf8`'s
width table, the empty hash table `start` copies (`.Lanon….15`, its control bytes the static group
of sixteen `EMPTY` bytes `.Lanon….14`), and `Program::new`'s `TABLES` and constants
(their content, `ProgramNew.TablesOk` and `ProgramNew.ConstsOk` ask). `StartStatics` states them,
apart from the caller's objects and the stack, none of the runtime's memory, apart from the GOT
slots, and what they hold in any memory that agrees on them (`AgreeOn`): a write elsewhere keeps
them. `StartPre` takes it.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (RegionsApart)

@[expose] public section

/-! ## Jump tables -/

/-- **A relative jump table** at `jt` (`.long target - jt`, rustc's), its `j`th `i32` the offset of
`targets[j]`'s address from the table. -/
def RelJtAt [Kraken.Labels] (d : DataMem) (jt : Label) (targets : List Label) : Prop :=
  let t := (Kraken.label! jt).toBitVec
  Mapped d t (4 * targets.length) ∧ NoWrap t (4 * targets.length) ∧
    ∀ j (h : j < targets.length), ∃ v : BitVec 32,
      BytesAt d (t + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
      t + v.signExtend 64 = (Kraken.label! targets[j]).toBitVec

/-- `core::ptr::drop_glue::<HashMap<u32, Vec<RHint>>>`'s jump table on an `RHint`'s tag. -/
def hintsJtLabel : Label := ".LJTI11_0"

/-- The jump table's targets, by tag: `AllocArm` (4), `WitnessStack` and `WitnessHeap` (6, 7) to
the `Vec` at byte `16`'s free, `Print` (15) to the `String` at byte `8`'s, the rest to the next
`RHint`. -/
def hintsJtTargets : List Label :=
  let next := ".LIsaRHintHashMap_11"; let at16 := ".LIsaRHintHashMap_9"
  [next, next, next, next, at16, next, at16, at16, next, next, next, next, next, next, next,
    ".LIsaRHintHashMap_8"]

/-- **The hint map's jump table**: data memory at `.LJTI11_0`, 64 bytes not wrapping around, its
`j`th `i32` the offset of target `j`'s address from the table. -/
def HintsJtAt [Kraken.Labels] (d : DataMem) : Prop :=
  let t := (Kraken.label! hintsJtLabel).toBitVec
  Mapped d t 64 ∧ NoWrap t 64 ∧ ∀ j (h : j < 16), ∃ v : BitVec 32,
    BytesAt d (t + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
    t + v.signExtend 64 = (Kraken.label! hintsJtTargets[j]).toBitVec

/-- `decode_hint`'s jump table on the kind, `.LJTI18_0`. A literal list: a label built by string
concatenation does not reduce in the kernel. -/
def decodeHintJt : List Label :=
  [".LLeanvmProverPinDecodeHint_2", ".LLeanvmProverPinDecodeHint_49",
    ".LLeanvmProverPinDecodeHint_35", ".LLeanvmProverPinDecodeHint_41",
    ".LLeanvmProverPinDecodeHint_10", ".LLeanvmProverPinDecodeHint_54",
    ".LLeanvmProverPinDecodeHint_70", ".LLeanvmProverPinDecodeHint_43",
    ".LLeanvmProverPinDecodeHint_81", ".LLeanvmProverPinDecodeHint_29",
    ".LLeanvmProverPinDecodeHint_77", ".LLeanvmProverPinDecodeHint_6",
    ".LLeanvmProverPinDecodeHint_19", ".LLeanvmProverPinDecodeHint_66",
    ".LLeanvmProverPinDecodeHint_4", ".LLeanvmProverPinDecodeHint_37"]

/-- `decode_hint`'s jump table on the tag of a hint whose unused words are not zero, `.LJTI18_1`:
`AllocArm`, `WitnessStack`, `WitnessHeap` to the free of the `Vec` they hold (`.LBB18_64`),
`Print` to its label's (`.LBB18_110`), the rest to the return (`.LBB18_116`). -/
def decodeHintErrJt : List Label :=
  [".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_64", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_64", ".LLeanvmProverPinDecodeHint_64",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_110"]

/-- `drop_glue::<RHint>`'s jump table on the tag, `.LJTI12_0`: `AllocArm`, `WitnessStack`,
`WitnessHeap` to the `Vec` at `16`, `Print` to the `String` at `8`, the rest to the return. A
literal list, as `decodeHintJt`. -/
def rhintDropJt : List Label :=
  [".LIsaRHintRHint_2", ".LIsaRHintRHint_2", ".LIsaRHintRHint_2", ".LIsaRHintRHint_2",
    ".LIsaRHintRHint_3", ".LIsaRHintRHint_2", ".LIsaRHintRHint_3", ".LIsaRHintRHint_3",
    ".LIsaRHintRHint_2", ".LIsaRHintRHint_2", ".LIsaRHintRHint_2", ".LIsaRHintRHint_2",
    ".LIsaRHintRHint_2", ".LIsaRHintRHint_2", ".LIsaRHintRHint_2", ".LIsaRHintRHint_1"]

/-! ## Constants -/

/-- `core::str::validations::UTF8_CHAR_WIDTH`, `from_utf8`'s table: `1` for the bytes below
`0x80`, `0` to `0xC1`, `2` to `0xDF`, `3` to `0xEF`, `4` to `0xF4`, `0` after. -/
def utf8WidthBytes : List UInt8 :=
  List.replicate 128 1 ++ List.replicate 66 0 ++ List.replicate 30 2 ++ List.replicate 16 3 ++
    List.replicate 5 4 ++ List.replicate 11 0

/-- The width table's label. -/
def utf8WidthLabel : Label := ".Lanon.0f363c1c2085502831f1e7e323c26323.199"

/-- The hint map's `reserve_rehash` constant pool, `.LCPI5_0`: sixteen `DELETED` bytes. -/
def rehashPools : List (Label × List UInt8) := [(".LCPI5_0", List.replicate 16 0x80)]

/-- `insert`'s constant pool, `.LCPI22_0`: the words `0`, `-1`. -/
def insertPools : List (Label × List UInt8) :=
  [(".LCPI22_0", List.replicate 8 0 ++ List.replicate 8 0xFF)]

/-- `decode_hint`'s constant pool, `.LCPI18_0`: the `u32` `1`, then twelve zero bytes. -/
def decodeHintPools : List (Label × List UInt8) :=
  [(".LCPI18_0", [1, 0, 0, 0] ++ List.replicate 12 0)]

/-- The empty hash table `start` copies into its map (`HashMap::new`'s `RawTable::NEW`). -/
def emptyTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- The static group of sixteen `EMPTY` control bytes the empty table points to. -/
def emptyGroupLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.14"

/-- **The empty table**: its control pointer the empty group's address, then three zero words
(mask, growth, items); the group sixteen `EMPTY` bytes, 16-aligned. -/
def EmptyTableAt [Kraken.Labels] (d : DataMem) : Prop :=
  let t := (Kraken.label! emptyTableLabel).toBitVec; let g := (Kraken.label! emptyGroupLabel).toBitVec
  WordAt d t 8 g.toNat ∧ BytesAt d (t + 8#64) (List.replicate 24 0) ∧
    BytesAt d g (List.replicate 16 0xFF) ∧ g.toNat % 16 = 0

/-- The read-only regions of `StartStatics` besides `Program::new`'s. -/
def startRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [((Kraken.label! hintsJtLabel).toBitVec, 64), ((Kraken.label! ".LJTI18_0").toBitVec, 64),
    ((Kraken.label! ".LJTI18_1").toBitVec, 64),
    ((Kraken.label! ".LJTI12_0").toBitVec, 64),
    ((Kraken.label! ProverX64V3Clmul.Shim.DecodeOp.tableLabel).toBitVec, 24),
    ((Kraken.label! utf8WidthLabel).toBitVec, 256), ((Kraken.label! emptyTableLabel).toBitVec, 32),
    ((Kraken.label! emptyGroupLabel).toBitVec, 16)] ++
  ProgramNew.jumpTables.map (fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ++
  HashTable.poolRegions (rehashPools ++ insertPools ++ decodeHintPools)

/-- Memory `d'` agrees with `d` on the regions `rs`. -/
def AgreeOn (d d' : DataMem) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)

/-- **Every region of the data `start` and its callees read**: `startRo`, `TABLES`, its
initializer's vtable slot, `clmul`'s and `keccak_f`'s tables. -/
def staticRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  startRo ++ [ProgramNew.tablesRegion, (ProverAsm.Runtime.addrOf Build.X64.gPowInitVtableLabel + 32#64, 8)] ++
    tableRegions Bus.clmulRodata ++ tableRegions Keccak.keccakFTables

/-- **What the data hold**, the runtime at `σ`: `TABLES` built or not (`GPowTablesAt`), its
initializer's vtable, `clmul`'s and `keccak_f`'s tables; the jump tables (`decode_op`'s for every
placement of its code, `Program::new`'s); the width table, the pools and the empty table. -/
def StaticsContent [Host] (σ : RtState) (d : DataMem) : Prop :=
  Build.X64.GPowTablesAt σ d ∧ Build.X64.GPowInitVtableAt d ∧
    (∀ ts ∈ [Bus.clmulRodata, Keccak.keccakFTables], ∀ t ∈ ts, TableDataAt d t) ∧
    HintsJtAt d ∧ RelJtAt d ".LJTI18_0" decodeHintJt ∧ RelJtAt d ".LJTI18_1" decodeHintErrJt ∧
    RelJtAt d ".LJTI12_0" rhintDropJt ∧
    (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k →
      ProverX64V3Clmul.Shim.DecodeOp.TableAt d k) ∧
    (∀ t ∈ ProgramNew.jumpTables, RelJtAt d t.1 t.2) ∧
    TableDataAt d (utf8WidthLabel, utf8WidthBytes) ∧
    HashTable.PoolsAt d (rehashPools ++ insertPools ++ decodeHintPools) ∧ EmptyTableAt d

/-- **The read-only data `start` and its callees read**, the runtime at `σ`, apart from the stack
`stk` and the caller's objects `objs`: what they hold (`StaticsContent`), in any memory that agrees
on their regions and on some blocks `gb` (`TABLES`' buffers); no byte of those regions in `stk` or
an object, each not wrapping around and apart from the GOT slots, the static ones none of the
runtime's. -/
def StartStatics [Host] (σ : RtState) (d : DataMem) (stk : BitVec 64 × Nat)
    (objs : List (BitVec 64 × Nat)) : Prop :=
  StaticsContent σ d ∧ ∃ gb : List (BitVec 64 × Nat),
    (∀ d', AgreeOn d d' (staticRegions ++ gb) → StaticsContent σ d') ∧
    (∀ r ∈ staticRegions ++ gb, NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ i < r.2,
      ¬ InRange stk.1 stk.2 (r.1 + BitVec.ofNat 64 i) ∧
      ∀ o ∈ objs, ¬ InRange o.1 o.2 (r.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ staticRegions, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- **The data kept across writes elsewhere**: in memory `d'` that agrees with `d` outside the
stack `stk`, with a smaller stack `stk'` and objects `objs'` each inside `stk` or one of `objs`. -/
theorem StartStatics.frame [Host] {σ : RtState} {d d' : DataMem} {stk stk' : BitVec 64 × Nat}
    {objs objs' : List (BitVec 64 × Nat)} (h : StartStatics σ d stk objs)
    (hd : ∀ p, ¬ InRange stk.1 stk.2 p → d'.get? p = d.get? p)
    (hstk : ∀ p, InRange stk'.1 stk'.2 p → InRange stk.1 stk.2 p)
    (hobj : ∀ o' ∈ objs', ∀ p, InRange o'.1 o'.2 p →
      InRange stk.1 stk.2 p ∨ ∃ o ∈ objs, InRange o.1 o.2 p) :
    StartStatics σ d' stk' objs' := by
  obtain ⟨-, gb, hc, hr, hown⟩ := h
  have hag : AgreeOn d d' (staticRegions ++ gb) := fun r hr' i hi ↦ hd _ ((hr r hr').2.2 i hi).1
  refine ⟨hc d' hag, gb, fun d'' h'' ↦ hc d'' fun r hr' i hi ↦ (h'' r hr' i hi).trans (hag r hr' i hi),
    fun r hr' ↦ ?_, hown⟩
  obtain ⟨hnw, hgot, hi⟩ := hr r hr'
  refine ⟨hnw, hgot, fun i hlt ↦ ⟨fun hin ↦ (hi i hlt).1 (hstk _ hin), fun o' ho' hin ↦ ?_⟩⟩
  rcases hobj o' ho' _ hin with hs | ⟨o, ho, hin'⟩
  · exact (hi i hlt).1 hs
  · exact (hi i hlt).2 o ho hin'

end

end ProverX64V3Clmul.Shim
