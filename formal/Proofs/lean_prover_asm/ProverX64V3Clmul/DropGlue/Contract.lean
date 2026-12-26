module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunRun
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellHashMap
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsRows
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecutionExecution
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64Vec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64Vec2
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Enumerate
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec2
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec3
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.KeccakGkrOutputClaimOutputClaim
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessWitness
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Shim.Drop.Run

/-!
# Drop glue's contracts (package B-F)

The drop glue of the prover's values that own heap blocks: `segments::run`'s `Run`, `Segment`,
`RowSet`, `Rows`, `Result<(), ExecError>` and `HashMap<u32, Cell>`; `cpu::execute`'s `Execution`
and `Trace`; `prove_execution`'s nested `Vec`s; `keccak_gkr`'s `OutputClaim` and `Witness`.

One contract for all (`GlueSpec`): from a value whose drop frees the heap blocks `bl`, in order,
the runtime takes them back. A drop passes only addresses to `free`, so a value's layout here is the
list of addresses its drop frees (`…Free`), read from memory, and the bytes it reads to find them
(`…Reads`), each inside the value or one of `bl`: the contract asks no element size, and its caller
names the blocks with the sizes its allocations gave them. The layouts are read off the pinned
assembly; a `Vec` is `(cap, ptr, len)` and owns a block only if its capacity is not zero; a hash
table (hashbrown) of `mask + 1` entries of `e` bytes owns, unless `mask` is `0` (the empty
singleton), the block from `ctrl` less the entries' bytes rounded up to `16`.

`ExecuteRunVec` (the `Vec<Option<Out>>` of `segments::run`) calls the out's drop, whose contract is
`OutDropSpec` (the segment worker's, `b-segwout`); its contract is stated there. `Trace`'s two
instances are `DropTraceSpec`'s (`b-tracedrop`). `ExecuteRunShim` and `ExecuteRunShim2` are not drop
glue: each is its job vtable's `call_once` (slot `24` of `.Lanon.fa7bb112913a791c48da4d7d7df50f96.13`
and `.21`), which no code reaches, `drain` calling slot `40`.
-/

namespace ProverX64V3Clmul.DropGlue

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-! ## The contract -/

/-- **A drop glue's precondition**, the value's caller objects `objs` (the bytes it reads, the
value itself first), the blocks `bl` it frees, in order, at the addresses `addrs`, and the bytes it
reads in them `reads`: the runtime's precondition with `S` bytes of stack, the direction flag clear;
the objects data memory, apart from the runtime's memory, the stack and the GOT slots; the blocks
live, distinct, at `addrs`, none of their bytes in an object or on the stack; each read inside a
block. -/
def GluePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (objs : List HeapBlock)
    (addrs : List (BitVec 64)) (reads : List HeapBlock) (bl : List HeapBlock) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Shim.CallerObjs σ m S objs ∧ (∀ o ∈ objs, GotApart o.1 o.2) ∧
    bl.map (·.1) = addrs ∧ bl.Nodup ∧ (∀ b ∈ bl, b ∈ σ.live ∧ 0 < b.2) ∧
    (∀ b ∈ bl, ∀ i < b.2, (∀ o ∈ objs, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)) ∧
      ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ reads, ∃ b ∈ bl, Shim.Drop.Within r.1 r.2 b.1 b.2

/-- **A drop glue's postcondition**: the runtime takes the blocks `bl` back, memory changing only in
its memory, the stack and the blocks, a freed block may be gone from memory, the live blocks without them,
the direction flag clear. -/
def GluePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bl : List HeapBlock)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPostRel rt S σ σ' (InBlocks bl) (InBlocks bl) m m' ∧ σ'.live = eraseAll bl σ.live ∧ m'.df = false

/-- **The contract of a drop glue at `entry`** whose value at RDI (the `size` bytes of it the drop
reads) frees the addresses
`free d a`, reading `reads d a` in its blocks, when `ok d a` holds. -/
def GlueSpec [Host] (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! entry)
    (fun m ↦ ok m.dmem (reg m .rdi) ∧
      GluePre rt S σ [(reg m .rdi, size)] (free m.dmem (reg m .rdi)) (reads m.dmem (reg m .rdi)) bl m)
    (GluePost rt S σ bl)

/-! ## Layouts: the addresses a drop frees, and what it reads -/

/-- Word `k` of the value at `a`, as an address. -/
def ptrOf (d : DataMem) (a : BitVec 64) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (fieldOf d a k)

/-- The `Vec` at `a`'s buffer, unless its capacity is `0`. -/
def vecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 0 then [] else [ptrOf d a 1]

/-- An `Option<Vec<T>>` at `a` (`None` the capacity `2 ^ 63`): its buffer, if it is `Some` with a
nonzero capacity (the drop tests the capacity as a signed number). -/
def optVecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 0 ∨ 2 ^ 63 ≤ fieldOf d a 0 then [] else [ptrOf d a 1]

/-- The `n` elements of `size` bytes from `p`, each's addresses `f`, in order. -/
def arrayFree (size : Nat) (p : BitVec 64) (n : Nat) (f : BitVec 64 → List (BitVec 64)) :
    List (BitVec 64) :=
  (List.range n).flatMap fun j ↦ f (p + BitVec.ofNat 64 (size * j))

/-- A `Vec<Vec<T>>` at `a`: each inner `Vec`'s buffer, then the outer's. -/
def vecVecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 24 (ptrOf d a 1) (fieldOf d a 2) (vecFree d) ++ vecFree d a

/-- What a `Vec<Vec<T>>`'s drop reads in its blocks: the outer buffer's `len` headers. -/
def vecVecReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  if fieldOf d a 2 = 0 then [] else [(ptrOf d a 1, 24 * fieldOf d a 2)]

/-- **A `Vec` at `a` whose drop reads its elements holds no more than its capacity** (Rust's
`len ≤ cap`). Then a `Vec` with elements owns its buffer, the block that holds what the drop reads,
which it frees after them: without it, the elements could lie in a block the drop already freed,
which `free` may overwrite. -/
def VecOk (d : DataMem) (a : BitVec 64) : Prop := fieldOf d a 2 ≤ fieldOf d a 0

/-- `k` values of `stride` bytes from `a`, each's addresses `f`. -/
def fieldsFree (stride k : Nat) (a : BitVec 64) (f : BitVec 64 → List (BitVec 64)) :
    List (BitVec 64) :=
  arrayFree stride a k f

/-- `k` values of `stride` bytes from `a`, each's reads `f`. -/
def fieldsReads (stride k : Nat) (a : BitVec 64) (f : BitVec 64 → List HeapBlock) : List HeapBlock :=
  (List.range k).flatMap fun j ↦ f (a + BitVec.ofNat 64 (stride * j))

/-- **A hash table's block**, entries of `e` bytes, from its control bytes `ctrl` and bucket mask
`mask`: none for the empty singleton. -/
def tableFree (e : Nat) (ctrl : BitVec 64) (mask : Nat) : List (BitVec 64) :=
  if mask = 0 then [] else [ctrl - BitVec.ofNat 64 ((e * (mask + 1) + 15) / 16 * 16)]

/-- A hash table's allocation fits (its `Layout`, below `2 ^ 63` bytes): the drop's overflow test
then never holds. -/
def TableFits (e mask : Nat) : Prop := (e * (mask + 1) + 15) / 16 * 16 + mask + 1 + 16 < 2 ^ 63

/-! ### `segments::run` -/

/-- `Rows<T>` (`{ chunks: Vec<Vec<T>>, len }`, 32 bytes): the chunks'. -/
def rowsFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) := vecVecFree d a

/-- `RowSet`: its six `Rows`, 32 bytes apart. -/
def rowSetFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) := fieldsFree 32 6 a (rowsFree d)

def rowSetReads (d : DataMem) (a : BitVec 64) : List HeapBlock := fieldsReads 32 6 a (vecVecReads d)

/-- `k` values of `stride` bytes from `a`, each a `Vec<Vec<T>>` first, each `VecOk`. -/
def FieldsOk (stride k : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ j < k, VecOk d (a + BitVec.ofNat 64 (stride * j))

/-- Each of a `RowSet`'s six `Rows` within its chunks' capacity. -/
def RowSetOk (d : DataMem) (a : BitVec 64) : Prop := FieldsOk 32 6 d a

/-- `Run`: two `Vec`s at `0` and `24`, the `RowSet` at `48`, `prof: Option<Vec<u64>>`
at `240`. -/
def runFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  vecFree d a ++ vecFree d (a + 24#64) ++ rowSetFree d (a + 48#64) ++ optVecFree d (a + 240#64)

/-- `Result<(), ExecError>`: `Ok` the word `2 ^ 64 - 1` at `0`; an `ExecError`'s `site`
`String` at `0`, then its fault's: `Fault::Witness` (tag `5`, the `u32` at `24`) owns a `String` at
`32`. -/
def execResultFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 2 ^ 64 - 1 then [] else
    vecFree d a ++ (if wordOf d (a + 24#64) 4 = 5 then vecFree d (a + 32#64) else [])

/-- `HashMap<u32, Cell>`'s drop takes the table's control bytes (RDI) and bucket mask (RSI);
entries of `40` bytes. -/
def cellMapFree (ctrl : BitVec 64) (mask : Nat) : List (BitVec 64) := tableFree 40 ctrl mask

/-- Whether bucket `i` of the table at `ctrl` is full: its control byte below `0x80`. -/
def full (d : DataMem) (ctrl : BitVec 64) (i : Nat) : Bool := bucketFull d ctrl i

/-- `HashMap<u32, Vec<u32>>` at `h` (`links`, 32-byte entries, the `Vec` at `8`): each full
bucket's `Vec`, by index, then the table. -/
def linksFree (d : DataMem) (h : BitVec 64) : List (BitVec 64) :=
  let ctrl := ptrOf d h 0
  let mask := fieldOf d h 1
  if mask = 0 then [] else
    ((List.range (mask + 1)).filter (full d ctrl)).flatMap
        (fun i ↦ vecFree d (ctrl - BitVec.ofNat 64 (32 * (i + 1)) + 8#64)) ++
      tableFree 32 ctrl mask

/-- What `links`' drop reads in its table: the control bytes, sixteen past the last bucket's, and
the full buckets. -/
def linksReads (d : DataMem) (h : BitVec 64) : List HeapBlock :=
  let ctrl := ptrOf d h 0
  let mask := fieldOf d h 1
  if mask = 0 then [] else
    (ctrl, mask + 1 + 16) ::
      ((List.range (mask + 1)).filter (full d ctrl)).map
        fun i ↦ (ctrl - BitVec.ofNat 64 (32 * (i + 1)), 32)

/-- **`links` is well formed**: unless empty, `mask + 1` a power of two, the control bytes
16-aligned (the drop scans them with `vmovdqa`), exactly `items` (word `3`) full buckets, the
allocation fitting. -/
def LinksOk (d : DataMem) (h : BitVec 64) : Prop :=
  fieldOf d h 1 ≠ 0 →
    (fieldOf d h 1 + 1).isPowerOfTwo ∧ fieldOf d h 0 % 16 = 0 ∧
    ((List.range (fieldOf d h 1 + 1)).filter (full d (ptrOf d h 0))).length = fieldOf d h 3 ∧
    TableFits 32 (fieldOf d h 1)

/-- `Segment`: `seeds: HashMap<u32, Cell>` at `88` (40-byte entries), `overlay:
HashMap<u32, Over>` at `120` (48), `links` at `152`, `events`, `fixups`, `pending` (`Vec`s at `0`,
`24`, `48`), `cache: HashMap<u64, u32>` at `192` (16). -/
def segFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  tableFree 40 (ptrOf d a 11) (fieldOf d a 12) ++ tableFree 48 (ptrOf d a 15) (fieldOf d a 16) ++
    linksFree d (a + 152#64) ++ vecFree d a ++ vecFree d (a + 24#64) ++ vecFree d (a + 48#64) ++
    tableFree 16 (ptrOf d a 24) (fieldOf d a 25)

def segReads (d : DataMem) (a : BitVec 64) : List HeapBlock := linksReads d (a + 152#64)

/-- The segment's tables fit, and `links` is well formed. -/
def SegOk (d : DataMem) (a : BitVec 64) : Prop :=
  TableFits 40 (fieldOf d a 12) ∧ TableFits 48 (fieldOf d a 16) ∧ LinksOk d (a + 152#64) ∧
    TableFits 16 (fieldOf d a 25)

/-! ### `cpu::execute` -/

/-- `Trace`: its six `Rows`, then `bytecode_count: Vec<u32>` at `192`. -/
def traceFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  rowSetFree d a ++ vecFree d (a + 192#64)

/-- `Execution`: `mem.pages: Vec<Box<[Cell; PAGE]>>` at `0` (each page, then the buffer),
`unconstrained_reads: Vec<u32>` at `32`, the `Trace` at `56`. -/
def executionFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 8 (ptrOf d a 1) (fieldOf d a 2) (fun e ↦ [ptrOf d e 0]) ++ vecFree d a ++
    vecFree d (a + 32#64) ++ traceFree d (a + 56#64)

def executionReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  (if fieldOf d a 2 = 0 then [] else [(ptrOf d a 1, 8 * fieldOf d a 2)]) ++
    rowSetReads d (a + 56#64)

/-- The pages' `Vec` and the trace's `Rows` within their capacities. -/
def ExecutionOk (d : DataMem) (a : BitVec 64) : Prop := VecOk d a ∧ RowSetOk d (a + 56#64)

/-! ### `prove_execution`'s and `keccak_gkr`'s values -/

/-- `[Vec<F192>; 2]`. -/
def vec2Free (d : DataMem) (a : BitVec 64) : List (BitVec 64) := fieldsFree 24 2 a (vecFree d)

/-- `k` `Vec<Vec<T>>`s, 24 bytes apart: `(Vec<Vec<F64>>, Vec<Vec<F64>>)` (`k = 2`),
`[Vec<Vec<F192>>; 3]` (`k = 3`). -/
def vecVecsFree (k : Nat) (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  fieldsFree 24 k a (vecVecFree d)

def vecVecsReads (k : Nat) (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  fieldsReads 24 k a (vecVecReads d)

/-- An `array::IntoIter<Vec<F192>, 3>` at `a` (`alive` at `0`, the array at `16`): its alive
`Vec`s'. -/
def intoIter3Free (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 24 (a + 16#64 + BitVec.ofNat 64 (24 * fieldOf d a 0)) (fieldOf d a 1 - fieldOf d a 0)
    (vecFree d)

/-- `Enumerate<Zip<Zip<IntoIter<…, 3>, IntoIter<…, 3>>, IntoIter<…, 3>>>`: the three iterators', at
`0`, `88` and `192`. -/
def enumerateFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  intoIter3Free d a ++ intoIter3Free d (a + 88#64) ++ intoIter3Free d (a + 192#64)

/-- Each iterator's `alive` range inside its array. -/
def EnumerateOk (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ o ∈ [0, 88, 192], fieldOf d (a + BitVec.ofNat 64 o) 0 ≤ fieldOf d (a + BitVec.ofNat 64 o) 1 ∧
    fieldOf d (a + BitVec.ofNat 64 o) 1 ≤ 3

/-- `OutputClaim`: `instance`, `weights`, `block_weights` (`Vec`s at `0`, `24`, `48`). -/
def outputClaimFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) := fieldsFree 24 3 a (vecFree d)

/-- `Witness`: `extents: Vec<Extent>` at `0` (40 bytes, each's `words` `Vec` at `0`), then
`padding: Option<Extent>` at `24` (its `words`' capacity the niche). -/
def witnessFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 40 (ptrOf d a 1) (fieldOf d a 2) (vecFree d) ++ vecFree d a ++ optVecFree d (a + 24#64)

def witnessReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  if fieldOf d a 2 = 0 then [] else [(ptrOf d a 1, 40 * fieldOf d a 2)]

/-! ## The contracts -/

variable [Host]

def RowsDropSpec := GlueSpec ProverX64V3Clmul.Execute.TraceRowsRows.entryLabel 24
  VecOk rowsFree vecVecReads
def RowSetDropSpec := GlueSpec ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel 184
  RowSetOk rowSetFree rowSetReads
def RunDropSpec := GlueSpec ProverX64V3Clmul.Execute.ExecuteRunRun.entryLabel 256
  (fun d a ↦ RowSetOk d (a + 48#64)) runFree fun d a ↦ rowSetReads d (a + 48#64)
def ExecResultDropSpec := GlueSpec ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.entryLabel 48
  (fun _ _ ↦ True) execResultFree fun _ _ ↦ []
def SegmentDropSpec := GlueSpec ProverX64V3Clmul.Execute.SegmentsSegmentSegment.entryLabel 208
  SegOk segFree segReads
def ExecutionDropSpec := GlueSpec ProverX64V3Clmul.Execute.ExecuteExecutionExecution.entryLabel 264
  ExecutionOk executionFree executionReads
/-- **`drop_glue::<Trace>`'s pinned copy** (`Execute.TraceTraceTrace2`, `.Lfunc_begin14`), which
`drop_glue::<Execution>` tail-calls on its trace (`addq $56, %rbx`, `jmp`): the `RowSet`'s six `Rows`, then
`bytecode_count`'s capacity and buffer (`cmpq $0, 192(%rbx)`, `movq 200(%rbx), %rdi`), 208 bytes read. Glue form of
`DropTraceSpec`'s instance, for a trace that need not hold a model trace. -/
def TraceDropSpec := GlueSpec ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel 208
  RowSetOk traceFree rowSetReads
def VecVecDropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264F64Vec.entryLabel 24
  VecOk vecVecFree vecVecReads
def VecVec2DropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264F64Vec2.entryLabel 48
  (FieldsOk 24 2) (vecVecsFree 2) (vecVecsReads 2)
def VecVec3DropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264x3F192Vec3.entryLabel 72
  (FieldsOk 24 3) (vecVecsFree 3) (vecVecsReads 3)
def Vec2DropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264x3F192Vec2.entryLabel 40
  (fun _ _ ↦ True) vec2Free fun _ _ ↦ []
def EnumerateDropSpec := GlueSpec ProverX64V3Clmul.Field.Gf264x3F192Enumerate.entryLabel 280
  EnumerateOk enumerateFree fun _ _ ↦ []
def OutputClaimDropSpec := GlueSpec ProverX64V3Clmul.KeccakGkr.KeccakGkrOutputClaimOutputClaim.entryLabel
  64 (fun _ _ ↦ True) outputClaimFree fun _ _ ↦ []
def WitnessDropSpec := GlueSpec ProverX64V3Clmul.KeccakGkr.WitnessWitnessWitness.entryLabel 40
  VecOk witnessFree witnessReads

/-- **`HashMap<u32, Cell>`'s drop** (`RawTableInner::drop_inner_table`'s instance), on the table's
control bytes (RDI) and bucket mask (RSI); no caller object. -/
def CellMapDropSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! ProverX64V3Clmul.Execute.ExecuteCellHashMap.entryLabel)
    (fun m ↦ TableFits 40 (reg m .rsi).toNat ∧
      GluePre rt S σ [] (cellMapFree (reg m .rdi) (reg m .rsi).toNat) [] bl m)
    (GluePost rt S σ bl)

end

end ProverX64V3Clmul.DropGlue
