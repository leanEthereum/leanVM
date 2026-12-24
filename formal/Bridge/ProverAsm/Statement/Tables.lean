module

public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The read-only data the prover's entry points read

A contract of an entry point whose code reads read-only data (the constant pools `.LCPI<n>_<k>`, tables
`.Lanon…`) takes it as a hypothesis: each table, a label and its bytes, holds them at the label's address,
apart from the stack and aligned as the code's loads need (`TableDataAt`, `TableAt`, `TablesAt`). The Keccak contracts
(`Statement/Keccak/Contracts.lean`) and the commitment's (`Statement/Commit/X64.lean`) share these. A contract whose
call allocates or dispatches also takes the data it reads to be none of the runtime's and none of the pool's
(`RodataSafe`), which those calls may write.
-/

@[expose] public section

namespace ProverAsm.Statement

open NativeRustcX64 ProverAsm.Runtime

/-- The alignment a table's address needs: `32` for the tables the code reads with an aligned 32-byte move
(`vmovdqa`, which faults on a misaligned address in Kraken's semantics as on the machine), which the assembly
places in `.rodata.cst32` with `.p2align 5`: Keccak's `.LCPI202_0` to `.LCPI202_2`, `.LCPI203_0`,
`.LCPI203_1`, `twiddle`'s `.LCPI638_0`, `standard`'s `.LCPI615_0` to `.LCPI615_12`, `run_layers`' closures'
`.LCPI635_0`, `.LCPI636_0` and `.LCPI637_0`, the opening's `.LCPI648_2` and `.LCPI660_2`, and the bus's `.LCPI384_0`,
`.LCPI384_1`, `.LCPI384_3`, `.LCPI384_5`, `.LCPI384_7`, `.LCPI336_0`, `.LCPI336_6`, `.LCPI308_0` and the other
32-byte constants of its lists (`Statement/Bus/Layout.lean`), `Flushes::state_derived`'s `.LCPI1181_0` and the 32-byte
constants of `flushesRodata`; `16` for those
it reads with an aligned 16-byte move, which the assembly places in `.rodata.cst16` with `.p2align 4`:
`standard`'s `.LCPI615_15`, `F64::inv`'s `.LCPI747_0`, the
opening's `.LCPI648_0`, `.LCPI648_1`, `.LCPI660_0` and `.LCPI660_1`, and the bus's `.LCPI384_2`, `.LCPI384_6`,
`.LCPI336_5` and the other 16-byte constants of its lists, and the opening's `.LCPI656_0` and its callees'
(`Whir.X64.recCalleeTables`, `foldRowsTables`) at 32 or 16 as the assembly places them; `keccak_gkr`'s `open`'s
`.LCPI256_0` to `.LCPI256_7` at 32 and `.LCPI223_0`, `.LCPI227_0`, `.LCPI253_0`, `.LCPI254_0`, `.LCPI259_0` at 16;
the transpose masks of `keccak_gkr`'s `block` closures (`.LCPI207_4`, `.LCPI209_4`, `.LCPI213_4`, `.LCPI214_4`) at 32
and the witness build's `.LCPI325_0` at 16; the tables' fills' `.LCPI420_0`, `.LCPI420_1` and
`KeccakTable::padding`'s `.LCPI418_0` to `.LCPI418_5` at 32, `clmul`'s `.LCPI1155_1` to `.LCPI1155_3`, `.LCPI420_3` to
`.LCPI420_5` and `.LCPI426_0` at 16;
`1` for the others (`open`'s `.LCPI263_1` to `.LCPI266_1`, single bytes in `.rodata` that `vpbroadcastb` reads,
among them). -/
def tableAlign (l : Label) : Nat :=
  if l ∈ [".LCPI202_0", ".LCPI202_1", ".LCPI202_2", ".LCPI203_0", ".LCPI203_1", ".LCPI638_0", ".LCPI648_2",
      ".LCPI660_2", ".LCPI384_0", ".LCPI384_1", ".LCPI384_3", ".LCPI384_5", ".LCPI384_7", ".LCPI336_0",
      ".LCPI336_6", ".LCPI308_0",
      ".LCPI1167_0", ".LCPI311_0", ".LCPI355_0", ".LCPI356_0", ".LCPI357_0", ".LCPI358_0", ".LCPI382_1",
      ".LCPI394_0", ".LCPI396_0", ".LCPI398_0", ".LCPI398_1", ".LCPI398_2", ".LCPI398_3", ".LCPI400_1", ".LCPI402_0",
      ".LCPI404_0", ".LCPI758_0", ".LCPI759_0",
      ".LCPI615_0", ".LCPI615_1", ".LCPI615_2", ".LCPI615_3", ".LCPI615_4", ".LCPI615_5", ".LCPI615_6",
      ".LCPI615_7", ".LCPI615_8", ".LCPI615_9", ".LCPI615_10", ".LCPI615_11", ".LCPI615_12", ".LCPI635_0",
      ".LCPI636_0", ".LCPI637_0",
      ".LCPI664_1", ".LCPI664_2", ".LCPI664_3", ".LCPI664_4", ".LCPI664_5", ".LCPI664_6", ".LCPI664_7",
      ".LCPI664_8", ".LCPI668_0", ".LCPI669_0", ".LCPI685_0", ".LCPI688_0", ".LCPI688_6", ".LCPI690_0",
      ".LCPI695_0", ".LCPI720_0", ".LCPI723_0", ".LCPI731_0",
      ".LCPI256_0", ".LCPI256_1", ".LCPI256_2", ".LCPI256_3", ".LCPI256_4", ".LCPI256_5", ".LCPI256_6",
      ".LCPI256_7", ".LCPI207_4", ".LCPI209_4", ".LCPI213_4", ".LCPI214_4", ".LCPI420_0", ".LCPI420_1",
      ".LCPI418_0", ".LCPI418_1", ".LCPI418_2", ".LCPI418_3", ".LCPI418_4", ".LCPI418_5", ".LCPI1181_0",
      ".LCPI1182_0", ".LCPI1184_0", ".LCPI1187_0", ".LCPI1188_0", ".LCPI1191_0", ".LCPI1194_0",
      ".LCPI1189_0", ".LCPI1189_1", ".LCPI1189_2", ".LCPI1189_3", ".LCPI1189_4", ".LCPI1189_5", ".LCPI1189_6",
      ".LCPI1189_7", ".LCPI1189_8", ".LCPI1189_9", ".LCPI1189_10", ".LCPI1189_11",
      ".LCPI1172_0", ".LCPI1172_1", ".LCPI1172_2", ".LCPI1172_3", ".LCPI1172_4", ".LCPI1172_5", ".LCPI1172_6",
      ".LCPI1172_7", ".LCPI1172_8", ".LCPI1172_9", ".LCPI1172_10", ".LCPI1172_11", ".LCPI1172_12", ".LCPI1172_13",
      ".LCPI1172_14", ".LCPI1172_15", ".LCPI1172_16", ".LCPI1172_17", ".LCPI1172_18", ".LCPI1172_19",
      ".LCPI1172_20", ".LCPI1172_21", ".LCPI1172_22"] then 32
  else if l ∈ [".LCPI1155_1", ".LCPI1155_2", ".LCPI1155_3", ".LCPI1161_0", ".LCPI648_0", ".LCPI648_1", ".LCPI660_0", ".LCPI660_1", ".LCPI384_2", ".LCPI384_6",
      ".LCPI336_5",
      ".LCPI332_1", ".LCPI332_6", ".LCPI382_0", ".LCPI382_2", ".LCPI383_0", ".LCPI385_0", ".LCPI386_0", ".LCPI747_0",
      ".LCPI751_0", ".LCPI756_0", ".LCPI758_1", ".LCPI761_0", ".LCPI763_1",
      ".LCPI615_15",
      ".LCPI114_0", ".LCPI656_0", ".LCPI664_0", ".LCPI667_0", ".LCPI668_1", ".LCPI670_0", ".LCPI672_0",
      ".LCPI677_0", ".LCPI685_8", ".LCPI686_0", ".LCPI687_0", ".LCPI690_1", ".LCPI693_0", ".LCPI720_1",
      ".LCPI723_1", ".LCPI764_1",
      ".LCPI223_0", ".LCPI227_0", ".LCPI253_0", ".LCPI254_0", ".LCPI259_0", ".LCPI325_0",
      ".LCPI1155_1", ".LCPI1155_2", ".LCPI1155_3", ".LCPI420_3", ".LCPI420_4", ".LCPI420_5", ".LCPI426_0"] then 16 else 1

/-- The lowest address of the `n` bytes below RSP. -/
def stackOf (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

section
variable [Kraken.Labels]

/-- The `len` bytes from `a` are data memory, do not wrap around, and are apart from the `n` bytes
of stack below RSP and the return address. -/
def BufAt (m : MachineData) (n : Nat) (a : BitVec 64) (len : Nat) : Prop :=
  Mapped m.dmem a len ∧ NoWrap a len ∧ Apart a len (stackOf m n) (n + 8)

/-- The table `t` holds its bytes at its label in `d`, aligned to `tableAlign t.1`. -/
def TableDataAt (d : DataMem) (t : Label × List UInt8) : Prop :=
  BytesAt d (Kraken.label! t.1).toBitVec t.2 ∧ (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- The table `t` holds its bytes at its label, aligned to `tableAlign t.1` (`TableDataAt`), apart from the
stack. -/
def TableAt (m : MachineData) (n : Nat) (t : Label × List UInt8) : Prop :=
  TableDataAt m.dmem t ∧ BufAt m n (Kraken.label! t.1).toBitVec t.2.length

/-- Each table of `ts` holds its bytes at its label, apart from the stack. -/
def TablesAt (m : MachineData) (n : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, TableAt m n t

/-- The tables' regions: each label's address and its byte count. -/
def tableRegions (ts : List (Label × List UInt8)) : List (BitVec 64 × Nat) :=
  ts.map fun t ↦ ((Kraken.label! t.1).toBitVec, t.2.length)

/-- **The regions of vtables**, each `(vtable, bytes)` of `vs`: the vtable's whole object, its byte count the pinned
assembly's `.size` of its label. A contract whose code reads a vtable after a call that allocates or dispatches
takes these regions as read-only data (`Regions`, `RodataSafe`), as it does its tables. -/
def vtableRegions (vs : List (Label × Nat)) : List (BitVec 64 × Nat) :=
  vs.map fun v ↦ (addrOf v.1, v.2)

/-- **`dyn Fn` vtables with their sizes**, each `(vtable, closure)` of `vs` (`VtablesAt`): `vtableCall + 8` bytes
(`drop`, `size`, `align`, `call_once`, `call_mut`, `call`; the pinned assembly's `.size …, 48`, as
`.Lanon.8452a034753561ef8dfe2924a1481160.188` at assembly line 454732). The pool's `drain` reads only the `call` word
of a job's vtable (`movq 40(%r13), %r13`, assembly line 234243), and a sink's caller only that word too
(`callq *40(%r8)`). -/
def dispatchVtables (vs : List (Label × Label)) : List (Label × Nat) :=
  vs.map fun v ↦ (v.1, vtableCall + 8)

/-- **The regions of local-dynamic `tls_index`es**, each at an address of `ts`: 16 bytes, the GOT pair the linker
makes for a `…@TLSLD` operand (`leaq …IN_TASK…@TLSLD(%rip), %rdi`, the pinned assembly's line 27987), the module
id (`R_X86_64_DTPMOD64`) and the offset `0`, written by the loader before the program runs, which
`__tls_get_addr` reads (`TlsGetAddrSpec`). They are not function slots of the runtime's GOT (`GotSlots`). A
contract whose code calls `__tls_get_addr` after a call that allocates or dispatches takes these regions as
read-only data (`Regions`, `RodataSafe`), as it does its tables; `IN_TASK`'s is at `inTaskTlsIndexLabel`,
`WORKER_ID`'s at `workerIdTlsIndexLabel` (`leaq …WORKER_ID…@TLSLD(%rip), %rdi`, line 313712 in `mle_eval_par`'s
trampoline). -/
def tlsIndexRegions (ts : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  ts.map fun t ↦ (t, 16)

/-- **A local-dynamic `tls_index` at `t`** in `d` (`tlsIndexRegions`): its 16 bytes data memory, not wrapping
around, and its offset word (the second) `0`, so `__tls_get_addr` returns the thread's block itself. -/
abbrev TlsIndexAt (d : DataMem) (t : BitVec 64) : Prop :=
  Mapped d t 16 ∧ NoWrap t 16 ∧ WordAt d (t + 8#64) 8 0

/-- The `len` bytes from `a`, written, are apart from each of the tables. -/
def ApartTables (a : BitVec 64) (len : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, Apart a len (Kraken.label! t.1).toBitVec t.2.length

end

/-- **Read-only data no call can write**: each region of `rs` (the tables a contract reads,
`GLOBAL_PANIC_COUNT`, the round constants) is data memory of `d` (`Mapped`: the loader maps `.rodata`,
`.data.rel.ro` and the statics' sections, which the ELF's `PT_LOAD` segments give, a trusted fact), and no byte of
it is the runtime's or the memory of the pool at `pool` with `T` workers at `wp`, which the allocator's calls
(`RtPost`) and a dispatch (`DispatchMem`) may write. -/
def RodataSafe (σ : RtState) (pool wp : BitVec 64) (T : Nat) (d : DataMem) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, Mapped d r.1 r.2 ∧
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ PoolMem pool wp T d (r.1 + BitVec.ofNat 64 i)

end ProverAsm.Statement

end
