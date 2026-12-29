module

public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Model.End.Entry
public import ProverAsm.Model.End.Repr
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Bus.Layout

/-!
# `isa::Program::new`'s contract, and its callees'

`Program::new(out, compiled)` (`crates/isa/src/program.rs`, `.Lfunc_begin188` of
`rustc_prover/shim/asm/prover-x86v3clmul.s`), which `start` calls at `.LBB19_133`: RDI the 216-byte
`Result<Program, VerifierError>`, RSI the 128-byte `CompiledProgram` it takes by value. It stacks the
instructions' tuples (`encode`, through `g_pow`), checks them (`Bytecode::new`'s
`is_valid_encoding_of_a_leanisa_program`), hashes the IV (`keccak_hash`) and cuts the stacked words
into blocks (a `BTreeMap<u64, Vec<u16>>` per block, collected and sorted by `driftsort_main`).

* `ProgramNewSpec`: on a `CompiledProgram` holding `prog` and `hints` (`CompiledAt`, its blocks `cbl`
  live), the result is `programNewE prog`: its failure as the niche `-1` and `BytecodeShape` (`24`),
  the compiled program dropped (`cbl` given back); or the program, its first 124 bytes the compiled
  program's, the rest the stacked bytecode (`StackedAt`) with the blocks `nbl` it adds
  (`stackedBlocks`), handed out by the call. The run may also stop (`SpecOrStop`: an allocation
  failure, or a stop of `TABLES`' initializer, whose contract `GPowInitSpec` is a `SpecOrStop`).
  `g_pow`'s `TABLES` may be built on the way (`GPowTablesAt` before and after).
* `GPowSpec`: `g_pow(e)` returns `(g^e).lane` (`Model.Shim.gPowWord`), building `TABLES` if needed,
  or stops (`SpecOrStop`, as its initializer's contract).
* `KeccakHashSpec`: `keccak_hash(out, data, len)` writes Keccak-256 of the `len` bytes at `data`.
* `DriftsortBcSpec`: `driftsort_main` on a slice of `(K, Vec<u16>)` (32 bytes) by its `Vec`'s length:
  the slice ends a permutation of itself.
* `CompiledDropSpec`: `drop_glue::<CompiledProgram>` gives the compiled program's blocks back.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Model.End
open ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)

@[expose] public section

/-! ## Labels -/

/-- `<isa::program::Program>::new`. -/
def programNewLabel : Label := "_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new"

/-- `isa::program::g_pow`. -/
def gPowLabel : Label := "_RNvNtCsd8h9mZOP97a_3isa7program5g_pow"

/-- `verifier::hash::keccak_hash`. -/
def keccakHashLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier4hash11keccak_hash"

/-- `driftsort_main::<(K, Vec<u16>), _, Vec<(K, Vec<u16>)>>` for `Bytecode::new`'s
`members.sort_by_key(|(_, at)| at.len())`. -/
def driftsortBcLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTNtNtCs2L9M1WNSt1a_8verifier5field1KINtNtCsgFX3jaOk65H_5alloc3vec3VectEENCINvMNtB1E_5sliceSBZ_11sort_by_keyjNCNCNvMNtB14_8bytecodeNtB2Q_8Bytecode3news_0s0_0E0IB1A_BZ_EEB14_"

/-- `core::ptr::drop_glue::<isa::CompiledProgram>`. -/
def compiledDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtCsd8h9mZOP97a_3isa15CompiledProgramEBD_"

/-! ## The model -/

/-- `Program::new` on the instructions `prog`: `programNew`, which consults no allocation oracle
(its allocations' failures stop the run). -/
def programNewE (prog : List Op) : Except Nat (Array Nat) :=
  (ProverAsm.Model.Shim.programNew prog).run' []

/-- `VerifierError::BytecodeShape`'s discriminant, word `1` of a failed result. -/
def bytecodeShape : Nat := 24

section
variable [Kraken.Labels]

/-! ## The constants the callees read -/

/-- `TABLES` (56 bytes at `gPowTablesLabel`). -/
def tablesRegion : BitVec 64 × Nat := (addrOf gPowTablesLabel, 56)

/-- The read-only data `Program::new`'s callees read: `clmul`'s (`g_pow`, `TABLES`' initializer)
and `keccak_f`'s round constants (`keccak_hash`), at their labels (`TablesAt`), none of the
runtime's and apart from the regions `rs`. -/
def ConstsOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ ts ∈ [Bus.clmulRodata, Keccak.keccakFTables], TablesAt m S ts ∧
    RegionsApart (tableRegions ts) rs ∧ ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- `g_pow`'s `TABLES` built or not (`GPowTablesAt`), off the stack, apart from the runtime's GOT
slots, from the regions `rs` and from every live block (its buffers among them); its initializer's
vtable holding the closure, its slot off the
stack. -/
def TablesOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  GPowTablesAt σ m.dmem ∧ OffStack m S tablesRegion.1 56 ∧ GotApart tablesRegion.1 56 ∧
    RegionsApart [tablesRegion] rs ∧ (∀ b ∈ σ.live, Apart b.1 b.2 tablesRegion.1 56) ∧
    GPowInitVtableAt m.dmem ∧
    OffStack m S (addrOf gPowInitVtableLabel + 32#64) 8

/-- `Program::new`'s jump tables: `.LJTI188_0` on the `Op`'s tag (`encode`'s arms) and `.LJTI188_1`
on the opcode's index (`is_valid_encoding_of_a_leanisa_program`'s), each `.long target - table`;
the targets by the names the ingestion gives the function's local labels (`.LBB188_19` is
`.LProgramNew_19`). -/
def jumpTables : List (Label × List Label) :=
  [(".LJTI188_0", [".LProgramNew_19", ".LProgramNew_27", ".LProgramNew_34", ".LProgramNew_39",
      ".LProgramNew_46", ".LProgramNew_53"]),
   (".LJTI188_1", [".LProgramNew_102", ".LProgramNew_102", ".LProgramNew_104", ".LProgramNew_126",
      ".LProgramNew_102", ".LProgramNew_121"])]

/-- **The jump tables** in `d`, as the linker writes them: each table's `4 j` bytes data memory, not
wrapping around, its `j`th `i32` the offset of target `j`'s address from the table; none of their
bytes the runtime's, on the call's stack or in the regions `rs`. -/
def JumpTablesOk (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ t ∈ jumpTables, let a := (Kraken.label! t.1).toBitVec
    OffStack m S a (4 * t.2.length) ∧ Mapped m.dmem a (4 * t.2.length) ∧
    RegionsApart [(a, 4 * t.2.length)] rs ∧ (∀ i < 4 * t.2.length, ¬ σ.own (a + BitVec.ofNat 64 i)) ∧
    ∀ j (h : j < t.2.length), ∃ v : BitVec 32,
      BytesAt m.dmem (a + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
      a + v.signExtend 64 = (Kraken.label! t.2[j]).toBitVec

/-- The blocks live at `σ'` but not at `σ` are among `bl` or `TABLES`' buffers. -/
def NewLiveIn (σ σ' : RtState) (d' : DataMem) (bl : List HeapBlock) : Prop :=
  ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ bl ∨ b ∈ gPowBlocks d'

/-! ## `Program::new` -/

/-- `Program::new(out, compiled)`'s precondition (RDI, RSI), the runtime at `σ`: the runtime's, the
direction flag clear, RSP `8` modulo `16`, the stack off the live blocks (`TABLES`' buffers among
them); RSI's 128 bytes `cbs` holding the instructions `prog` and the hint map `hints`
(`CompiledAt`, read through the restriction to its blocks `cbl`, `compiledBlocks`), `cbl` live and
pairwise distinct; the slot, the compiled program and `cbl` data memory, apart from the runtime's
memory, the call's stack, the GOT slots and each other; `TABLES`, the callees' constants and the
jump tables. -/
def ProgramNewPre (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (hints : List (Nat × List RHint)) (cbl : List HeapBlock) (m : MachineData) : Prop :=
  let res := reg m .rdi; let cp := reg m .rsi
  let objs := [(res, 216), (cp, 128)] ++ cbl
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ cbs.length = 128 ∧ BytesAt m.dmem cp cbs ∧
    cbl = compiledBlocks cbs (restrict m.dmem cbl) ∧ CompiledAt (restrict m.dmem cbl) cbs prog hints ∧
    cbl.Nodup ∧ (∀ b ∈ cbl, b ∈ σ.live) ∧
    CallerObjs σ m S objs ∧ TranscriptTier.Disjoint objs ∧ GotApart res 216 ∧ GotApart cp 128 ∧
    TablesOk σ m S objs ∧ ConstsOk σ m S (tablesRegion :: objs) ∧ JumpTablesOk σ m S (tablesRegion :: objs)

/-- `Program::new`'s return: the runtime at some `σ'`, the direction flag clear, `TABLES` built or
not (`GPowTablesAt`); by `programNewE prog`:

* a failure: the slot's words `0` and `1` the niche `2^64 - 1` and `bytecodeShape`; memory changed
  only in the slot, the compiled program, `TABLES` and `cbl` (`RtPostW`); `cbl` no longer live, every
  other live block kept, the newly live ones `TABLES`';
* the stacked bytecode `stacked`: the slot's 216 bytes `bs`, word `0` not the niche, the first 124 the
  compiled program's, the rest `StackedAt` read through the restriction to `cbl ++ nbl`, `nbl` the
  blocks it adds (`stackedBlocks`), handed out by the call (`Owned`); memory changed only in the
  slot, the compiled program and `TABLES`; every live block kept, the newly live ones `nbl`'s or
  `TABLES`'. -/
def ProgramNewPost (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (cbl : List HeapBlock) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let cp := reg m .rsi
  let W := fun p ↦ InRange res 216 p ∨ InRange cp 128 p ∨ InRange tablesRegion.1 56 p
  ∃ σ', m'.df = false ∧ GPowTablesAt σ' m'.dmem ∧
    match programNewE prog with
    | .error _ =>
      RtPostW rt S σ σ' (fun p ↦ W p ∨ InRegions cbl p) m m' ∧
        fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧ fieldOf m'.dmem res 1 = bytecodeShape ∧
        (∀ b ∈ cbl, b ∉ σ'.live) ∧ (∀ b ∈ σ.live, b ∉ cbl → b ∈ σ'.live) ∧ NewLiveIn σ σ' m'.dmem []
    | .ok stacked =>
      RtPostW rt S σ σ' W m m' ∧ fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧
        ∃ (bs : List UInt8) (nbl : List HeapBlock), bs.length = 216 ∧ BytesAt m'.dmem res bs ∧
          bs.take 124 = cbs.take 124 ∧ nbl = stackedBlocks bs (restrict m'.dmem (cbl ++ nbl)) ∧
          StackedAt (restrict m'.dmem (cbl ++ nbl)) bs stacked ∧ Owned σ m σ' nbl ∧ KeepsLive σ σ' ∧
          NewLiveIn σ σ' m'.dmem nbl

end

/-- **`Program::new`'s contract**, with `S` bytes of stack, for every runtime state, compiled
program and its blocks. -/
def ProgramNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cbs prog hints cbl, SpecOrStop (Kraken.label! programNewLabel)
    (ProgramNewPre rt S σ cbs prog hints cbl) (ProgramNewPost rt S σ cbs prog cbl)

/-! ## `g_pow` -/

section
variable [Kraken.Labels]

/-- `g_pow(e)`'s precondition (EDI `e`): the runtime's, the direction flag clear, RSP `8` modulo
`16`, the stack off the live blocks (it reads `TABLES`' buffers); `TABLES` and `clmul`'s
constants. -/
def GPowPre (rt : Runtime) (S : Nat) (σ : RtState) (e : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ (reg m .rdi).toNat % 2 ^ 32 = e ∧
    TablesOk σ m S [] ∧ ConstsOk σ m S [tablesRegion]

/-- `g_pow`'s return: RAX `g^e`'s word; memory changed only in `TABLES` (`RtPostW`), built
(`GPowTablesAt`, its `Once` word `0`); every live block kept, the newly live ones `TABLES`'; the
direction flag clear. -/
def GPowPost (rt : Runtime) (S : Nat) (σ : RtState) (e : Nat) (m m' : MachineData) : Prop :=
  ∃ σ', m'.df = false ∧ RtPostW rt S σ σ' (InRange tablesRegion.1 56) m m' ∧ KeepsLive σ σ' ∧
    NewLiveIn σ σ' m'.dmem [] ∧ GPowTablesAt σ' m'.dmem ∧
    WordAt m'.dmem (tablesRegion.1 + 48#64) 4 0 ∧
    (reg m' .rax).toNat = ProverAsm.Model.Shim.gPowWord e

end

/-- **`g_pow`'s contract.** -/
def GPowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ e, SpecOrStop (Kraken.label! gPowLabel) (GPowPre rt S σ e) (GPowPost rt S σ e)

/-! ## `keccak_hash` -/

section
variable [Kraken.Labels]

/-- `keccak_hash(out, data, len)`'s precondition (RDI, RSI, RDX), the input's bytes `bs`: the
runtime's, the direction flag clear; `bs` at RSI, `len = bs.length`; the 32 bytes at RDI; both data
memory, apart from the runtime's memory, the call's stack and each other; the round constants. -/
def KeccakHashPre (rt : Runtime) (S : Nat) (σ : RtState) (bs : List UInt8) (m : MachineData) :
    Prop :=
  let out := reg m .rdi; let src := reg m .rsi
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rdx).toNat = bs.length ∧ BytesAt m.dmem src bs ∧
    CallerObjs σ m S [(out, 32), (src, bs.length)] ∧ Apart out 32 src bs.length ∧
    ConstsOk σ m S [(out, 32), (src, bs.length)]

/-- `keccak_hash`'s return: the 32 bytes at RDI Keccak-256 of `bs`; memory changed only there
(`RtPostW`), every live block kept, none new; the direction flag clear. -/
def KeccakHashPost (rt : Runtime) (S : Nat) (σ : RtState) (bs : List UInt8) (m m' : MachineData) :
    Prop :=
  ∃ σ', m'.df = false ∧ RtPostW rt S σ σ' (InRange (reg m .rdi) 32) m m' ∧ KeepsLive σ σ' ∧
    (∀ b ∈ σ'.live, b ∈ σ.live) ∧
    BytesAt m'.dmem (reg m .rdi)
      (LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256 bs))

end

/-- **`keccak_hash`'s contract.** -/
def KeccakHashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bs, Spec (Kraken.label! keccakHashLabel) (KeccakHashPre rt S σ bs) (KeccakHashPost rt S σ bs)

/-! ## `driftsort_main` on `(K, Vec<u16>)` -/

section
variable [Kraken.Labels]

/-- `driftsort_main(v, len)`'s precondition (RDI, RSI) on the 32-byte elements `es` (each element's
bytes): the runtime's, the direction flag clear, the slice's bytes data memory, below `2^64`, none of
the runtime's nor the call's stack. -/
def DriftsortBcPre (rt : Runtime) (S : Nat) (σ : RtState) (es : List (List UInt8))
    (m : MachineData) : Prop :=
  let v := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rsi).toNat = es.length ∧ (∀ e ∈ es, e.length = 32) ∧
    BytesAt m.dmem v es.flatten ∧ CallerObjs σ m S [(v, 32 * es.length)]

/-- `driftsort_main`'s return: the slice's bytes a permutation of its elements; memory changed only
in the slice (`RtPostW`), every live block kept, none new; the direction flag clear. -/
def DriftsortBcPost (rt : Runtime) (S : Nat) (σ : RtState) (es : List (List UInt8))
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (es' : List (List UInt8)), m'.df = false ∧
    RtPostW rt S σ σ' (InRange (reg m .rdi) (32 * es.length)) m m' ∧
    KeepsLive σ σ' ∧ (∀ b ∈ σ'.live, b ∈ σ.live) ∧ es'.Perm es ∧ BytesAt m'.dmem (reg m .rdi) es'.flatten

end

/-- **`driftsort_main`'s contract** on `Bytecode::new`'s blocks. -/
def DriftsortBcSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ es, Spec (Kraken.label! driftsortBcLabel) (DriftsortBcPre rt S σ es) (DriftsortBcPost rt S σ es)

/-! ## `drop_glue::<CompiledProgram>` -/

section
variable [Kraken.Labels]

/-- The drop glue's precondition (RDI): a `CompiledProgram` of bytes `cbs` holding `prog` and
`hints`, its blocks `cbl` live and pairwise distinct; its 128 bytes and `cbl` apart from the
runtime's memory, the call's stack and each other. -/
def CompiledDropPre (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (hints : List (Nat × List RHint)) (cbl : List HeapBlock) (m : MachineData) : Prop :=
  let cp := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ cbs.length = 128 ∧ BytesAt m.dmem cp cbs ∧
    cbl = compiledBlocks cbs (restrict m.dmem cbl) ∧ CompiledAt (restrict m.dmem cbl) cbs prog hints ∧
    cbl.Nodup ∧ (∀ b ∈ cbl, b ∈ σ.live) ∧ CallerObjs σ m S ((cp, 128) :: cbl) ∧
    TranscriptTier.Disjoint ((cp, 128) :: cbl)

/-- The drop glue's return: `cbl` given back, every other live block kept, none new; memory changed
only in `cbl` (`RtPost`); the direction flag clear. -/
def CompiledDropPost (rt : Runtime) (S : Nat) (σ : RtState) (cbl : List HeapBlock)
    (m m' : MachineData) : Prop :=
  ∃ σ', m'.df = false ∧ RtPost rt S σ σ' (InRegions cbl) m m' ∧ (∀ b ∈ cbl, b ∉ σ'.live) ∧
    (∀ b ∈ σ.live, b ∉ cbl → b ∈ σ'.live) ∧ (∀ b ∈ σ'.live, b ∈ σ.live)

end

/-- **`drop_glue::<CompiledProgram>`'s contract.** -/
def CompiledDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cbs prog hints cbl, Spec (Kraken.label! compiledDropLabel)
    (CompiledDropPre rt S σ cbs prog hints cbl) (CompiledDropPost rt S σ cbl)

end

end ProverX64V3Clmul.Shim.ProgramNew
