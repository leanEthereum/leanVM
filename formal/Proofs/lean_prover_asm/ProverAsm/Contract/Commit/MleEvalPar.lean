module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `mle_eval_par`'s machine-code contract

`primitives::multilinear::mle_eval_par(table, point) -> F192` in the pinned `x86v3clmul` tier: RDI the
result's 24 bytes, RSI and RDX the table (`F64`s), RCX and R8 the point (`F192`s). It panics unless the table
has at most `2^|point|` words (and, on its parallel path, a whole number of rows), so a run may end at a stop
entry (`SpecOrStop`). Otherwise it returns the multilinear of the table zero-padded to `2^|point|` words at the
point: `mleK`, as lane B's model `ProverAsm.Mle.mleEvalPar_eq` proves of the Rust's evaluation. On a large table it
dispatches on the thread pool (`fill_eq_table`'s `eq` table, then `map_reduce` over the rows), so the call returns
as code that dispatches (`DispatchPost`).

It is a callee of `pcs::ood::ood_sample` (`ProverAsm.Statement.Commit.X64.OodSpec`), whose read-only data
(`oodTables`) and job vtables (`mleEvalVtables`, `fillEqVtables`) are the ones it and its callees read.

On a table of exactly `2^|point|` words below `PAR_THRESHOLD` it jumps to `primitives::multilinear::mle_eval`
(`MleEvalSpec`), which takes the same arguments and returns the same value. `mle_eval` panics unless the table has
`2^|point|` words. It evaluates the low `eq` table of at most `MLE_LOW_VARS = 10` coordinates (`packed_eq`, which
calls `fill_eq_table`, code that dispatches, though below `2^16` entries it fills the table on the calling thread),
and folds the rows (`fold_low_k`, inlined, or a row loop of `dot_base`, inlined, then `fold_ladder`). Its contract
is `mle_eval_par`'s pattern with `fill_eq_table`'s vtable alone, and returns as `mle_eval_par` does
(`MleEvalParPost`), so the jump meets `mle_eval_par`'s return.
-/

@[expose] public section

namespace ProverAsm.Contract.Commit.MleEvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- `primitives::multilinear::mle_eval_par`. -/
def mleEvalParLabel : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear12mle_eval_par"

/-- The multilinear of `table`, zero past its end, at `point`: `mle_eval_par`'s value. -/
def mleValue (table : List K) (point : List E) : E :=
  mleK (Array.ofFn (n := 2 ^ point.length) fun i ↦ table.getD i.val 0) point

section
variable [Kraken.Labels]

/-- The regions of `mle_eval_par`'s and `mle_eval`'s arguments: the result, the table, the point. -/
def mleRegions (m : MachineData) (tableLen pointLen : Nat) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (reg m .rsi, 8 * tableLen), (reg m .rcx, 24 * pointLen)]

/-- `mle_eval_par`'s entry state, with `S` bytes of stack, the direction flag clear and RSP `8` modulo `16` (the
System V ABI's entry, which `drain` needs): the runtime at `σ`, the pool set up with the workers' scratches `sc`;
the table's words `table` at RSI, its length in RDX; the point's scalars `point` at RCX, its length in R8, at most
`63`; the result's 24 bytes at RDI mapped; the read-only data (`oodTables`) and the jobs' vtables
(`mleEvalVtables`, `fillEqVtables`); the thread's `tls_index` at `inTaskTlsIndexLabel` (offset `0`,
local-dynamic) and its `IN_TASK` at `tb + addrOf inTaskDtpoffLabel` clear (`tb` the dispatcher's block of
thread-local storage, `sc.tbs 0`), which the dispatch path reaches through `__tls_get_addr` after its allocations
and sets for the dispatch; the `tls_index` at `workerIdTlsIndexLabel` (offset `0`, local-dynamic, not wrapping
around), through which each claim's trampoline reads its `WORKER_ID` (at `cell`, `PoolReady`). The arguments and
`IN_TASK`'s byte are apart, off the stack, none of the runtime's (the call writes its frame before a dispatch reads
the vtables); the tables, the vtables and the `tls_index`es are off the stack, none of the runtime's and apart from
them, but two of those may share bytes, for no code writes them (`RegionsRo`: the linker merges equal constants, so
`.LCPI751_0`, `.LCPI756_0`, `.LCPI758_1` and `.LCPI761_0` are one object, and may make one `tls_index` for the whole
program; each still holds its bytes at its label); no thread has panicked, and the counter is apart from
what the call writes and from the tables and the vtables (`PanicFree`); the tables, the vtables, the `tls_index`es
and the counter are none of the runtime's or the pool's (`RodataSafe`); the pool's memory and the statics a
dispatch reads are apart from them (`SharedApart`), and the scratches from them (`ScratchPre`); the workers'
scratches hold no byte of the stack or the return address (the call writes them, and a dispatch reads the
scratches; stated by byte, `InlineDispatchPre`'s form). -/
def MleEvalParPre (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (table : List K) (point : List E) (m : MachineData) : Prop :=
  let rs := mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]
  let ro := tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    KsAt m.dmem (reg m .rsi) table ∧ (reg m .rdx).toNat = table.length ∧
    BytesAt m.dmem (reg m .rcx) (point.flatMap E.toBytes) ∧ (reg m .r8).toNat = point.length ∧
    point.length ≤ 63 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ TablesAt m S oodTables ∧
    VtablesAt m.dmem (mleEvalVtables ++ fillEqVtables) ∧
    RodataSafe σ pool wp T m.dmem (ro ++ [(TranscriptTier.panicCountAddr, 8)]) ∧
    RegionsRo σ m S rs ro ∧
    ScratchPre T sc (rs ++ ro) ∧ PanicFree S (rs ++ ro ++ sc.regions T) m ∧
    SharedApart σ S pool wp T cell sc (rs ++ ro) m ro ∧ (∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p) ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)

/-- `mle_eval_par`'s return: the table's multilinear at the point (`mleValue`) at the result; `IN_TASK` clear
again; memory changed only in the result, `IN_TASK` and what code that dispatches may write; the pool ready for
the next dispatch (`DispatchPost`); no byte of the hole mapped that was not (`HoleKept`). -/
def MleEvalParPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (table : List K) (point : List E) (m m' : MachineData) : Prop :=
  (∃ σ', DispatchPost rt S σ σ' pool wp cell T sc
      (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p) m.dmem m m' ∧
    WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧
    BytesAt m'.dmem (reg m .rdi) (mleValue table point).toBytes) ∧ HoleKept m m'

/-- `primitives::multilinear::mle_eval`. -/
def mleEvalLabel : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear8mle_eval"

/-- `mle_eval`'s entry state, `MleEvalParPre`'s with `fill_eq_table`'s vtable alone (`packed_eq` publishes no other
job): with `S` bytes of stack, the direction flag clear and RSP `8` modulo `16` (the System V ABI's entry, which
`malloc`, `posix_memalign` and `drain` need): the runtime at `σ`, the pool set up with the workers' scratches `sc`;
the table's words `table` at RSI, its length in RDX; the point's scalars `point` at RCX, its length in R8, at most
`63` (the code computes `1 << |point|` with `shlx`, which takes the count modulo `64`, so at `64` it would compare
the table's length with `1` and read past the table); the result's 24 bytes at RDI mapped; the read-only data
(`oodTables`, which holds `.LCPI751_0`, read by `mle_eval`, `.LCPI758_0`, `.LCPI758_1` and
`.Lanon.94652743c5a109e45c8ff487e7f2c5e1.51`, read by `fill_eq_doubling` under `packed_eq`, and `.LCPI761_0`, read
by `fold_ladder`) and `fill_eq_table`'s job vtable (`fillEqVtables`); the `tls_index` at `inTaskTlsIndexLabel`
and `IN_TASK` at `tb + addrOf inTaskDtpoffLabel` clear, which `fill_eq_table`'s dispatch path reaches. The
arguments and `IN_TASK`'s byte are apart, off the stack, none of the runtime's; the tables, the vtable and the
`tls_index` are off the stack, none of the runtime's and apart from them, but two of those may share bytes
(`RegionsRo`, as in `MleEvalParPre`); no thread has panicked, and
the counter is apart from what the call writes and from the tables and the vtable (`PanicFree`); the tables, the
vtable, the `tls_index` and the counter are none of the runtime's or the pool's (`RodataSafe`); the pool's memory
and the statics a dispatch reads are apart from them (`SharedApart`), and the scratches from them (`ScratchPre`);
no byte of the workers' scratches is on the stack or the return address. -/
def MleEvalPre (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (table : List K) (point : List E) (m : MachineData) : Prop :=
  let rs := mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]
  let ro := tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    KsAt m.dmem (reg m .rsi) table ∧ (reg m .rdx).toNat = table.length ∧
    BytesAt m.dmem (reg m .rcx) (point.flatMap E.toBytes) ∧ (reg m .r8).toNat = point.length ∧
    point.length ≤ 63 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ TablesAt m S oodTables ∧
    VtablesAt m.dmem fillEqVtables ∧
    RodataSafe σ pool wp T m.dmem (ro ++ [(TranscriptTier.panicCountAddr, 8)]) ∧
    RegionsRo σ m S rs ro ∧
    ScratchPre T sc (rs ++ ro) ∧ PanicFree S (rs ++ ro ++ sc.regions T) m ∧
    SharedApart σ S pool wp T cell sc (rs ++ ro) m ro ∧ (∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p) ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0

end

/-- **`mle_eval`'s contract**, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its block of
thread-local storage at `tb`, `SCRATCH` at its `@DTPOFF` `off`: from `MleEvalPre`, it returns as `mle_eval_par`
does (`MleEvalParPost`: the table's multilinear at the point at the result, the table having `2^|point|` words,
and the pool ready for the next dispatch), or panics. -/
def MleEvalSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! mleEvalLabel) (MleEvalPre rt S σ T pool wp cell sc table point)
      (MleEvalParPost rt S σ T pool wp cell sc table point)

/-- **`mle_eval_par`'s contract**, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its block of
thread-local storage at `tb`, `SCRATCH` at its `@DTPOFF` `off`. -/
def MleEvalParSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! mleEvalParLabel) (MleEvalParPre rt S σ T pool wp cell sc table point)
      (MleEvalParPost rt S σ T pool wp cell sc table point)

end ProverAsm.Contract.Commit.MleEvalPar
