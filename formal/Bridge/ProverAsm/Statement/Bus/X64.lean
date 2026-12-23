module

public import Bridge.ProverAsm.Statement.Bus.Spec

/-!
# The machine-code contracts of the bus's GKR and table sumcheck, x86-64 `x86v3clmul`

Statement-only module: the contract of each entry symbol of `lean_vm_core::{gkr, table_sumcheck}` (C8) in the pinned
tier (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`) whose arguments and result the specification's terms
describe, with its System V arguments, the layout of what they point to (`Bus/Layout.lean`), its footprint, the
runtime's contracts it calls (`ProverAsm.Runtime.Contracts`), and the transcript's moves and result as the
specification's scripts (`Bus/Spec.lean`). A run may end at a panic or abort entry (`SpecOrStop`).

- `gkr::prove_products_with(leaves: [Leaves; 3], ps) -> Products` (RDI the result's 96 bytes; RSI the three
  `Leaves`, moved; RDX the `ProverState`): the batched GKR `gkrA` over the three trees whose leaves the `Leaves`
  hold, its point and values in a new `Products`; the leaves' buffers taken back. The tier has no AVX-512, so
  `two_rounds` is dead and the code reads no register for it. Dispatches on the thread pool (`DrainSpec`:
  `next_level`, `fold_scalar`, `sum_tasks`, `vertical::{message, fold}`, `Sites/BusGkr.lean`).
- `gkr::products_into(current, out) -> &mut [F192]` (RDI, RSI the level; RDX, RCX the output; RAX, RDX): the
  products of the level's four-tuples, the level two above it (`mulPairsA` twice), as the leaf builder forms them.
  Calls `vertical::products_into`'s kernel (no dispatch) and `memcpy`.
- `table_sumcheck::prove(inputs: &[TableInput], zeta: &[F192], ps) -> Vec<Claims>` (RDI the result; RSI the six
  inputs, their count a constant the pinned code folded in; RDX, RCX the bus's point; R8 the `ProverState`):
  `tableFast`'s rounds and evaluations on the inputs' summands and columns (`tableSumcheckA`), and per table its
  claims at the rounds' point. `expand` and `fold_and_message` are inlined into it; their dispatches and the claims'
  `map_collect` are its (`Sites/BusTable.lean`).

The entry points append to the proof through the transcript's out-of-line `add_scalar` and `duplex`, whose
contracts (`TranscriptTier`) take the whole `ProverState` (`TranscriptTier.ProverStateAt`: its sponge, its proof,
its openings and their heap blocks) and the round constants (`RcAt`); a contract here keeps the openings and moves
the proof's block as those do (`TranscriptTier.Moved`), the new block possibly made of blocks the call freed (`PsPost`,
`Owned`). Each entry point reads its `.rodata.cst*` constants (`TablesAt`, `Statement/Tables.lean`), some by aligned
loads, reads `GLOBAL_PANIC_COUNT` in its inlined mutex guards (`PanicFree`), and starts and returns with the direction
flag clear (System V).

The contracts whose arguments or result only the Rust-shaped models describe (`leaf::prove_balance` with
`build_leaves` inlined, on `Block`s of `Coord`s and returning `BusForm`s; the callees `gkr::coarsen`,
`QuaternaryLayerState::leave_groups`, `vertical::Message::flush`, `table_sumcheck::message_small`) are the
package's (`ProverAsm.Contract.Bus`).

The placement of the pinned functions on the host (`placed`) and the stack each entry uses are parameters, as in
`ProverAsm.Statement.Commit.X64`.

**Open trust gap.** The parameters of `Theorems` (`placed`, `Frames`) are free: `Frames.products := 2^64` makes a
field vacuous (its stack unmapped). They stay free until the end theorem fixes them from the ingested code; until
then the fields mean something only at the values the end theorem supplies.
-/

namespace ProverAsm.Statement.Bus.X64

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

@[expose] public section

/-! ## Labels -/

/-- `gkr::prove_products_with`. -/
def proveProductsLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr19prove_products_with"

/-- `table_sumcheck::prove`. -/
def tableProveLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5prove"

/-- `gkr::products_into`. -/
def productsIntoLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr13products_into"

/-- The vtable of `gkr::vertical::fold`'s `map_reduce` job. -/
def verticalFoldVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.2"

/-- The vtable of `QuaternaryLayerState::round_message_scalar`'s `sum_tasks` job. -/
def roundMessageVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.7"

/-- The vtable of `QuaternaryLayerState::fold_and_message_scalar`'s `sum_tasks` job. -/
def foldMessageVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.8"

/-- The vtable of `gkr::vertical::message`'s `sum_tasks` job. -/
def verticalMessageVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.9"

/-- The vtable of `QuaternaryLayerState::fold_scalar`'s `for_each_chunks_mut` job. -/
def foldScalarVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.19"

/-- The vtable of `gkr::next_level`'s `for_each_chunks_mut` job. -/
def nextLevelVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.20"

/-- The vtables of the jobs `prove_products_with` and its callees publish, with their trampolines. -/
def gkrVtables : List (Label × Label) :=
  [(verticalFoldVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsAANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_j3_NCINvB4_10map_reduceBJ_NCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8vertical4folds4_0NCB2h_s2_0NCB2h_s3_0E0Es_0B2n_"),
   (roundMessageVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_NCINvB4_10map_reduceBJ_NCINvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr9sum_tasksNCNvMs0_B2g_NtB2g_20QuaternaryLayerState20round_message_scalars_0E0B39_NvB2g_4add4E0Es_0B2i_"),
   (foldMessageVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_NCINvB4_10map_reduceBJ_NCINvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr9sum_tasksNCNvMs0_B2g_NtB2g_20QuaternaryLayerState23fold_and_message_scalar0E0B39_NvB2g_4add4E0Es_0B2i_"),
   (verticalMessageVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_NCINvB4_10map_reduceBJ_NCINvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr9sum_tasksNCNvNtB2g_8vertical7message0E0B39_NvB2g_4add4E0Es_0B2i_"),
   (foldScalarVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB3A_20QuaternaryLayerState11fold_scalars1_0E0E0E0B3C_"),
   (nextLevelVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr10next_level0E0E0E0B3y_")]

/-- The vtable of `table_sumcheck::expand`'s `map_reduce_with_state` job. -/
def expandVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.10"

/-- The vtable of `table_sumcheck::fold_and_message`'s `map_reduce_with_state` job. -/
def tableFoldVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.11"

/-- The vtable of `table_sumcheck::prove`'s `map_collect` job. -/
def tableCollectVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.15"

/-- The vtable of `message_small`'s first closure, which `array::try_from_fn` calls. -/
def messageSmallAVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.213"

/-- The vtable of `message_small`'s second closure, which `array::try_from_fn` calls. -/
def messageSmallBVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.214"

/-- The vtable of `message_small`'s third closure, which `array::try_from_fn` calls. -/
def messageSmallCVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.355"

/-- The vtables `table_sumcheck::prove` and its callees read: their jobs', with their trampolines, and `message_small`'s closures', with the closures. -/
def tableVtables : List (Label × Label) :=
  [(expandVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x84avx25F64x8EANtB1j_5Prod8j3_ENCINvB4_21map_reduce_with_stateBK_B2p_NCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck6expands4_00NCB3k_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtB1j_6F192x8EKj2_BK_B2p_B3i_B4v_NCB3k_s0_0INvB3o_3xorKB2C_EE0B6L_E0Es_0B3q_"),
   (tableFoldVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuANtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x84avx25Prod8j2_ENCINvB4_21map_reduce_with_stateuBL_NCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck16fold_and_message0NCB2y_s_0NCINvB4_21map_reduce_chunks_mutNtBO_6F192x8Kj4_uBL_B2w_B3O_NCB2y_s0_0INvB2A_3xorKB1T_EE0B54_E0Es_0B2C_"),
   (tableCollectVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5proves1_000E0E0B26_"),
   (messageSmallAVtableLabel,
    "_RNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_smalls0_00B7_"),
   (messageSmallBVtableLabel,
    "_RNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_smalls1_00B7_"),
   (messageSmallCVtableLabel,
    "_RNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_smalls2_0B5_")]

/-- The vtable of `leaf::build_leaves`' `for_each` job. -/
def buildLeavesVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.29"

/-- The vtable of the job `prove_balance` publishes besides its callees', with its trampoline. -/
def balanceVtables : List (Label × Label) :=
  [(buildLeavesVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess6_0E0BG_")]

/-! ## What the contracts share -/

/-- The `n` bytes from `p` are the result's own: none (`n = 0`, a `Vec` that never allocated), or within a heap
block live after the call that the call handed out from the runtime's memory, unmapped memory or `G`, the blocks the
call freed (`Handed`; a block freed and allocated again may be the same block). -/
def Owned (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) (p : BitVec 64) (n : Nat) :
    Prop :=
  n = 0 ∨ ∃ k, n ≤ k ∧ Handed S σ σ' G m m' p k ∧ (p, k) ∈ σ'.live

/-- The transcript an entry point is handed: the sponge, the proof so far, the openings and the `ProverState`'s
heap blocks (`TranscriptTier.PsHeap`). -/
structure PsArgs where
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  heap : TranscriptTier.PsHeap

/-- The `ProverState` at `ps` and its heap blocks. -/
def PsArgs.regions (t : PsArgs) (ps : BitVec 64) : List (BitVec 64 × Nat) :=
  (ps, TranscriptTier.psSize) :: t.heap.blocks

/-- The proof's heap block, which a call may move. -/
def PsArgs.proofBlock (t : PsArgs) : List (BitVec 64 × Nat) := t.heap.proof.block 1

/-- **The transcript before a call**: the `ProverState` at `ps` holds `t` (`TranscriptTier.ProverStateAt`) with no
grind's challenge waiting, and the round constants are in place (`RcAt`). -/
def PsPre [Kraken.Labels] (σ : RtState) (ps : BitVec 64) (t : PsArgs) (d : DataMem) : Prop :=
  TranscriptTier.ProverStateAt σ d ps t.sponge t.proof t.openings t.heap ∧ t.sponge.ground = none ∧
    TranscriptTier.RcAt d

/-- **The transcript after a call**: the `ProverState` at `ps` holds the sponge `sp'`, the proof `t.proof ++ bytes`
and the same openings, its proof's block the old one or one the call handed out in its place from the runtime's
memory, unmapped memory or `G`, the blocks the call freed (`TranscriptTier.Moved` with `G` for the old block). -/
def PsPost (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (ps : BitVec 64) (t : PsArgs) (sp' : Sponge)
    (bytes : List UInt8) (m m' : MachineData) : Prop :=
  ∃ pv, TranscriptTier.ProverStateAt σ' m'.dmem ps sp' (t.proof ++ bytes) t.openings { t.heap with proof := pv } ∧
    (pv.block 1 = t.proofBlock ∨ ∀ b ∈ pv.block 1, Handed S σ σ' G m m' b.1 b.2)

/-- The read-only data every entry point here reads besides its constants: `GLOBAL_PANIC_COUNT` and the round
constants. -/
def busShared [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)]

/-- An entry point's constants: in place, aligned and apart from the stack (`TablesAt`) and from the regions `rs`. -/
def RodataPre [Kraken.Labels] (S : Nat) (ts : List (Label × List UInt8)) (rs : List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  TablesAt m S ts ∧ RegionsApart (tableRegions ts) rs

/-- The return of a call into code that dispatches and frees the blocks `taken`: the runtime's invariant holds for
some `σ'` that keeps every other live block but the workers' scratches' lines, the live blocks are apart from the
runtime's memory and from each other and mapped, the runtime's GOT slots hold its functions (`GotSlots`), the
workers' scratches hold some lines (`TlsScratch`), the callee-saved registers and the mapped memory are kept, and
memory changes only where code that dispatches may write (`DispatchMem`, the workers' scratches among it) and in
`W`. -/
def FreesPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches)
    (W : BitVec 64 → Prop) (taken : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧ GotSlots σ' m'.dmem ∧
    (∀ b ∈ σ.live, b ∉ taken → b ∉ sc.blocks T → b ∈ σ'.live) ∧
    (∃ lines', TlsScratch σ' T sc.tbs sc.off lines' m'.dmem) ∧
    Saved m m' ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ W p)

/-! ## `gkr::prove_products_with` -/

/-- `prove_products_with`'s arguments: the trees' depth `D`; per tree its leaves `P t` (`2^D` of them), what its
`Leaves` holds and where; the transcript. -/
structure ProductsArgs where
  D : Nat
  P : Fin 3 → Array E
  leaves : Fin 3 → LeafVecs
  bufs : Fin 3 → LeavesBufs
  ps : PsArgs

/-- The heap blocks the three `Leaves` own. -/
def ProductsArgs.taken (a : ProductsArgs) : List (BitVec 64 × Nat) :=
  (List.finRange 3).flatMap fun t ↦ (a.bufs t).blocks

/-- The regions `prove_products_with` reads or writes besides the runtime's: the result, the three `Leaves`, the
`ProverState` and its blocks, the leaves' buffers. -/
def ProductsArgs.regions (a : ProductsArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, productsBytes), (reg m .rsi, 3 * leavesBytes)] ++ a.ps.regions (reg m .rdx) ++ a.taken

/-- The bytes `prove_products_with` may free before it allocates: the leaves' blocks, the proof's block and the
workers' scratches' lines. -/
def ProductsArgs.freed (a : ProductsArgs) (T : Nat) (sc : Scratches) : BitVec 64 → Prop :=
  InRegions (a.taken ++ a.ps.proofBlock ++ sc.blocks T)

/-- `prove_products_with`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up with the workers'
scratches `sc` (`PoolReady`), apart from the arguments (`ScratchPre`); the result's 96 bytes at RDI mapped; at RSI the
three `Leaves`, tree
`t`'s at `96·t`, holding the leaves of the product tree of `P t` (`LeavesOf`), in live heap blocks; `D` the first tree's
depth, `log2Ceil` of its stored leaves; at RDX the `ProverState` (`PsPre`); the constants in place (`RodataPre`); the
vtables of the jobs it and its callees publish (`gkrVtables`, `fillEqVtables`); no
thread panicked (`PanicFree`); the constants, the counter and the round constants none of the runtime's or the pool's
(`RodataSafe`, the `tls_index` among them); the direction flag clear and RSP `8` modulo `16` (the System V ABI's
entry, which `drain` needs); the thread's `tls_index` at `tlsIndex` (offset `0`, local-dynamic) and its `IN_TASK` at
`tb + dtpoff` clear (`tb` the dispatcher's block of thread-local storage, `sc.tbs 0`), which the code reaches through
`__tls_get_addr` after its allocations. The regions, the `tls_index`, `IN_TASK`'s byte and the round constants with them,
are apart, off the stack, none of the runtime's; the workers' scratches are apart from them and from the constants,
and off the stack. The pool's memory and the statics a dispatch reads are safe from the call's other
writes, the arguments and the constants among them (`SharedApart`, which also says the bytes of `TOPOLOGY` and `POOL`
that a dispatch reads do not wrap around).
When the push and pull trees' products differ, the Rust's assertion stops the run (`SpecOrStop`). -/
def ProductsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tlsIndex dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m : MachineData) : Prop :=
  let rs := a.regions m ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ Mapped m.dmem (reg m .rdi) productsBytes ∧
    (∀ t : Fin 3, LeavesAt m.dmem (off (reg m .rsi) (leavesBytes * t.val)) (a.bufs t) (a.leaves t) ∧
      LeavesOf (a.P t) a.D (a.leaves t)) ∧
    (∀ b ∈ a.taken, b ∈ σ.live) ∧ a.D = LeanVM.log2Ceil (a.leaves 0).values.length ∧
    PsPre σ (reg m .rdx) a.ps m.dmem ∧ RodataPre S productsRodata (a.regions m) m ∧
    VtablesAt m.dmem (gkrVtables ++ fillEqVtables) ∧
    PanicFree S (a.regions m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions productsRodata ++ busShared ++
      ProverAsm.Statement.tlsIndexRegions [tlsIndex]) ∧
    Regions σ m S rs ∧ ScratchPre T sc (rs ++ tableRegions productsRodata) ∧
    (∀ r ∈ sc.regions T, OffStack m S r.1 r.2) ∧ SharedApart σ S pool wp T cell sc (rs ++ tableRegions productsRodata) m ∧
    Mapped m.dmem tlsIndex 16 ∧ WordAt m.dmem (tlsIndex + 8#64) 8 0 ∧ WordAt m.dmem (sc.tbs 0 + dtpoff) 1 0

/-- `prove_products_with`'s return: the transcript ran `gkrA` on the three trees (`productsA`), to the point and the
values there, which the result holds, its point in a heap block it handed out (`Owned`, from the blocks it freed among
others); the transcript after it (`PsPost`); the leaves' blocks taken back, every other live block but the proof's and
the scratches' lines kept; memory changed only in the result, the `Leaves`, the `ProverState` and its blocks, the
leaves' buffers and where code that dispatches may write; the direction flag clear. -/
def ProductsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m m' : MachineData) : Prop :=
  ∃ σ' point values sp' bytes zp zcap,
    transcriptRun (productsA a.D a.P) a.ps.sponge = some ((point, values), sp', bytes) ∧ m'.df = false ∧
    FreesPost rt S σ σ' pool wp T sc (InRegions (a.regions m)) (a.taken ++ a.ps.proofBlock) m m' ∧
    PsPost S σ σ' (a.freed T sc) (reg m .rdx) a.ps sp' bytes m m' ∧
    ProductsAt m'.dmem (reg m .rdi) zp point values ∧ UsizeAt m'.dmem (reg m .rdi) zcap ∧
    Owned S σ σ' (a.freed T sc) m m' zp (24 * zcap)

/-- **`prove_products_with`'s contract**, on a pool of `T` threads, the dispatcher's block of thread-local storage at
`tb`, `SCRATCH` at its `@DTPOFF` `off`, and the local-dynamic access to `IN_TASK` through `tlsIndex` and `dtpoff`. -/
def ProductsSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! proveProductsLabel)
    (ProductsPre rt S σ T pool wp cell tlsIndex dtpoff sc a) (ProductsPost rt S σ T pool wp sc a)

/-! ## `gkr::products_into` -/

/-- `products_into(current, out)`'s entry state, with `S` bytes of stack: the level `cur` at RDI, RSI; at RDX, RCX
the output, `⌊|cur| / 4⌋` slots, mapped; both off the stack and apart; the constant in place; the loader's GOT slot
holding `memcpy`'s address, apart from the stack and both slices (`GotAt`); the level's bytes below `2 ^ 63`, as
Rust bounds a slice by `isize::MAX` bytes (the code's tail starts at `|cur| / 4` masked to 57 bits); the direction
flag clear. -/
def ProductsIntoPre [Kraken.Labels] (S : Nat) (cur : List E) (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m S ∧ RodataPre S productsIntoRodata
    [(reg m .rdi, 24 * cur.length), (reg m .rdx, 24 * (cur.length / 4))] m ∧
    (reg m .rsi).toNat = cur.length ∧ EsAt m.dmem (reg m .rdi) cur ∧
    (reg m .rcx).toNat = cur.length / 4 ∧ Mapped m.dmem (reg m .rdx) (24 * (cur.length / 4)) ∧
    OffStack m S (reg m .rdi) (24 * cur.length) ∧ OffStack m S (reg m .rdx) (24 * (cur.length / 4)) ∧
    Apart (reg m .rdi) (24 * cur.length) (reg m .rdx) (24 * (cur.length / 4)) ∧
    GotAt m S [(reg m .rdi, 24 * cur.length), (reg m .rdx, 24 * (cur.length / 4))] ["memcpy"] ∧
    24 * cur.length < 2 ^ 63

/-- `products_into`'s return: the output slice in RAX, RDX, holding the products of the level's four-tuples, the
level two above it (`mulPairsA` twice); memory changed only in the output and the stack; the direction flag
clear. -/
def ProductsIntoPost (S : Nat) (cur : List E) (m m' : MachineData) : Prop :=
  m'.df = false ∧ reg m' .rax = reg m .rdx ∧ (reg m' .rdx).toNat = cur.length / 4 ∧
    EsAt m'.dmem (reg m .rdx) (mulPairsA (mulPairsA cur.toArray)).toList ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdx) (24 * (cur.length / 4)) p ∨ scratch m S p) ∧
    Saved m m'

/-- **`products_into`'s contract.** -/
def ProductsIntoSpec [Host] (S : Nat) : Prop :=
  ∀ cur, SpecOrStop (Kraken.label! productsIntoLabel) (ProductsIntoPre S cur) (ProductsIntoPost S cur)

/-! ## `table_sumcheck::prove` -/

/-- `table_sumcheck::prove`'s arguments: the six tables and where their data is; the bus's point `zeta`; the
transcript. -/
structure TableArgs where
  ts : List TableInputData
  bufs : List TableInputBufs
  zeta : List E
  ps : PsArgs

/-- The variables of the sumcheck: the tallest table's log-height. -/
def TableArgs.n (a : TableArgs) : Nat := (a.ts.map (·.tau)).foldl max 0

/-- The regions `table_sumcheck::prove` writes besides the runtime's: the result, the `ProverState` and its blocks. -/
def TableArgs.written (a : TableArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  (reg m .rdi, 24) :: a.ps.regions (reg m .r8)

/-- The regions `table_sumcheck::prove` reads or writes besides the runtime's: those it writes, the inputs, the
point, the inputs' data. -/
def TableArgs.regions (a : TableArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  a.written m ++ [(reg m .rsi, 6 * tableInputBytes), (reg m .rdx, 24 * a.zeta.length)] ++
    (a.bufs.zip a.ts).flatMap fun bt ↦ bt.1.regions bt.2

/-- The bytes `table_sumcheck::prove` may free before it allocates: the proof's block and the workers' scratches'
lines. -/
def TableArgs.freed (a : TableArgs) (T : Nat) (sc : Scratches) : BitVec 64 → Prop :=
  InRegions (a.ps.proofBlock ++ sc.blocks T)

/-- `table_sumcheck::prove`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up with the
workers' scratches `sc` (`PoolReady`), apart from the arguments (`ScratchPre`); the result's 24 bytes at RDI mapped; at
RSI the six `TableInput`s, input
`t` at `96·t`, each table of `τ ≤ 61` with a coefficient per column, its columns `2^τ` words each and its products over
its columns; at RDX, RCX the point, at least `n` scalars; at R8 the `ProverState` (`PsPre`); the constants in place
(`RodataPre`); the vtables of the jobs it and its callees publish and of `message_small`'s closures (`tableVtables`,
`fillEqVtables`); no thread panicked (`PanicFree`); the constants, the counter and the round constants none of the
runtime's or the pool's (`RodataSafe`); the direction flag clear and RSP `8` modulo `16` (the System V ABI's entry, which `drain` needs). The regions are apart, off the stack, none of the
runtime's. -/
def TablePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : TableArgs) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    a.ts.length = 6 ∧ a.bufs.length = 6 ∧
    (∀ i < 6, TableInputAt m.dmem (off (reg m .rsi) (tableInputBytes * i)) (a.bufs.getD i default)
      (a.ts.getD i default)) ∧
    (∀ t ∈ a.ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) ∧
    (reg m .rcx).toNat = a.zeta.length ∧ EsAt m.dmem (reg m .rdx) a.zeta ∧ a.n ≤ a.zeta.length ∧
    PsPre σ (reg m .r8) a.ps m.dmem ∧ RodataPre S tableRodata (a.regions m) m ∧
    VtablesAt m.dmem (tableVtables ++ fillEqVtables) ∧
    PanicFree S (a.regions m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions tableRodata ++ busShared) ∧
    Regions σ m S (a.regions m) ∧ ScratchPre T sc (a.regions m)

/-- `table_sumcheck::prove`'s return: the transcript ran the table sumcheck (`tableSumcheckA`) to the point `chi` its
rounds bound and the evaluations it sent, which are, in table order, each table's columns' evaluations at `chi[..τ_t]`;
the result is a `Vec` of six `Claims` in heap blocks it handed out (`Owned`), table `t`'s `tableClaim chi`; the
transcript after it (`PsPost`); every live block but the proof's and the scratches' lines kept; memory changed only in
the result, the `ProverState` and its blocks and where code that dispatches may write; the direction flag clear. -/
def TablePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (sc : Scratches) (a : TableArgs) (m m' : MachineData) : Prop :=
  ∃ σ' chi evals sp' bytes vp vcap,
    transcriptRun (tableSumcheckA a.zeta a.ts) a.ps.sponge = some ((chi, evals), sp', bytes) ∧ m'.df = false ∧
    FreesPost rt S σ σ' pool wp T sc (InRegions (a.written m)) a.ps.proofBlock m m' ∧
    PsPost S σ σ' (a.freed T sc) (reg m .r8) a.ps sp' bytes m m' ∧
    evals = a.ts.flatMap (fun t ↦ (tableClaim chi t).2) ∧
    VecAt m'.dmem (reg m .rdi) vp 6 ∧ UsizeAt m'.dmem (reg m .rdi) vcap ∧
    Owned S σ σ' (a.freed T sc) m m' vp (claimsBytes * vcap) ∧
    ∀ i < 6, ∃ cp ccap ep ecap,
      ClaimsAt m'.dmem (off vp (claimsBytes * i)) cp ep (tableClaim chi (a.ts.getD i default)).1
        (tableClaim chi (a.ts.getD i default)).2 ∧
      UsizeAt m'.dmem (off vp (claimsBytes * i)) ccap ∧ Owned S σ σ' (a.freed T sc) m m' cp (24 * ccap) ∧
      UsizeAt m'.dmem (off vp (claimsBytes * i + 24)) ecap ∧ Owned S σ σ' (a.freed T sc) m m' ep (24 * ecap)

/-- **`table_sumcheck::prove`'s contract**, on a pool of `T` threads, the dispatcher's block of thread-local storage
at `tb`, `SCRATCH` at its `@DTPOFF` `off`. -/
def TableSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! tableProveLabel)
    (TablePre rt S σ T pool wp cell sc a) (TablePost rt S σ T pool wp sc a)

/-! ## The theorems -/

/-- The stack each entry point uses, and the runtime's callees' budget. -/
structure Frames where
  /-- The stack budget of the runtime's callees. -/
  rt : Nat
  products : Nat
  table : Nat
  productsInto : Nat
  /-- The offset of the dispatcher's `SCRATCH` in its block of thread-local storage (`@DTPOFF`). -/
  scratchOff : Nat
  /-- The `tls_index` of `IN_TASK@TLSLD`. -/
  tlsIndex : BitVec 64
  /-- `IN_TASK@DTPOFF`, the byte's offset in the thread's block. -/
  dtpoff : BitVec 64

/-- **The x86-64 contracts of the bus's GKR and table sumcheck**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts (the dispatcher's block of thread-local storage at `tb`, its
`WORKER_ID` at `cell`, its `SCRATCH` at `tb + scratchOff`). -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) : Prop where
  /-- `prove_products_with` runs the batched GKR on the three trees. -/
  products : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    ProductsSpec rt F.products cell tb F.scratchOff F.tlsIndex F.dtpoff
  /-- `table_sumcheck::prove` runs the table sumcheck and returns the tables' claims. -/
  table : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    TableSpec rt F.table cell tb F.scratchOff
  /-- `products_into` forms the products of a level's four-tuples. -/
  productsInto : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → ProductsIntoSpec F.productsInto

end

end ProverAsm.Statement.Bus.X64
