module

public import Bridge.ProverAsm.Statement.Whir.Spec
public import Bridge.ProverAsm.Statement.TranscriptTier.Grind

/-!
# The machine-code contract of the ring switch and the WHIR opening, x86-64 `x86v3clmul`

Statement-only module: the contract of C10's entry symbol in the pinned tier
(`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`), with its System V arguments, the
layout of what they point to (`Whir/Layout.lean`), its footprint, the runtime's contracts it calls
(`ProverAsm.Runtime.Contracts`), and the state it leaves as the specification's function
(`Whir/Spec.lean`). A run may end at a panic or abort entry (`SpecOrStop`).

`stack_open::open_batch_mixed_whir_stacked(ps, log_n, stack, prover_data, config, point_claims,
ring) -> Result<(), GrindFailed>` (RDI, RSI, RDX the stack's `Vec<F64>`, RCX the `ProverData`, R8,
R9 and the first stack word the claims' slice, the second the `RingSwitchOpen`; AL `0` for `Ok`,
`1` for `Err`): the ring switch and the opening of the ring claim and the column and out-of-domain
claims, against the commitment `commit_keeping` left. Where the verifier's ring switching and
stacked opening (`openingProgram`) accepts along the specification's `ringFast` then `openingFast`
from the sponge and the stack's tree (`Accepts`), its proof is that run's, or `Err` when a
proof-of-work search finds no nonce. `Accepts` is the protocol's completeness, not an entry
hypothesis: every entry hypothesis is about the machine's state. The call takes the stack and the
`ProverData` (their heap blocks are freed) and dispatches on the thread pool (`DrainSpec`), writing
the workers' scratches (`Scratches`, `ScratchPre`) and its `IN_TASK` byte, which it reaches by a
local-dynamic access (`IN_TASK@TLSLD`, `__tls_get_addr`, `IN_TASK@DTPOFF`) as `grind` does. Its
callees' preconditions on the shared state are its own (`CalleesPre`): `GLOBAL_PANIC_COUNT`, which
the code reads throughout (a nonzero count leads to `is_zero_slow_path`, which has no contract;
`PoolAt` holds it at `0`), apart from what it writes, the round constants for `duplex`, `grind`'s and
`twiddle`'s read-only data, `grind`'s closure vtable, the `tls_index` and `IN_TASK` clear, apart
from what the call writes.

The steps the call composes (`recursive_prover_with_prepared_basis`, `initial_basis`,
`Terms::{project, lift}`, the level-0 rounds of `whir_lanes::LaneRounds`, the inlined ring switch
preparation and `induce_basis_auto`) are the package's (`ProverAsm.Contract.Whir`), stated on the
Rust-shaped model (`ProverAsm.Model.Whir`).

The placement of the pinned functions on the host (`placed`) is a parameter, as in `Commit.X64`;
the call's stack is its frame and its callees' budget (`openStack`).
-/

namespace ProverAsm.Statement.Whir.X64

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-! ## Labels and read-only data -/

/-- `stack_open::open_batch_mixed_whir_stacked`. -/
def openLabel : Label :=
  "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open29open_batch_mixed_whir_stacked"

/-- A byte shuffle's 16 bytes, the opening's `.LCPI648_0`, `.LCPI660_0` and others. -/
def shuffleA : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- The second byte shuffle's 16 bytes, `.LCPI660_1` and others. -/
def shuffleB : List UInt8 := [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]

/-- The read-only data that the functions `recursive_prover_with_prepared_basis` calls read, those with no
contract of their own here: the closures it runs on the pool, `Terms::project`, the WHIR lanes' and
`whir_induce`'s helpers, the NTT's `standard` and `run_layers`, `hash_many_from_state_uninit`, the field's
`inv` and `powers`, `memchr` (`rodata-closure.py` lists the closure's reads). The bytes are the pinned
assembly's. -/
def recCalleeTables : List (Label × List UInt8) :=
  [(".LCPI114_0", [0x101010101010100, 0x101010101010100].flatMap wordBytes),
    (".LCPI203_0", [0x605040302010007, 0xe0d0c0b0a09080f, 0x1615141312111017, 0x1e1d1c1b1a19181f].flatMap wordBytes),
    (".LCPI203_1", [0x7060504030201, 0x80f0e0d0c0b0a09, 0x1017161514131211, 0x181f1e1d1c1b1a19].flatMap wordBytes),
    (".LCPI203_2", wordBytes 0x8000000000000000),
    (".LCPI203_3", wordBytes 0x80000001),
    (".LCPI203_4", wordBytes 0x8000000080008008),
    (".LCPI615_0", [1, 2, 4, 8].flatMap wordBytes),
    (".LCPI615_1", [16, 32, 64, 128].flatMap wordBytes),
    (".LCPI615_2", [256, 512, 1024, 2048].flatMap wordBytes),
    (".LCPI615_3", [4096, 8192, 16384, 32768].flatMap wordBytes),
    (".LCPI615_4", [0x10000, 0x20000, 0x40000, 0x80000].flatMap wordBytes),
    (".LCPI615_5", [0x100000, 0x200000, 0x400000, 0x800000].flatMap wordBytes),
    (".LCPI615_6", [0x1000000, 0x2000000, 0x4000000, 0x8000000].flatMap wordBytes),
    (".LCPI615_7", [0x10000000, 0x20000000, 0x40000000, 0x80000000].flatMap wordBytes),
    (".LCPI615_8", [0x100000000, 0x200000000, 0x400000000, 0x800000000].flatMap wordBytes),
    (".LCPI615_9", [0x1000000000, 0x2000000000, 0x4000000000, 0x8000000000].flatMap wordBytes),
    (".LCPI615_10", [0x10000000000, 0x20000000000, 0x40000000000, 0x80000000000].flatMap wordBytes),
    (".LCPI615_11", [0x100000000000, 0x200000000000, 0x400000000000, 0x800000000000].flatMap wordBytes),
    (".LCPI615_12", [0, 1, 2, 3].flatMap wordBytes),
    (".LCPI615_13", wordBytes 1),
    (".LCPI615_14", wordBytes 4),
    (".LCPI615_16", wordBytes 8),
    (".LCPI615_17", wordBytes 12),
    (".LCPI615_18", wordBytes 63),
    (".LCPI615_19", wordBytes 16),
    (".LCPI615_15", shuffleB),
    (".LCPI635_0", shuffleA ++ shuffleA),
    (".LCPI636_0", shuffleA ++ shuffleA),
    (".LCPI637_0", shuffleA ++ shuffleA),
    (".LCPI664_0", shuffleA),
    (".LCPI664_1",
      [0x8080080080808080, 0x8080090180808080, 0x1a12808080808080, 0x1b13808080808080].flatMap wordBytes),
    (".LCPI664_2", [0x800808080808080, 0x901808080808080, 0x80801a1280808080, 0x80801b1380808080].flatMap wordBytes),
    (".LCPI664_3",
      [0x8080808080800800, 0x8080808080800901, 0x808080801a128080, 0x808080801b138080].flatMap wordBytes),
    (".LCPI664_4",
      [0x8080808008008080, 0x8080808009018080, 0x8080808080801a12, 0x8080808080801b13].flatMap wordBytes),
    (".LCPI664_5",
      [0x80800c0480808080, 0x80800d0580808080, 0x1e16808080808080, 0x1f17808080808080].flatMap wordBytes),
    (".LCPI664_6", [0xc04808080808080, 0xd05808080808080, 0x80801e1680808080, 0x80801f1780808080].flatMap wordBytes),
    (".LCPI664_7",
      [0x8080808080800c04, 0x8080808080800d05, 0x808080801e168080, 0x808080801f178080].flatMap wordBytes),
    (".LCPI664_8",
      [0x808080800c048080, 0x808080800d058080, 0x8080808080801e16, 0x8080808080801f17].flatMap wordBytes),
    (".LCPI664_9", wordBytes 0xaa00aa00aa00aa),
    (".LCPI664_10", wordBytes 0xcccc0000cccc),
    (".LCPI664_11", wordBytes 0xf0f0f0f0),
    (".LCPI664_13", [0x0f]),
    (".LCPI667_0", shuffleA),
    (".LCPI668_0", shuffleA ++ shuffleA),
    (".LCPI668_1", shuffleA),
    (".LCPI669_0", shuffleA ++ shuffleA),
    (".LCPI670_0", shuffleA),
    (".LCPI672_0", shuffleA),
    (".LCPI677_0", shuffleA),
    (".LCPI685_0", [1, 2, 3, 4].flatMap wordBytes),
    (".LCPI685_7", [0, 1, 2, 3].flatMap wordBytes),
    (".LCPI685_1", wordBytes 4),
    (".LCPI685_2", wordBytes 8),
    (".LCPI685_3", wordBytes 12),
    (".LCPI685_4", wordBytes 63),
    (".LCPI685_5", wordBytes 1),
    (".LCPI685_6", wordBytes 16),
    (".LCPI685_8", shuffleB),
    (".LCPI686_0", shuffleA),
    (".LCPI687_0", shuffleA),
    (".LCPI688_0", [0, 1, 2, 3].flatMap wordBytes),
    (".LCPI688_6", shuffleA ++ shuffleA),
    (".LCPI688_1", wordBytes 4),
    (".LCPI688_2", wordBytes 8),
    (".LCPI688_3", wordBytes 12),
    (".LCPI688_4", wordBytes 63),
    (".LCPI688_5", wordBytes 16),
    (".LCPI689_0", [8, 8, 8, 16].flatMap wordBytes),
    (".LCPI689_1", [8, 16, 8, 16].flatMap wordBytes),
    (".LCPI689_2", wordBytes 0x8000000000000000),
    (".LCPI690_0", shuffleA ++ shuffleA),
    (".LCPI690_1", shuffleA),
    (".LCPI693_0", shuffleA),
    (".LCPI695_0", shuffleA ++ shuffleA),
    (".LCPI720_0", shuffleA ++ shuffleA),
    (".LCPI720_1", shuffleA),
    (".LCPI721_0", wordBytes 1),
    (".LCPI723_0", shuffleA ++ shuffleA),
    (".LCPI723_1", shuffleA),
    (".LCPI731_0", shuffleA ++ shuffleA),
    (".LCPI747_0", shuffleB),
    (".LCPI758_0", shuffleA ++ shuffleA),
    (".LCPI758_1", shuffleA),
    (".LCPI759_0", shuffleA ++ shuffleA),
    (".LCPI764_1", shuffleA),
    (".LCPI764_2", [0x01, 0x00, 0x00, 0x00]),
    (".Lanon.8452a034753561ef8dfe2924a1481160.106", wordBytes 0),
    (".Lanon.8452a034753561ef8dfe2924a1481160.226", List.replicate 200 0),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", [1, 0, 0].flatMap wordBytes)]

/-- `recursive_prover_with_prepared_basis`'s read-only data (`.rodata.cst16`, `.rodata.cst32`,
`.rodata.cst8` before it in the pinned assembly): two byte shuffles, the lane indices `0, 1, 2, 3` and the
broadcast words `4`, `8`, `12`, `63`, `16`, aligned as `tableAlign` says; then its callees'
(`recCalleeTables`). -/
def recTables : List (Label × List UInt8) :=
  [(".LCPI660_0", shuffleA), (".LCPI660_1", shuffleB),
    (".LCPI660_2", [0, 1, 2, 3].flatMap wordBytes), (".LCPI660_3", wordBytes 4), (".LCPI660_4", wordBytes 8),
    (".LCPI660_5", wordBytes 12), (".LCPI660_6", wordBytes 63), (".LCPI660_7", wordBytes 16)] ++
    recCalleeTables

/-- `open_batch_mixed_whir_stacked`'s read-only data (`.rodata.cst16` and `.rodata.cst32` before it):
a byte shuffle, the words `3, 4` and `8, 8, 0, 8`; `stack_open::basis::extend_table`'s shuffle; then
its callee `recursive_prover_with_prepared_basis`'s (`recTables`). The callees with a contract of
their own (`grind`, `duplex`, `twiddle`) read `calleeTables`. -/
def openTables : List (Label × List UInt8) :=
  [(".LCPI648_0", shuffleA), (".LCPI648_1", [3, 4].flatMap wordBytes),
    (".LCPI648_2", [8, 8, 0, 8].flatMap wordBytes), (".LCPI656_0", shuffleA)] ++ recTables

/-- `whir_lanes::fold_rows`'s read-only data: the byte shuffle `.LCPI693_0`. -/
def foldRowsTables : List (Label × List UInt8) := [(".LCPI693_0", shuffleA)]

/-- `open_batch_mixed_whir_stacked`'s frame: six pushes and `4·4096 + 1624` bytes. -/
abbrev openFrame : Nat := 48 + 4 * 4096 + 1624

/-- The stack `open_batch_mixed_whir_stacked` uses: its frame, a callee's return address, and the
budget `calls` of the stack its callees use. -/
abbrev openStack (calls : Nat) : Nat := openFrame + 8 + calls

/-- The read-only data the opening's callees read: `ProverState::grind`'s (`firstNonceTables`, the
round constants among them, which `duplex` reads too), `twiddle`'s (`twiddleTables`), which
`standard` and `transform` call, and `FROBENIUS`, which `F64::inv` reads (`frobeniusTables`). -/
def calleeTables : List (Label × List UInt8) := Keccak.firstNonceTables ++ twiddleTables ++ frobeniusTables

/-- The vtable of `recursive_prover_with_prepared_basis`' `map_reduce` job. -/
def recReduceVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.14"

/-- The vtable of `whir::round_msg_lsb`'s `map_reduce` job. -/
def roundMsgVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.15"

/-- The vtable of `whir::fold_and_msg_lsb`'s `map_reduce_with_state` job. -/
def foldMsgVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.17"

/-- The vtable of `Terms::project`'s `map_collect` job. -/
def projectVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.18"

/-- The vtable of `Terms::lift`'s first `for_each_chunks_mut` job. -/
def liftAVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.22"

/-- The vtable of `Terms::lift`'s second `for_each_chunks_mut` job. -/
def liftBVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.23"

/-- The vtable of `whir_lanes::fold_lanes`' `for_each_chunks_mut` job. -/
def foldLanesVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.24"

/-- The vtable of `whir_induce::induce_basis`' `for_each_chunks_mut` job on `F192`. -/
def induceBasisVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.25"

/-- The vtable of `whir_induce::induce_basis`' `for_each_chunks_mut` job on `Weights8`. -/
def induceWeightsVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.27"

/-- The vtable of `whir::fold_lsb`'s `for_each_chunks_mut` job. -/
def foldLsbVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.26"

/-- The vtable of `whir::glue`'s `for_each_chunks_mut` job. -/
def glueVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.30"

/-- The vtable of `transpose_forward_ntt_sparse_ext`'s second closure's job. -/
def sparseNttAVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.37"

/-- The vtable of `transpose_forward_ntt_sparse_ext`'s first closure's job. -/
def sparseNttBVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.38"

/-- The vtable of `commit_keeping`'s sink, the closure the recursive prover hands to `transform`. -/
def recSinkVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.193"

/-- The vtables the recursive prover and its callees read: their jobs', with their trampolines, and the sink's it hands to `transform`, with the closure. -/
def whirVtables : List (Label × Label) :=
  [(recReduceVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCINvB4_10map_reduceBJ_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir36recursive_prover_with_prepared_basiss0_0NCB29_s1_0NCB29_s2_0E0Es_0B2d_"),
   (roundMsgVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x83sum4Acc8BK_ENCINvB4_10map_reduceBJ_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir13round_msg_lsbs0_0NCB2i_0NCB2i_s_0E0Es_0B2m_"),
   (foldMsgVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x83sum4Acc8BM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir21accumulate_msg_chunksNCNvB2A_16fold_and_msg_lsb0E0NCB2x_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtBS_8gf2_64x34F192EKj2_uBL_B2v_B41_NCB2x_s0_0NCB2x_s1_0E0B6m_E0Es_0B2C_"),
   (projectVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB2B_5Terms7project0E0E0B2F_"),
   (liftAVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB3B_5Terms4lifts0_00E0E0E0B3F_"),
   (liftBVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB3B_5Terms4lifts_00E0E0E0B3F_"),
   (foldLanesVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10whir_lanes10fold_laness_00E0E0E0B3A_"),
   (induceBasisVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce12induce_basiss_00E0E0E0B3A_"),
   (induceWeightsVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x38Weights8EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce12induce_basis00E0E0E0B3E_"),
   (foldLsbVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir8fold_lsb00E0E0E0B3A_"),
   (glueVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192Kj1_NCINvB4_10chunks_mutB13_NCINvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir4glueKj2_E0E0E0E0B2D_"),
   (sparseNttAVtableLabel,
    "_RNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_exts1_0B5_"),
   (sparseNttBVtableLabel,
    "_RNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_exts_0B5_"),
   (recSinkVtableLabel,
    "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_")]

/-- The vtable of `ring_switch::fold_1b_rows`' `map_reduce_with_state` job. -/
def fold1bRowsVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.16"

/-- The vtable of `ring_switch::prove_prepare`'s `map_collect` job. -/
def provePrepareVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.19"

/-- The vtable of `basis::equal_blocks`' `map_collect` job. -/
def equalBlocksVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.20"

/-- The vtables of the jobs `open_batch_mixed_whir_stacked` publishes besides the recursive prover's, with their trampolines. -/
def openVtables : List (Label × Label) :=
  [(fold1bRowsVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j40_ENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11ring_switch12fold_1b_rows0NCB2R_s_0NvB2T_8xor_accsE0RB2P_NCB2t_s_0B40_E0Es_0B2V_"),
   (provePrepareVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11ring_switch13prove_prepare0E0E0B22_"),
   (equalBlocksVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectbNCNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis12equal_blocks0E0E0B14_")]

/-- **What the opening and its callees need of the shared state**, with `S` bytes of stack, the
read-only data `ts` of the code itself, and the regions `rs` the code writes: `GLOBAL_PANIC_COUNT`
apart from the stack and `rs` (`PanicFree`; the pool's `PoolAt` holds it at `0`); the round
constants (`RcAt`); `ts` and `calleeTables` at their labels, apart from `rs`; they, the count and
`grind`'s closure vtable none of the runtime's and none of the pool's (`RodataSafe`), which the
calls that allocate or dispatch may write; the vtable holding its `call` slot; the vtables of the jobs
the callees publish and of the sink the recursive prover hands to `transform` (`whirVtables`,
`transformVtables`, `rowsVtables`, `fillEqVtables`); the thread's block of
thread-local storage at `tb`, the `tls_index` at `tlsIndex` with offset `0` (local-dynamic), the thread's `IN_TASK` at
`tb + dtpoff` clear; the memory `grind` reads besides its state (`GrindShared`, with the
`WORKER_ID` at `cell`) apart from the stack, the read-only data and `rs`, and not the runtime's. -/
def CalleesPre [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (ts : List (Label × List UInt8)) (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  PanicFree S rs m ∧ TranscriptTier.RcAt m.dmem ∧ TablesAt m S (ts ++ calleeTables) ∧
    (∀ r ∈ rs, ApartTables r.1 r.2 (ts ++ calleeTables)) ∧
    RodataSafe σ pool wp T m.dmem (tableRegions (ts ++ calleeTables) ++
      [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize),
        (addrOf TranscriptTier.grindVtableLabel, 48)]) ∧
    VtableSlotAt m.dmem (addrOf TranscriptTier.grindVtableLabel) vtableCall
      (Kraken.label! TranscriptTier.grindClaimSym) ∧
    VtablesAt m.dmem (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) ∧
    Mapped m.dmem tlsIndex 16 ∧ WordAt m.dmem (tlsIndex + 8#64) 8 0 ∧ WordAt m.dmem (tb + dtpoff) 1 0 ∧
    ∀ q, TranscriptTier.GrindShared pool wp T tb cell tlsIndex dtpoff m.dmem q →
      ¬ InRegions (TranscriptTier.stackRegion m S :: tableRegions (ts ++ calleeTables) ++ rs) q ∧ ¬ σ.own q

/-! ## `stack_open::open_batch_mixed_whir_stacked` -/

/-- `open_batch_mixed_whir_stacked`'s arguments: the `ProverState` at `ps`, a state of `sponge`
holding `proof` and `openings` in `psBufs`; the stack of `2^μ` cells at the rate `2^-ρ`, the
levels `levels`; the stack's `Vec<F64>` at `stackVec` holding `stack` in the buffer at `stackBuf`;
the `ProverData` at `data`; the `WhirConfig` at `config`, its buffers `configBufs`; the claims
`rest` (`point_claims`, their `StackClaim`s from `claims`, their points at `claimPtrs`); the
`RingSwitchOpen` at `ring` of the Keccak reduction's `point` and its 64 slices `slices` on the layout
`layout`; and `owned`, the heap blocks of the stack and the `ProverData`, which the call takes. -/
structure OpenArgs where
  ps : BitVec 64
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  psBufs : PsBufs
  μ : Nat
  ρ : Nat
  levels : List Whir.Level
  stackVec : BitVec 64
  stackBuf : BitVec 64
  stack : List K
  data : BitVec 64
  dataBufs : DataBufs
  config : BitVec 64
  configBufs : ConfigBufs
  claims : BitVec 64
  claimPtrs : List (BitVec 64)
  rest : List ClaimDesc
  ring : BitVec 64
  ringBufs : RingBufs
  layout : Verifier.Layout
  point : List E
  slices : List E
  owned : List (BitVec 64 × Nat)

/-- The stack's lanes: its whole blocks of `2^(μ - 6)` words. -/
def OpenArgs.nLanes (a : OpenArgs) : Nat := a.stack.length / 2 ^ (a.μ - 6)

/-- The verifier's program the call's run is beside. -/
def OpenArgs.program (a : OpenArgs) : VerifierProgram Unit :=
  openingProgram a.μ a.ρ a.layout a.point a.slices a.rest

/-- The specification's honest prover of the call. -/
def OpenArgs.script (a : OpenArgs) : Script Unit :=
  openingScript a.μ a.ρ a.stack.toArray a.layout a.point a.slices a.rest

/-- The trees committed before the call: the stack's, its leaves carrying the `nLanes` lanes. -/
def OpenArgs.trees (a : OpenArgs) : List (Tree × Nat) := [(stackTree a.μ a.ρ a.stack, a.nLanes)]

/-- The heap blocks the stack and the `ProverData` hold at `d`, each its buffer and its capacity in
bytes, those of a positive capacity: the stack's, the NTT's evaluations and tables, the tree's
nodes, and the codeword's buffer unless it holds none (tag `2`). -/
def OpenArgs.taken (a : OpenArgs) (d : DataMem) : List (BitVec 64 × Nat) :=
  ([(a.stackBuf, 8 * wordOf d a.stackVec 8), (a.dataBufs.ev, 8 * wordOf d (off a.data 72) 8),
    (a.dataBufs.tb, tableBytes * wordOf d (off a.data 96) 8),
    (a.dataBufs.nodes, 32 * wordOf d (off a.data 120) 8)] ++
    (if wordOf d a.data 8 = 2 then []
      else [(BitVec.ofNat 64 (wordOf d (off a.data 56) 8), 8 * wordOf d (off a.data 48) 8)])).filter
    fun b ↦ 0 < b.2

/-- The regions the call reads or writes, besides the heap blocks it takes: the `ProverState`, the
stack's `Vec`, the `ProverData`, the `WhirConfig` and its three buffers, the claims and their
points, the `RingSwitchOpen`, its claim, the claim's point and slices. -/
def OpenArgs.regions (a : OpenArgs) : List (BitVec 64 × Nat) :=
  [(a.ps, proverStateBytes), (a.stackVec, 24), (a.data, proverDataBytes), (a.config, whirConfigBytes),
    (a.claims, stackClaimBytes * a.rest.length), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes),
    (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] ++
    a.configBufs.regions a.levels.length ++
    (List.zip a.claimPtrs a.rest).map fun pc ↦ (pc.1, 24 * (pointOf a.μ pc.2).lowPoint.length)

/-- `open_batch_mixed_whir_stacked`'s entry state, with `S` bytes of stack: the runtime at `σ`, the
pool set up with the workers' scratches `sc`; RSP `8` mod `16` (the call's alignment), the direction
flag clear, its callees' needs (`CalleesPre`, the read-only data `openTables`); the arguments in their
registers and stack words, as `OpenArgs` says, the levels the ladder's at `2^μ` cells and the rate
`2^-ρ`; the stack `nLanes` whole lanes, `1 ≤ nLanes ≤ 64`, and the `ProverData` its commitment;
the claims on whole blocks, the ring claim's
point of `q_keccak`'s variables, its slices `64`; the layout of `2^μ` cells and `nLanes` committed
lanes. The `ProverState`'s blocks and the taken heap blocks, which are `owned`, are live; the
regions and those blocks are apart, off the stack, none of the runtime's; the scratches are none of
them and none of the read-only data; the pool's memory and the statics a dispatch reads are apart from
the stack, the scratches, the regions and the blocks (`SharedApart`, which the return's `DispatchRt`
needs). -/
def OpenPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64) (sc : Scratches) (a : OpenArgs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell dtpoff sc m.dmem ∧
    (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
    CalleesPre S σ T pool wp tb cell tlsIndex dtpoff openTables
      (a.regions ++ a.owned ++ a.psBufs.blocks ++ sc.regions T) m ∧ VtablesAt m.dmem openVtables ∧
    reg m .rdi = a.ps ∧ ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧
    (reg m .rsi).toNat = a.μ ∧ Whir.ladder a.μ a.ρ = some a.levels ∧
    reg m .rdx = a.stackVec ∧ VecKAt m.dmem a.stackVec a.stackBuf a.stack ∧
    a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 ∧
    reg m .rcx = a.data ∧ ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack ∧
    reg m .r8 = a.config ∧ WhirConfigAt m.dmem a.config a.configBufs a.levels ∧
    reg m .r9 = a.claims ∧ stackArg m 1 = a.rest.length ∧
    StackClaimsAt m.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ)) ∧ (∀ d ∈ a.rest, Sliced a.μ d) ∧
    stackArg m 2 = a.ring.toNat ∧
    RingOpenAt m.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices ∧
    a.point.length = (a.layout.placement qkeccak).variableCount ∧
    (a.layout.placement qkeccak).variableCount ≤ a.μ ∧ a.slices.length = 64 ∧
    a.layout.stackLog = a.μ ∧ a.layout.stackLanes = a.nLanes ∧
    Mapped m.dmem (off (rspOf m) 8) 16 ∧
    (∀ b ∈ a.owned, b ∈ σ.live) ∧ (∀ b ∈ a.taken m.dmem, b ∈ a.owned) ∧ (∀ b ∈ a.psBufs.blocks, b ∈ σ.live) ∧
    Regions σ m S (a.regions ++ a.owned ++ a.psBufs.blocks) ∧
    ScratchPre T sc (a.regions ++ a.owned ++ a.psBufs.blocks ++ tableRegions (openTables ++ calleeTables)) ∧
    SharedApart σ S pool wp T cell sc (a.regions ++ a.owned ++ a.psBufs.blocks) m

/-- `open_batch_mixed_whir_stacked`'s return: the `ProverState` at `ps` holds a state of some sponge
and a proof and openings in live heap blocks, and, if the program accepts along the honest script
(`Accepts`): if the specification's run writes the bytes `r`, the call returns `Ok` and
`into_proof`'s bytes are those before the call with `r` inserted after the proof
(`ProverAsm.Model.Transcript.proveFrom_intoProof`'s form); if a proof-of-work search finds no
nonce, it returns `Err`. The callee-saved registers are kept and the direction flag clear; the runtime
and the pool after it as `DispatchRt` states (its GOT slots holding its functions, the workers'
scratches some lines, the pool ready for the next dispatch), the taken blocks and the `ProverState`'s
old buffers the ones it may hand back; `IN_TASK` is clear; memory changes only in the `ProverState`,
those blocks, `IN_TASK` and where code that dispatches may write (`DispatchMem`, the scratches with
what they regrow into among it). -/
def OpenPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (a : OpenArgs) (m m' : MachineData) : Prop :=
  ∃ σ' sponge' proof' openings' bufs',
    (∃ lines', DispatchRt rt σ σ' pool wp cell dtpoff T sc (a.owned ++ a.psBufs.blocks) lines' m m') ∧
    Saved m m' ∧ m'.df = false ∧ WordAt m'.dmem (tb + dtpoff) 1 0 ∧
    (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (tb + dtpoff) 1 p ∨
      InRegions ((a.ps, proverStateBytes) :: a.owned ++ a.psBufs.blocks) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    (Accepts a.program (some a.script) a.sponge a.trees →
      match runBytes a.program a.script a.sponge a.trees with
      | some r => (reg m' .rax).toNat % 256 = 0 ∧
          intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
      | none => (reg m' .rax).toNat % 256 = 1)

/-- **`open_batch_mixed_whir_stacked`'s contract**, on a pool of `T` threads, the dispatcher's
`WORKER_ID` at `cell`, its block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`,
and the local-dynamic access to `IN_TASK` through `tlsIndex` and `dtpoff`. -/
def OpenSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! openLabel)
    (OpenPre rt S σ T pool wp tb cell tlsIndex dtpoff sc a)
    (OpenPost rt S σ T pool wp cell tb dtpoff sc a)

/-! ## The theorems -/

/-- The runtime's callees' budget, the budget of the stack `open_batch_mixed_whir_stacked`'s
callees use, `SCRATCH`'s offset in the thread's block of thread-local storage (its `@DTPOFF`),
and the local-dynamic access to `IN_TASK`: the `tls_index` its `@TLSLD` names and its `@DTPOFF`.
All are free until the end theorem fixes them from the ingested code and the host's relocations
(`calls` from the call graph's deepest callee, as lane B pins it). -/
structure Frames where
  /-- The stack budget of the runtime's callees. -/
  rt : Nat
  /-- The stack budget of `open_batch_mixed_whir_stacked`'s callees. -/
  calls : Nat
  /-- `SCRATCH`'s offset in the thread's block of thread-local storage. -/
  scratchOff : Nat
  /-- The `tls_index` of `IN_TASK@TLSLD`. -/
  tlsIndex : BitVec 64
  /-- `IN_TASK@DTPOFF`, the byte's offset in the thread's block. -/
  dtpoff : BitVec 64

/-- **The x86-64 contract of the ring switch and the WHIR opening**, on any host placing the pinned
functions (`placed`) and under the runtime's contracts (the dispatcher's block of thread-local
storage at `tb`, its `WORKER_ID` at `cell`, its `SCRATCH` at `tb + scratchOff`), with the stack of
`openStack F.calls` bytes. The parameters are free until the end theorem fixes them from the
ingested code, as `Commit.X64.Theorems`'s. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) : Prop where
  /-- `open_batch_mixed_whir_stacked` writes the specification's ring switch and opening. -/
  «open» : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    OpenSpec rt (openStack F.calls) cell tb F.scratchOff F.tlsIndex F.dtpoff

end

end ProverAsm.Statement.Whir.X64
