module

public import Bridge.ProverAsm.Statement.Bus.X64
public import ProverAsm.Model.KeccakGkr.Open.Model

/-!
# `open::open`'s contract on x86-64

`open(ps, shape, committed, claim, eq, at_instance) -> Opening` (`crates/prover/keccak_gkr/src/open.rs`)
on the pinned `x86v3clmul` tier, ingested as `ProverX64V3Clmul.KeccakGkr.OpenOpen`. rustc passes:

- RDI: the result's 48 bytes, an `Opening` (`point: Vec<F192>` at `0`, `slices: Vec<F192>` at `24`);
- RSI: the `ProverState` (`&mut`);
- RDX, RCX: the `Shape`, `n_log` then `depth`;
- R8, R9: `committed`, its address and its count of `F64`s;
- the stack words at entry RSP `+8`, `+16`, `+24`: `&Claim`, then `eq` and `at_instance`, both moved
  in by reference to their bytes.

In the pinned layout a `Claim` is 456 bytes: `point: Vec<F192>` at `0`, `weights: Vec<F192>` at `24`,
`value` at `48`, `mu: [F192; 16]` at `72` (`slot_weights` reads the point at `0`, the weights at
`24`; the rows closure reads `mu[t % 16]` at `72 + 24 (t % 16)`). An `AtInstance` is 72 bytes: `sums`,
`committed_weights`, `block_weights`, a `Vec<F192>` each, at `0`, `24`, `48`.

The model is `ProverAsm.Model.KeccakGkr.open`, a `Script` of the transcript's moves; the contract
states its run on the sponge (`transcriptRun`): the value is the `Opening` at RDI, the moves are the
`ProverState`'s (`PsPost`). The function frees `eq`'s and the three `AtInstance` buffers, and
dispatches on the pool (`step_sums`' `map_collect` and `chunks_mut`, `rows_and_sums`'
`map_reduce_chunks_mut`, `slot_slices`' `fold_reduce`, `eq_table`'s fill), so its return is
`FreesPost`'s, the pool's footprint among it. Before each dispatch it checks and sets the thread's
`IN_TASK` byte, which it reaches by a local-dynamic access (`IN_TASK@TLSLD`, `__tls_get_addr`,
`IN_TASK@DTPOFF`), and clears it after: the contract takes the `tls_index` at `tlsIndex` and the
byte at `tb + dtpoff`, clear before and after, as `Whir.X64`'s `CalleesPre` and `OpenPost` do. Its
panics (`handle_error`, `unwrap_failed`,
`slice_index_fail`, `panic_bounds_check`, `panic_fmt`, `resume_unwind`) are stop entries
(`SpecOrStop`).

`openRodata`: the constants the function and the closures it dispatches read, `F192`'s reduction
table (`reduceNibbles`) in each and `slot_slices`' bit-transpose masks (`.LCPI256_*`), and the
multilinear library's (`eqRodata`, `eq_table`'s fill).
-/

namespace ProverX64V3Clmul.KeccakGkr.Open

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64
open ProverAsm.Model.KeccakGkr (Shape AtInstance Opening)

@[expose] public section

/-! ## Labels and sizes -/

/-- `open::open`'s label in the pinned prover. -/
def openLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open4open"

/-- The result's bytes: two `Vec<F192>`. -/
abbrev openingBytes : Nat := 48

/-- A `Claim`'s bytes. -/
abbrev claimBytes : Nat := 456

/-- An `AtInstance`'s bytes. -/
abbrev atInstanceBytes : Nat := 72

/-- `open`'s own stack: six pushes, `824` bytes of locals, a callee's return address. -/
abbrev frameBytes : Nat := 880

/-! ## The constants -/

/-- `slot_slices`' bit-transpose masks (`bit_transpose_64bytes` inlined in its `fold_reduce`
closure), as the pinned assembly holds them. -/
def transposeRodata : List (Label × List UInt8) :=
  [(".LCPI256_0", [128, 128, 128, 128, 0, 8, 128, 128, 128, 128, 128, 128, 1, 9, 128, 128, 128, 128, 128, 128, 128, 128, 18, 26, 128, 128, 128, 128, 128, 128, 19, 27]),
    (".LCPI256_1", [128, 128, 128, 128, 128, 128, 0, 8, 128, 128, 128, 128, 128, 128, 1, 9, 128, 128, 128, 128, 18, 26, 128, 128, 128, 128, 128, 128, 19, 27, 128, 128]),
    (".LCPI256_2", [0, 8, 128, 128, 128, 128, 128, 128, 1, 9, 128, 128, 128, 128, 128, 128, 128, 128, 18, 26, 128, 128, 128, 128, 128, 128, 19, 27, 128, 128, 128, 128]),
    (".LCPI256_3", [128, 128, 0, 8, 128, 128, 128, 128, 128, 128, 1, 9, 128, 128, 128, 128, 18, 26, 128, 128, 128, 128, 128, 128, 19, 27, 128, 128, 128, 128, 128, 128]),
    (".LCPI256_4", [128, 128, 128, 128, 4, 12, 128, 128, 128, 128, 128, 128, 5, 13, 128, 128, 128, 128, 128, 128, 128, 128, 22, 30, 128, 128, 128, 128, 128, 128, 23, 31]),
    (".LCPI256_5", [128, 128, 128, 128, 128, 128, 4, 12, 128, 128, 128, 128, 128, 128, 5, 13, 128, 128, 128, 128, 22, 30, 128, 128, 128, 128, 128, 128, 23, 31, 128, 128]),
    (".LCPI256_6", [4, 12, 128, 128, 128, 128, 128, 128, 5, 13, 128, 128, 128, 128, 128, 128, 128, 128, 22, 30, 128, 128, 128, 128, 128, 128, 23, 31, 128, 128, 128, 128]),
    (".LCPI256_7", [128, 128, 4, 12, 128, 128, 128, 128, 128, 128, 5, 13, 128, 128, 128, 128, 22, 30, 128, 128, 128, 128, 128, 128, 23, 31, 128, 128, 128, 128, 128, 128]),
    (".LCPI256_8", wordsLE [47851476196393130]), (".LCPI256_9", wordsLE [225176545447116]),
    (".LCPI256_10", wordsLE [4042322160]), (".LCPI256_12", [15])]

/-- **`open`'s read-only data**: `F192`'s reduction table in `open`, `slot_weights`, the
`rows_and_sums` closures, the `slot_sumcheck` fold's iterator; the byte broadcasts of the
`fold_group`s; `slot_slices`' masks; and the multilinear library's (`eqRodata`). -/
def openRodata : List (Label × List UInt8) :=
  [(".LCPI227_0", reduceNibbles), (".LCPI223_0", reduceNibbles), (".LCPI253_0", reduceNibbles),
    (".LCPI254_0", reduceNibbles), (".LCPI259_0", reduceNibbles),
    (".LCPI263_1", [15]), (".LCPI264_1", [15]), (".LCPI265_1", [15]), (".LCPI266_1", [15])] ++
    transposeRodata ++ eqRodata

/-! ## The arguments -/

/-- A `Claim` at `a`: the point and the weights in the buffers `pp`, `wp`, the value, sixteen `mu`. -/
def ClaimAt (d : DataMem) (a pp wp : BitVec 64) (c : KeccakClaim) : Prop :=
  VecEAt d a pp c.point ∧ VecEAt d (off a 24) wp c.weights ∧ EsAt d (off a 48) [c.value] ∧
    c.mu.length = 16 ∧ EsAt d (off a 72) c.mu

/-- A moved `Vec<F192>` at `a` holding `xs` in the heap block `b` (address, capacity). -/
def OwnedVecEAt (d : DataMem) (a : BitVec 64) (b : BitVec 64 × Nat) (xs : List E) : Prop :=
  VecEAt d a b.1 xs ∧ UsizeAt d a b.2

/-- `open`'s arguments: the shape; the committed block; the claim on the inputs and its buffers;
`eq` and the `AtInstance`, and the heap blocks they own (address, capacity); the transcript. -/
structure OpenArgs where
  sh : Shape
  committed : List K
  claim : KeccakClaim
  pointBuf : BitVec 64
  weightsBuf : BitVec 64
  eq : List E
  sums : List E
  committedWeights : List E
  blockWeights : List E
  eqBuf : BitVec 64 × Nat
  sumsBuf : BitVec 64 × Nat
  cwBuf : BitVec 64 × Nat
  bwBuf : BitVec 64 × Nat
  ps : PsArgs

/-- The model's `AtInstance`. -/
def OpenArgs.atInstance (a : OpenArgs) : AtInstance :=
  ⟨a.sums.toArray, a.committedWeights.toArray, a.blockWeights.toArray⟩

/-- The stack word `k` words above the return address, an address. -/
def argPtr (m : MachineData) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (stackArg m k)

/-- The heap blocks `open` takes over and frees: `eq`'s and the `AtInstance`'s buffers. -/
def OpenArgs.taken (a : OpenArgs) : List (BitVec 64 × Nat) :=
  [(a.eqBuf.1, 24 * a.eqBuf.2), (a.sumsBuf.1, 24 * a.sumsBuf.2), (a.cwBuf.1, 24 * a.cwBuf.2),
    (a.bwBuf.1, 24 * a.bwBuf.2)]

/-- The regions `open` writes besides the runtime's: the result, the `ProverState` and its blocks. -/
def OpenArgs.written (a : OpenArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  (reg m .rdi, openingBytes) :: a.ps.regions (reg m .rsi)

/-- The regions `open` reads or writes besides the runtime's: those it writes, the committed block,
the claim and its buffers, `eq`'s and the `AtInstance`'s bytes and the blocks they own. -/
def OpenArgs.regions (a : OpenArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  a.written m ++ [(reg m .r8, 8 * a.committed.length), (argPtr m 1, claimBytes),
    (a.pointBuf, 24 * a.claim.point.length), (a.weightsBuf, 24 * a.claim.weights.length),
    (argPtr m 2, 24), (argPtr m 3, atInstanceBytes)] ++ a.taken

/-- The bytes `open` may free before it allocates: the taken blocks, the proof's block and the
workers' scratches' lines. -/
def OpenArgs.freed (a : OpenArgs) (T : Nat) (sc : Scratches) : BitVec 64 → Prop :=
  InRegions (a.taken ++ a.ps.proofBlock ++ sc.blocks T)

/-- **`open`'s entry state**, with `S` bytes of stack: the runtime at `σ`, the pool set up with the
workers' scratches `sc` (`PoolReady`), apart from the arguments (`ScratchPre`); the result's 48 bytes
at RDI mapped; the `ProverState` at RSI (`PsPre`); the shape in RDX, RCX, as `Shape::new` builds it
(`9 ≤ n_log ≤ 40`, `depth` dividing `24`); `committed` at R8, R9, at least `2^slot_log` slots of `n`
words; the claim at the first stack word, `1600` weights and a point of `pack_vars + seg_log`
coordinates; `eq` (`n` entries) and the `AtInstance` (`2 n` sums, two tables of `64·2^slot_log`
weights) at the next two, each `Vec` owning its live block; the constants in place (`RodataPre`); no
thread panicked (`PanicFree`); the constants, the counter and the round constants none of the
runtime's or the pool's (`RodataSafe`); the `tls_index` at `tlsIndex` (offset `0`, local-dynamic) and
the thread's `IN_TASK` at `tb + dtpoff` clear; the direction flag clear and RSP `8` modulo `16`. The
regions are apart, off the stack, none of the runtime's. -/
def OpenPre [Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64) (sc : Scratches) (a : OpenArgs) (m : MachineData) :
    Prop :=
  let n := a.sh.n; let slots := 2 ^ a.sh.slotLog
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    Mapped m.dmem (reg m .rdi) openingBytes ∧ PsPre σ (reg m .rsi) a.ps m.dmem ∧
    (reg m .rdx).toNat = a.sh.nLog ∧ (reg m .rcx).toNat = a.sh.depth ∧
    9 ≤ a.sh.nLog ∧ a.sh.nLog ≤ 40 ∧ 0 < a.sh.depth ∧ a.sh.depth ∣ 24 ∧
    (reg m .r9).toNat = a.committed.length ∧ slots * n ≤ a.committed.length ∧
    KsAt m.dmem (reg m .r8) a.committed ∧
    ClaimAt m.dmem (argPtr m 1) a.pointBuf a.weightsBuf a.claim ∧ a.claim.weights.length = 1600 ∧
    a.claim.point.length = a.sh.packVars + a.sh.segLog ∧
    OwnedVecEAt m.dmem (argPtr m 2) a.eqBuf a.eq ∧ a.eq.length = n ∧
    OwnedVecEAt m.dmem (argPtr m 3) a.sumsBuf a.sums ∧ a.sums.length = 2 * n ∧
    OwnedVecEAt m.dmem (off (argPtr m 3) 24) a.cwBuf a.committedWeights ∧
    a.committedWeights.length = 64 * slots ∧
    OwnedVecEAt m.dmem (off (argPtr m 3) 48) a.bwBuf a.blockWeights ∧
    a.blockWeights.length = 64 * slots ∧
    (∀ b ∈ a.taken, b ∈ σ.live) ∧
    RodataPre S openRodata (a.regions m) m ∧ PanicFree S (a.regions m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions openRodata ++ busShared) ∧
    Regions σ m S (a.regions m) ∧ ScratchPre T sc (a.regions m) ∧
    Mapped m.dmem tlsIndex 16 ∧ WordAt m.dmem (tlsIndex + 8#64) 8 0 ∧ WordAt m.dmem (tb + dtpoff) 1 0 ∧
    RegionsApart [(tb + dtpoff, 1), (tlsIndex, 16)]
      (TranscriptTier.stackRegion m S :: tableRegions openRodata ++ a.regions m) ∧
    ¬ σ.own (tb + dtpoff)

/-- **`open`'s return**: the transcript ran the model's `open` (`transcriptRun`) to the opening `op`,
which the result holds, its two buffers heap blocks it handed out (`Owned`, from the blocks it freed
among others); the transcript after it (`PsPost`); `eq`'s and the `AtInstance`'s blocks taken back,
every other live block but the proof's and the scratches' lines kept; memory changed only in the
result, the `ProverState` and its blocks, `IN_TASK` and where code that dispatches may write;
`IN_TASK` clear; the direction flag clear. -/
def OpenPost [Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb dtpoff : BitVec 64)
    (sc : Scratches) (a : OpenArgs) (m m' : MachineData) : Prop :=
  ∃ σ' (op : Opening) sp' bytes pp pcap sp scap,
    transcriptRun (ProverAsm.Model.KeccakGkr.open a.sh a.committed.toArray a.claim a.eq.toArray
      a.atInstance) a.ps.sponge = some (op, sp', bytes) ∧ m'.df = false ∧
    FreesPost rt S σ σ' pool wp T sc (fun p ↦ InRegions (a.written m) p ∨ InRange (tb + dtpoff) 1 p)
      (a.taken ++ a.ps.proofBlock) m m' ∧ WordAt m'.dmem (tb + dtpoff) 1 0 ∧
    PsPost S σ σ' (a.freed T sc) (reg m .rsi) a.ps sp' bytes m m' ∧
    VecEAt m'.dmem (reg m .rdi) pp op.point ∧ UsizeAt m'.dmem (reg m .rdi) pcap ∧
    Owned S σ σ' (a.freed T sc) m m' pp (24 * pcap) ∧
    VecEAt m'.dmem (off (reg m .rdi) 24) sp op.slices ∧ UsizeAt m'.dmem (off (reg m .rdi) 24) scap ∧
    Owned S σ σ' (a.freed T sc) m m' sp (24 * scap)

/-- **`open`'s contract**, on a pool of `T` threads, the dispatcher's block of thread-local storage at
`tb`, `SCRATCH` at its `@DTPOFF` `off`, and the local-dynamic access to `IN_TASK` through `tlsIndex`
and `dtpoff`. -/
def OpenSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat)
    (tlsIndex dtpoff : BitVec 64) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (label openLabel)
    (OpenPre rt S σ T pool wp tb cell tlsIndex dtpoff sc a) (OpenPost rt S σ T pool wp tb dtpoff sc a)

end

end ProverX64V3Clmul.KeccakGkr.Open
