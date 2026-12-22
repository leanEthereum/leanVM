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
the thread's scratch (`ScratchPre`, `ScratchPost`) and its `IN_TASK` byte, which it reaches by a
local-dynamic access (`IN_TASK@TLSLD`, `__tls_get_addr`, `IN_TASK@DTPOFF`) as `grind` does. Its
callees' preconditions on the shared state are its own (`CalleesPre`): no panic so far
(`GLOBAL_PANIC_COUNT`, which the code reads throughout: a nonzero count leads to
`is_zero_slow_path`, which has no contract), the round constants for `duplex`, `grind`'s and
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

/-- A byte shuffle's 16 bytes, the opening's `.LCPI648_0` and `.LCPI660_0`. -/
def shuffleA : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- `recursive_prover_with_prepared_basis`'s read-only data (`.rodata.cst16`, `.rodata.cst32`,
`.rodata.cst8` before it in the pinned assembly): two byte shuffles, the lane indices `0, 1, 2, 3` and the
broadcast words `4`, `8`, `12`, `63`, `16`, aligned as `tableAlign` says. -/
def recTables : List (Label × List UInt8) :=
  [(".LCPI660_0", shuffleA),
    (".LCPI660_1", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
    (".LCPI660_2", [0, 1, 2, 3].flatMap wordBytes), (".LCPI660_3", wordBytes 4), (".LCPI660_4", wordBytes 8),
    (".LCPI660_5", wordBytes 12), (".LCPI660_6", wordBytes 63), (".LCPI660_7", wordBytes 16)]

/-- `open_batch_mixed_whir_stacked`'s read-only data (`.rodata.cst16` and `.rodata.cst32` before it):
a byte shuffle, the words `3, 4` and `8, 8, 0, 8`; then its callee `recursive_prover_with_prepared_basis`'s
(`recTables`). The other callees' read-only data is their contracts'. -/
def openTables : List (Label × List UInt8) :=
  [(".LCPI648_0", shuffleA), (".LCPI648_1", [3, 4].flatMap wordBytes),
    (".LCPI648_2", [8, 8, 0, 8].flatMap wordBytes)] ++ recTables

/-- `open_batch_mixed_whir_stacked`'s frame: six pushes and `4·4096 + 1624` bytes. -/
abbrev openFrame : Nat := 48 + 4 * 4096 + 1624

/-- The stack `open_batch_mixed_whir_stacked` uses: its frame, a callee's return address, and the
budget `calls` of the stack its callees use. -/
abbrev openStack (calls : Nat) : Nat := openFrame + 8 + calls

/-- The read-only data the opening's callees read: `ProverState::grind`'s (`firstNonceTables`, the
round constants among them, which `duplex` reads too) and `twiddle`'s (`twiddleTables`), which
`standard` and `transform` call. -/
def calleeTables : List (Label × List UInt8) := Keccak.firstNonceTables ++ twiddleTables

/-- **What the opening and its callees need of the shared state**, with `S` bytes of stack, the
read-only data `ts` of the code itself, and the regions `rs` the code writes: no panic so far, the
count apart from the stack and `rs` (`PanicFree`); the round constants (`RcAt`); `ts` and
`calleeTables` at their labels, apart from `rs`, and they and the count none of the runtime's and
none of the pool's (`RodataSafe`), which the calls that allocate or dispatch may write; `grind`'s
closure vtable holding its `call` slot; the thread's block of thread-local storage
at `tb`, the `tls_index` at `tlsIndex` with offset `0` (local-dynamic), the thread's `IN_TASK` at
`tb + dtpoff` clear; the memory `grind` reads besides its state (`GrindShared`, with the
`WORKER_ID` at `cell`) apart from the stack, the read-only data and `rs`, and not the runtime's. -/
def CalleesPre [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (ts : List (Label × List UInt8)) (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  PanicFree S rs m ∧ TranscriptTier.RcAt m.dmem ∧ TablesAt m S (ts ++ calleeTables) ∧
    (∀ r ∈ rs, ApartTables r.1 r.2 (ts ++ calleeTables)) ∧
    RodataSafe σ pool wp T m.dmem (tableRegions (ts ++ calleeTables) ++
      [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)]) ∧
    WordAt m.dmem (addrOf TranscriptTier.grindVtableLabel + 40#64) 8
      (Kraken.label! TranscriptTier.grindClaimSym).toBitVec.toNat ∧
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
pool set up, the scratch at `sc`; RSP `8` mod `16` (the call's alignment), the direction flag clear,
its callees' needs (`CalleesPre`, the read-only data `openTables`); the arguments in their
registers and stack words, as `OpenArgs` says, the levels the ladder's at `2^μ` cells and the rate
`2^-ρ`; the stack `nLanes` whole lanes, `1 ≤ nLanes ≤ 64`, and the `ProverData` its commitment;
the claims on whole blocks, the ring claim's
point of `q_keccak`'s variables, its slices `64`; the layout of `2^μ` cells and `nLanes` committed
lanes. The `ProverState`'s blocks and the taken heap blocks, which are `owned`, are live; the
regions and those blocks are apart, off the stack, none of the runtime's, and none the scratch's. -/
def OpenPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell sc tlsIndex dtpoff : BitVec 64) (line : BitVec 64 × Nat) (a : OpenArgs)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
    CalleesPre S σ T pool wp tb cell tlsIndex dtpoff openTables (a.regions ++ a.owned ++ a.psBufs.blocks) m ∧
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
    ScratchPre σ sc line (a.regions ++ a.owned ++ a.psBufs.blocks) m.dmem

/-- `open_batch_mixed_whir_stacked`'s return: the `ProverState` at `ps` holds a state of some sponge
and a proof and openings in live heap blocks, and, if the program accepts along the honest script
(`Accepts`): if the specification's run writes the bytes `r`, the call returns `Ok` and
`into_proof`'s bytes are those before the call with `r` inserted after the proof
(`ProverAsm.Model.Transcript.proveFrom_intoProof`'s form); if a proof-of-work search finds no
nonce, it returns `Err`. The callee-saved registers are kept and the direction flag clear; the live
blocks stay live but the taken ones, the `ProverState`'s old buffers and the scratch's old lines;
the scratch holds its lines or regrown ones (`ScratchPost`); `IN_TASK` is clear; memory changes
only in the `ProverState`, those blocks, `IN_TASK` and where code that dispatches may write. -/
def OpenPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb sc dtpoff : BitVec 64)
    (line : BitVec 64 × Nat) (a : OpenArgs) (m m' : MachineData) : Prop :=
  ∃ σ' sponge' proof' openings' bufs', rt.Inv σ' m'.dmem ∧ LiveApart σ' ∧ Saved m m' ∧ m'.df = false ∧
    ScratchPost S σ σ' sc line m m' ∧ WordAt m'.dmem (tb + dtpoff) 1 0 ∧
    (∀ b ∈ σ.live, b ∉ a.owned → b ∉ a.psBufs.blocks → b ≠ lineBlock line → b ∈ σ'.live) ∧
    (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc line m p ∨ InRange (tb + dtpoff) 1 p ∨
      InRegions ((a.ps, proverStateBytes) :: a.owned ++ a.psBufs.blocks) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    (Accepts a.program (some a.script) a.sponge a.trees →
      match runBytes a.program a.script a.sponge a.trees with
      | some r => (reg m' .rax).toNat % 256 = 0 ∧
          intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
      | none => (reg m' .rax).toNat % 256 = 1)

/-- **`open_batch_mixed_whir_stacked`'s contract**, on a pool of `T` threads, the dispatcher's
block of thread-local storage at `tb`, its `WORKER_ID` at `cell`, its scratch at `sc`, and the
local-dynamic access to `IN_TASK` through `tlsIndex` and `dtpoff`. -/
def OpenSpec [Host] (rt : Runtime) (S : Nat) (tb cell sc tlsIndex dtpoff : BitVec 64) : Prop :=
  ∀ σ T pool wp line a, SpecOrStop (Kraken.label! openLabel)
    (OpenPre rt S σ T pool wp tb cell sc tlsIndex dtpoff line a) (OpenPost rt S σ T pool wp tb sc dtpoff line a)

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
  «open» : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    OpenSpec rt (openStack F.calls) tb cell (off tb F.scratchOff) F.tlsIndex F.dtpoff

end

end ProverAsm.Statement.Whir.X64
