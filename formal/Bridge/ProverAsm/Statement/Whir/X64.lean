module

public import Bridge.ProverAsm.Statement.Whir.Spec

/-!
# The machine-code contracts of the ring switch and the WHIR opening, x86-64 `x86v3clmul`

Statement-only module: the contracts of C10's entry symbol and of its steps that rustc inlined and
whose result the specification states, in the pinned tier
(`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`), with their System V arguments, the
layout of what they point to (`Whir/Layout.lean`), their footprint, the runtime's contracts they
call (`ProverAsm.Runtime.Contracts`), and the state they leave as the specification's function
(`Whir/Spec.lean`). A run may end at a panic or abort entry (`SpecOrStop`, `FragmentOrStop`).

- `stack_open::open_batch_mixed_whir_stacked(ps, log_n, stack, prover_data, config, point_claims,
  ring) -> Result<(), GrindFailed>` (RDI, RSI, RDX the stack's `Vec<F64>`, RCX the `ProverData`,
  R8, R9 and the first stack word the claims' slice, the second the `RingSwitchOpen`; AL `0` for
  `Ok`, `1` for `Err`): the ring switch and the opening of the ring claim and the column and
  out-of-domain claims, against the commitment `commit_keeping` left. Its proof is the
  specification's run of `ringFast` then `openingFast` beside the verifier's ring switching and
  stacked opening (`openingProgram`), from the sponge and the stack's tree, when that script
  follows the program (`Follows`); a proof-of-work search that finds no nonce returns `Err`. It
  takes the stack and the `ProverData` (their heap blocks are freed) and dispatches on the thread
  pool (`DrainSpec`).
- The ring switch's preparation (`ring_switch::{prove_prepare, sample_map_challenges,
  build_coordinate_weights}`, inlined into `open_batch_mixed_whir_stacked`): a fragment that keeps
  the claim's point and slices (`RingSwitchProveState`), draws the map's sixteen challenges, and
  tabulates the map on the coordinate basis (`coordinateWeights`).
- `whir_induce::induce_basis_auto` (inlined into `whir::recursive_prover_with_prepared_basis`, with
  its dense path `induce_basis` and its sparse path `induce_basis_via_ntt`): a fragment that leaves
  a level's query table, the specification's `queryTableA`.

`recursive_prover_with_prepared_basis`, `initial_basis`, `Terms::{project, lift}` and the level-0
rounds of `whir_lanes::LaneRounds` take or leave the weight's terms (`stack_open::basis::Terms`),
which the Rust-shaped model holds (`ProverAsm.Model.Whir.StackOpen`): their contracts are the
package's (`ProverAsm.Contract.Whir`), and `open_batch_mixed_whir_stacked`'s contract here is what
they compose to.

The placement of the pinned functions on the host (`placed`), the stack each entry uses and the
fragments' addresses are parameters, as in `Commit.X64`.
-/

namespace ProverAsm.Statement.Whir.X64

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir

@[expose] public section

/-! ## Labels -/

/-- `stack_open::open_batch_mixed_whir_stacked`. -/
def openLabel : Label :=
  "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open29open_batch_mixed_whir_stacked"

/-! ## What the contracts share -/

/-- **A fragment's return** from `m` to `m'` that dispatches: RSP as at the start, the runtime's
invariant for some `σ'` that keeps every live block, the live blocks apart from the runtime's
memory, the mapped memory kept, and memory changed only where code that dispatches may write
(`DispatchMem`) and in `W`. -/
def FragmentPost (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (T : Nat)
    (tls W : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' ∧ KeepsLive σ σ' ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨ W p)

/-! ## `stack_open::open_batch_mixed_whir_stacked` -/

/-- `open_batch_mixed_whir_stacked`'s arguments: the `ProverState` at `ps`, a state of `sponge`
holding `proof` and `openings` in `psBufs`; the stack of `2^μ` cells at the rate `2^-ρ`, the
levels `levels`; the stack's `Vec<F64>` at `stackVec` holding `stack` in the buffer at `stackBuf`;
the `ProverData` at `data`; the `WhirConfig` at `config`; the claims `rest` (`point_claims`, their
`StackClaim`s from `claims`); the `RingSwitchOpen` at `ring` of the Keccak reduction's `point` and
slices `sHat` on the layout `layout`; `slices`, the slices the verifier holds; and `owned`, the heap
blocks of the stack and the `ProverData`, which the call takes. -/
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
  claims : BitVec 64
  claimPtrs : List (BitVec 64)
  rest : List ClaimDesc
  ring : BitVec 64
  ringBufs : RingBufs
  layout : Verifier.Layout
  point : List E
  sHat : List E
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

/-- The heap buffers the stack and the `ProverData` hold at `d`: the stack's, the NTT's
evaluations and tables, the tree's nodes, and the codeword's buffer if it holds one. -/
def OpenArgs.taken (a : OpenArgs) (d : DataMem) : List (BitVec 64) :=
  [a.stackBuf, a.dataBufs.ev, a.dataBufs.tb, a.dataBufs.nodes] ++
    ((CodewordBuf d a.data).map (·.1)).toList

/-- The regions the call reads or writes, besides the heap blocks: the `ProverState`, the stack's
`Vec`, the `ProverData`, the `WhirConfig`, the claims, the `RingSwitchOpen` and its claim. -/
def OpenArgs.regions (a : OpenArgs) : List (BitVec 64 × Nat) :=
  [(a.ps, proverStateBytes), (a.stackVec, 24), (a.data, proverDataBytes), (a.config, whirConfigBytes),
    (a.claims, stackClaimBytes * a.rest.length), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes)]

/-- `open_batch_mixed_whir_stacked`'s entry state, with `S` bytes of stack: the runtime at `σ`, the
pool set up; the arguments in their registers and stack words, as `OpenArgs` says, the levels the
ladder's at `2^μ` cells and the rate `2^-ρ`; the stack `nLanes` whole lanes, `1 ≤ nLanes ≤ 64`,
and the `ProverData` its commitment; the claims on whole blocks, the ring claim's point of
`q_keccak`'s variables, its slices `64`; the layout of `2^μ` cells and `nLanes` committed lanes;
the script following the program from the sponge and the stack's tree. The regions and the taken
heap blocks, which are live and cover the stack's and the `ProverData`'s buffers, are apart, off
the stack and none of the runtime's. -/
def OpenPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (a : OpenArgs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    reg m .rdi = a.ps ∧ ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧
    (reg m .rsi).toNat = a.μ ∧ Whir.ladder a.μ a.ρ = some a.levels ∧ 6 < a.μ ∧ 1 ≤ a.ρ ∧
    a.μ - 6 + a.ρ ≤ 63 ∧
    reg m .rdx = a.stackVec ∧ VecKAt m.dmem a.stackVec a.stackBuf a.stack ∧
    a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 ∧
    reg m .rcx = a.data ∧ ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack ∧
    reg m .r8 = a.config ∧ WhirConfigAt m.dmem a.config a.levels ∧
    reg m .r9 = a.claims ∧ stackArg m 1 = a.rest.length ∧
    StackClaimsAt m.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ)) ∧ (∀ d ∈ a.rest, Sliced a.μ d) ∧
    stackArg m 2 = a.ring.toNat ∧ RingOpenAt m.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.sHat ∧
    a.point.length = (a.layout.placement qkeccak).variableCount ∧
    (a.layout.placement qkeccak).variableCount ≤ a.μ ∧ a.sHat.length = 64 ∧
    a.layout.stackLog = a.μ ∧ a.layout.stackLanes = a.nLanes ∧
    Mapped m.dmem (off (rspOf m) 8) 16 ∧
    Follows a.program (some a.script) a.sponge a.trees ∧
    (∀ b ∈ a.owned, b ∈ σ.live) ∧ (∀ p ∈ a.taken m.dmem, ∃ b ∈ a.owned, b.1 = p) ∧
    Regions σ m S (a.regions ++ a.owned ++ a.psBufs.blocks) ∧
    ∀ p, tls p → ¬ InRegions (a.regions ++ a.owned ++ a.psBufs.blocks) p

/-- `open_batch_mixed_whir_stacked`'s return: the `ProverState` at `ps` holds a state of some sponge
and a proof and openings in live heap blocks, and, if the specification's run writes the bytes `r`,
the call returns `Ok` and `into_proof`'s bytes are those before the call with `r` inserted after
the proof (`ProverAsm.Model.Transcript.proveFrom_intoProof`'s form); if a proof-of-work search
finds no nonce, it returns `Err`. The callee-saved registers are kept; the live blocks stay live
but the taken ones and the `ProverState`'s old buffers; memory changes only in the `ProverState`,
those blocks and where code that dispatches may write. -/
def OpenPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (a : OpenArgs) (m m' : MachineData) : Prop :=
  ∃ σ' sponge' proof' openings' bufs', rt.Inv σ' m'.dmem ∧ LiveApart σ' ∧ Saved m m' ∧
    (∀ b ∈ σ.live, b ∉ a.owned → b ∉ a.psBufs.blocks → b ∈ σ'.live) ∧ (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨
      InRegions ((a.ps, proverStateBytes) :: a.owned ++ a.psBufs.blocks) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    match runBytes a.program a.script a.sponge a.trees with
    | some r => (reg m' .rax).toNat % 256 = 0 ∧
        intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
    | none => (reg m' .rax).toNat % 256 = 1

/-- **`open_batch_mixed_whir_stacked`'s contract**, on a pool of `T` threads. -/
def OpenSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ T pool wp cell tls a, SpecOrStop (Kraken.label! openLabel) (OpenPre rt S σ T pool wp cell tls a)
    (OpenPost rt S σ T pool wp tls a)

/-! ## The ring switch's preparation, inlined into `open_batch_mixed_whir_stacked` -/

/-- Where the ring switch's arguments and results are at the fragment's start: the `ProverState`,
the `RingSwitchOpen`, the prepared states' `Vec<RingSwitchProveState>` and the coordinate
weights' `[F192; 192]`. -/
structure RingLoc where
  ps : MachineData → BitVec 64
  ring : MachineData → BitVec 64
  states : MachineData → BitVec 64
  weights : MachineData → BitVec 64

/-- Bytes of a `RingSwitchProveState`, and of the coordinate weights. -/
abbrev proveStateBytes : Nat := 1560
abbrev coordinateWeightsBytes : Nat := 4608

/-- The ring switch's entry state, with `S` bytes of stack: the runtime at `σ`; the `ProverState`'s
sponge a state of `sponge`; the `RingSwitchOpen` of one claim at the point `point` with the 64
slices `sHat`; the results' bytes mapped. The regions are apart, off the stack, none of the
runtime's. -/
def RingPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (loc : RingLoc) (sponge : Sponge)
    (b : RingBufs) (offset : Nat) (point sHat : List E) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Transcript.X64.StateAt m.dmem (loc.ps m) sponge ∧
    RingOpenAt m.dmem (loc.ring m) b offset point sHat ∧ sHat.length = 64 ∧
    Mapped m.dmem (loc.states m) 24 ∧ Mapped m.dmem (loc.weights m) coordinateWeightsBytes ∧
    Regions σ m S [(loc.ps m, proverStateBytes), (loc.ring m, ringOpenBytes), (b.claims, ringClaimBytes),
      (b.point, 24 * point.length), (b.slices, 24 * sHat.length), (loc.states m, 24),
      (loc.weights m, coordinateWeightsBytes)]

/-- The ring switch's result: the sponge after drawing the map's sixteen challenges `ch`; at
`states` a `Vec` of one `RingSwitchProveState` in a fresh heap block, holding the claim's point in a
fresh heap block and its slices; at `weights` the map's coordinate weights of `ch`. Memory changes
only in the sponge's bytes, the results and the runtime's memory; RSP is as at the start. -/
def RingPost (rt : Runtime) (S : Nat) (σ : RtState) (loc : RingLoc) (sponge : Sponge)
    (point sHat : List E) (m m' : MachineData) : Prop :=
  let ch := (sampledN sponge 16).1
  ∃ σ' sp pp cap pcap, rspOf m' = rspOf m ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' ∧ KeepsLive σ σ' ∧
    Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone ∨
      InRegions [(loc.ps m, Transcript.stateSize), (loc.states m, 24),
        (loc.weights m, coordinateWeightsBytes)] p) ∧
    Transcript.X64.StateAt m'.dmem (loc.ps m) (sampledN sponge 16).2 ∧
    VecAt m'.dmem (loc.states m) sp 1 ∧ UsizeAt m'.dmem (loc.states m) cap ∧
    Fresh S σ σ' m m' sp (proveStateBytes * cap) ∧
    VecEAt m'.dmem sp pp point ∧ UsizeAt m'.dmem sp pcap ∧ (0 < pcap → Fresh S σ σ' m m' pp (24 * pcap)) ∧
    EsAt m'.dmem (off sp 24) sHat ∧ EsAt m'.dmem (loc.weights m) (coordinateWeights ch)

/-- **The ring switch's contract**, as a fragment of `open_batch_mixed_whir_stacked`, from `start`
to `stop`. -/
def RingSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : RingLoc) : Prop :=
  ∀ σ sponge b offset point sHat, FragmentOrStop start stop
    (RingPre rt S σ loc sponge b offset point sHat) (RingPost rt S σ loc sponge point sHat)

/-! ## `whir_induce::induce_basis_auto`, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where `induce_basis_auto`'s arguments and result are at the fragment's start: `log_msg_cols`,
`log_inv_rate`, the queries' and the weights' addresses and count, and the result's `Vec<F192>`. -/
structure InduceLoc where
  mu : MachineData → Nat
  rate : MachineData → Nat
  queries : MachineData → BitVec 64
  weights : MachineData → BitVec 64
  count : MachineData → Nat
  out : MachineData → BitVec 64

/-- `induce_basis_auto`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set
up; the queries `qs`, at least one, each a position of the level's codeword of `2^(mu + rate)`
rows, `mu + rate ≤ 63`; their weights `ws`, as many; the result's 24 bytes mapped. The regions are
apart, off the stack, none of the runtime's. -/
def InducePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : InduceLoc) (qs : List Nat) (ws : List E) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    UsizesAt m.dmem (loc.queries m) qs ∧ EsAt m.dmem (loc.weights m) ws ∧ loc.count m = qs.length ∧
    ws.length = qs.length ∧ 0 < qs.length ∧ (∀ q ∈ qs, q < 2 ^ (loc.mu m + loc.rate m)) ∧
    loc.mu m + loc.rate m ≤ 63 ∧ Mapped m.dmem (loc.out m) 24 ∧
    let rs := [(loc.queries m, 8 * qs.length), (loc.weights m, 24 * ws.length), (loc.out m, 24)]
    Regions σ m S rs ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `induce_basis_auto`'s result: at `out` a `Vec<F192>` in a fresh heap block holding the level's
query table `queryTableA mu qs ws`; memory changes only in the result and where code that
dispatches may write. -/
def InducePost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : InduceLoc) (qs : List Nat) (ws : List E) (m m' : MachineData) :
    Prop :=
  ∃ σ' ptr cap, FragmentPost rt S σ σ' pool wp T tls (InRange (loc.out m) 24) m m' ∧
    VecEAt m'.dmem (loc.out m) ptr (queryTableA (loc.mu m) qs ws).toList ∧
    UsizeAt m'.dmem (loc.out m) cap ∧ Fresh S σ σ' m m' ptr (24 * cap)

/-- **`induce_basis_auto`'s contract**, as a fragment of `recursive_prover_with_prepared_basis`,
from `start` to `stop`, on a pool of `T` threads. -/
def InduceSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : InduceLoc) : Prop :=
  ∀ σ T pool wp cell tls qs ws, FragmentOrStop start stop
    (InducePre rt S σ T pool wp cell tls loc qs ws) (InducePost rt S σ T pool wp tls loc qs ws)

/-! ## The theorems -/

/-- The stack each entry point uses, the runtime's callees' budget, and the fragments'. -/
structure Frames where
  /-- The stack budget of the runtime's callees. -/
  rt : Nat
  «open» : Nat
  ring : Nat
  induce : Nat

/-- **The x86-64 contracts of the ring switch and the WHIR opening**, on any host placing the
pinned functions (`placed`) and under the runtime's contracts, the inlined steps at `ringAt` and
`induceAt` with their arguments where `ringLoc` and `induceLoc` say. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) (ringAt induceAt : ∀ [Host], Int64 × Int64)
    (ringLoc : RingLoc) (induceLoc : InduceLoc) : Prop where
  /-- `open_batch_mixed_whir_stacked` writes the specification's ring switch and opening. -/
  «open» : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell → OpenSpec rt F.open
  /-- The ring switch draws the map's challenges and tabulates the map. -/
  ring : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    RingSpec rt F.ring ringAt.1 ringAt.2 ringLoc
  /-- `induce_basis_auto` builds the level's query table. -/
  induce : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    InduceSpec rt F.induce induceAt.1 induceAt.2 induceLoc

end

end ProverAsm.Statement.Whir.X64
