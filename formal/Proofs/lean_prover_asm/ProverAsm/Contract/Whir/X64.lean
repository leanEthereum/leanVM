module

public import ProverAsm.Contract.Whir.Layout
public import ProverAsm.Model.Whir.StackOpen.Full

/-!
# The opening's machine-code contracts, on the model

The contracts of the WHIR opening's steps, in the pinned `x86v3clmul` tier, that
`open_batch_mixed_whir_stacked`'s contract (`ProverAsm.Statement.Whir.X64.OpenSpec`) composes: the
weight's terms (`stack_open::basis::Terms`) and level 0's rounds on them, stated on the Rust-shaped
model (`ProverAsm.Model.Whir.StackOpen`, `ProverAsm.Model.Whir.Induce`), and two inlined steps
whose result the specification states.

- `whir::recursive_prover_with_prepared_basis(config, log_n, witness, b_initial, target,
  prover_data, ps)` (RDI, RSI, RDX the stack's `Vec<F64>`, RCX the `InitialBasis`, R8 the target,
  R9 the `ProverData`, the first stack word the `ProverState`; AL `0` for `Ok`, `1` for `Err`): the
  proof's bytes the specification's run of the model's script (`recursiveOf`) writes beside any
  program that accepts along it (`Accepts`, not an entry hypothesis).
- `stack_open::basis::initial_basis` (inlined into `open_batch_mixed_whir_stacked`): a fragment
  that leaves the model's `initialBasis` of the stack, the point claims with their scales and the
  ring weights.
- The ring switch's preparation (`ring_switch::{prove_prepare, sample_map_challenges,
  build_coordinate_weights}`, inlined into `open_batch_mixed_whir_stacked`): a fragment that keeps
  the claim's point and slices (`RingSwitchProveState`), draws the map's sixteen challenges, and
  tabulates the map on the coordinate basis (`coordinateWeights`).
- `Terms::project` (inlined into `recursive_prover_with_prepared_basis`, through
  `LaneRounds::new`): a fragment that leaves the projections of the stack's lanes onto the terms,
  `P(l, t) = Σ_x lane(l, x)·K_t(x)`, the model's `ProjectSpec`, at any thread count.
- `Terms::lift` (inlined, through `LaneRounds::finish`): a fragment that leaves the model's
  `Terms.lift` of the last row of `A`.
- Level 0's rounds (`whir_lanes::LaneRounds::{message, fold, finish}` and the loop of
  `recursive_prover_with_prepared_basis` that sends their messages and samples their challenges,
  inlined): a fragment that leaves the model's `LaneRounds.rounds`, its moves on the transcript
  (`driveSS`).
- `whir_induce::induce_basis_auto` (inlined into `recursive_prover_with_prepared_basis`, with its
  dense path `induce_basis` and its sparse path `induce_basis_via_ntt`): a fragment that leaves a
  level's query table, the specification's `queryTableA`.
- `whir_lanes::fold_rows(rows, width, r) -> Vec<F192>` (RDI the result, RSI, RDX, RCX, R8 the
  challenge): the model's `foldRows`.

A fragment's location (`*Loc`) names, besides its arguments, the enclosing frame's slots it
clobbers (`frame`) and the registers live at its `stop` with their values (`regs`), as
`Commit.X64.CommitLoc` does; a fragment that dispatches writes the thread's scratch (`ScratchPre`,
`ScratchPost`). `whir_lanes::dot` returns an unreduced `Acc8`, which the field's lane library
models; it has no contract here, and the rounds' fragment covers it.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Model.Whir.StackOpen

/-! ## Labels -/

/-- `whir::recursive_prover_with_prepared_basis`. -/
def recursiveLabel : Label :=
  "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir36recursive_prover_with_prepared_basis"

/-- `whir_lanes::fold_rows`. -/
def foldRowsLabel : Label := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10whir_lanes9fold_rows"

/-! ## Fragments -/

/-- **A fragment's frame at its start**: the enclosing frame's slots the fragment clobbers are mapped
and apart from its arguments' regions `rs`. -/
def FramePre (frame rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  (∀ r ∈ frame, Mapped m.dmem r.1 r.2) ∧ RegionsApart frame rs

/-- **A fragment's return** from `m` to `m'` that dispatches, as `Commit.X64.CommitPost`'s: RSP as at
the start, the live registers `regs` holding their values, the direction flag clear, the runtime and
the pool after it (`DispatchRt`, the scratches `sc` of `T` workers, the blocks `freed` the only ones
it may hand back), `IN_TASK` at `tb + dtpoff` clear, the mapped memory kept, and memory changed only
where code that dispatches may write (`DispatchMem`), in `IN_TASK`, in the frame's slots `frame` and
in `W`. -/
def FragmentPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp cell : BitVec 64) (T : Nat)
    (tb dtpoff : BitVec 64) (sc : Scratches) (freed : List (BitVec 64 × Nat)) (regs : LiveRegs)
    (frame : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ RegsAt regs m m' ∧ m'.df = false ∧
    (∃ lines', DispatchRt rt σ σ' pool wp cell dtpoff T sc freed lines' m m') ∧
    WordAt m'.dmem (tb + dtpoff) 1 0 ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRange (tb + dtpoff) 1 p ∨ W p ∨ InRegions frame p)

/-- A fragment's entry state that dispatches: the runtime at `σ`, the pool set up with the scratches
`sc`, RSP `0` mod `16` (the body's alignment, which its aligned moves to the frame need), the
direction flag clear; the callees' needs (`CalleesPre`, the read-only data `openTables`, which
covers both functions'); the regions `rs` apart, off the stack, none of the runtime's; the frame's
slots mapped and apart from them; the scratches none of them and none of the read-only data; the
pool's memory and the statics a dispatch reads apart from the stack, the scratches, `rs` and the
frame (`SharedApart`, which the return's `DispatchRt` needs). -/
def FragmentPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64) (sc : Scratches) (frame rs : List (BitVec 64 × Nat))
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell dtpoff sc m.dmem ∧ (rspOf m).toNat % 16 = 0 ∧ m.df = false ∧
    CalleesPre S σ T pool wp tb cell tlsIndex dtpoff openTables (rs ++ frame ++ sc.regions T) m ∧
    Regions σ m S rs ∧ FramePre frame rs m ∧
    ScratchPre T sc (rs ++ frame ++ Statement.tableRegions (openTables ++ calleeTables)) ∧
    SharedApart σ S pool wp T cell sc (rs ++ frame) m

/-! ## A script of sends and samples on the transcript -/

/-- The moves of a script that only sends and samples, from the sponge `sp` with the proof's bytes
`proof`: a scalar is observed and its bytes appended (`add_scalar`), a challenge squeezed
(`sample`); the script's value, the sponge and the bytes, or `none` at any other move. -/
def driveSS {α : Type} : Script α → Sponge → List UInt8 → Option (α × Sponge × List UInt8)
  | .ret a, sp, proof => some (a, sp, proof)
  | .send x k, sp, proof => driveSS k (Statement.Transcript.observed sp x) (proof ++ x.toBytes)
  | .sample k, sp, proof =>
    driveSS (k (Statement.Transcript.sampled sp).1) (Statement.Transcript.sampled sp).2 proof
  | _, _, _ => none

/-! ## `whir::recursive_prover_with_prepared_basis` -/

/-- `recursive_prover_with_prepared_basis`'s arguments: the configuration at `config` of the
levels, the ladder's at `2^μ` cells and the rate `2^-ρ`, in its buffers `configBufs`; the stack's
`Vec<F64>` at `stackVec` holding `stack` in `stackBuf`; the basis `B` at `basis`; the target at
`target`; the `ProverData` at `data`; the `ProverState` at `ps`; `owned`, the heap blocks the call
takes (the stack's, the basis's, the `ProverData`'s). -/
structure RecArgs where
  config : BitVec 64
  configBufs : ConfigBufs
  μ : Nat
  ρ : Nat
  levels : List Whir.Level
  stackVec : BitVec 64
  stackBuf : BitVec 64
  stack : List K
  basis : BitVec 64
  B : InitialBasis
  target : BitVec 64
  targetVal : E
  data : BitVec 64
  dataBufs : DataBufs
  ps : BitVec 64
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  psBufs : PsBufs
  owned : List (BitVec 64 × Nat)

/-- The stack's lanes. -/
def RecArgs.nLanes (a : RecArgs) : Nat := a.stack.length / 2 ^ (a.μ - 6)

/-- The model's script of the call, on `T` threads with the glue's chunk size `chunkOf`. -/
def RecArgs.script (a : RecArgs) (T : Nat) (chunkOf : Nat → Nat) : Script Unit :=
  recursiveOf a.levels a.μ T a.nLanes chunkOf a.stack.toArray a.B a.targetVal

/-- The regions the call reads or writes besides the heap blocks. -/
def RecArgs.regions (a : RecArgs) : List (BitVec 64 × Nat) :=
  [(a.ps, proverStateBytes), (a.stackVec, 24), (a.basis, basisBytes), (a.target, 24),
    (a.data, proverDataBytes), (a.config, whirConfigBytes)] ++ a.configBufs.regions a.levels.length

/-- `recursive_prover_with_prepared_basis`'s entry state, with `S` bytes of stack: the runtime at
`σ`, the pool set up with `T` threads and their scratches `sc`; RSP `8` mod `16`, the direction flag
clear, its callees' needs (`CalleesPre`, the read-only data `recTables`); the arguments as
`RecArgs` says. The `ProverState`'s blocks and `owned` are live; the regions and those blocks are
apart, off the stack, none of the runtime's; the scratches none of them and none of the read-only
data; the pool's memory and the statics a dispatch reads apart from the stack, the scratches, the
regions and the blocks (`SharedApart`). -/
def RecPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64) (sc : Scratches) (a : RecArgs) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell dtpoff sc m.dmem ∧
    (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
    CalleesPre S σ T pool wp tb cell tlsIndex dtpoff recTables
      (a.regions ++ a.owned ++ a.psBufs.blocks ++ sc.regions T) m ∧
    reg m .rdi = a.config ∧ WhirConfigAt m.dmem a.config a.configBufs a.levels ∧
    Whir.ladder a.μ a.ρ = some a.levels ∧ (reg m .rsi).toNat = a.μ ∧
    reg m .rdx = a.stackVec ∧ VecKAt m.dmem a.stackVec a.stackBuf a.stack ∧
    a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 ∧
    reg m .rcx = a.basis ∧ BasisAt m.dmem a.basis a.B ∧
    reg m .r8 = a.target ∧ EAt m.dmem a.target a.targetVal ∧
    reg m .r9 = a.data ∧ ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack ∧
    stackArg m 1 = a.ps.toNat ∧ ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧
    Mapped m.dmem (off (rspOf m) 8) 8 ∧ (∀ b ∈ a.owned, b ∈ σ.live) ∧ (∀ b ∈ a.psBufs.blocks, b ∈ σ.live) ∧
    Regions σ m S (a.regions ++ a.owned ++ a.psBufs.blocks) ∧
    ScratchPre T sc (a.regions ++ a.owned ++ a.psBufs.blocks ++ Statement.tableRegions (recTables ++ calleeTables)) ∧
    SharedApart σ S pool wp T cell sc (a.regions ++ a.owned ++ a.psBufs.blocks) m

/-- `recursive_prover_with_prepared_basis`'s return: as `OpenPost`, for the model's script beside
any program `P` that accepts along it from the sponge and the trees `cs`. -/
def RecPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (chunkOf : Nat → Nat) (a : RecArgs) (m m' : MachineData) : Prop :=
  ∃ σ' sponge' proof' openings' bufs',
    (∃ lines', DispatchRt rt σ σ' pool wp cell dtpoff T sc (a.owned ++ a.psBufs.blocks) lines' m m') ∧
    Saved m m' ∧ m'.df = false ∧ WordAt m'.dmem (tb + dtpoff) 1 0 ∧
    (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (tb + dtpoff) 1 p ∨
      InRegions ((a.ps, proverStateBytes) :: a.owned ++ a.psBufs.blocks) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    ∀ (P : VerifierProgram Unit) (cs : List (Tree × Nat)), Accepts P (some (a.script T chunkOf)) a.sponge cs →
      match runBytes P (a.script T chunkOf) a.sponge cs with
      | some r => (reg m' .rax).toNat % 256 = 0 ∧
          intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
      | none => (reg m' .rax).toNat % 256 = 1

/-- **`recursive_prover_with_prepared_basis`'s contract**, on a pool of `T` threads whose glue
takes chunks of `chunkOf T n` of a weight of `n` entries, the dispatcher's `WORKER_ID` at `cell`, its
block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`. -/
def RecSpec [Host] (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) (chunkOf : Nat → Nat → Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! recursiveLabel)
    (RecPre rt S σ T pool wp tb cell tlsIndex dtpoff sc a)
    (RecPost rt S σ T pool wp cell tb dtpoff sc (chunkOf T) a)

/-! ## `stack_open::basis::initial_basis`, inlined into `open_batch_mixed_whir_stacked` -/

/-- Where `initial_basis`'s arguments and result are at the fragment's start: the stack's words and
count, `log_n`, `lane_vars`, the point claims and their count, their scales, the
`RingSwitchOpen`, the ring weights' `Vec<RingWeight>`, the result's 160 bytes, the frame's slots
and the live registers. -/
structure BasisLoc where
  stack : MachineData → BitVec 64
  stackLen : MachineData → Nat
  logN : MachineData → Nat
  laneVars : MachineData → Nat
  claims : MachineData → BitVec 64
  count : MachineData → Nat
  lambdas : MachineData → BitVec 64
  ring : MachineData → BitVec 64
  weights : MachineData → BitVec 64
  out : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs

/-- The point claim the opening receives, as the statement lays it out. -/
def stackPointOf (c : PointClaim) : StackPoint := ⟨c.offset, c.lowPoint, c.value⟩

/-- The regions `initial_basis` reads or writes. -/
def BasisLoc.regions (loc : BasisLoc) (stack : List K) (ptrs : List (BitVec 64)) (claims : List PointClaim)
    (lambdas : List E) (wptr : BitVec 64) (weights : List RingWeight) (m : MachineData) :
    List (BitVec 64 × Nat) :=
  [(loc.stack m, 8 * stack.length), (loc.claims m, stackClaimBytes * claims.length),
    (loc.lambdas m, 24 * lambdas.length), (loc.ring m, ringOpenBytes), (loc.weights m, 24),
    (wptr, ringWeightBytes * weights.length), (loc.out m, basisBytes)] ++
    (List.zip ptrs claims).map (fun pc ↦ (pc.1, 24 * pc.2.lowPoint.length))

/-- `initial_basis`'s entry state, with `S` bytes of stack: a fragment's (`FragmentPre`); the stack's
words; the point claims with as many scales; the `RingSwitchOpen`'s offset; the ring weights;
`laneVars ≤ logN ≤ 63`; the result's bytes mapped. -/
def BasisPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (sc : Scratches) (loc : BasisLoc) (stack : List K) (ptrs : List (BitVec 64))
    (claims : List PointClaim) (lambdas : List E) (offset : Nat) (wptr : BitVec 64)
    (weights : List RingWeight) (m : MachineData) : Prop :=
  FragmentPre rt S σ T pool wp tb cell tlsIndex dtpoff sc (loc.frame m)
      (loc.regions stack ptrs claims lambdas wptr weights m) m ∧
    KsAt m.dmem (loc.stack m) stack ∧ loc.stackLen m = stack.length ∧
    StackClaimsAt m.dmem (loc.claims m) ptrs (claims.map stackPointOf) ∧ loc.count m = claims.length ∧
    EsAt m.dmem (loc.lambdas m) lambdas ∧ lambdas.length = claims.length ∧
    Mapped m.dmem (loc.ring m) ringOpenBytes ∧ UsizeAt m.dmem (off (loc.ring m) 24) offset ∧
    VecOfAt m.dmem (loc.weights m) wptr ringWeightBytes 8 (RingWeightAt m.dmem) weights ∧
    loc.laneVars m ≤ loc.logN m ∧ loc.logN m ≤ 63 ∧ Mapped m.dmem (loc.out m) basisBytes

/-- `initial_basis`'s result: at `out` the model's `initialBasis` of the stack, the claims, their
scales, the offset and the ring weights, in heap blocks handed out during the fragment; memory
changes only in the result, the frame's slots and where code that dispatches may write. -/
def BasisPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (loc : BasisLoc) (stack : List K) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (m m' : MachineData) : Prop :=
  ∃ σ', FragmentPost rt S σ σ' pool wp cell T tb dtpoff sc []
      loc.regs (loc.frame m) (InRange (loc.out m) basisBytes) m m' ∧
    BasisAt m'.dmem (loc.out m)
      (initialBasis stack.toArray (loc.logN m) (loc.laneVars m) claims lambdas offset weights)

/-- **`initial_basis`'s contract**, as a fragment of `open_batch_mixed_whir_stacked`, from `start`
to `stop`. -/
def BasisSpec [Host] (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) (start stop : Int64) (loc : BasisLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) stack ptrs claims lambdas offset wptr weights,
    sc.tbs 0 = tb → sc.off = off → FragmentOrStop start stop
    (BasisPre rt S σ T pool wp tb cell tlsIndex dtpoff sc loc stack ptrs claims lambdas offset wptr weights)
    (BasisPost rt S σ T pool wp cell tb dtpoff sc loc stack claims lambdas offset weights)

/-! ## The ring switch's preparation, inlined into `open_batch_mixed_whir_stacked` -/

/-- Where the ring switch's arguments and results are at the fragment's start: the `ProverState`,
the `RingSwitchOpen`, the prepared states' `Vec<RingSwitchProveState>` and the coordinate weights'
`[F192; 192]`, the frame's slots it clobbers (at `open_batch_mixed_whir_stacked`'s site `32`,
`640` (with the 384-byte copy at `9888`) and the weights at `5248(%rsp)`) and the live registers. -/
structure RingLoc where
  ps : MachineData → BitVec 64
  ring : MachineData → BitVec 64
  states : MachineData → BitVec 64
  weights : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs

/-- Bytes of a `RingSwitchProveState`, and of the coordinate weights. -/
abbrev proveStateBytes : Nat := 1560
abbrev coordinateWeightsBytes : Nat := 4608

/-- The regions the ring switch reads or writes. -/
def RingLoc.regions (loc : RingLoc) (b : RingBufs) (point sHat : List E) (m : MachineData) :
    List (BitVec 64 × Nat) :=
  [(loc.ps m, proverStateBytes), (loc.ring m, ringOpenBytes), (b.claims, ringClaimBytes),
    (b.point, 24 * point.length), (b.slices, 24 * sHat.length), (loc.states m, 24),
    (loc.weights m, coordinateWeightsBytes)]

/-- The ring switch's entry state, with `S` bytes of stack: the runtime at `σ`, RSP `0` mod `16`
(its aligned moves to the frame), the direction flag clear; the round constants for `duplex`
(`RcAt`) and the read-only data (`openTables`, `.LCPI648_1` among them) at their labels, both none
of the runtime's, which the fragment's allocations may write; the
`ProverState`'s sponge a state of `sponge`; the `RingSwitchOpen` of one claim at the point `point`
with the 64 slices `sHat`; the results' bytes mapped; the frame's slots mapped and apart from the
regions. The regions are apart, off the stack, none of the runtime's. -/
def RingPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (loc : RingLoc) (sponge : Sponge)
    (b : RingBufs) (offset : Nat) (point sHat : List E) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 0 ∧ m.df = false ∧
    Statement.TranscriptTier.RcAt m.dmem ∧ Statement.TablesAt m S openTables ∧
    (∀ r ∈ Statement.tableRegions openTables ++
        [(Statement.TranscriptTier.rcAddr, Statement.TranscriptTier.rcSize)],
      ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
    Statement.Transcript.X64.StateAt m.dmem (loc.ps m) sponge ∧
    RingOpenAt m.dmem (loc.ring m) b offset point sHat ∧ sHat.length = 64 ∧
    Mapped m.dmem (loc.states m) 24 ∧ Mapped m.dmem (loc.weights m) coordinateWeightsBytes ∧
    Regions σ m S (loc.regions b point sHat m) ∧ FramePre (loc.frame m) (loc.regions b point sHat m) m

/-- The ring switch's result: the sponge after drawing the map's sixteen challenges `ch`; at
`states` a `Vec` of one `RingSwitchProveState` in a fresh heap block, holding the claim's point in a
fresh heap block and its slices; at `weights` the map's coordinate weights of `ch`. Memory changes
only in the sponge's bytes, the results, the frame's slots and the runtime's memory; RSP is as at
the start, the live registers hold their values, the direction flag is clear. -/
def RingPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (loc : RingLoc) (sponge : Sponge)
    (point sHat : List E) (m m' : MachineData) : Prop :=
  let ch := (sampledN sponge 16).1
  ∃ σ' sp pp cap pcap, rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧ m'.df = false ∧ rt.Inv σ' m'.dmem ∧
    LiveApart σ' m'.dmem ∧ GotSlots σ' m'.dmem ∧ KeepsLive σ σ' ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone ∨
      InRegions [(loc.ps m, Statement.Transcript.stateSize), (loc.states m, 24),
        (loc.weights m, coordinateWeightsBytes)] p ∨ InRegions (loc.frame m) p) ∧
    Statement.Transcript.X64.StateAt m'.dmem (loc.ps m) (sampledN sponge 16).2 ∧
    VecAt m'.dmem (loc.states m) sp 1 ∧ UsizeAt m'.dmem (loc.states m) cap ∧
    Fresh S σ σ' m m' sp (proveStateBytes * cap) ∧
    VecEAt m'.dmem sp pp point ∧ UsizeAt m'.dmem sp pcap ∧ (0 < pcap → Fresh S σ σ' m m' pp (24 * pcap)) ∧
    EsAt m'.dmem (off sp 24) sHat ∧ EsAt m'.dmem (loc.weights m) (coordinateWeights ch)

/-- **The ring switch's contract**, as a fragment of `open_batch_mixed_whir_stacked`, from `start`
to `stop`. -/
def RingSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : RingLoc) : Prop :=
  ∀ σ sponge b offset point sHat, FragmentOrStop start stop
    (RingPre rt S σ loc sponge b offset point sHat) (RingPost rt S σ loc sponge point sHat)

/-! ## `Terms::project`, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where `Terms::project`'s arguments and result are: the terms, the stack's words and count, the
result's `Vec<F192>`, the frame's slots and the live registers. -/
structure ProjectLoc where
  terms : MachineData → BitVec 64
  stack : MachineData → BitVec 64
  stackLen : MachineData → Nat
  out : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs

/-- `Terms::project`'s entry state, with `S` bytes of stack: a fragment's (`FragmentPre`); the terms
`T`; the stack's words, whole lanes of `2^laneVars`; the result's 24 bytes mapped. -/
def ProjectPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (sc : Scratches) (loc : ProjectLoc) (Tm : Terms) (stack : List K) (m : MachineData) : Prop :=
  FragmentPre rt S σ T pool wp tb cell tlsIndex dtpoff sc (loc.frame m)
      [(loc.terms m, termsBytes), (loc.stack m, 8 * stack.length), (loc.out m, 24)] m ∧
    TermsAt m.dmem (loc.terms m) Tm ∧ KsAt m.dmem (loc.stack m) stack ∧ loc.stackLen m = stack.length ∧
    stack.length % 2 ^ Tm.laneVars = 0 ∧ Mapped m.dmem (loc.out m) 24

/-- `Terms::project`'s result: at `out` the projections, a row of `nTerms` per lane, entry
`l·nTerms + t` the sum `Σ_x lane(l, x)·K_t(x)` (`ProjectSpec`'s form); memory changes only in the
result, the frame's slots and where code that dispatches may write. -/
def ProjectPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (loc : ProjectLoc) (Tm : Terms) (stack : List K) (m m' : MachineData) : Prop :=
  let nL := stack.length / 2 ^ Tm.laneVars
  ∃ σ' xs, FragmentPost rt S σ σ' pool wp cell T tb dtpoff sc []
      loc.regs (loc.frame m) (InRange (loc.out m) 24) m m' ∧
    VecEOf m'.dmem (loc.out m) xs ∧ xs.length = nL * Tm.nTerms ∧
    ∀ l < nL, ∀ t < Tm.nTerms, xs.getD (l * Tm.nTerms + t) 0 =
      sumRange (2 ^ Tm.laneVars) fun x ↦ ofK (stack.getD (l * 2 ^ Tm.laneVars + x) 0) * Tm.kernel t x

/-- **`Terms::project`'s contract**, as a fragment, from `start` to `stop`. -/
def ProjectContract [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) (start stop : Int64)
    (loc : ProjectLoc) : Prop :=
  ∀ σ T pool wp (sc : Scratches) Tm stack, sc.tbs 0 = tb → sc.off = off → FragmentOrStop start stop
    (ProjectPre rt S σ T pool wp tb cell tlsIndex dtpoff sc loc Tm stack)
    (ProjectPost rt S σ T pool wp cell tb dtpoff sc loc Tm stack)

/-! ## `Terms::lift`, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where `Terms::lift`'s arguments and result are: the terms, the row's words and count, the
result's `Vec<F192>`, the frame's slots and the live registers. -/
structure LiftLoc where
  terms : MachineData → BitVec 64
  row : MachineData → BitVec 64
  rowLen : MachineData → Nat
  out : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs

/-- `Terms::lift`'s entry state, with `S` bytes of stack: a fragment's (`FragmentPre`); the terms `T`;
the row `a` of `nTerms` entries; the result's 24 bytes mapped. -/
def LiftPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (sc : Scratches) (loc : LiftLoc) (Tm : Terms) (a : List E) (m : MachineData) : Prop :=
  FragmentPre rt S σ T pool wp tb cell tlsIndex dtpoff sc (loc.frame m)
      [(loc.terms m, termsBytes), (loc.row m, 24 * a.length), (loc.out m, 24)] m ∧
    TermsAt m.dmem (loc.terms m) Tm ∧ EsAt m.dmem (loc.row m) a ∧ loc.rowLen m = a.length ∧
    a.length = Tm.nTerms ∧ Tm.lowVars ≤ Tm.laneVars ∧ Tm.laneVars ≤ 63 ∧ Mapped m.dmem (loc.out m) 24

/-- `Terms::lift`'s result: at `out` the model's `Terms.lift` of the row; memory changes only in
the result, the frame's slots and where code that dispatches may write. -/
def LiftPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (loc : LiftLoc) (Tm : Terms) (a : List E) (m m' : MachineData) : Prop :=
  ∃ σ', FragmentPost rt S σ σ' pool wp cell T tb dtpoff sc [] loc.regs (loc.frame m) (InRange (loc.out m) 24)
      m m' ∧
    VecEOf m'.dmem (loc.out m) (Tm.lift a.toArray).toList

/-- **`Terms::lift`'s contract**, as a fragment, from `start` to `stop`. -/
def LiftSpec [Host] (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) (start stop : Int64) (loc : LiftLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) Tm a, sc.tbs 0 = tb → sc.off = off → FragmentOrStop start stop
    (LiftPre rt S σ T pool wp tb cell tlsIndex dtpoff sc loc Tm a)
    (LiftPost rt S σ T pool wp cell tb dtpoff sc loc Tm a)

/-! ## Level 0's rounds, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where the rounds' state is: the `LaneRounds`, the `ProverState`, the round count `initial_k`,
the results (the folded lane `p` and the weight `w`), the frame's slots and the live registers. -/
structure RoundsLoc where
  lanes : MachineData → BitVec 64
  ps : MachineData → BitVec 64
  rounds : MachineData → Nat
  p : MachineData → BitVec 64
  w : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs

/-- The regions the rounds read or write. -/
def RoundsLoc.regions (loc : RoundsLoc) (b : PsBufs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(loc.lanes m, laneRoundsBytes), (loc.ps m, proverStateBytes), (loc.p m, 24), (loc.w m, 24)] ++ b.blocks

/-- The rounds' entry state, with `S` bytes of stack: a fragment's (`FragmentPre`); the
`LaneRounds` in the model's state `lr` over the terms `T`, no round run; the `ProverState`'s sponge a
state of `sponge`, its proof `proof` in the buffers `b`, live; the results' bytes mapped. -/
def RoundsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (sc : Scratches) (loc : RoundsLoc) (lr : ProverAsm.Model.Whir.Induce.LaneRounds)
    (Tm : Terms) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (m : MachineData) : Prop :=
  FragmentPre rt S σ T pool wp tb cell tlsIndex dtpoff sc (loc.frame m) (loc.regions b m) m ∧
    LaneRoundsAt m.dmem (loc.lanes m) lr Tm ∧ lr.rs = [] ∧
    ProverStateAt m.dmem (loc.ps m) sponge proof openings b ∧ sponge.ground = none ∧
    (∀ x ∈ b.blocks, x ∈ σ.live) ∧ Mapped m.dmem (loc.p m) 24 ∧ Mapped m.dmem (loc.w m) 24

/-- The rounds' result: the moves of the model's `rounds` with `Terms.lift`, on the transcript,
leave the sponge and the proof's bytes, and the folded lane at `p` and the weight at `w`; memory
changes only in the `LaneRounds`, the `ProverState`, its blocks, the results, the frame's slots and
where code that dispatches may write. -/
def RoundsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (loc : RoundsLoc) (lr : ProverAsm.Model.Whir.Induce.LaneRounds)
    (Tm : Terms) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (m m' : MachineData) : Prop :=
  ∃ σ' r b', FragmentPost rt S σ σ' pool wp cell T tb dtpoff sc b.blocks
      loc.regs (loc.frame m) (InRegions (loc.regions b m)) m m' ∧
    driveSS (ProverAsm.Model.Whir.Induce.LaneRounds.rounds Tm.lift (loc.rounds m) lr) sponge proof = some r ∧
    ProverStateAt m'.dmem (loc.ps m) r.2.1 r.2.2 openings b' ∧ (∀ x ∈ b'.blocks, x ∈ σ'.live) ∧
    VecEOf m'.dmem (loc.p m) r.1.2.toList ∧ VecEOf m'.dmem (loc.w m) r.1.1.toList

/-- **Level 0's rounds' contract**, as a fragment, from `start` to `stop`. -/
def RoundsSpec [Host] (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) (start stop : Int64) (loc : RoundsLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) lr Tm sponge proof openings b,
    sc.tbs 0 = tb → sc.off = off → FragmentOrStop start stop
    (RoundsPre rt S σ T pool wp tb cell tlsIndex dtpoff sc loc lr Tm sponge proof openings b)
    (RoundsPost rt S σ T pool wp cell tb dtpoff sc loc lr Tm sponge proof openings b)

/-! ## `whir_induce::induce_basis_auto`, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where `induce_basis_auto`'s arguments and result are at the fragment's start: `log_msg_cols`,
`log_inv_rate`, the queries' and the weights' addresses and count, the result's `Vec<F192>`, the
frame's slots it clobbers (at `recursive_prover_with_prepared_basis`'s site `standard`'s result at
`1168(%rsp)` and the slots at `936`, `944`, `960`, `992`, `2088`, `600`, `840(%rsp)`) and the live
registers. -/
structure InduceLoc where
  mu : MachineData → Nat
  rate : MachineData → Nat
  queries : MachineData → BitVec 64
  weights : MachineData → BitVec 64
  count : MachineData → Nat
  out : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs

/-- `induce_basis_auto`'s entry state, with `S` bytes of stack: a fragment's (`FragmentPre`); the
queries `qs`, at least one, each a position of the level's codeword of `2^(mu + rate)` rows,
`mu + rate ≤ 63`; their weights `ws`, as many; the result's 24 bytes mapped. -/
def InducePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell tlsIndex dtpoff : BitVec 64)
    (sc : Scratches) (loc : InduceLoc) (qs : List Nat) (ws : List E) (m : MachineData) : Prop :=
  FragmentPre rt S σ T pool wp tb cell tlsIndex dtpoff sc (loc.frame m)
      [(loc.queries m, 8 * qs.length), (loc.weights m, 24 * ws.length), (loc.out m, 24)] m ∧
    UsizesAt m.dmem (loc.queries m) qs ∧ EsAt m.dmem (loc.weights m) ws ∧ loc.count m = qs.length ∧
    ws.length = qs.length ∧ 0 < qs.length ∧ (∀ q ∈ qs, q < 2 ^ (loc.mu m + loc.rate m)) ∧
    loc.mu m + loc.rate m ≤ 63 ∧ Mapped m.dmem (loc.out m) 24

/-- `induce_basis_auto`'s result: at `out` a `Vec<F192>` in a fresh heap block holding the level's
query table `queryTableA mu qs ws`; memory changes only in the result, the frame's slots and where
code that dispatches may write. -/
def InducePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (loc : InduceLoc) (qs : List Nat) (ws : List E) (m m' : MachineData) :
    Prop :=
  ∃ σ' ptr cap, FragmentPost rt S σ σ' pool wp cell T tb dtpoff sc []
      loc.regs (loc.frame m) (InRange (loc.out m) 24) m m' ∧
    VecEAt m'.dmem (loc.out m) ptr (queryTableA (loc.mu m) qs ws).toList ∧
    UsizeAt m'.dmem (loc.out m) cap ∧ Fresh S σ σ' m m' ptr (24 * cap)

/-- **`induce_basis_auto`'s contract**, as a fragment of `recursive_prover_with_prepared_basis`,
from `start` to `stop`. -/
def InduceSpec [Host] (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (tlsIndex dtpoff : BitVec 64) (start stop : Int64) (loc : InduceLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) qs ws, sc.tbs 0 = tb → sc.off = off → FragmentOrStop start stop
    (InducePre rt S σ T pool wp tb cell tlsIndex dtpoff sc loc qs ws)
    (InducePost rt S σ T pool wp cell tb dtpoff sc loc qs ws)

/-! ## `whir_lanes::fold_rows` -/

/-- `fold_rows`'s entry state, with `S` bytes of stack: the runtime at `σ`, RSP `8` mod `16` (the
call's alignment), the direction flag clear; its read-only data at its labels (`foldRowsTables`,
`.LCPI693_0` 16-aligned as `tableAlign` has it), none of the runtime's, which its allocation may
write, and apart from the result it writes; the result's 24 bytes at RDI; the rows at RSI, RDX;
`width > 0` in RCX, its double below `2^64` (the code computes `2 * width` in 64 bits for
`rows.chunks(2 * width)`; the caller `fold` (`whir_lanes.rs`) discharges it, its slice `a` of at
least `2 · n_terms` scalars being in a live block of fewer than `2^63` bytes: `LiveMapped`,
`Contract.Bus.Bounds.lt_of_live`); the challenge at R8. The regions are apart, off the stack, none of the
runtime's. -/
def FoldRowsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (rows : List E) (width : Nat) (r : E)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ Statement.TablesAt m S foldRowsTables ∧
    (∀ t ∈ Statement.tableRegions foldRowsTables, ∀ i < t.2, ¬ σ.own (t.1 + BitVec.ofNat 64 i)) ∧
    Statement.ApartTables (reg m .rdi) 24 foldRowsTables ∧
    Mapped m.dmem (reg m .rdi) 24 ∧
    EsAt m.dmem (reg m .rsi) rows ∧ (reg m .rdx).toNat = rows.length ∧ (reg m .rcx).toNat = width ∧
    0 < width ∧ 2 * width < 2 ^ 64 ∧ EAt m.dmem (reg m .r8) r ∧
    Regions σ m S [(reg m .rdi, 24), (reg m .rsi, 24 * rows.length), (reg m .r8, 24)]

/-- `fold_rows`'s return: at the result a `Vec<F192>` in a fresh heap block holding the model's
`foldRows`; memory changes only in the result, the runtime's memory and the stack; the runtime given
nothing (`NoGift`). -/
def FoldRowsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (rows : List E) (width : Nat) (r : E)
    (m m' : MachineData) : Prop :=
  ∃ σ' ptr cap, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    m'.df = false ∧
    VecEAt m'.dmem (reg m .rdi) ptr (ProverAsm.Model.Whir.Induce.foldRows rows.toArray width r).toList ∧
    UsizeAt m'.dmem (reg m .rdi) cap ∧ (0 < cap → Fresh S σ σ' m m' ptr (24 * cap))

/-- **`fold_rows`'s contract.** -/
def FoldRowsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ rows width r, SpecOrStop (Kraken.label! foldRowsLabel) (FoldRowsPre rt S σ rows width r)
    (FoldRowsPost rt S σ rows width r)

/-! ## The theorems -/

/-- The stacks of the entry points and the fragments, the runtime's callees' budget, and
`SCRATCH`'s offset in the thread's block of thread-local storage. -/
structure Frames where
  rt : Nat
  recursive : Nat
  basis : Nat
  ring : Nat
  project : Nat
  lift : Nat
  rounds : Nat
  induce : Nat
  foldRows : Nat
  scratchOff : Nat
  tlsIndex : BitVec 64
  dtpoff : BitVec 64

/-- Where the fragments are, and their arguments. -/
structure Fragments where
  basisAt : ∀ [Host], Int64 × Int64
  ringAt : ∀ [Host], Int64 × Int64
  projectAt : ∀ [Host], Int64 × Int64
  liftAt : ∀ [Host], Int64 × Int64
  roundsAt : ∀ [Host], Int64 × Int64
  induceAt : ∀ [Host], Int64 × Int64
  basis : BasisLoc
  ring : RingLoc
  project : ProjectLoc
  lift : LiftLoc
  rounds : RoundsLoc
  induce : InduceLoc

/-- **The x86-64 contracts of the opening's steps on the model**, on any host placing the pinned
functions (`placed`) and under the runtime's contracts (the dispatcher's block of thread-local
storage at `tb`, its `WORKER_ID` at `cell`, its `SCRATCH` at `tb + scratchOff`), the glue's chunk
size on `T` threads `chunkOf T` (`parallel::recommended_chunk_size`). -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) (G : Fragments) (chunkOf : Nat → Nat → Nat) :
    Prop where
  recursive : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    RecSpec rt F.recursive cell tb F.scratchOff F.tlsIndex F.dtpoff chunkOf
  basis : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    BasisSpec rt F.basis cell tb F.scratchOff F.tlsIndex F.dtpoff G.basisAt.1 G.basisAt.2 G.basis
  ring : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    RingSpec rt F.ring G.ringAt.1 G.ringAt.2 G.ring
  project : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    ProjectContract rt F.project cell tb F.scratchOff F.tlsIndex F.dtpoff G.projectAt.1 G.projectAt.2 G.project
  lift : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    LiftSpec rt F.lift cell tb F.scratchOff F.tlsIndex F.dtpoff G.liftAt.1 G.liftAt.2 G.lift
  rounds : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    RoundsSpec rt F.rounds cell tb F.scratchOff F.tlsIndex F.dtpoff G.roundsAt.1 G.roundsAt.2 G.rounds
  induce : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    InduceSpec rt F.induce cell tb F.scratchOff F.tlsIndex F.dtpoff G.induceAt.1 G.induceAt.2 G.induce
  foldRows : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → FoldRowsSpec rt F.foldRows

end ProverAsm.Contract.Whir

end
