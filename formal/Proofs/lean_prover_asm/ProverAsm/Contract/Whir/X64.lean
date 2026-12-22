module

public import ProverAsm.Contract.Whir.Layout
public import ProverAsm.Model.Whir.StackOpen.Full

/-!
# The opening's machine-code contracts, on the model

The contracts of the WHIR opening's steps whose state the Rust-shaped model holds
(`ProverAsm.Model.Whir.StackOpen`, `ProverAsm.Model.Whir.Induce`), in the pinned `x86v3clmul`
tier: the weight's terms (`stack_open::basis::Terms`) and level 0's rounds on them. They are the
steps that `open_batch_mixed_whir_stacked`'s contract
(`ProverAsm.Statement.Whir.X64.OpenSpec`) composes, with the model's `stackedOpening_eq`.

- `whir::recursive_prover_with_prepared_basis(config, log_n, witness, b_initial, target,
  prover_data, ps)` (RDI, RSI, RDX the stack's `Vec<F64>`, RCX the `InitialBasis`, R8 the target,
  R9 the `ProverData`, the first stack word the `ProverState`; AL `0` for `Ok`, `1` for `Err`): the
  proof's bytes the specification's run of the model's script (`recursiveOf`) writes beside any
  program it follows.
- `stack_open::basis::initial_basis` (inlined into `open_batch_mixed_whir_stacked`): a fragment
  that leaves the model's `initialBasis` of the stack, the point claims with their scales and the
  ring weights.
- `Terms::project` (inlined into `recursive_prover_with_prepared_basis`, through
  `LaneRounds::new`): a fragment that leaves the projections of the stack's lanes onto the terms,
  `P(l, t) = Σ_x lane(l, x)·K_t(x)`: the model's `ProjectSpec`, which another branch proves of the
  model's `Terms.project`, at any thread count.
- `Terms::lift` (inlined, through `LaneRounds::finish`): a fragment that leaves the model's
  `Terms.lift` of the last row of `A`.
- Level 0's rounds (`whir_lanes::LaneRounds::{message, fold, finish}` and the loop of
  `recursive_prover_with_prepared_basis` that sends their messages and samples their challenges,
  inlined): a fragment that leaves the model's `LaneRounds.rounds`, its moves on the transcript
  (`driveSS`).
- `whir_lanes::fold_rows(rows, width, r) -> Vec<F192>` (RDI the result, RSI, RDX, RCX, R8 the
  challenge): the model's `foldRows`.

`whir_lanes::dot` returns an unreduced `Acc8`, which the field's lane library models; it has no
contract here, and the rounds' fragment covers it.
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
levels, the ladder's at `2^μ` cells and the rate `2^-ρ`; the stack's `Vec<F64>` at `stackVec`
holding `stack` in `stackBuf`; the basis `B` at `basis`; the target at `target`; the `ProverData`
at `data`; the `ProverState` at `ps`; the thread count `T` and the glue's chunk size `chunkOf`;
`owned`, the heap blocks the call takes (the stack's, the basis's, the `ProverData`'s). -/
structure RecArgs where
  config : BitVec 64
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
    (a.data, proverDataBytes), (a.config, whirConfigBytes)]

/-- `recursive_prover_with_prepared_basis`'s entry state, with `S` bytes of stack: the runtime at
`σ`, the pool set up with `T` threads; the arguments as `RecArgs` says; the model's script
following the program `P` from the sponge and the trees `cs`. The regions and the taken heap
blocks are apart, off the stack, none of the runtime's. -/
def RecPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (chunkOf : Nat → Nat) (P : VerifierProgram Unit)
    (cs : List (Tree × Nat)) (a : RecArgs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    reg m .rdi = a.config ∧ WhirConfigAt m.dmem a.config a.levels ∧ Whir.ladder a.μ a.ρ = some a.levels ∧
    (reg m .rsi).toNat = a.μ ∧ 6 < a.μ ∧ 1 ≤ a.ρ ∧ a.μ - 6 + a.ρ ≤ 63 ∧
    reg m .rdx = a.stackVec ∧ VecKAt m.dmem a.stackVec a.stackBuf a.stack ∧
    a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 ∧
    reg m .rcx = a.basis ∧ BasisAt m.dmem a.basis a.B ∧
    reg m .r8 = a.target ∧ EAt m.dmem a.target a.targetVal ∧
    reg m .r9 = a.data ∧ ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack ∧
    stackArg m 1 = a.ps.toNat ∧ ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧
    Mapped m.dmem (off (rspOf m) 8) 8 ∧
    Follows P (some (a.script T chunkOf)) a.sponge cs ∧ (∀ b ∈ a.owned, b ∈ σ.live) ∧
    Regions σ m S (a.regions ++ a.owned ++ a.psBufs.blocks) ∧
    ∀ p, tls p → ¬ InRegions (a.regions ++ a.owned ++ a.psBufs.blocks) p

/-- `recursive_prover_with_prepared_basis`'s return: as `OpenPost`, for the model's script beside
`P`. -/
def RecPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (chunkOf : Nat → Nat) (P : VerifierProgram Unit)
    (cs : List (Tree × Nat)) (a : RecArgs) (m m' : MachineData) : Prop :=
  ∃ σ' sponge' proof' openings' bufs', rt.Inv σ' m'.dmem ∧ LiveApart σ' ∧ Saved m m' ∧
    (∀ b ∈ σ.live, b ∉ a.owned → b ∉ a.psBufs.blocks → b ∈ σ'.live) ∧ (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨
      InRegions ((a.ps, proverStateBytes) :: a.owned ++ a.psBufs.blocks) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    match runBytes P (a.script T chunkOf) a.sponge cs with
    | some r => (reg m' .rax).toNat % 256 = 0 ∧
        intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
    | none => (reg m' .rax).toNat % 256 = 1

/-- **`recursive_prover_with_prepared_basis`'s contract**, on a pool of `T` threads whose glue
takes chunks of `chunkOf n` of a weight of `n` entries. -/
def RecSpec [Host] (rt : Runtime) (S : Nat) (chunkOf : Nat → Nat → Nat) : Prop :=
  ∀ σ T pool wp cell tls P cs a, SpecOrStop (Kraken.label! recursiveLabel)
    (RecPre rt S σ T pool wp cell tls (chunkOf T) P cs a) (RecPost rt S σ T pool wp tls (chunkOf T) P cs a)

/-! ## `stack_open::basis::initial_basis`, inlined into `open_batch_mixed_whir_stacked` -/

/-- Where `initial_basis`'s arguments and result are at the fragment's start: the stack's words and
count, `log_n`, `lane_vars`, the point claims and their count, their scales, the
`RingSwitchOpen`, the ring weights' `Vec<RingWeight>`, and the result's 160 bytes. -/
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

/-- The point claim the opening receives, as the statement lays it out. -/
def stackPointOf (c : PointClaim) : StackPoint := ⟨c.offset, c.lowPoint, c.value⟩

/-- `initial_basis`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the
stack's words; the point claims with as many scales; the `RingSwitchOpen`'s offset; the ring weights;
`laneVars ≤ logN ≤ 63`; the result's bytes mapped. The regions are apart, off the stack, none of the
runtime's. -/
def BasisPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : BasisLoc) (stack : List K) (ptrs : List (BitVec 64))
    (claims : List PointClaim) (lambdas : List E) (offset : Nat) (wptr : BitVec 64)
    (weights : List RingWeight) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    KsAt m.dmem (loc.stack m) stack ∧ loc.stackLen m = stack.length ∧
    StackClaimsAt m.dmem (loc.claims m) ptrs (claims.map stackPointOf) ∧ loc.count m = claims.length ∧
    EsAt m.dmem (loc.lambdas m) lambdas ∧ lambdas.length = claims.length ∧
    Mapped m.dmem (loc.ring m) ringOpenBytes ∧ UsizeAt m.dmem (off (loc.ring m) 24) offset ∧
    VecOfAt m.dmem (loc.weights m) wptr ringWeightBytes 8 (RingWeightAt m.dmem) weights ∧
    loc.laneVars m ≤ loc.logN m ∧ loc.logN m ≤ 63 ∧ Mapped m.dmem (loc.out m) basisBytes ∧
    let rs := [(loc.stack m, 8 * stack.length), (loc.claims m, stackClaimBytes * claims.length),
      (loc.lambdas m, 24 * lambdas.length), (loc.ring m, ringOpenBytes), (loc.weights m, 24),
      (wptr, ringWeightBytes * weights.length), (loc.out m, basisBytes)]
    Regions σ m S rs ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `initial_basis`'s result: at `out` the model's `initialBasis` of the stack, the claims, their
scales, the offset and the ring weights, in heap blocks handed out during the fragment; memory
changes only in the result and where code that dispatches may write. -/
def BasisPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : BasisLoc) (stack : List K) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (m m' : MachineData) : Prop :=
  ∃ σ', FragmentPost rt S σ σ' pool wp T tls (InRange (loc.out m) basisBytes) m m' ∧
    BasisAt m'.dmem (loc.out m)
      (initialBasis stack.toArray (loc.logN m) (loc.laneVars m) claims lambdas offset weights)

/-- **`initial_basis`'s contract**, as a fragment of `open_batch_mixed_whir_stacked`, from `start`
to `stop`. -/
def BasisSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : BasisLoc) : Prop :=
  ∀ σ T pool wp cell tls stack ptrs claims lambdas offset wptr weights, FragmentOrStop start stop
    (BasisPre rt S σ T pool wp cell tls loc stack ptrs claims lambdas offset wptr weights)
    (BasisPost rt S σ T pool wp tls loc stack claims lambdas offset weights)

/-! ## `Terms::project`, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where `Terms::project`'s arguments and result are: the terms, the stack's words and count, the
result's `Vec<F192>`. -/
structure ProjectLoc where
  terms : MachineData → BitVec 64
  stack : MachineData → BitVec 64
  stackLen : MachineData → Nat
  out : MachineData → BitVec 64

/-- `Terms::project`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up;
the terms `T`; the stack's words, whole lanes of `2^laneVars`; the result's 24 bytes mapped. The
terms' memory is read only; the regions are apart, off the stack, none of the runtime's. -/
def ProjectPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : ProjectLoc) (Tm : Terms) (stack : List K) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    TermsAt m.dmem (loc.terms m) Tm ∧ KsAt m.dmem (loc.stack m) stack ∧ loc.stackLen m = stack.length ∧
    stack.length % 2 ^ Tm.laneVars = 0 ∧ Mapped m.dmem (loc.out m) 24 ∧
    let rs := [(loc.terms m, termsBytes), (loc.stack m, 8 * stack.length), (loc.out m, 24)]
    Regions σ m S rs ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `Terms::project`'s result: at `out` the projections, a row of `nTerms` per lane, entry
`l·nTerms + t` the sum `Σ_x lane(l, x)·K_t(x)` (`ProjectSpec`'s form); memory changes only in the
result and where code that dispatches may write. -/
def ProjectPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : ProjectLoc) (Tm : Terms) (stack : List K) (m m' : MachineData) :
    Prop :=
  let nL := stack.length / 2 ^ Tm.laneVars
  ∃ σ' xs, FragmentPost rt S σ σ' pool wp T tls (InRange (loc.out m) 24) m m' ∧
    VecEOf m'.dmem (loc.out m) xs ∧ xs.length = nL * Tm.nTerms ∧
    ∀ l < nL, ∀ t < Tm.nTerms, xs.getD (l * Tm.nTerms + t) 0 =
      sumRange (2 ^ Tm.laneVars) fun x ↦ ofK (stack.getD (l * 2 ^ Tm.laneVars + x) 0) * Tm.kernel t x

/-- **`Terms::project`'s contract**, as a fragment, from `start` to `stop`. -/
def ProjectContract [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : ProjectLoc) : Prop :=
  ∀ σ T pool wp cell tls Tm stack, FragmentOrStop start stop
    (ProjectPre rt S σ T pool wp cell tls loc Tm stack) (ProjectPost rt S σ T pool wp tls loc Tm stack)

/-! ## `Terms::lift`, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where `Terms::lift`'s arguments and result are: the terms, the row's words and count, the
result's `Vec<F192>`. -/
structure LiftLoc where
  terms : MachineData → BitVec 64
  row : MachineData → BitVec 64
  rowLen : MachineData → Nat
  out : MachineData → BitVec 64

/-- `Terms::lift`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the
terms `T`; the row `a` of `nTerms` entries; the result's 24 bytes mapped. The regions are apart, off
the stack, none of the runtime's. -/
def LiftPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : LiftLoc) (Tm : Terms) (a : List E) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    TermsAt m.dmem (loc.terms m) Tm ∧ EsAt m.dmem (loc.row m) a ∧ loc.rowLen m = a.length ∧
    a.length = Tm.nTerms ∧ Tm.lowVars ≤ Tm.laneVars ∧ Tm.laneVars ≤ 63 ∧ Mapped m.dmem (loc.out m) 24 ∧
    let rs := [(loc.terms m, termsBytes), (loc.row m, 24 * a.length), (loc.out m, 24)]
    Regions σ m S rs ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `Terms::lift`'s result: at `out` the model's `Terms.lift` of the row; memory changes only in
the result and where code that dispatches may write. -/
def LiftPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : LiftLoc) (Tm : Terms) (a : List E) (m m' : MachineData) : Prop :=
  ∃ σ', FragmentPost rt S σ σ' pool wp T tls (InRange (loc.out m) 24) m m' ∧
    VecEOf m'.dmem (loc.out m) (Tm.lift a.toArray).toList

/-- **`Terms::lift`'s contract**, as a fragment, from `start` to `stop`. -/
def LiftSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : LiftLoc) : Prop :=
  ∀ σ T pool wp cell tls Tm a, FragmentOrStop start stop
    (LiftPre rt S σ T pool wp cell tls loc Tm a) (LiftPost rt S σ T pool wp tls loc Tm a)

/-! ## Level 0's rounds, inlined into `recursive_prover_with_prepared_basis` -/

/-- Where the rounds' state is: the `LaneRounds`, the `ProverState`, the round count `initial_k`,
and the results: the folded lane `p` and the weight `w`. -/
structure RoundsLoc where
  lanes : MachineData → BitVec 64
  ps : MachineData → BitVec 64
  rounds : MachineData → Nat
  p : MachineData → BitVec 64
  w : MachineData → BitVec 64

/-- The rounds' entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the
`LaneRounds` in the model's state `lr` over the terms `T`, no round run; the `ProverState`'s sponge a
state of `sponge`, its proof `proof` in the buffers `b`; the results' bytes mapped. The regions and
the proof's blocks are apart, off the stack, none of the runtime's. -/
def RoundsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : RoundsLoc) (lr : ProverAsm.Model.Whir.Induce.LaneRounds)
    (Tm : Terms) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    LaneRoundsAt m.dmem (loc.lanes m) lr Tm ∧ lr.rs = [] ∧
    ProverStateAt m.dmem (loc.ps m) sponge proof openings b ∧ sponge.ground = none ∧
    Mapped m.dmem (loc.p m) 24 ∧ Mapped m.dmem (loc.w m) 24 ∧
    let rs := [(loc.lanes m, laneRoundsBytes), (loc.ps m, proverStateBytes), (loc.p m, 24), (loc.w m, 24)]
    Regions σ m S (rs ++ b.blocks) ∧ ∀ p, tls p → ¬ InRegions (rs ++ b.blocks) p

/-- The rounds' result: the moves of the model's `rounds` with `Terms.lift`, on the transcript,
leave the sponge and the proof's bytes, and the folded lane at `p` and the weight at `w`; memory
changes only in the `LaneRounds`, the `ProverState`, its blocks, the results and where code that
dispatches may write. -/
def RoundsPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : RoundsLoc) (lr : ProverAsm.Model.Whir.Induce.LaneRounds)
    (Tm : Terms) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (m m' : MachineData) : Prop :=
  ∃ σ' r b', FragmentPost rt S σ σ' pool wp T tls
      (InRegions ((loc.lanes m, laneRoundsBytes) :: (loc.ps m, proverStateBytes) :: (loc.p m, 24) ::
        (loc.w m, 24) :: b.blocks)) m m' ∧
    driveSS (ProverAsm.Model.Whir.Induce.LaneRounds.rounds Tm.lift (loc.rounds m) lr) sponge proof = some r ∧
    ProverStateAt m'.dmem (loc.ps m) r.2.1 r.2.2 openings b' ∧ (∀ x ∈ b'.blocks, x ∈ σ'.live) ∧
    VecEOf m'.dmem (loc.p m) r.1.2.toList ∧ VecEOf m'.dmem (loc.w m) r.1.1.toList

/-- **Level 0's rounds' contract**, as a fragment, from `start` to `stop`. -/
def RoundsSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : RoundsLoc) : Prop :=
  ∀ σ T pool wp cell tls lr Tm sponge proof openings b, FragmentOrStop start stop
    (RoundsPre rt S σ T pool wp cell tls loc lr Tm sponge proof openings b)
    (RoundsPost rt S σ T pool wp tls loc lr Tm sponge proof openings b)

/-! ## `whir_lanes::fold_rows` -/

/-- `fold_rows`'s entry state, with `S` bytes of stack: the runtime at `σ`; the result's 24 bytes
at RDI; the rows at RSI, RDX; `width > 0` in RCX; the challenge at R8. The regions are apart, off
the stack, none of the runtime's. -/
def FoldRowsPre (rt : Runtime) (S : Nat) (σ : RtState) (rows : List E) (width : Nat) (r : E)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    EsAt m.dmem (reg m .rsi) rows ∧ (reg m .rdx).toNat = rows.length ∧ (reg m .rcx).toNat = width ∧
    0 < width ∧ EAt m.dmem (reg m .r8) r ∧
    Regions σ m S [(reg m .rdi, 24), (reg m .rsi, 24 * rows.length), (reg m .r8, 24)]

/-- `fold_rows`'s return: at the result a `Vec<F192>` in a fresh heap block holding the model's
`foldRows`; memory changes only in the result, the runtime's memory and the stack. -/
def FoldRowsPost (rt : Runtime) (S : Nat) (σ : RtState) (rows : List E) (width : Nat) (r : E)
    (m m' : MachineData) : Prop :=
  ∃ σ' ptr cap, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ KeepsLive σ σ' ∧
    VecEAt m'.dmem (reg m .rdi) ptr (ProverAsm.Model.Whir.Induce.foldRows rows.toArray width r).toList ∧
    UsizeAt m'.dmem (reg m .rdi) cap ∧ (0 < cap → Fresh S σ σ' m m' ptr (24 * cap))

/-- **`fold_rows`'s contract.** -/
def FoldRowsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ rows width r, SpecOrStop (Kraken.label! foldRowsLabel) (FoldRowsPre rt S σ rows width r)
    (FoldRowsPost rt S σ rows width r)

/-! ## The theorems -/

/-- The stacks of the entry points and the fragments, and the runtime's callees' budget. -/
structure Frames where
  rt : Nat
  recursive : Nat
  basis : Nat
  project : Nat
  lift : Nat
  rounds : Nat
  foldRows : Nat

/-- Where the fragments are, and their arguments. -/
structure Fragments where
  basisAt : ∀ [Host], Int64 × Int64
  projectAt : ∀ [Host], Int64 × Int64
  liftAt : ∀ [Host], Int64 × Int64
  roundsAt : ∀ [Host], Int64 × Int64
  basis : BasisLoc
  project : ProjectLoc
  lift : LiftLoc
  rounds : RoundsLoc

/-- **The x86-64 contracts of the opening's steps on the model**, on any host placing the pinned
functions (`placed`) and under the runtime's contracts, the glue's chunk size on `T` threads
`chunkOf T` (`parallel::recommended_chunk_size`). -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) (G : Fragments) (chunkOf : Nat → Nat → Nat) :
    Prop where
  recursive : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell → RecSpec rt F.recursive chunkOf
  basis : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    BasisSpec rt F.basis G.basisAt.1 G.basisAt.2 G.basis
  project : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    ProjectContract rt F.project G.projectAt.1 G.projectAt.2 G.project
  lift : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    LiftSpec rt F.lift G.liftAt.1 G.liftAt.2 G.lift
  rounds : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell →
    RoundsSpec rt F.rounds G.roundsAt.1 G.roundsAt.2 G.rounds
  foldRows : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell → FoldRowsSpec rt F.foldRows

end ProverAsm.Contract.Whir

end
