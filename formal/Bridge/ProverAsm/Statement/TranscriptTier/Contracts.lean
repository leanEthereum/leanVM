module

public import Bridge.ProverAsm.Statement.TranscriptTier.Reserve
public import Bridge.ProverAsm.Statement.Transcript.Spec
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar

/-!
# Contracts of the transcript's functions in the pinned prover

The out-of-line functions of `fiat_shamir_prover` in the pinned prover (`x86v3clmul`), each a
`NativeRustcX64.Spec` (or `SpecOrStop`, for those that allocate) at its symbol, its post-state the
verifier's sponge (`Spec/Verifier/Transcript.lean`) after the step the model takes
(`ProverAsm.Model.Transcript`: `holds_observe`, `holds_duplex`, `addScalar_*`, `addRoot_*`,
`ProverState.intoProof`):

- `duplex(out, fs)` (RDI, RSI): the permutation of the waiting scalars, the challenge at `out`
  (`DuplexSpec`); on any lanes, as `FiatShamirState::new` calls it (`DuplexRawSpec`). `keccak_f` is
  inlined: no callee.
- `observe(fs, &x)` (RDI, RSI): `observed` (`ObserveSpec`). Calls `duplex`.
- `ProverState::add_scalar(ps, &x)` (RDI, RSI): observe, then the scalar's 24 bytes appended to the
  proof (`AddScalarSpec`). Calls `duplex` and `do_reserve_and_handle` (`ReserveSpec`).
- `ProverState::add_root(ps, &root)` (RDI, RSI): observe the root's two halves, append its 32 bytes
  (`AddRootSpec`). Calls `duplex` and `do_reserve_and_handle`.
- `ProverState::into_proof(out, ps)` (RDI, RSI, the state moved in by reference): the proof's bytes,
  then the openings, the last one first, in a `Vec<u8>` at `out`; the openings' blocks freed
  (`IntoProofSpec`). Calls `do_reserve_and_handle` and `free`.

`ProverState::grind` has its own module (`Grind.lean`). The functions the source has but rustc
inlined: `FiatShamirState::new` and `sample` (`ground.take()` or a call of `duplex`) at their
callers, `absorb` (into `observe`, `add_scalar`, `add_root`, `grind`),
`grind` and `absorb_nonce`'s steps (into `ProverState::grind`), `ProverState::add_scalars` and
`add_round_poly` (loops calling `add_scalar`, at their callers).

Every contract takes and leaves the direction flag clear (`m.df = false`), as the System V ABI
requires at a call and a return, and as its callees' contracts take it.

Each function's stack (`duplexStack`, ...) is its frame, its red zone, and its callees' stacks
(`S` bytes for a call of the runtime or of `do_reserve_and_handle`). A method of `ProverState` is
entered with RSP 8 below a multiple of 16, as the System V ABI has it at a call (`PsCallPre`):
`add_root` and `grind` move vectors to their frames with aligned moves (`vmovaps`).

The `*Correct` statements say that a function's ingested code, placed on a host, meets its contract
given its callees' contracts (`observe`, `add_scalar`: the code is named; `duplex`, `add_root`,
`into_proof`, the grind closure and `grind`: a host that `placed` holds of). The callees' contracts
of `add_root`, `into_proof` and `grind` are also bundled (`AddRootCallees`, `IntoProofCallees`,
`GrindCallees`).
-/

@[expose] public section

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## Stacks -/

/-- `duplex`'s stack: six pushes, a 120-byte frame, and the 128-byte red zone below it. -/
abbrev duplexStack : Nat := 48 + 120 + 128

/-- `observe`'s stack: two pushes, a 24-byte frame, then a call of `duplex`. -/
abbrev observeStack : Nat := 40 + 8 + duplexStack

/-- `add_scalar`'s stack: four pushes, a 24-byte frame, then a call of `duplex` or of a callee with
`S` bytes. -/
abbrev addScalarStack (S : Nat) : Nat := 56 + 8 + max duplexStack S

/-- `add_root`'s stack: two pushes, a 56-byte frame, then a call of `duplex` or of a callee with `S`
bytes. -/
abbrev addRootStack (S : Nat) : Nat := 72 + 8 + max duplexStack S

/-- `into_proof`'s stack: six pushes, a 24-byte frame, then a call of a callee with `S` bytes (its
tail call of `free` uses less). -/
abbrev intoProofStack (S : Nat) : Nat := 72 + 8 + S

/-! ## `duplex` -/

/-- The sponge after `duplex`: the permutation of its input, nothing waiting, the ground kept. -/
def duplexed (sponge : Sponge) : Sponge := Id.run (duplex (m := Id) keccakF1600 sponge)

/-- `duplex(out, fs)`'s precondition: the stack, the round constants, a state of `sponge` at RSI
and 24 bytes at RDI, apart. -/
def DuplexPre [Kraken.Labels] (sponge : Sponge) (m : MachineData) : Prop :=
  let out := reg m .rdi; let fs := reg m .rsi
  m.df = false ∧ StackOk m duplexStack ∧ RcAt m.dmem ∧ FsAt m.dmem fs sponge ∧ Mapped m.dmem out scalarSize ∧
    Disjoint [stackRegion m duplexStack, (rcAddr, rcSize), (fs, stateSize), (out, scalarSize)]

/-- `duplex`'s postcondition: the challenge of the permutation's output at `out`, the state at `fs`
`duplexed`, memory changed only there and on the scratch stack. -/
def DuplexPost (sponge : Sponge) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let fs := reg m .rsi
  BytesAt m'.dmem out (challengeOf (duplexed sponge).state).toBytes ∧
    FsAt m'.dmem fs (duplexed sponge) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange fs stateSize p ∨ InRange out scalarSize p ∨ scratch m duplexStack p) ∧
    Saved m m' ∧ m'.df = false

/-- **`duplex`'s contract.** -/
def DuplexSpec [Host] : Prop :=
  ∀ sponge, Spec (Kraken.label! duplexSym) (DuplexPre sponge) (DuplexPost sponge)

/-! ### `duplex` on raw lanes

`FiatShamirState::new`, inlined at its callers, writes the IV and the public input into the lanes
and calls `duplex` on a state no sponge's `StateBytes` describes: the rate holds the seed, not
waiting scalars. `DuplexRawSpec` is `duplex`'s contract on such a state: the 240 bytes are a ground's
bytes, any 25 lanes and any count (`RawFsAt`), and `duplex` permutes the lanes as they are.
`DuplexSpec` is its case `lanes := duplexInput sponge`, `n := sponge.pending.length`. -/

/-- The 240 bytes at `a` are a `FiatShamirState` with the ground `ground`, the lanes `lanes` and the
count `n`, in `StateBytes`'s layout, whatever the lanes. -/
def RawFsAt (d : DataMem) (a : BitVec 64) (ground : Option E) (lanes : KeccakState) (n : Nat) : Prop :=
  ∃ spare : List UInt8, spare.length = scalarSize ∧
    BytesAt d a (groundBytes ground spare ++ lanesBytes lanes ++ wordBytes n.toUInt64)

/-- `duplex(out, fs)`'s precondition on raw lanes: as `DuplexPre`, the state at RSI `RawFsAt`. -/
def DuplexRawPre [Kraken.Labels] (ground : Option E) (lanes : KeccakState) (n : Nat)
    (m : MachineData) : Prop :=
  let out := reg m .rdi; let fs := reg m .rsi
  m.df = false ∧ StackOk m duplexStack ∧ RcAt m.dmem ∧ RawFsAt m.dmem fs ground lanes n ∧
    Mapped m.dmem out scalarSize ∧
    Disjoint [stackRegion m duplexStack, (rcAddr, rcSize), (fs, stateSize), (out, scalarSize)]

/-- `duplex`'s postcondition on raw lanes: the challenge of the permutation of `lanes` at `out`, the
state at `fs` the sponge of that permutation with nothing waiting and the ground kept, memory
changed only there and on the scratch stack. -/
def DuplexRawPost (ground : Option E) (lanes : KeccakState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let fs := reg m .rsi
  BytesAt m'.dmem out (challengeOf (keccakF1600 lanes)).toBytes ∧
    FsAt m'.dmem fs { state := keccakF1600 lanes, pending := [], ground := ground } ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange fs stateSize p ∨ InRange out scalarSize p ∨ scratch m duplexStack p) ∧
    Saved m m' ∧ m'.df = false

/-- **`duplex`'s contract on raw lanes.** -/
def DuplexRawSpec [Host] : Prop :=
  ∀ ground lanes n,
    Spec (Kraken.label! duplexSym) (DuplexRawPre ground lanes n) (DuplexRawPost ground lanes)

/-! ## `observe` -/

/-- `observe(fs, &x)`'s precondition: the stack, the round constants, a state of `sponge` with no
grind's challenge waiting at RDI (else `absorb` panics), the scalar `x` at RSI, apart. -/
def ObservePre [Kraken.Labels] (sponge : Sponge) (x : E) (m : MachineData) : Prop :=
  let fs := reg m .rdi; let xa := reg m .rsi
  m.df = false ∧ StackOk m observeStack ∧ RcAt m.dmem ∧ FsAt m.dmem fs sponge ∧ sponge.ground = none ∧
    BytesAt m.dmem xa x.toBytes ∧
    Disjoint [stackRegion m observeStack, (rcAddr, rcSize), (fs, stateSize), (xa, scalarSize)]

/-- `observe`'s postcondition: the state at `fs` `observed`, memory changed only there and on the
scratch stack. -/
def ObservePost (sponge : Sponge) (x : E) (m m' : MachineData) : Prop :=
  let fs := reg m .rdi
  FsAt m'.dmem fs (observed sponge x) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs stateSize p ∨ scratch m observeStack p) ∧
    Saved m m' ∧ m'.df = false

/-- **`observe`'s contract.** -/
def ObserveSpec [Host] : Prop :=
  ∀ sponge x, Spec (Kraken.label! observeSym) (ObservePre sponge x) (ObservePost sponge x)

/-! ## `ProverState`'s methods -/

/-- A call on the `ProverState` at `ps` with `n` bytes of stack, the runtime at `σ`: the direction
flag clear, RSP 8 below a multiple of 16 (the return address just pushed), the runtime's
precondition, the state holding `sponge`, `proof` and `openings` in the heap `h`, and the regions
`extra` the call reads, the stack, the structure and its blocks apart; neither `extra` nor the
structure the runtime's; the structure apart from the runtime's GOT slots. -/
def PsCallPre [Kraken.Labels] (rt : Runtime) (n : Nat) (σ : RtState) (ps : BitVec 64) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (extra : List Region)
    (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt n σ m ∧
    ProverStateAt σ m.dmem ps sponge proof openings h ∧
    Disjoint (stackRegion m n :: extra ++ (ps, psSize) :: h.blocks) ∧
    NotOwned σ ((ps, psSize) :: extra) ∧ GotApart ps psSize

/-- The return of a call on the `ProverState` at `ps` with `n` bytes of stack that leaves it
holding `sponge'`, `proof'` and the same openings: the runtime goes to some `σ'`, memory changes
only in the structure, the proof's old block, which `realloc` may unmap, and `G` (`RtPostRel`), and the proof's block is the old
one or a new one that replaces it among the live blocks. What a next call on the same state needs
again holds: the runtime does not own the structure, and the stack is apart from it and its
blocks. -/
def ProofGrown [Kraken.Labels] (rt : Runtime) (n : Nat) (σ : RtState) (ps : BitVec 64) (h : PsHeap)
    (G : BitVec 64 → Prop) (sponge' : Sponge) (proof' : List UInt8)
    (openings : List (List UInt8)) (m m' : MachineData) : Prop :=
  ∃ σ' pv, RtPostRel rt n σ σ' (fun p ↦ InRange ps psSize p ∨ InRegions (h.proof.block 1) p ∨ G p)
      (InRegions (h.proof.block 1)) m m' ∧
    ProverStateAt σ' m'.dmem ps sponge' proof' openings { h with proof := pv } ∧
    LiveSwap σ σ' (h.proof.block 1) (pv.block 1) ∧ Moved n σ σ' m m' (h.proof.block 1) (pv.block 1) ∧
    NotOwned σ' [(ps, psSize)] ∧
    Disjoint (stackRegion m n :: (ps, psSize) :: { h with proof := pv }.blocks) ∧ m'.df = false

/-! ### `add_scalar` -/

/-- `add_scalar(ps, &x)`'s precondition: a call on the `ProverState` at RDI (`PsCallPre`) with no
grind's challenge waiting, reading the round constants and the scalar `x` at RSI. -/
def AddScalarPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : E) (m : MachineData) :
    Prop :=
  let ps := reg m .rdi; let xa := reg m .rsi
  PsCallPre rt (addScalarStack S) σ ps sponge proof openings h [(rcAddr, rcSize), (xa, scalarSize)] m ∧
    RcAt m.dmem ∧ sponge.ground = none ∧ BytesAt m.dmem xa x.toBytes

/-- `add_scalar`'s postcondition: the state `observed`, the scalar's bytes appended to the proof
(`addScalar_fs`, `addScalar_proof`). -/
def AddScalarPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (m m' : MachineData) : Prop :=
  ProofGrown rt (addScalarStack S) σ (reg m .rdi) h (fun _ ↦ False) (observed sponge x)
    (proof ++ x.toBytes) openings m m'

/-- **`add_scalar`'s contract**: it returns as `AddScalarPost`, or stops when the proof's growth
fails. -/
def AddScalarSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h x, SpecOrStop (Kraken.label! addScalarSym)
    (AddScalarPre rt S σ sponge proof openings h x) (AddScalarPost rt S σ sponge proof openings h x)

/-! ### `add_root` -/

/-- The sponge after `add_root` observes `root`: its two halves (`digestHalves`), in order. -/
def rootObserved (sponge : Sponge) (root : Digest256) : Sponge :=
  observed (observed sponge (digestHalves root).1) (digestHalves root).2

/-- `add_root(ps, &root)`'s precondition: a call on the `ProverState` at RDI with no grind's
challenge waiting, reading the round constants and the 32 bytes of `root` at RSI. -/
def AddRootPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (root : Digest256)
    (m : MachineData) : Prop :=
  let ps := reg m .rdi; let ra := reg m .rsi
  PsCallPre rt (addRootStack S) σ ps sponge proof openings h [(rcAddr, rcSize), (ra, digestSize)] m ∧
    RcAt m.dmem ∧ sponge.ground = none ∧ BytesAt m.dmem ra (digestBytes root)

/-- `add_root`'s postcondition: the root's halves observed, its bytes appended to the proof
(`addRoot_fs`, `addRoot_proof`). -/
def AddRootPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (root : Digest256) (m m' : MachineData) : Prop :=
  ProofGrown rt (addRootStack S) σ (reg m .rdi) h (fun _ ↦ False) (rootObserved sponge root)
    (proof ++ digestBytes root) openings m m'

/-- **`add_root`'s contract**: it returns as `AddRootPost`, or stops when the proof's growth
fails. -/
def AddRootSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h root, SpecOrStop (Kraken.label! addRootSym)
    (AddRootPre rt S σ sponge proof openings h root) (AddRootPost rt S σ sponge proof openings h root)

/-! ### `into_proof` -/

/-- `into_proof(out, ps)`'s precondition: a call on the `ProverState` at RSI, which it consumes, and
24 bytes at RDI for the result, apart from the runtime's GOT slots. -/
def IntoProofPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (m : MachineData) : Prop :=
  let out := reg m .rdi; let ps := reg m .rsi
  PsCallPre rt (intoProofStack S) σ ps sponge proof openings h [(out, vecSize)] m ∧
    Mapped m.dmem out vecSize ∧ GotApart out vecSize

/-- `into_proof`'s postcondition: the `Vec<u8>` at `out` holds the proof's bytes, then the openings,
the last one first (`ProverState.intoProof`), in the proof's old block or a new one; the state's
other blocks are taken back. Memory changes only in the result, the consumed state and its blocks,
which may be unmapped (`RtPostRel`). The runtime does not own the result's 24 bytes, and they, the stack and the result's
block are pairwise apart. -/
def IntoProofPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let ps := reg m .rsi; let n := intoProofStack S
  ∃ σ' v, RtPostRel rt n σ σ'
      (fun p ↦ InRange out vecSize p ∨ InRange ps psSize p ∨ InRegions h.blocks p) (InRegions h.blocks) m m' ∧
    BytesVecAt σ' m'.dmem out v (proof ++ openings.reverse.flatten) ∧
    LiveSwap σ σ' h.blocks (v.block 1) ∧ Moved n σ σ' m m' (h.proof.block 1) (v.block 1) ∧
    NotOwned σ' [(out, vecSize)] ∧ Disjoint ((out, vecSize) :: stackRegion m n :: v.block 1) ∧
    m'.df = false

/-- **`into_proof`'s contract**: it returns as `IntoProofPost`, or stops when the proof's growth
fails. -/
def IntoProofSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h, SpecOrStop (Kraken.label! intoProofSym)
    (IntoProofPre rt S σ sponge proof openings h) (IntoProofPost rt S σ proof openings h)

/-! ## The ingested code meets the contracts -/

/-- `duplex`'s code, on a host that `placed` holds of, meets its contract. -/
def DuplexCorrect (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] (_hPlaced : placed), DuplexSpec

/-- `duplex`'s code, on a host that `placed` holds of, meets its contract on raw lanes. -/
def DuplexRawCorrect (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] (_hPlaced : placed), DuplexRawSpec

/-- `observe`'s ingested code, placed, meets its contract given `duplex`'s. -/
def ObserveCorrect : Prop :=
  ∀ [Host] {k : Nat} (_hPlaced : Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code k)
    (_hDuplex : DuplexSpec), ObserveSpec

/-- `add_scalar`'s ingested code, placed, meets its contract given `duplex`'s and
`do_reserve_and_handle`'s. -/
def AddScalarCorrect : Prop :=
  ∀ [Host] {k : Nat} (_hPlaced : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k)
    (rt : Runtime) (S : Nat) (_hDuplex : DuplexSpec) (_hReserve : ReserveSpec rt S),
    AddScalarSpec rt S

/-- The contracts `add_root` calls: `duplex`'s and `do_reserve_and_handle`'s. -/
def AddRootCallees [Host] (rt : Runtime) (S : Nat) : Prop := DuplexSpec ∧ ReserveSpec rt S

/-- `add_root`'s code, on a host that `placed` holds of, meets its contract given its callees'. -/
def AddRootCorrect (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] (_hPlaced : placed) (rt : Runtime) (S : Nat) (_hCallees : AddRootCallees rt S),
    AddRootSpec rt S

/-- The contracts `into_proof` calls: `do_reserve_and_handle`'s and `free`'s. -/
def IntoProofCallees [Host] (rt : Runtime) (S : Nat) : Prop := ReserveSpec rt S ∧ FreeSpec rt S

/-- `into_proof`'s code, on a host that `placed` holds of, meets its contract given its callees'. -/
def IntoProofCorrect (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] (_hPlaced : placed) (rt : Runtime) (S : Nat) (_hCallees : IntoProofCallees rt S),
    IntoProofSpec rt S

end ProverAsm.Statement.TranscriptTier

end
