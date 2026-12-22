module

public import Bridge.ProverAsm.Statement.Stages
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Transcript.Spec
public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Model.KeccakGkr.Open.Reduction

/-!
# `Witness::prove`'s contract on x86-64

`Witness::prove(&self, ps, committed, output) -> Opening` (`crates/prover/keccak_gkr/src/lib.rs`)
against its model `Witness.WitnessM.prove` (`ProverAsm.Model.KeccakGkr.Open.Reduction`), whose layer
prover `pl` (`prover::prove_layer`) is a parameter. On the pinned tier the opening is returned
through RDI (48 bytes), `&self` is RSI, `ps` RDX, `committed` RCX (its address) and R8 (its length),
`&output` R9.

The layouts (from the pinned assembly: `Witness::from_committed` writes its result, `prove` reads
`self`'s shape):

- `Witness`, 88 bytes (`WitnessMAt`): `extents`, a `Vec<Extent>`, at `0`; `padding`, an
  `Option<Extent>`, at `24` (`None` the capacity word `vecNoneTag`); the shape's `n_log` and `depth`
  at `64` and `72`; `written` at `80`;
- `Extent`, 40 bytes (`ExtentAt`): its words, a `Vec<u64>` of `320000` words per block, at `0`;
  `first` at `24`; `blocks` at `32`;
- `OutputClaim` and `Opening` as `Stages` lays them out (`OutputClaimAt`, `KeccakOpeningAt`); the
  `ProverState` as `TranscriptTier` does (`ProverStateAt`).

The transcript: the model's `Script` makes only sends (`add_scalar`: the scalar observed, its 24
bytes appended to the proof) and samples (`sample`: the sponge squeezed); `drive` runs such a
script on a sponge and the proof's bytes, as the code does.

- `ProvePre`: the runtime's precondition with the function's frame (`proveFrame`) and `S` bytes for
  its callees, the transcript at RDX, the witness at RSI, `committed`, the output claim at R9, the
  read objects' bytes in `Rd`, which is apart from the stack, the opening, the transcript and its
  blocks, and the runtime's memory; the round constants; the pool between two dispatches;
- `ProvePost`: the opening at RDI and the transcript after `drive` of the model's script, memory
  changed only in the opening, the transcript and its proof's block, the runtime's memory, the
  stack and where it was unmapped; the runtime owning only what it owned, what was unmapped and the
  proof's old block; the live blocks kept but the proof's, the opening's two new;
- `ProveSpec`: the contract, a `SpecOrStop` (the function panics on a bad shape or a failed
  allocation, which are stop entries).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap Region InRegions Disjoint psSize
  RcAt rcAddr rcSize)
open ProverAsm.Model.KeccakGkr (OutputClaim Opening)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (KeccakClaim)

@[expose] public section

/-! ## The transcript -/

/-- **A script of sends and samples, run** from the sponge `sp` and the proof's bytes `pf`: a send
observes its scalar and appends its 24 bytes (`add_scalar`), a sample squeezes the sponge
(`sample`). `none` for a script that grinds, commits or queries. -/
def drive {α : Type} : Script α → Sponge → List UInt8 → Option (α × Sponge × List UInt8)
  | .ret a, sp, pf => some (a, sp, pf)
  | .send x k, sp, pf => drive k (observed sp x) (pf ++ x.toBytes)
  | .sample k, sp, pf => drive (k (sampled sp).1) (sampled sp).2 pf
  | .grind _, _, _ => none
  | .commit _ _, _, _ => none
  | .query _, _, _ => none

/-! ## The layouts -/

/-- Words per block of an extent: `25` rounds of `12800` words. -/
def blockWords : Nat := 25 * 12800

/-- `Extent` at `a`, 40 bytes: its `blocks · 320000` words, a `Vec<u64>`, at `0`, the model's
`words`; `first` at `24`; `blocks` at `32`. -/
def ExtentAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (e : ProverAsm.Model.KeccakGkr.Witness.Extent) : Prop :=
  VecAt R 8 8 (fun d p (w : UInt64) ↦ NatAt R d p 8 w.toNat) d a
      ((List.range (blockWords * e.blocks)).map e.words) ∧
    NatAt R d (at' a 24) 8 e.first ∧ NatAt R d (at' a 32) 8 e.blocks

/-- **`Witness` at `a`**, 88 bytes: the extents at `0`, the padding at `24`, the shape at `64`,
`written` at `80`. -/
def WitnessMAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) : Prop :=
  VecAt R 40 8 (ExtentAt R) d a w.extents ∧
    (match w.padding with
      | none => NatAt R d (at' a 24) 8 vecNoneTag
      | some e => ExtentAt R d (at' a 24) e) ∧
    NatAt R d (at' a 64) 8 w.shape.nLog ∧ NatAt R d (at' a 72) 8 w.shape.depth ∧
    NatAt R d (at' a 80) 8 w.written

/-- `prove`'s frame: six pushes, `1944` bytes of locals, the return address. -/
def proveFrame : Nat := 2000

/-- The runtime's functions `prove` calls through their GOT slots. -/
def gotSyms : List Label := ["malloc", "realloc", "posix_memalign", "free", "memcpy", "memset", "syscall"]

/-! ## The contract -/

section
variable [Kraken.Labels]

/-- **`Witness::prove`'s precondition**: the model's witness `w`, `committed`, `output`, the
transcript's sponge `sp`, proof `pf` and openings `os` in the heap `h`; `Rd` holds the bytes the
function only reads. -/
structure ProvePre (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (Rd : BitVec 64 → Prop)
    (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) (committed : Array K) (output : OutputClaim)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m : MachineData) :
    Prop where
  rt : RtPre rt (S + proveFrame) σ m
  /-- The callees' stack: at least the 8 bytes the frame's region takes below the calls' RSP. -/
  big : 8 ≤ S
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  got : GotAt m (S + proveFrame) [] gotSyms
  /-- The shape `prove` asserts: a valid one, the instance's variables, the whole block. -/
  shape : w.shape.Valid
  inst : output.instance.length = w.shape.nLog
  block : committed.size = 2 ^ (w.shape.nLog + LeanVM.log2Ceil (25 * (24 / w.shape.depth)))
  ps : ProverStateAt σ m.dmem (reg m .rdx) sp pf os h
  witness : WitnessMAt Rd m.dmem (reg m .rsi) w
  committed : (reg m .r8).toNat = committed.size ∧
    SliceAt 8 8 (KAt Rd) m.dmem (reg m .rcx).toNat committed.toList
  output : OutputClaimAt Rd m.dmem (reg m .r9) output.instance output.weights
    output.blockWeights.toList output.value
  /-- The witness's 88 bytes and the output claim's 96 (with the bytes of an absent padding) are
  read bytes, data memory that does not wrap. -/
  objs : ∀ q ∈ [(reg m .rsi, 88), (reg m .r9, 96)], NoWrap q.1 q.2 ∧
    ∀ i < q.2, Rd (q.1 + BitVec.ofNat 64 i) ∧ (m.dmem.get? (q.1 + BitVec.ofNat 64 i)).isSome
  /-- The opening's 48 bytes and the transcript's are data memory, and hold no GOT slot. -/
  outMap : Mapped m.dmem (reg m .rdi) 48
  psMap : Mapped m.dmem (reg m .rdx) psSize
  gotApart : GotApart (reg m .rdi) 48 ∧ GotApart (reg m .rdx) psSize
  /-- The round constants the transcript's sponge reads (`sample_vec`'s precondition). -/
  rc : RcAt m.dmem
  /-- The opening's 48 bytes, the round constants, the transcript and its blocks, the stack and the
  read bytes apart; none the runtime's. -/
  apart : Disjoint ((ProverAsm.Statement.TranscriptTier.stackRegion m (S + proveFrame)) ::
    (reg m .rdi, 48) :: (rcAddr, rcSize) :: (reg m .rdx, psSize) :: h.blocks)
  outOwn : ∀ p, InRange (reg m .rdi) 48 p ∨ InRange rcAddr rcSize p ∨
    InRange (reg m .rdx) psSize p → ¬ σ.own p
  rd : ∀ p, Rd p → ¬ σ.own p ∧ ¬ scratchRet m (S + proveFrame) p ∧ ¬ InRange (reg m .rdi) 48 p ∧
    ¬ InRange (reg m .rdx) psSize p ∧ ¬ InRegions h.blocks p
  /-- The pool between two dispatches, its workers' scratches at `tbs`. -/
  pool : ∃ p wp, PoolAt p wp T m.dmem
  tls : TlsScratch σ T tbs off lines m.dmem

/-- **`Witness::prove`'s postcondition**: `drive` of the model's script, with the layer prover
`pl`, returns the opening `o` and the transcript `sp'`, `pf'`; the opening at RDI, the transcript at
RDX; memory changed only in the opening, the transcript and its proof's block, the runtime's memory,
the stack and where it was unmapped; the runtime owning only what it owned, what was unmapped and
the proof's old block (`RtPost`'s `G` also names the opening and the transcript, which it writes). -/
def ProvePost (rt : Runtime) (S : Nat) (σ : RtState)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim)
    (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) (committed : Array K) (output : OutputClaim)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m m' : MachineData) :
    Prop :=
  ∃ o sp' pf', drive (w.prove pl committed output) sp pf = some (o, sp', pf') ∧
    ∃ σ' pv, RtPost rt (S + proveFrame) σ σ' (fun p ↦ InRange (reg m .rdi) 48 p ∨
        InRange (reg m .rdx) psSize p ∨ InRegions (h.proof.block 1) p) m m' ∧
      m'.df = false ∧
      (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.proof.block 1) p) ∧
      ProverStateAt σ' m'.dmem (reg m .rdx) sp' pf' os { h with proof := pv } ∧
      KeccakOpeningAt (fun p ↦ σ'.own p → False) m'.dmem (reg m .rdi) o.point o.slices ∧
      ∀ b ∈ σ.live, b ∉ h.proof.block 1 → b ∈ σ'.live

end

/-- `Witness::prove`'s symbol in the pinned assembly. -/
def proveSym : Label := "_RNvMs_CsgcXrHLfkoV6_21keccak_gkr_x86v3clmulNtNtB4_7witness7Witness5prove"

/-- **`Witness::prove`'s contract**, for the layer prover `pl` that `prove_layer` realizes. -/
def ProveSpec [Host] (rt : Runtime) (S : Nat) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim) :
    Prop :=
  ∀ σ lines Rd w committed output sp pf os h, SpecOrStop (Kraken.label! proveSym)
    (ProvePre rt S σ T tbs off lines Rd w committed output sp pf os h)
    (ProvePost rt S σ pl w committed output sp pf os h)

end

end ProverX64V3Clmul.KeccakGkr.Prove
