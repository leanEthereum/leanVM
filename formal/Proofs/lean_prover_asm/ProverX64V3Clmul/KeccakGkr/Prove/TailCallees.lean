module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverX64V3Clmul.KeccakGkr.Prove.Callees
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The contracts `Witness::prove`'s tail takes of its callees (x86-64)

Past `slot_weights` (directive `267`) `prove` calls, besides the runtime and the C library:

- the allocator's Rust entries `__rust_alloc` and `__rust_alloc_zeroed` (`Scratch::new`):
  `RustAllocSpec`, `RustAllocZeroedSpec` (`Runtime/Alloc.lean`), proved in
  `ProverAsm/Runtime/X64/RustAlloc.lean` and `RustAllocZeroed.lean`;
- `FiatShamirState::duplex` and the transcript's `do_reserve_and_handle` (the inlined
  `add_scalar`): `TranscriptTier.DuplexSpec`, `TranscriptTier.ReserveSpec`;
- `eq_table` (the segment's): `Mle.EqTab.EqTableSpec`;
- `keccak_gkr`'s `RawVec::grow_one` (`step_sums`' groups): `KgRawVecSpecs`;
- the dispatches' `parallel::drain`, `TopologyInitSpec`, `PoolInitSpec` (`Runtime/Pool.lean`), and
  `step_sums`' two closures and `AtInstance::value`'s, as `JobSpec`s; `lock_contended` and
  `is_zero_slow_path` are not reached: the pool's locks are free and no thread panicked between two
  dispatches (`PoolAt`, `NoPanic`);

and, with no contract in the repository yet, stated here:

- `prover::prove_layer` (`ProveLayerSpec`): the model's layer prover `pl` run on the transcript;
- `open::open` (`OpenKSpec`): the model's `open` run on the transcript, in this lane's terms
  (`ProverStateAt`, `DispAt`; lane A's parked `OpenSpec` states it in `Bus.X64`'s);
- `drop_glue::<EnteredSpan>` of a disabled span (`SpanDropSpec`): nothing.

`prove_layer` and `open` share their effect on the runtime and the transcript (`TCallPost`): as
`ProvePost`'s, the runtime taking back the proof's old block and the workers' old lines, and
handing out new blocks (`Gv`) apart from the workers' new lines and the transcript.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap Region InRegions Disjoint psSize
  stackRegion NotOwned RcAt rcAddr rcSize)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (KeccakClaim)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

/-! ## Labels -/

/-- `prover::prove_layer`'s symbol. -/
def proveLayerSym : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover11prove_layer"

/-- `open::open`'s symbol. -/
def openSym : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open4open"

/-- `drop_glue::<EnteredSpan>`'s symbol. -/
def spanDropSym : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCse17wdnk3MrT_7tracing4span11EnteredSpanECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-! ## Layouts -/

section
variable [Kraken.Labels]

/-- A `Vec<F192>`'s heap block: its buffer and its capacity's `24` bytes each. -/
def vecBlock (b : BitVec 64 × Nat) : Region := (b.1, 24 * b.2)

/-- A `Vec<[F192; 2]>`'s heap block: its buffer and its capacity's `48` bytes each. -/
def pairBlock (b : BitVec 64 × Nat) : Region := (b.1, 48 * b.2)

/-- **A `Vec<[F192; 2]>` at `a`** holding the flat list `xs`, entry `t`'s two `F192`s its `2 t` and
`2 t + 1`: the capacity, the buffer and the length `xs.length / 2` in entries of `48` bytes (as
`AtInstance::sums`: `n` stored at code offset `360`, directive `1230`; `48 n` bytes, `886`–`890`),
the `F192`s `24` bytes apart from the buffer. -/
def PairVecEAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  ∃ cap ptr, NatAt R d a 8 cap ∧ NatAt R d (at' a 8) 8 ptr ∧ NatAt R d (at' a 16) 8 (xs.length / 2) ∧
    xs.length % 2 = 0 ∧ xs.length / 2 ≤ cap ∧ cap < 2 ^ 63 ∧ SliceAt 24 8 (F192At R) d ptr xs

/-- **A `Claim` at `a`**, 456 bytes: the point's `Vec<F192>` at `0` (buffer and capacity `pb`),
the weights' at `24` (`wb`), the value at `48`, the sixteen `mu` at `72`. -/
def ClaimAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (pb wb : BitVec 64 × Nat)
    (cl : KeccakClaim) : Prop :=
  VecEAt R d a cl.point ∧ WordAt d a 8 pb.2 ∧ WordAt d (a + 8#64) 8 pb.1.toNat ∧
    VecEAt R d (at' a 24) cl.weights ∧ WordAt d (at' a 24) 8 wb.2 ∧
    WordAt d (at' a 32) 8 wb.1.toNat ∧ F192At R d (at' a 48) cl.value ∧ cl.mu.length = 16 ∧
    SliceAt 24 8 (F192At R) d (at' a 72).toNat cl.mu

/-- The claim's blocks: none for an empty capacity. -/
def claimBlocks (pb wb : BitVec 64 × Nat) : List Region :=
  (if pb.2 = 0 then [] else [vecBlock pb]) ++ (if wb.2 = 0 then [] else [vecBlock wb])

/-- **`prover::Scratch` at `a`**, 48 bytes: `table` and `pads`, each a `Vec<u64>` (capacity, buffer,
length) whose buffer is the block `tb` (`pb`) of `8` bytes a word. Their contents are dead between
two layers (each pass writes what the next reads), so the layout states none. -/
def ScratchAt (d : DataMem) (a : BitVec 64) (tb pb : BitVec 64 × Nat) : Prop :=
  WordAt d a 8 tb.2 ∧ WordAt d (a + 8#64) 8 tb.1.toNat ∧ WordAt d (a + 16#64) 8 tb.2 ∧
    WordAt d (a + 24#64) 8 pb.2 ∧ WordAt d (a + 32#64) 8 pb.1.toNat ∧
    WordAt d (a + 40#64) 8 pb.2 ∧ 0 < tb.2 ∧ 0 < pb.2

/-- The scratch's two blocks. -/
def scratchBlocks (tb pb : BitVec 64 × Nat) : List Region := [(tb.1, 8 * tb.2), (pb.1, 8 * pb.2)]

/-! ## A transcript call's effect -/

/-- A byte of one of the lines `lines`. -/
def LineByte (X : Disp) (lines : Nat → BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

/-- **The common precondition of a call that runs the transcript and dispatches**, with `N` bytes
of stack: the runtime's; the direction flag clear, RSP `8` modulo `16`; the transcript at `ps`, the
round constants; the regions `rs` the call touches (its arguments and their blocks) data memory, not
wrapping, pairwise apart, and none of their bytes the stack's, the round constants', the
transcript's or its blocks', the runtime's or a GOT slot's; the transcript and its blocks off the
stack and the round constants; the round constants and the transcript not wrapping, off the stack,
none of the runtime's; the dispatch's shared memory (which holds the pool's state between two
dispatches, as `eq_table`'s and `slot_weights`' contracts take it), none of it on
the stack, in the round constants, the transcript, its blocks or the arguments. -/
def TCallPre (rt : Runtime) (N : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (ps : BitVec 64) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap)
    (rs : List Region) (m : MachineData) : Prop :=
  RtPre rt N σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    ProverStateAt σ m.dmem ps sp pf os h ∧ RcAt m.dmem ∧
    (∀ r ∈ rs, NoWrap r.1 r.2 ∧ Mapped m.dmem r.1 r.2) ∧
    rs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    (∀ p, InRegions rs p → ¬scratchRet m N p ∧ ¬InRange rcAddr rcSize p ∧ ¬InRange ps psSize p ∧
      ¬InRegions h.blocks p ∧ ¬σ.own p ∧ GotApart p 1) ∧
    (∀ p, InRange ps psSize p ∨ InRegions h.blocks p → ¬scratchRet m N p ∧
      ¬InRange rcAddr rcSize p) ∧
    NoWrap rcAddr rcSize ∧ NoWrap ps psSize ∧
    (∀ p, InRange rcAddr rcSize p ∨ InRange ps psSize p → ¬scratchRet m N p ∧ ¬σ.own p) ∧
    GotApart ps psSize ∧ DispAt X σ lines m.dmem ∧
    (∀ q, scratchRet m N q ∨ InRange rcAddr rcSize q ∨ InRange ps psSize q ∨ InRegions rs q ∨
      InRegions h.blocks q → ¬X.Shared lines m.dmem q)

/-- What a call may hand out (`TCallPost`): the runtime's memory, unmapped memory, the proof's old
block, the old lines and the blocks `F` the call took. -/
def Gv (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat) (h : PsHeap) (F : List Region)
    (m : MachineData) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.proof.block 1) p ∨ LineByte X lines p ∨
    InRegions F p

/-- **The common postcondition**, the transcript's sponge and proof now `sp'`, `pf'`: memory
changed only in `W` (the call's own results), the transcript and its proof's block, the dispatches'
bytes, the runtime's memory, the stack and where it was unmapped; the runtime owning only what it
may hand out (`Gv`); the transcript with its proof's new block `pv`, from `Gv`; the live blocks of
positive size kept but the proof's, the old lines' and `F`'s; the dispatch's shared memory with new
lines from `Gv`, none of the transcript's; the workers' array unchanged; the handed-out blocks `nb`
live, of positive size, from `Gv`, data memory, none of the runtime's, of the shared bytes or of the
transcript's; the direction flag clear. -/
def TCallPost (rt : Runtime) (N : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (ps : BitVec 64) (os : List (List UInt8)) (h : PsHeap) (W : BitVec 64 → Prop)
    (F nb : List Region) (sp' : Sponge) (pf' : List UInt8) (σ' : RtState) (m m' : MachineData) :
    Prop :=
  RtPostRel rt N σ σ' (fun p ↦ W p ∨ InRange ps psSize p ∨ InRegions (h.proof.block 1) p ∨
      X.W lines m.dmem p ∨ InRegions F p)
      (fun p ↦ InRegions (h.proof.block 1) p ∨ LineByte X lines p ∨ InRegions F p) m m' ∧ m'.df = false ∧
    (∀ p, σ'.own p → Gv σ X lines h F m p) ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∉ h.proof.block 1 → (∀ i < X.T, b ≠ lineBlock (lines i)) →
      b ∉ F → b ∈ σ'.live) ∧
    (2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → m'.dmem.get? q = m.dmem.get? q) ∧
    ∃ pv, ProverStateAt σ' m'.dmem ps sp' pf' os { h with proof := pv } ∧
      (∀ p, InRegions (pv.block 1) p → Gv σ X lines h F m p) ∧
      ∃ lines', DispAt X σ' lines' m'.dmem ∧
        (∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
          Gv σ X lines h F m p) ∧
        (∀ q, InRange ps psSize q ∨ InRegions ({ h with proof := pv } : PsHeap).blocks q →
          ¬X.Shared lines' m'.dmem q) ∧
        ∀ b ∈ nb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ p, InRange b.1 b.2 p →
          Gv σ X lines h F m p ∧ ¬σ'.own p ∧ (m'.dmem.get? p).isSome ∧
            ¬X.Shared lines' m'.dmem p ∧ ¬InRange ps psSize p ∧
            ¬InRegions ({ h with proof := pv } : PsHeap).blocks p

/-! ## `prove_layer` -/

/-- **`prove_layer(out, ps, witness, scratch, step, claim)`'s precondition** (RDI, RSI, RDX, RCX,
R8, R9), with `N` bytes of stack: `TCallPre` on the regions it touches (the result's 456 bytes,
the scratch's 48 and its blocks, the claim's 456 and its blocks); the witness `w` in read bytes
`Rd` (none touched, none shared); `step` below `depth`; the claim's blocks and the scratch's live. -/
def ProveLayerPre (rt : Runtime) (N : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (Rd : BitVec 64 → Prop)
    (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) (cl : KeccakClaim) (pb wb tb pdb : BitVec 64 × Nat)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m : MachineData) :
    Prop :=
  let rs := (reg m .rdi, 456) :: (reg m .rcx, 48) :: (reg m .r9, 456) ::
    scratchBlocks tb pdb ++ claimBlocks pb wb
  TCallPre rt N σ X lines (reg m .rsi) sp pf os h rs m ∧
    WitnessMAt Rd m.dmem (reg m .rdx) w ∧
    (∀ p, Rd p → ¬σ.own p ∧ ¬scratchRet m N p ∧ ¬InRegions rs p ∧ ¬InRange (reg m .rsi) psSize p ∧
      ¬InRegions h.blocks p ∧ ¬X.Shared lines m.dmem p ∧ GotApart p 1) ∧
    (reg m .r8).toNat < w.shape.depth ∧ Mapped m.dmem (reg m .rdi) 456 ∧
    ScratchAt m.dmem (reg m .rcx) tb pdb ∧ ClaimAt (fun _ ↦ True) m.dmem (reg m .r9) pb wb cl ∧
    ∀ b ∈ scratchBlocks tb pdb ++ claimBlocks pb wb, b ∈ σ.live

/-- **`prove_layer`'s postcondition**: `drive` of the model's layer `pl w step claim` returns the
next claim `cl'` and the transcript `sp'`, `pf'`; the next claim at RDI, in its 456 bytes and its
blocks, which `TCallPost` hands out, apart; the result's 456 bytes and the scratch's blocks
written. -/
def ProveLayerPost (rt : Runtime) (N : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim)
    (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) (cl : KeccakClaim) (tb pdb : BitVec 64 × Nat)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m m' : MachineData) :
    Prop :=
  ∃ (cl' : KeccakClaim) (sp' : Sponge) (pf' : List UInt8) (σ' : RtState)
    (pb' wb' : BitVec 64 × Nat), drive (pl w (reg m .r8).toNat cl) sp pf = some (cl', sp', pf') ∧
    ClaimAt (fun p ↦ InRange (reg m .rdi) 456 p ∨ InRegions (claimBlocks pb' wb') p) m'.dmem
      (reg m .rdi) pb' wb' cl' ∧
    (claimBlocks pb' wb').Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    TCallPost rt N σ X lines (reg m .rsi) os h
      (fun p ↦ InRange (reg m .rdi) 456 p ∨ InRegions (scratchBlocks tb pdb) p) []
      (claimBlocks pb' wb') sp' pf' σ' m m'

end

/-- **`prove_layer`'s contract**, with `N` bytes of stack, for the model's layer prover `pl`. -/
def ProveLayerSpec [Host] (rt : Runtime) (N : Nat) (X : Disp)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim) :
    Prop :=
  ∀ σ lines Rd w cl pb wb tb pdb sp pf os h, SpecOrStop (Kraken.label! proveLayerSym)
    (ProveLayerPre rt N σ X lines Rd w cl pb wb tb pdb sp pf os h)
    (ProveLayerPost rt N σ X lines pl w cl tb pdb sp pf os h)

section
variable [Kraken.Labels]

/-! ## `open` -/

/-- The stack word `k` words above the return address. -/
def stackWord (m : MachineData) (k : Nat) : BitVec 64 → Prop :=
  fun v ↦ WordAt m.dmem (rspOf m + BitVec.ofNat 64 (8 * k)) 8 v.toNat

/-- `open`'s moved arguments: `eq` (a `Vec<F192>`, block `eb`) and the `AtInstance` (72 bytes:
`sums`, `committed_weights`, `block_weights`, blocks `sb`, `cb`, `bb`). -/
structure OpenMoved where
  eq : Array E
  ai : ProverAsm.Model.KeccakGkr.AtInstance
  eb : BitVec 64 × Nat
  sb : BitVec 64 × Nat
  cb : BitVec 64 × Nat
  bb : BitVec 64 × Nat

/-- The blocks `open` takes over and frees. -/
def OpenMoved.taken (a : OpenMoved) : List Region :=
  [vecBlock a.eb, pairBlock a.sb, vecBlock a.cb, vecBlock a.bb]

/-- **`open(out, ps, n_log, depth, committed, len, &claim, &eq, &at_instance)`'s precondition**
(RDI, RSI, RDX, RCX, R8, R9, then the stack words at `+8`, `+16`, `+24`): `TCallPre` on the
regions it touches (the result's 48 bytes, the claim's 456 and its blocks, `eq`'s 24 and the
`AtInstance`'s 72, the taken blocks); the shape `sh`; `committed` in read bytes `Rd`; the claim,
`eq` and the `AtInstance` (each `Vec` owning its live block of positive capacity). -/
def OpenKPre (rt : Runtime) (N : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (Rd : BitVec 64 → Prop) (sh : ProverAsm.Model.KeccakGkr.Shape) (committed : Array K)
    (cl : KeccakClaim) (pb wb : BitVec 64 × Nat) (a : OpenMoved) (ca ea ia : BitVec 64)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m : MachineData) :
    Prop :=
  let rs := (reg m .rdi, 48) :: (ca, 456) :: (ea, 24) :: (ia, 72) :: claimBlocks pb wb ++ a.taken
  TCallPre rt N σ X lines (reg m .rsi) sp pf os h rs m ∧
    stackWord m 1 ca ∧ stackWord m 2 ea ∧ stackWord m 3 ia ∧
    (reg m .rdx).toNat = sh.nLog ∧ (reg m .rcx).toNat = sh.depth ∧
    (reg m .r9).toNat = committed.size ∧
    SliceAt 8 8 (KAt Rd) m.dmem (reg m .r8).toNat committed.toList ∧
    (∀ p, Rd p → ¬σ.own p ∧ ¬scratchRet m N p ∧ ¬InRegions rs p ∧ ¬InRange (reg m .rsi) psSize p ∧
      ¬InRegions h.blocks p ∧ ¬X.Shared lines m.dmem p ∧ GotApart p 1) ∧
    Mapped m.dmem (reg m .rdi) 48 ∧ ClaimAt (fun _ ↦ True) m.dmem ca pb wb cl ∧
    VecEAt (fun _ ↦ True) m.dmem ea a.eq.toList ∧ WordAt m.dmem ea 8 a.eb.2 ∧
    WordAt m.dmem (ea + 8#64) 8 a.eb.1.toNat ∧
    PairVecEAt (fun _ ↦ True) m.dmem ia a.ai.sums.toList ∧ WordAt m.dmem ia 8 a.sb.2 ∧
    WordAt m.dmem (ia + 8#64) 8 a.sb.1.toNat ∧
    VecEAt (fun _ ↦ True) m.dmem (at' ia 24) a.ai.committedWeights.toList ∧
    WordAt m.dmem (at' ia 24) 8 a.cb.2 ∧ WordAt m.dmem (at' ia 32) 8 a.cb.1.toNat ∧
    VecEAt (fun _ ↦ True) m.dmem (at' ia 48) a.ai.blockWeights.toList ∧
    WordAt m.dmem (at' ia 48) 8 a.bb.2 ∧ WordAt m.dmem (at' ia 56) 8 a.bb.1.toNat ∧
    (∀ b ∈ [a.eb, a.sb, a.cb, a.bb], 0 < b.2) ∧
    ∀ b ∈ claimBlocks pb wb ++ a.taken, b ∈ σ.live

/-- **`open`'s postcondition**: `drive` of the model's `open` returns the opening `o` and the
transcript `sp'`, `pf'`; the opening at RDI, in its 48 bytes and its two blocks (`ob`, `sb`), which
`TCallPost` hands out; the result's 48 bytes written, the moved blocks taken. -/
def OpenKPost (rt : Runtime) (N : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (sh : ProverAsm.Model.KeccakGkr.Shape) (committed : Array K) (cl : KeccakClaim) (a : OpenMoved)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m m' : MachineData) :
    Prop :=
  ∃ (o : ProverAsm.Model.KeccakGkr.Opening) (sp' : Sponge) (pf' : List UInt8) (σ' : RtState) (ob sb : BitVec 64 × Nat),
    drive (ProverAsm.Model.KeccakGkr.«open» sh committed cl a.eq a.ai) sp pf = some (o, sp', pf') ∧
    KeccakOpeningAt (fun p ↦ InRange (reg m .rdi) 48 p ∨ InRegions (claimBlocks ob sb) p)
      m'.dmem (reg m .rdi) o.point o.slices ∧
    WordAt m'.dmem (reg m .rdi) 8 ob.2 ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 ob.1.toNat ∧
    WordAt m'.dmem (at' (reg m .rdi) 24) 8 sb.2 ∧
    WordAt m'.dmem (at' (reg m .rdi) 32) 8 sb.1.toNat ∧
    TCallPost rt N σ X lines (reg m .rsi) os h (fun p ↦ InRange (reg m .rdi) 48 p) a.taken
      (claimBlocks ob sb) sp' pf' σ' m m'

end

/-- **`open`'s contract**, with `N` bytes of stack. -/
def OpenKSpec [Host] (rt : Runtime) (N : Nat) (X : Disp) : Prop :=
  ∀ σ lines Rd sh committed cl pb wb a ca ea ia sp pf os h, SpecOrStop (Kraken.label! openSym)
    (OpenKPre rt N σ X lines Rd sh committed cl pb wb a ca ea ia sp pf os h)
    (OpenKPost rt N σ X lines sh committed cl a sp pf os h)

/-! ## A disabled span's drop -/

/-- **`drop_glue::<EnteredSpan>(span)`** (RDI) of a disabled span (its `inner` the `None` tag
`2`): it returns, writing only its scratch stack (five pushes). -/
def SpanDropSpec [Host] (rt : Runtime) (N : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! spanDropSym)
    (fun m ↦ RtPre rt N σ m ∧ m.df = false ∧ WordAt m.dmem (reg m .rdi) 8 2)
    (fun m m' ↦ RtPost rt N σ σ (fun _ ↦ False) m m' ∧ m'.df = false)

end

end ProverX64V3Clmul.KeccakGkr.Prove
