module

public import Bridge.ProverAsm.Statement.Stages
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Transcript.Spec
public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Model.KeccakGkr.Open.Reduction
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Contract
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract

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
  blocks, and the runtime's memory; the round constants; the pool between two dispatches, the
  dispatch's shared memory (`FillTab.DispAt`, parameters `X`) apart from the stack, the objects and
  the read bytes; the constants `fill_eq_doubling`, `slot_weights` and `step_sums` (its permutation
  table and `fold_group`'s masks) read, read bytes; the stack for
  `eq_table`'s and `slot_weights`' dispatches (`Sc` for the dispatch's callees);
- `ProvePost`: the opening at RDI and the transcript after `drive` of the model's script, memory
  changed only in the opening, the transcript and its proof's block, the dispatches' bytes, the
  runtime's memory, the stack and where it was unmapped; the runtime owning only what it owned, what
  was unmapped, the proof's old block and the old scratch lines; the live blocks of positive size
  kept but those; the dispatch's shared memory again, its new lines from what the runtime may own;
- `ProveSpec`: the contract, a `SpecOrStop` (the function panics on a bad shape or a failed
  allocation, which are stop entries).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap Region InRegions Disjoint psSize
  RcAt rcAddr rcSize)
open ProverAsm.Model.KeccakGkr (OutputClaim Opening)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (KeccakClaim)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)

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

/-- `prove`'s reduction table's label. -/
def redLabel : Label := ".LCPI220_0"

/-- `step_sums`' permutation table (`STEP`, `512` bytes): qword `q` is `stepOf q`. -/
def permLabel : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.67"

/-- The permutation table's value, little-endian: `stepOf q` at qword `q`. -/
def permValue : Nat :=
  ((List.range 64).map fun q ↦ ProverAsm.Model.KeccakGkr.stepOf q * 2 ^ (64 * q)).sum

/-- A constant of `n` bytes the function's callees read, holding `v`: read bytes (`Rd`), not
wrapping around. -/
def ConstAt (Rd : BitVec 64 → Prop) (d : DataMem) (l : Label) (n v : Nat) : Prop :=
  ProverAsm.Runtime.WordAt d (ProverAsm.Runtime.addrOf l) n v ∧ NoWrap (ProverAsm.Runtime.addrOf l) n ∧
    ∀ i < n, Rd (ProverAsm.Runtime.addrOf l + BitVec.ofNat 64 i)

/-- **A dispatch's vtable** at the label `l`: its `call` slot (offset `40`) the trampoline `tramp`,
its `48` bytes read bytes (`Rd`, so no write of the run reaches them) that do not wrap around. -/
def ProveVt (Rd : BitVec 64 → Prop) (d : DataMem) (l tramp : Label) : Prop :=
  ProverAsm.Runtime.VtableSlotAt d (ProverAsm.Runtime.addrOf l) 40 (Kraken.label! tramp) ∧
    NoWrap (ProverAsm.Runtime.addrOf l) 48 ∧
    ∀ i < 48, Rd (ProverAsm.Runtime.addrOf l + BitVec.ofNat 64 i)

/-- The trampoline: the `call` of `map_collect`'s `for_each` closure for `step_sums`' `BitFold`s. -/
def foldsTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit_fold7BitFoldNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKj2_Es_0E0E0B1Y_"

/-- The closure's vtable (`787`). -/
def foldsVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.16"

/-- The trampoline: the `call` of `chunks_mut`'s `for_each` closure for `step_sums`' sums. -/
def sumsTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j2_Kj1_NCINvB4_10chunks_mutB13_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKB25_Es0_0E0E0E0B2H_"

/-- The sums closure's vtable (`1054`). -/
def sumsVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.18"

/-- `drain_into_slots`' claim closure for `AtInstance::value`: the vtable `.Lanon…12`'s `call`. -/
def vTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvMs_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4openNtB31_10AtInstance5value0NCB2W_s_0NCB2W_s0_0E0RB2U_NCB2y_s_0B4h_E0Es_0B33_"

/-- `AtInstance::value`'s closure's vtable. -/
def vVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.12"

/-- **`Witness::prove`'s precondition**: the model's witness `w`, `committed`, `output`, the
transcript's sponge `sp`, proof `pf` and openings `os` in the heap `h`; `Rd` holds the bytes the
function only reads; the dispatch's parameters `X`, its workers' scratches `lines`, `Sc` bytes of
stack for the dispatch's callees. -/
structure ProvePre (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp) (Sc : Nat)
    (lines : Nat → BitVec 64 × Nat) (Rd : BitVec 64 → Prop)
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
  /-- The output claim's `block_weights`, one per slot and bit of the committed block:
  `64 · 2^slot_log` of them. The caller's producer `keccak_output_claim`
  (`lean_vm_core/src/cpu/mod.rs`) gives `input_weights`, `64 (QKECCAK_SLOTS + QKECCAK_SPARE)` long
  (`verifier/src/keccak.rs`, `layout.rs`), that is `64 · 2^log2_ceil(25 · 24 / KECCAK_DEPTH)`, at
  the shape of depth `KECCAK_DEPTH` it proves (`log2Ceil_slots_keccakDepth`). -/
  bws : output.blockWeights.size = 64 * 2 ^ LeanVM.log2Ceil (25 * (24 / w.shape.depth))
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
  /-- With two threads or more, the pool between two dispatches. -/
  pool : 2 ≤ X.T → ∃ p wp, PoolAt p wp X.T m.dmem
  /-- The dispatch's shared memory, none of it on the stack, in the opening, the round constants,
  the transcript and its blocks, or a read byte; the read bytes no GOT slot's. -/
  disp : DispAt X σ lines m.dmem
  stackX : ∀ q, scratchRet m (S + proveFrame) q → ¬ X.Shared lines m.dmem q
  /-- With two threads or more, the pool's threads ready for a dispatch. -/
  there : 2 ≤ X.T → X.There σ lines m.dmem
  objX : ∀ q, InRange (reg m .rdi) 48 q ∨ InRange rcAddr rcSize q ∨ InRange (reg m .rdx) psSize q ∨
    InRegions h.blocks q → ¬ X.Shared lines m.dmem q
  rdX : ∀ q, Rd q → ¬ X.Shared lines m.dmem q ∧ GotApart q 1
  /-- `fill_eq_doubling`'s constants and `slot_weights`' reduction table. -/
  one : ConstAt Rd m.dmem oneConst 16 1
  s32 : ConstAt Rd m.dmem spill32 32 spill32Word ∧
    (ProverAsm.Runtime.addrOf spill32).toNat % 32 = 0
  s16 : ConstAt Rd m.dmem spill16 16 spillWord ∧
    (ProverAsm.Runtime.addrOf spill16).toNat % 16 = 0
  table : ConstAt Rd m.dmem SlotWeights.tableLabel 16 spillWord ∧
    (ProverAsm.Runtime.addrOf SlotWeights.tableLabel).toNat % 16 = 0
  /-- The callees' stack: `slot_weights`' frame and `eq_table`'s dispatch on the instance's
  variables (the most any callee takes), `Sc` for the dispatch's callees. -/
  eqStack : SlotWeights.frameBytes + Mle.EqTab.frameSize + Mle.FillTab.stackFor w.shape.nLog Sc ≤ S
  hSc : 160 ≤ Sc
  /-- `eq_table`'s variables: the instance's, below `59`. -/
  nLog59 : w.shape.nLog < 59
  /-- `prove`'s own reduction table (`add_scalar`'s and the segment's products), as
  `slot_weights`'. -/
  t220 : ConstAt Rd m.dmem redLabel 16 spillWord ∧
    (ProverAsm.Runtime.addrOf redLabel).toNat % 16 = 0
  /-- `step_sums`' permutation table, which the sums trampoline reads. -/
  perm : ConstAt Rd m.dmem permLabel 512 permValue
  /-- `fold_group::<N>`'s nibble masks, the byte `15` each. -/
  masks : ∀ N ∈ FoldGroup.chunkCounts, ConstAt Rd m.dmem (FoldGroup.maskLabel N) 1 15
  /-- The dispatches' vtables: the `BitFold`s' (`foldsVt`, its `call` slot `foldsTramp`), the
  sums' (`sumsVt`, `sumsTramp`) and `AtInstance::value`'s (`vVt`, `vTramp`), read bytes.
  Satisfiable, all in one memory: `proveVt_sat` (`Mid/DispKitSitesSat`). -/
  vt : ProveVt Rd m.dmem foldsVt foldsTramp
  vtS : ProveVt Rd m.dmem sumsVt sumsTramp
  vtV : ProveVt Rd m.dmem vVt vTramp

omit [Kraken.Labels] in
/-- At the caller's depth `KECCAK_DEPTH = 12`, `slot_log` is `6`: `QKECCAK_SLOTS + QKECCAK_SPARE =
50 + 14 = 2^6`, so `ProvePre.bws` asks for the `4096` weights `input_weights` returns. -/
theorem log2Ceil_slots_keccakDepth :
    64 * 2 ^ LeanVM.log2Ceil (25 * (24 / 12)) = 64 * (50 + 14) := by
  have h49 : Nat.log2 49 = 5 := (Nat.log2_eq_iff (by decide)).2 ⟨by decide, by decide⟩
  have h6 : LeanVM.log2Ceil (25 * (24 / 12)) = 6 := by
    show (if 49 = 0 then 0 else Nat.log2 49 + 1) = 6
    simp [h49]
  rw [h6]
  rfl

/-- **`Witness::prove`'s postcondition**: `drive` of the model's script, with the layer prover
`pl`, returns the opening `o` and the transcript `sp'`, `pf'`; the opening at RDI, the transcript at
RDX; memory changed only in the opening, the transcript and its proof's block, the bytes the
dispatches may write (`X.W lines`: the pool's memory, `IN_TASK`, the workers' old scratch lines),
the runtime's memory, the stack and where it was unmapped (`RtPost`'s `G` names the written
bytes); the runtime owning only what it owned, what was unmapped, the proof's old block and the old
lines, so none of the opening, the transcript or the pool's memory; the live blocks of positive
size kept but the proof's and the old lines; the dispatch's shared memory with new lines `lines'`
from the runtime's memory, unmapped memory, the old lines and the proof's old block. -/
def ProvePost (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim)
    (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) (committed : Array K) (output : OutputClaim)
    (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (h : PsHeap) (m m' : MachineData) :
    Prop :=
  let oldLine : BitVec 64 → Prop := fun p ↦
    ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p
  ∃ o sp' pf', drive (w.prove pl committed output) sp pf = some (o, sp', pf') ∧
    ∃ σ' pv, RtPostRel rt (S + proveFrame) σ σ' (fun p ↦ InRange (reg m .rdi) 48 p ∨
        InRange (reg m .rdx) psSize p ∨ InRegions (h.proof.block 1) p ∨ X.W lines m.dmem p)
        (fun p ↦ InRegions (h.proof.block 1) p ∨ oldLine p) m m' ∧
      m'.df = false ∧
      (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.proof.block 1) p ∨
        oldLine p) ∧
      ProverStateAt σ' m'.dmem (reg m .rdx) sp' pf' os { h with proof := pv } ∧
      KeccakOpeningAt (fun p ↦ σ'.own p → False) m'.dmem (reg m .rdi) o.point o.slices ∧
      (∀ b ∈ σ.live, 0 < b.2 → b ∉ h.proof.block 1 → (∀ i < X.T, b ≠ lineBlock (lines i)) →
        b ∈ σ'.live) ∧
      ∃ lines', DispAt X σ' lines' m'.dmem ∧ ∀ i < X.T, ∀ p,
        InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
          σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.proof.block 1) p ∨ oldLine p

end

/-- `Witness::prove`'s symbol in the pinned assembly. -/
def proveSym : Label := "_RNvMs_CsgcXrHLfkoV6_21keccak_gkr_x86v3clmulNtNtB4_7witness7Witness5prove"

/-- **`Witness::prove`'s contract**, for the layer prover `pl` that `prove_layer` realizes. -/
def ProveSpec [Host] (rt : Runtime) (S : Nat) (X : Disp) (Sc : Nat)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim) :
    Prop :=
  ∀ σ lines Rd w committed output sp pf os h, SpecOrStop (Kraken.label! proveSym)
    (ProvePre rt S σ X Sc lines Rd w committed output sp pf os h)
    (ProvePost rt S σ X lines pl w committed output sp pf os h)

end

end ProverX64V3Clmul.KeccakGkr.Prove
