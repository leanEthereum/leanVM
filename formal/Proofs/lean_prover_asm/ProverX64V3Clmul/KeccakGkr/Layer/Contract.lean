module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverAsm.Model.KeccakGkr.Callees.Model
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `prove_layer`'s contract (x86-64)

`keccak_gkr::prover::prove_layer(ps, witness, scratch, step, claim) -> Claim`
(`crates/prover/keccak_gkr/src/prover.rs`) on the pinned `x86v3clmul` tier, ingested as
`ProverX64V3Clmul.KeccakGkr.ProverProveLayer` (28 parts). rustc returns the `Claim` through RDI and
passes `ps` (RSI), `witness` (RDX), `scratch` (RCX), `step` (R8) and `&claim` (R9).

The function makes the moves of the words-level model `Callees.proveLayerW` (the product
polynomial sent, `s` drawn, the rounds over the packs and segments, the position rounds, `t`, `β`)
on the `ProverState`'s sponge and proof, and returns the model's next claim. `play` runs a script of
sends and samples on a sponge: a send is `observed` and the scalar's 24 bytes appended to the
proof (`add_scalar`), a sample is `sampled` (the inlined `sample`). This is a package contract
(untrusted): its consumer is the Keccak GKR stage (`Stage.Spec.LayerEnds`, through
`Callees.proveLayerW`).

Layouts, from the pinned assembly:

- `Claim` (456 bytes): `point` a `Vec<F192>` at `0`, `weights` a `Vec<F192>` at `24` (its drop glue
  frees the buffers at `8` and `32`), `value` at `48`, `mu` (`[F192; 16]`) at `72` (the return
  writes `value` at `48` and copies `mu`'s 384 bytes to `72`).
- `Witness`: `shape.n_log` at `64`, `shape.depth` at `72`, `written` at `80`; the blocks through
  `Witness::layer` (`Skip.LayerSpec`), its invariant `WitInv` on its bytes `WitFp`.
- `Scratch`: `table` a `Vec<u64>` at `0`, `pads` a `Vec<u64>` at `24` (`pads` read at `32`, `40`).

The function dispatches on the thread pool four times (`pack_products_buckets`, `skip_sums`,
`Layer::tables`, `Round::pass`'s folds), so memory changes as `Commit.X64.DispatchMem` allows,
besides its arguments. It may stop (`SpecOrStop`): bounds checks, a failed allocation,
`PowerField::new`'s `expect`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.KeccakGkr.Layer (LayerWitness)
open ProverAsm.Model.KeccakGkr.Callees (WRow proveLayerW)

@[expose] public section

/-- `prove_layer`'s label in the pinned prover. -/
def proveLayerLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover11prove_layer"

/-- Bytes of a `Claim`, and the offsets of its fields. -/
abbrev claimBytes : Nat := 456
abbrev claimWeights : Nat := 24
abbrev claimValue : Nat := 48
abbrev claimMu : Nat := 72

/-- `PACK`: the instance weights of a claim. -/
abbrev packSize : Nat := 16

/-- Words of a table row in the power basis: three per bit position (`ROW`). -/
abbrev rowWords : Nat := 3 * keccakBits

/-- **A script of sends and samples, played on a sponge**: its result, the sponge after, and the
scalars it sent, in order; `none` for a script that grinds, commits or queries. -/
def play {α : Type} : Script α → Sponge → Option (α × Sponge × List E)
  | .ret a, sp => some (a, sp, [])
  | .send x k, sp => (play k (ProverAsm.Statement.Transcript.observed sp x)).map fun r ↦ (r.1, r.2.1, x :: r.2.2)
  | .sample k, sp => play (k (ProverAsm.Statement.Transcript.sampled sp).1) (ProverAsm.Statement.Transcript.sampled sp).2
  | .grind _, _ => none
  | .commit _ _, _ => none
  | .query _, _ => none

/-- The elements `xs` from `a`, 24 bytes each, not wrapping around. -/
def EsAt (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  NoWrap a (24 * xs.length) ∧ BytesAt d a (xs.flatMap E.toBytes)

/-- A `Claim` at `a`, its point's buffer at `pp` and its weights' at `wp`. -/
def ClaimAt (d : DataMem) (a pp wp : BitVec 64) (c : KeccakClaim) : Prop :=
  VecAt d a pp c.point.length ∧ EsAt d pp c.point ∧
    VecAt d (off a claimWeights) wp c.weights.length ∧ EsAt d wp c.weights ∧
    BytesAt d (off a claimValue) c.value.toBytes ∧ c.mu.length = packSize ∧
    EsAt d (off a claimMu) c.mu

/-- The scratch's padding rows: `pads` a `Vec<u64>` at `24` of `rows` rows of `rowWords` words in
the buffer at `pp`, row `r` word `i` holding `pads[r] i`. -/
def PadsAt (d : DataMem) (sc pp : BitVec 64) (pads : Array WRow) : Prop :=
  VecAt d (off sc 24) pp (rowWords * pads.size) ∧ NoWrap pp (8 * rowWords * pads.size) ∧
    ∀ r < pads.size, ∀ i < rowWords,
      WordAt d (off pp (8 * (rowWords * r + i))) 8 ((pads.getD r fun _ ↦ 0) i % 2 ^ 64)

/-- The witness's words `prove_layer` reads, and its blocks: the shape at `64` and `72`, `written`
at `80`, `Witness::layer`'s contract with the blocks of `W` (`Skip.LayerSpec`), its invariant
`WitInv`, which reads only its bytes `WitFp`. -/
def WitnessOk [Host] (S : Nat) (wit : BitVec 64) (WitInv : DataMem → Prop) (WitFp : BitVec 64 → Prop)
    (W : LayerWitness) (d : DataMem) : Prop :=
  UsizeAt d (off wit 64) W.shape.nLog ∧ UsizeAt d (off wit 72) W.shape.depth ∧
    UsizeAt d (off wit 80) W.written ∧ WitInv d ∧ Skip.WitFrame WitInv WitFp ∧
    (∀ i < 88, WitFp (off wit i)) ∧
    Skip.LayerSpec S wit WitInv WitFp W.written fun r g i ↦ BitVec.ofNat 64 (W.layer r g i)

/-- The claims `prove_layer` takes: a point of `n_log - 3` coordinates (a pack index, then a
segment index, `LayerEnds`'), a weight per bit position, `PACK` instance weights. -/
def ClaimOk (W : LayerWitness) (c : KeccakClaim) : Prop :=
  c.point.length = W.shape.nLog - 3 ∧ c.weights.length = keccakBits ∧ c.mu.length = packSize

/-- The arguments of a call: the `ProverState` at `ps` (its proof's buffer `buf` of `cap0` bytes),
the witness at `wit`, the scratch at `sc` (its table's buffer `tb` of `tbBytes` bytes, its pads'
`pp`), the claim at `ca` (its buffers `cpp`, `cwp`), the result's 456 bytes at `out`. -/
structure Args where
  ps : BitVec 64
  buf : BitVec 64
  cap0 : Nat
  wit : BitVec 64
  sc : BitVec 64
  tb : BitVec 64
  tbBytes : Nat
  pp : BitVec 64
  ca : BitVec 64
  cpp : BitVec 64
  cwp : BitVec 64
  out : BitVec 64

/-- The regions a call writes: the `ProverState`, the proof's buffer, the scratch's two buffers, the
result. -/
def Args.writes (a : Args) (nPads : Nat) : List (BitVec 64 × Nat) :=
  [(a.ps, 288), (a.buf, a.cap0), (a.tb, a.tbBytes), (a.pp, 8 * rowWords * nPads), (a.out, claimBytes)]

/-- The regions a call reads and does not write: the scratch's and the claim's headers, the
claim's buffers. -/
def Args.reads (a : Args) (c : KeccakClaim) : List (BitVec 64 × Nat) :=
  [(a.sc, 48), (a.ca, claimBytes), (a.cpp, 24 * c.point.length), (a.cwp, 24 * c.weights.length)]

/-- **`prove_layer`'s precondition**, with `S` bytes of stack and `Sw` for `Witness::layer`: the
runtime's precondition, the pool ready (`T` threads, the scratches `sc`), the direction flag clear; the arguments in
their registers; a `ProverState` holding `sponge` (no grind's challenge waiting) and `proof`, in
the live block `(buf, cap0)`; the witness (`WitnessOk`), the scratch's table buffer and its padding
rows `pads`, the claim `c` (`ClaimOk`); the regions apart, off the stack, none of the runtime's,
none in the witness's bytes or `tls`. -/
def LayerPre [Host] (rt : Runtime) (S Sw : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (tls : BitVec 64 → Prop) (a : Args) (sponge : Sponge) (proof : List UInt8) (WitInv : DataMem → Prop)
    (WitFp : BitVec 64 → Prop) (W : LayerWitness) (pads : Array WRow) (step : Nat) (c : KeccakClaim)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ m.df = false ∧
    reg m .rdi = a.out ∧ reg m .rsi = a.ps ∧ reg m .rdx = a.wit ∧ reg m .rcx = a.sc ∧
    reg m .r8 = BitVec.ofNat 64 step ∧ reg m .r9 = a.ca ∧
    ProverAsm.Statement.Transcript.X64.StateAt m.dmem a.ps sponge ∧ sponge.ground = none ∧
    ProofBytesAt m.dmem a.ps a.buf proof ∧ (a.buf, a.cap0) ∈ σ.live ∧ proof.length ≤ a.cap0 ∧
    WitnessOk Sw a.wit WitInv WitFp W m.dmem ∧
    VecAt m.dmem a.sc a.tb (a.tbBytes / 8) ∧ PadsAt m.dmem a.sc a.pp pads ∧
    ClaimAt m.dmem a.ca a.cpp a.cwp c ∧ ClaimOk W c ∧
    let rs := a.writes pads.size ++ a.reads c
    Regions σ m S rs ∧ ∀ p, (tls p ∨ WitFp p) → ¬ InRegions rs p

/-- **`prove_layer`'s postcondition**: `proveLayerW` played on the sponge returns the claim `c'`,
sending `sent`; the `ProverState` holds the sponge after, the proof `proof` then `sent`'s bytes, its
buffer the old one or a fresh one; the result is `c'`, its two buffers fresh; the scratch's padding
rows some rows of the same count; memory changes only in the writes and what code that dispatches
may write, RSP as at the start. -/
def LayerPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : Args) (sponge : Sponge) (proof : List UInt8) (W : LayerWitness)
    (pads : Array WRow) (step : Nat) (c : KeccakClaim) (m m' : MachineData) : Prop :=
  ∃ c' sponge' sent, play (proveLayerW W pads step c) sponge = some (c', sponge', sent) ∧
  ∃ σ' ptr cap pp' wp' pads', rspOf m' = rspOf m ∧
    DispatchPost rt S σ σ' pool wp cell T sc (fun p ↦ InRegions (a.writes pads.size) p) m.dmem m m' ∧
    m'.df = false ∧
    ProverAsm.Statement.Transcript.X64.StateAt m'.dmem a.ps sponge' ∧
    ProofBytesAt m'.dmem a.ps ptr (proof ++ sent.flatMap E.toBytes) ∧
    UsizeAt m'.dmem (off a.ps 240) cap ∧ ((ptr, cap) = (a.buf, a.cap0) ∨ Fresh S σ σ' m m' ptr cap) ∧
    ClaimAt m'.dmem a.out pp' wp' c' ∧
    Fresh S σ σ' m m' pp' (24 * c'.point.length) ∧ Fresh S σ σ' m m' wp' (24 * c'.weights.length) ∧
    pads'.size = pads.size ∧ PadsAt m'.dmem a.sc a.pp pads'

/-- **`prove_layer`'s contract**: it returns as `LayerPost`, or stops. -/
def ProveLayerSpec [Host] (rt : Runtime) (S Sw : Nat) : Prop :=
  ∀ σ T pool wp cell sc tls a sponge proof WitInv WitFp W pads step c,
    SpecOrStop (Kraken.label! proveLayerLabel)
      (LayerPre rt S Sw σ T pool wp cell sc tls a sponge proof WitInv WitFp W pads step c)
      (LayerPost rt S σ T pool wp cell sc a sponge proof W pads step c)

end

end ProverX64V3Clmul.KeccakGkr.Layer
