module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverAsm.Model.KeccakGkr.Callees.Model
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `prove_layer`'s layouts and scripts (x86-64)

The vocabulary `prove_layer`'s callees' contracts share (`Bind`, `RoundAdd`, `Pass`, `FoldPass`).
`prove_layer`'s own contract is `Prove.ProveLayerSpec` (`Prove/TailCallees.lean`).

`play` runs a script of sends and samples on a sponge: a send is `observed` and the scalar's 24
bytes appended to the proof (`add_scalar`), a sample is `sampled` (the inlined `sample`).

Layouts, from the pinned assembly:

- `Claim` (456 bytes): `point` a `Vec<F192>` at `0`, `weights` a `Vec<F192>` at `24` (its drop glue
  frees the buffers at `8` and `32`), `value` at `48`, `mu` (`[F192; 16]`) at `72` (the return
  writes `value` at `48` and copies `mu`'s 384 bytes to `72`).
- `Scratch`: `table` a `Vec<u64>` at `0`, `pads` a `Vec<u64>` at `24` (`pads` read at `32`, `40`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.KeccakGkr.Layer (LayerWitness)
open ProverAsm.Model.KeccakGkr.Callees (WRow proveLayerW)

@[expose] public section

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

end

end ProverX64V3Clmul.KeccakGkr.Layer
