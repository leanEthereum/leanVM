module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The opening's values in memory

The byte layouts, at the pinned compiler's offsets (`-Zprint-type-sizes` on the pinned build of
`pcs_x86v3clmul`, and the field accesses of `open_batch_mixed_whir_stacked` and
`recursive_prover_with_prepared_basis` in `formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`),
of the values that `pcs::stack_open` and `pcs::whir` take, in the specification's terms:

- `EsAt`, `VecEAt`: `F192` words, 24 bytes each, the limbs little-endian (`E.toBytes`), alone or
  in a `Vec<F192>` (`Commit.VecAt`: its capacity at `0`, its buffer at `8`, its length at `16`).
- `ProverStateAt`: a `fiat_shamir_prover::ProverState`, 288 bytes: the sponge (`FiatShamirState`)
  at `0` (`Transcript.X64.StateAt`), the proof's bytes so far, a `Vec<u8>`, at `240`, the Merkle
  openings so far, a `Vec<Vec<u8>>` in protocol order, at `264`.
- `StackClaimAt`: a `pcs::StackClaim` (its one variant `Point`), 56 bytes: `low_point`, a
  `Vec<F192>`, at `0`, the offset at `24`, the value at `32`.
- `RingOpenAt`: a `pcs::RingSwitchOpen` of one claim, 32 bytes: the claims, a
  `Vec<RingSwitchClaim>`, at `0`, the offset of `q_keccak` in the stack at `24`; the claim
  (`RingSwitchClaim`, 48 bytes) holds `suffix_point` at `0` and `s_hat_v`, `Some` of the 64
  slices, at `24`.
- `WhirConfigAt`: a `verifier::WhirConfig`, 64 bytes: `log_inv_rates` at `0` and `folds` at `24`,
  `Vec<usize>`s, `queries`, a `&[usize]`, at `48` (address) and `56` (length).
- `ProverDataAt`: a `pcs::whir::ProverData`, 168 bytes: the codeword (`Commit.CodewordAt`) at `0`,
  the NTT's table (`Commit.NttAt`) at `72`, the tree cut at its cut (`Commit.CutTreeAt`) at `120`,
  `row_words` at `160`: what `whir::commit_keeping` leaves (`Commit.X64.CommitPost`).

Words are little-endian. The predicates name the buffers' addresses, which the contracts'
footprints use.

`ProverStateAt`, `StackClaimAt`, `RingOpenAt`, `VecEAt`, `EsAt` and `UsizesAt` say what lane B's stage
boundaries (`ProverAsm.Statement.Stages`: `ProverStateAt`, `StackClaimAt`, `RingSwitchOpenAt`, `VecEAt`)
say of the same values; the two are to be merged into one at the H2 merge.
-/

namespace ProverAsm.Statement.Whir

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Prover ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## Scalars and vectors -/

/-- The `F192` words `xs` from `a`, 24 bytes each, not wrapping around. -/
def EsAt (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  NoWrap a (24 * xs.length) ∧ BytesAt d a (xs.flatMap E.toBytes)

/-- A `Vec<F192>` at `a` holding `xs` in the buffer at `ptr`. -/
def VecEAt (d : DataMem) (a ptr : BitVec 64) (xs : List E) : Prop :=
  VecAt d a ptr xs.length ∧ EsAt d ptr xs

/-- The `usize`s `ns` from `a`, not wrapping around. -/
def UsizesAt (d : DataMem) (a : BitVec 64) (ns : List Nat) : Prop :=
  NoWrap a (8 * ns.length) ∧ ∀ i (h : i < ns.length), UsizeAt d (off a (8 * i)) ns[i]

/-- A `Vec<usize>` at `a` holding `ns` in the buffer at `ptr`. -/
def VecUsizesAt (d : DataMem) (a ptr : BitVec 64) (ns : List Nat) : Prop :=
  VecAt d a ptr ns.length ∧ UsizesAt d ptr ns

/-- A `Vec<u8>` at `a` holding `bytes` in the buffer of `cap` bytes at `ptr`: the capacity at `0`
(at least the length, below `2^63`), the buffer's address at `8`, nonzero, the length at `16`. -/
def VecBytesAt (d : DataMem) (a ptr : BitVec 64) (cap : Nat) (bytes : List UInt8) : Prop :=
  UsizeAt d a cap ∧ UsizeAt d (off a 8) ptr.toNat ∧ UsizeAt d (off a 16) bytes.length ∧
    bytes.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0 ∧ NoWrap ptr bytes.length ∧ BytesAt d ptr bytes

/-! ## The transcript -/

/-- Bytes of a `ProverState`. -/
abbrev proverStateBytes : Nat := 288

/-- The heap buffers of a `ProverState`'s vectors: the proof's (address, capacity in bytes), the
openings' vector's (address, capacity in elements), and each opening's (address, capacity in
bytes). -/
structure PsBufs where
  proof : BitVec 64 × Nat
  openings : BitVec 64 × Nat
  each : List (BitVec 64 × Nat)

/-- **The `ProverState` at `ps`**: its sponge a state of `sponge`, the proof's bytes so far
`proof`, the openings so far `openings`, in the buffers `b`. -/
def ProverStateAt (d : DataMem) (ps : BitVec 64) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (b : PsBufs) : Prop :=
  Transcript.X64.StateAt d ps sponge ∧ VecBytesAt d (off ps 240) b.proof.1 b.proof.2 proof ∧
    UsizeAt d (off ps 264) b.openings.2 ∧ UsizeAt d (off ps 272) b.openings.1.toNat ∧
    UsizeAt d (off ps 280) openings.length ∧ openings.length ≤ b.openings.2 ∧
    b.openings.2 < 2 ^ 63 ∧ b.openings.1 ≠ 0 ∧ b.openings.1.toNat % 8 = 0 ∧
    NoWrap b.openings.1 (24 * openings.length) ∧ b.each.length = openings.length ∧
    ∀ i (h : i < openings.length) (h' : i < b.each.length),
      VecBytesAt d (off b.openings.1 (24 * i)) b.each[i].1 b.each[i].2 openings[i]

/-- The heap blocks a `ProverState`'s vectors own: those of a positive capacity. -/
def PsBufs.blocks (b : PsBufs) : List (BitVec 64 × Nat) :=
  (b.proof :: (b.openings.1, 24 * b.openings.2) :: b.each).filter fun r ↦ 0 < r.2

/-- The proof `into_proof` makes of a `ProverState`: the bytes, then the openings, the last one
first. -/
def intoProofBytes (proof : List UInt8) (openings : List (List UInt8)) : List UInt8 :=
  proof ++ openings.reverse.flatten

/-! ## The claims -/

/-- A point claim on the stack, as the opening receives it: `eq(lowPoint, ·)` on the aligned slice
`[offset, offset + 2^|lowPoint|)`, of value `value`. -/
structure StackPoint where
  offset : Nat
  lowPoint : List E
  value : E

/-- **The `StackClaim` at `a`** of the point claim `c`, its point in the buffer at `ptr`. -/
def StackClaimAt (d : DataMem) (a ptr : BitVec 64) (c : StackPoint) : Prop :=
  VecEAt d a ptr c.lowPoint ∧ UsizeAt d (off a 24) c.offset ∧ BytesAt d (off a 32) c.value.toBytes

/-- The `StackClaim`s of the point claims `cs` from `a`, their points in the buffers `ptrs`. -/
def StackClaimsAt (d : DataMem) (a : BitVec 64) (ptrs : List (BitVec 64)) (cs : List StackPoint) :
    Prop :=
  NoWrap a (stackClaimBytes * cs.length) ∧ ptrs.length = cs.length ∧
    ∀ i (h : i < cs.length) (h' : i < ptrs.length),
      StackClaimAt d (off a (stackClaimBytes * i)) ptrs[i] cs[i]

/-- Bytes of a `RingSwitchOpen`, and of a `RingSwitchClaim`. -/
abbrev ringOpenBytes : Nat := 32
abbrev ringClaimBytes : Nat := 48

/-- The buffers of a `RingSwitchOpen` of one claim: the claims' vector, the claim's point and its
slices. -/
structure RingBufs where
  claims : BitVec 64
  point : BitVec 64
  slices : BitVec 64

/-- **The `RingSwitchOpen` at `a`** of one claim on `q_keccak` at `offset`, at the point `point`,
with the slices `sHat` (`Some`). -/
def RingOpenAt (d : DataMem) (a : BitVec 64) (b : RingBufs) (offset : Nat) (point sHat : List E) :
    Prop :=
  VecAt d a b.claims 1 ∧ UsizeAt d (off a 24) offset ∧ VecEAt d b.claims b.point point ∧
    VecEAt d (off b.claims 24) b.slices sHat

/-! ## The configuration and the commitment -/

/-- Bytes of a `WhirConfig`. -/
abbrev whirConfigBytes : Nat := 64

/-- The buffers of a `WhirConfig`: its rate exponents', its folds' and its query counts'. -/
structure ConfigBufs where
  rates : BitVec 64
  folds : BitVec 64
  queries : BitVec 64

/-- **The `WhirConfig` at `a`** of the levels `config`: their rate exponents, their folds and their
query counts, in the buffers `b`. -/
def WhirConfigAt (d : DataMem) (a : BitVec 64) (b : ConfigBufs) (config : List Whir.Level) : Prop :=
  VecUsizesAt d a b.rates (config.map (·.logInvRate)) ∧
    VecUsizesAt d (off a 24) b.folds (config.map (·.fold)) ∧
    UsizeAt d (off a 48) b.queries.toNat ∧ UsizeAt d (off a 56) config.length ∧ b.queries ≠ 0 ∧
    b.queries.toNat % 8 = 0 ∧ UsizesAt d b.queries (config.map (·.queries))

/-- The regions of a `WhirConfig`'s buffers. -/
def ConfigBufs.regions (b : ConfigBufs) (n : Nat) : List (BitVec 64 × Nat) :=
  [(b.rates, 8 * n), (b.folds, 8 * n), (b.queries, 8 * n)]

/-- Bytes of a `ProverData`. -/
abbrev proverDataBytes : Nat := 168

/-- The heap buffers of a `ProverData`: the NTT's evaluations and tables, the tree's nodes. -/
structure DataBufs where
  ev : BitVec 64
  tb : BitVec 64
  nodes : BitVec 64

/-- **The `ProverData` at `p`** of the commitment to the stack `msg` of `2^logN` words at the rate
`2^-ρ`, its buffers `b`: what `commit_keeping` leaves. -/
def ProverDataAt (d : DataMem) (p : BitVec 64) (b : DataBufs) (logN ρ : Nat) (msg : List K) :
    Prop :=
  let N := logN - 6 + ρ
  let nLanes := msg.length / 2 ^ (logN - 6)
  let rw := rowWordsOf nLanes
  CodewordAt d p N ρ rw (laneMsg msg nLanes rw (2 ^ (logN - 6))) msg ∧ NttAt d (off p 72) b.ev b.tb N ∧
    CutTreeAt d (off p 120) b.nodes N (cutOf N) (committedWord logN ρ msg) ∧ UsizeAt d (off p 160) rw

end

end ProverAsm.Statement.Whir
