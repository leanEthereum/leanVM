/-
  LeanVM.FvEntry.Batch

  The deferred claims' values and their batching, as an honest prover (`crates/aggregation/src/deferred.rs`).
-/

module

public import Statement.LeanVmGuestBatching
public import Statement.Prover.Run

/-!
# The deferred claims and their batching (`crates/aggregation/src/deferred.rs`)

A claim's value at a point of the stacked bytecode is read off the bytecode's sums at the point
(`bytecodeSums`, `bytecodeValue`): the table with the weight of the point summed out on all but its
low `blockVars` variables. `aggregateDeferredClaims` is the batching's prover
(`aggregate_deferred_claims`): it absorbs what the guest absorbs before its challenge (the
statement's `Batch.cellsBeforeChallenge`, the count's cells and each child's, padded to whole
rates), grinds, samples the challenge whose powers weigh the claims, and runs the product sumcheck
of the bytecode against the weighted `eq` tables, its low `blockVars` rounds on the claims' sums and
the rest on the table's rows, as the Rust does. It returns the guest's hints (`BatchingHints`) and
the claim they reduce to.

The arithmetic is the Rust's, product for product, written on arrays and loops (no recursion), so
that a compiled copy with `E`'s word-level product (`fast_copy_modules`) computes it.
-/

@[expose] public section

namespace LeanVM.FvEntry.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- `BLOCK_VARS`: the stacked bytecode's low row variables, which the batch binds first. -/
def blockVars : ℕ := 10

/-- `BLOCK`: a row's entries. -/
def block : ℕ := 2 ^ blockVars

/-- `isa::BYTECODE_SLOTS` (`crates/isa/src/program.rs`): the populated slots, `OPCODE_SLOT = 3` to
`OPCODE_SLOT + 1 + BYTECODE_OPERANDS = 16`. -/
def bytecodeSlots : ℕ × ℕ := (3, 16)

/-- `bytecode_rows()`: the rows of `block` entries of a table of `size` entries that hold the
populated slots; every other row is zero. -/
def bytecodeRows (size : ℕ) : ℕ × ℕ :=
  let perSlot := size / block / 2 ^ busBits
  (bytecodeSlots.1 * perSlot, bytecodeSlots.2 * perSlot)

/-- **`bytecode_sums(point)`**: `G(low) = Σ_r eq(point[blockVars..], r) · row_r[low]` over the populated
rows `r` (`combine_rows`); for the all-zero point, a leaf's, the first row. -/
def bytecodeSums (table : Array K) (point : List E) : Array E := Id.run do
  if point.all (· = 0) then return (table.extract 0 block).map ofK
  let (lo, hi) := bytecodeRows table.size
  let eq := (eqKernel (point.drop blockVars)).toArray
  let mut sums : Array E := Array.replicate block 0
  for r in [lo:hi] do
    let weight := eq.getD r 0
    for low in [0:block] do
      sums := sums.modify low (· + weight * ofK (table.getD (r * block + low) 0))
  return sums

/-- **`bytecode_value(sums, point)`**: the stacked bytecode at `point`, from its sums. -/
def bytecodeValue (sums : Array E) (point : List E) : E :=
  dot (eqKernel (point.take blockVars)) sums.toList

/-- **`DeferredBytecodeClaim::from_sums`**: the claim at `point`, its value read off the point's sums. -/
def claimFromSums (point : List E) (sums : Array E) : DeferredBytecodeClaim :=
  ⟨point, bytecodeValue sums point⟩

/-- `DeferredBytecodeClaim::leaf`: what a leaf defers, the all-zero point of `vars` coordinates,
where the value is the table's first entry. -/
def leafClaim (table : Array K) (vars : ℕ) : DeferredBytecodeClaim :=
  ⟨List.replicate vars 0, ofK (table.getD 0 0)⟩

/-! ## The prover's transcript (`FiatShamirState`, `crates/fiat_shamir_prover/src/lib.rs`), over Keccak-f[1600] -/

/-- `observe`: absorb a scalar with the tag `DS_OBSERVE`. -/
def observe (sponge : Sponge) (x : E) : Sponge := Id.run (absorb (m := Id) keccakF1600 sponge x dsObserve)

/-- `sample`. -/
def sample (sponge : Sponge) : E × Sponge := Id.run (squeeze (m := Id) keccakF1600 sponge)

/-- `grind(bits)`: nothing at `0` bits; otherwise the smallest passing `u64` nonce, absorbed with the
tag `DS_POW_NONCE` and permuted, its challenge kept for the next `sample` (`findNonceM` and
`absorbNonce`, as the honest prover's run grinds). `none` if no nonce below `2^64 - 1` passes:
`grind_from` never tries `u64::MAX` (its last batch ends there, exclusive). -/
def grind (bits : ℕ) (sponge : Sponge) : Option (Option E × Sponge) :=
  if bits = 0 then some (none, sponge) else
  match Id.run (LeanVM.Prover.findNonceM (m := Id) keccakF1600 bits false sponge (2 ^ 64 - 1)) with
  | none => none
  | some nonce => some (some nonce, (Id.run (absorbNonce (m := Id) keccakF1600 sponge nonce)).2)

/-- `FiatShamirState::from_label(label)`: the sponge from the label's Keccak-256 hash and a zero
public input. -/
def fromLabel (label : List UInt8) : Sponge :=
  ⟨keccakF1600 (seedInput (Id.run (keccak256With (m := Id) keccakF1600 label)) (Vector.replicate 4 0)), [], none⟩

/-! ## The sumcheck (`round`) -/

/-- A round's message `(g(1), g(∞))` of the product of `u` and `m`: `Σ u₁·m₁` and
`Σ (u₀ + u₁)·(m₀ + m₁)` over the pairs of entries. -/
def roundMessage (u m : Array E) : E × E := Id.run do
  let mut g1 : E := 0
  let mut gInfinity : E := 0
  for i in [0:u.size / 2] do
    let (u0, u1) := (u.getD (2 * i) 0, u.getD (2 * i + 1) 0)
    let (m0, m1) := (m.getD (2 * i) 0, m.getD (2 * i + 1) 0)
    g1 := g1 + u1 * m1
    gInfinity := gInfinity + (u0 + u1) * (m0 + m1)
  return (g1, gInfinity)

/-- `fold(table, 1, challenge)`: each pair of entries `(lo, hi)` to `lo + challenge · (lo + hi)`
(`interp`). -/
def foldTable (table : Array E) (challenge : E) : Array E :=
  (Array.range (table.size / 2)).map fun i ↦
    let lo := table.getD (2 * i) 0
    lo + challenge * (lo + table.getD (2 * i + 1) 0)

/-- **`count` rounds of the product sumcheck of `u·m`** (`round`): observe the message
`(g(1), g(∞))`, grind for the round's degree two, sample the challenge, fold both tables on their low
variable. The messages, the challenges, the sponge and the folded tables; `none` if a grind finds no
nonce. A round grinds `grindingBits 2` bits, none at `securityBits = 125`, so it sends no nonce
(`Batch.sumcheckRoundCells`). -/
def sumcheckRounds (count : ℕ) (sponge : Sponge) (u m : Array E) :
    Option (List (E × E) × List E × Sponge × Array E × Array E) := Id.run do
  let mut sponge := sponge
  let mut u := u
  let mut m := m
  let mut messages : Array (E × E) := #[]
  let mut challenges : Array E := #[]
  for _ in [0:count] do
    let (g1, gInfinity) := roundMessage u m
    sponge := observe (observe sponge g1) gInfinity
    let some (_, ground) := grind (grindingBits 2) sponge | return none
    let (challenge, next) := sample ground
    sponge := next
    messages := messages.push (g1, gInfinity)
    challenges := challenges.push challenge
    u := foldTable u challenge
    m := foldTable m challenge
  return some (messages.toList, challenges.toList, sponge, u, m)

/-! ## The batching (`aggregate_deferred_claims`) -/

/-- The claims a node batches, child by child: its fresh claim, then its carried one. -/
def batchedClaims (children : List ChildClaims) : List DeferredBytecodeClaim :=
  children.flatMap fun child ↦ [child.freshClaim, child.carriedClaim]

/-- **`aggregate_deferred_claims`**: the batching's hints and the claim they reduce to, from the
children's claims and the claims' sums (`sums`, in `batchedClaims`' order). From the label's sponge
(`RECURSION_AGG_LABEL`, the statement's `batchingLabel`): absorb the count's and the children's cells
(`Batch.cellsBeforeChallenge`, the Rust's `observe`s and `pad`s), grind `BATCH_LAM_GRIND_BITS`, sample
`λ`, claim `i` weighed by `λ^i`; the low `blockVars` rounds on the claims' sums against their scaled
`eq` tables on the low variables, then the rest on the table's populated rows dotted with the low
challenges' `eq` table (`dot_rows`) against each claim's `eq` table on the high variables scaled by
what its low rounds left. The value is the rows' last fold. `none` if a grind finds no nonce. -/
def aggregateDeferredClaims (table : Array K) (children : List ChildClaims)
    (sums : List (Array E)) : Option (BatchingHints × DeferredBytecodeClaim) := do
  let vars := Nat.log2 table.size
  let claims := batchedClaims children
  let sponge := (Guest.Batch.cellsBeforeChallenge children).foldl observe (fromLabel batchingLabel)
  let (nonce, sponge) ← grind Guest.Batch.batchLambdaGrindBits sponge
  let (lam, sponge) := sample sponge
  let lowWeights := (claims.zip (powers lam claims.length)).foldl (fun acc (claim, power) ↦
    acc ++ ((eqKernel (claim.bytecodePoint.take blockVars)).map (power * ·)).toArray) #[]
  let (lowMessages, lowChallenges, sponge, _, lowWeights) ←
    sumcheckRounds blockVars sponge (sums.foldl (· ++ ·) #[]) lowWeights
  let (lo, hi) := bytecodeRows table.size
  let lowEq := (eqKernel lowChallenges).toArray
  let rows : Array E := (Array.range (table.size / block)).map fun r ↦
    if lo ≤ r ∧ r < hi then
      (Array.range block).foldl (fun acc low ↦
        acc + ofK (table.getD (r * block + low) 0) * lowEq.getD low 0) 0
    else 0
  let weights : Array E := (claims.zip lowWeights.toList).foldl (fun acc (claim, lowWeight) ↦
    (acc.zip (eqKernel (claim.bytecodePoint.drop blockVars)).toArray).map fun (w, e) ↦
      w + lowWeight * e) (Array.replicate (table.size / block) 0)
  let (highMessages, highChallenges, _, rows, _) ←
    sumcheckRounds (vars - blockVars) sponge rows weights
  let value := rows.getD 0 0
  return (⟨nonce.getD 0, lowMessages ++ highMessages, value⟩,
    ⟨lowChallenges ++ highChallenges, value⟩)

end LeanVM.FvEntry.Batch

end
