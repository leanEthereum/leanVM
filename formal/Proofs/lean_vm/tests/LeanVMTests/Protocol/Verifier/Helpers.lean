import LeanVM.Prover.Fast.Prover
import Security.CostMachine
import LeanVM.Protocol.Verifier.Cost
import LeanVM.Protocol.WithHash
import LeanVM.Protocol.Verifier.DeferredShape
import LeanVM.Protocol.Verifier
import LeanVM.Protocol.WithHashBridge

-- The library code the `#guard`s run, compiled with the copies.
fast_copy_modules LeanVM.Protocol.Verifier.Cost

/-!
# Tests: the verifier's helpers

The parts, in order:

* The query cost of verifier programs
* The deferring verifier, its claims true
* Verifier helper tests: differential against the verifier at its pin
* The compiled verifier: the Fiat-Shamir sponge pinned, and garbage rejected
-/

/-!
## The query cost of verifier programs

Regression and negative tests for `LeanVM.Protocol.Compile.Cost` and
`LeanVM.Protocol.Verifier.Cost`.

* The calculus, in quarters of a query: a small program with a commitment and an opening has
  the cost the accounting gives, and the conditions doing the work are load-bearing: a
  commitment taller than the height bound, an opening charged per position and level, and a
  budget one short are refuted.
* The leanVM constants: the bound is `13799`; the height bound is attained by an admissible
  ladder (`μ = 32` at rate `4`), and the WHIR bound by the ladder at `μ = 32`, rate `1`.
* The seed: the leanVM seeding has three hash steps.
* An executed run: the compiled leanVM verifier, its hash and permutation counting their calls,
  rejects a garbage proof at the bus's first GKR check after exactly the queries the sponge makes,
  within the bound.
-/

namespace LeanVMTests.Protocol.Verifier.Cost

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Semantics

/-! ### The calculus -/

/-- A read, a commitment of height `3`, and an opening of two positions. -/
def small : VerifierProgram Bool := do
  let _ ← VerifierProgram.readScalar
  VerifierProgram.readCommitment 3 1
  let _ ← VerifierProgram.queryOpenings 0 [5, 6]
  return true

/-- Its cost at height `3`, in quarters: `1 + 2 + 4 · 2 · (1 + 3) = 35`. -/
theorem small_cost : small.CostLE 3 35 :=
  VerifierProgram.Costs.seq VerifierProgram.Costs.readE (fun _ _ ↦ VerifierProgram.Costs.seq
      (VerifierProgram.Costs.commitP 1 le_rfl (by decide))
    (fun _ _ ↦ VerifierProgram.Costs.seq (VerifierProgram.Costs.queryP 0 _) (fun _ _ ↦ trivial)
        (by decide))
    (by decide)) (by decide)

/-- Its query bound against the random oracles, with a seed of one permutation. -/
example (π : Proof) :
    OracleComp.IsTotalQueryBound (verifierComp ⟨[], fun _ ↦ default⟩ small π) (0 + 1 + 35 / 4) :=
  isTotalQueryBound_verifierComp small_cost _ π

/-- One short of the budget is refuted. -/
example : ¬ small.CostLE 3 34 := by
  intro h
  obtain ⟨-, h⟩ := h
  obtain ⟨-, -, -, h⟩ := h 0
  exact absurd (h.1) (by decide)

/-- A commitment taller than the height bound is refuted, whatever the budget. -/
example (n : ℕ) : ¬ (VerifierProgram.readCommitment 5 1).CostLE 4 n := fun h ↦ absurd h.1
    (by decide)

/-- An opening is charged one leaf and one level per position: two positions at height `3` cost
`8` queries, `32` quarters, not `31`. -/
example : ¬ (VerifierProgram.queryOpenings 0 [0, 1]).CostLE 3 31 := fun h ↦ absurd h.1 (by decide)

/-! ### The leanVM constants -/

example : leanVmQueryBound = 13799 := leanVmQueryBound_eq

/-- The WHIR bound is attained, by the ladder at `μ = 32`, rate `1`. -/
example : whirCost costHeight 32 ((Whir.ladder 32 1).getD []) = whirBound := by
  decide +kernel

/-- The height bound is attained: the stack's commitment at `μ = 32`, rate `4`, has height
`32 - 6 + 4 = 30`. -/
example : stackHeightLE (costHeight - 1) 32 ((Whir.ladder 32 4).getD []) = false := by
  decide +kernel

/-- The bus depth bound: `54` blocks of `2^30` rows. -/
example : gkrCost 36 0 = gkrBound := by decide

/-- The seed has `1` hash, the IV's. -/
example (bytecode : List K) (publicInput : Digest256) :
    (leanVmSeed bytecode publicInput).hs.length = 1 := rfl

/-! ### An executed run -/

/-- The driver's 64-bit word generator. -/
def fw (k lane : ℕ) : ℕ :=
  ((k + 1) * 0x9E3779B97F4A7C15 + lane * 0xD1B54A32D192ED03 + 0x632BE59BD9B4E019) % 2 ^ 64

/-- An `E` element from its three limbs. -/
def e (c0 c1 c2 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2)

/-- The bytecode: 32 words. -/
def sampleBytecode : List K := (List.range 32).map fun i ↦ K.ofBits (fw i 9)

/-- The public input. -/
def samplePublicInput : Digest256 := Vector.ofFn fun j : Fin 4 ↦ (fw j 10).toUInt64

/-- The proof: the sizes' scalars (memory `2^16`, small tables, rate `4`), the root's 32 bytes,
then `n` scalars. -/
def stream (n : ℕ) : Bytes :=
  (([eOfNat 16] ++ [2, 1, 1, 2, 2, 3].map eOfNat ++ [eOfNat 4]).flatMap E.toBytes) ++
    ([fw 8 0, fw 8 1, fw 9 0, fw 9 1].flatMap fun w ↦ K.toBytes (K.ofBits w)) ++
    ((List.range n).map fun k ↦ e (fw (10 + k) 0) (fw (10 + k) 1) (fw (10 + k) 2)).flatMap E.toBytes

/-- Keccak-256, counting its calls. -/
def countingHash (x : Bytes) : StateM ℕ Digest256 := do
  modify (· + 1)
  return keccak256 x

/-- Keccak-f[1600], counting its calls. -/
def countingPerm (s : KeccakState) : StateM ℕ KeccakState := do
  modify (· + 1)
  return keccakF1600 s

/-- The verdict and the number of queries of the compiled verifier on a stream. -/
def countedRun (n : ℕ) : Bool × ℕ :=
  (verifyWithHash countingHash countingPerm sampleBytecode samplePublicInput
    (stream n)).run 0

-- Rejected at the bus's first GKR check (the children's products miss the combined claim), after
-- the IV's hash and the seed's permutation, then the sponge's permutations: the fifth of the eight
-- sizes, the root's first half (four scalars waiting), the OOD point's nineteen coordinates (the
-- sample layout's `stackLog`), the slot point's four challenges and `β`, the GKR step's combiner,
-- and one among its children's scalars.
#guard countedRun 100 = (false, 1 + 1 + 1 + 1 + 19 + 4 + 1 + 1 + 1)
#guard (countedRun 100).2 ≤ leanVmQueryBound

end LeanVMTests.Protocol.Verifier.Cost

/-!
## The deferring verifier, its claims true

* `verify_of_verifyDeferred` and `verifyDeferred_shaped` rest on Lean's three standard axioms.
* **The condition doing the work.** A false claim on the bytecode does not refine the computed
  value: with the empty bytecode, whose multilinear extension is `0`, a claim of `1` at the empty
  point is accepted where the computed value is `0`, so `Evaluations.Le` fails and the deferring
  verifier's acceptance says nothing of the deployed one's.
* A true claim, the bytecode `[1]`'s value `1` at the empty point, refines.
-/

namespace LeanVMTests.Protocol.Verifier.Deferred

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- info: 'LeanVM.Protocol.Verifier.verify_of_verifyDeferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Verifier.verify_of_verifyDeferred

/-- info: 'LeanVM.Protocol.Verifier.verifyDeferred_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Verifier.verifyDeferred_shaped

theorem le_ret {a b : E} (h : VerifierProgram.Le (VerifierProgram.ret a) (VerifierProgram.ret b)) :
    a = b := by
  cases h; rfl

/-- A claim of `value` on the bytecode at the empty point. -/
def claimAt (value : E) : BytecodeClaim := ⟨[], value⟩

/-- A false claim does not refine: the empty bytecode's value is `0`, the claim `1`. -/
example : ¬ Evaluations.Le [] (claimedBytecodeValue (claimAt 1)) computedBytecodeValue := by
  intro h
  have h0 := h [] 1
  have hz : multilinearEval (List.map ofK []) [] ≠ 1 := by simp [multilinearEval]
  simp only [claimedBytecodeValue, computedBytecodeValue, VerifierProgram.require, claimAt,
      true_and, ↓reduceIte, hz] at h0
  cases h0

/-- A true claim on the bytecode: `[1]`'s value at the empty point is `1`. -/
example : multilinearEval ([1].map ofK) (claimAt 1).bytecodePoint = (claimAt 1).bytecodeValue := by
  simp [multilinearEval, claimAt, ofK, E.one_def]

end LeanVMTests.Protocol.Verifier.Deferred

/-!
## Verifier helper tests: differential against the verifier at its pin

The inputs are drawn from the word generator `fw`. The expected values of the field, multilinear,
WHIR, ring-map, RMFE, carry-less and Keccak helpers, the tables, the sample layout and its bus, the IV
and the seed are the Rust verifier's
(`crates/verifier`), printed by a driver that mirrors `fw` exactly (the verifier crate's sources
with their items made crate-visible and a module printing each probe, kept outside the
repository). Those of the sponge's `duplex` and `absorb_nonce` are the Lean verifier's own, pinned as regressions: the differential tests on the
fixtures (`scripts/fuzz-verifier.py`) run the Lean verifier on the Rust prover's proofs, which
exercise them. The line citations are to `crates/verifier/src/`. Compiled checks (`#guard`): `E` multiplication does not reduce
in the kernel from module files.

Covered: `powers`, `eq_kernel`, `multilinear_eval` (on `E` and on lifted `K` tables), `eq_eval`,
`dot`, `index_mle`, `poly_eval`, `gpow`, `padding_weight`, `log2_ceil`, `log2_strict`,
`selector_point`; `subspace_roots`, `Subspace::at`, `novel_eval`, `fold_row`,
`induced_weight`, `ext_row`; the ring map's `ring_coefficients`, `ring_psi`, `ring_target`,
`ring_weight` and `frobenius_8`; `stack_offsets`, `Placement::stack_point` and `eq_above`; the
tables' columns, widths, global bases, log-height floors, count columns and
padding rows, `KECCAK`'s virtual columns; `build_layout` on a sample bytecode and sizes (log-heights,
stack log-size, every placement, every bus block's shape and flushed tuple at a sample row),
`bus_layout` of the three sides; `derive_config` on every admissible pair; `along`,
`linear_transpose`, `instance_weights`, `slot_row`, `output_weights`, `input_slice_weights`,
`RMFE_EMBED`, `RMFE_PROJECT`, the carry-less product and the Keccak reduction's
constants; `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI`, `keccak_f`, `keccak_hash` across the block
boundary, the sponge's `duplex`, `sample` and `absorb_nonce`; `TAG` (`versionTag`), the IV
(`fiatShamirIv`), the public input's halves, and the Fiat-Shamir seed (`Sponge::new`: Keccak-f of
`iv ‖ pi ‖ 0`). `build_layout`'s rejections are checked against what the verifier rejects on the
same inputs.
-/

namespace LeanVMTests.Protocol.Verifier.Helpers

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

/-! ### Inputs, as the driver draws them -/

/-- The driver's 64-bit word generator. -/
def fw (k lane : ℕ) : ℕ :=
  ((k + 1) * 0x9E3779B97F4A7C15 + lane * 0xD1B54A32D192ED03 + 0x632BE59BD9B4E019) % 2 ^ 64

/-- An `E` element from its three limbs. -/
def e (c0 c1 c2 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2)

/-- The driver's `fe(k)`. -/
def fe (i : ℕ) : E := e (fw i 0) (fw i 1) (fw i 2)

/-- `fe(a), …, fe(a + n - 1)`. -/
def fes (a n : ℕ) : List E := (List.range n).map fun i ↦ fe (a + i)

/-- A lifted `K` table of sixteen entries. -/
def kTable : List E := (List.range 16).map fun i ↦ ofK (K.ofBits (fw i 5))

/-- A domain point outside the small subspaces: the word `fw(3, 7)`. -/
def samplePoint : K := K.ofBits (fw 3 7)

/-- A sample placement (its two checks printed). -/
def samplePlacement : Placement := { variableCount := 3, index := 0b1011001 }

/-- The sample bytecode: 32 words, so `log_bytecode = 1`. -/
def sampleBytecode : List K := (List.range 32).map fun i ↦ K.ofBits (fw i 9)

/-- The sample row counts: `xor, mul, set, deref, jump, keccak`. Their log-heights are
`2, 1, 1, 2, 2, 9`, `KECCAK`'s raised to its floor `KECCAK_MIN_STEPS_LOG`. -/
def sampleRows : List ℕ := [3, 2, 2, 4, 3, 5]

/-- The sample layout, at memory log-size 16. -/
def sampleLayout : Layout :=
  (buildLayout sampleBytecode 16 sampleRows).getD ⟨0, 0, [], [], [], [], [], 0, 0, []⟩

/-- Each block's log-height, owner, arity, and its flushed tuple at the row `fe(200 + i)`,
batched by powers of `fe 300`. -/
def blockProbe (blocks : List BusBlock) : List (ℕ × ℕ × ℕ × E) :=
  blocks.map fun b ↦ (b.logRows, b.owner, b.coordinates.length,
    dot ((powers (fe 300) 16).take b.coordinates.length)
      (b.coordinates.map (·.evaluate fun i ↦ fe (200 + i))))

/-- A side's bus layout: its depth and every placement's size and offset. -/
def busProbe (frameworkLogRows : List ℕ) (blocks : List BusBlock) : ℕ × List (ℕ × ℕ) :=
  let bl := busLayout frameworkLogRows blocks
  (bl.depth, (bl.framework ++ bl.tables).map fun q ↦ (q.variableCount, q.index))

/-- The sample public input: the 32 bytes `fw(i, 10) mod 256`. -/
def samplePublicInput : Digest256 :=
  digestOfBytes ((List.range 32).map fun i ↦ (fw i 10 % 256).toUInt8)

/-- The `n` bytes `fw(i, 15) mod 256`, hashed across Keccak-256's block boundary. -/
def sampleBytes (n : ℕ) : List UInt8 := (List.range n).map fun i ↦ (fw i 15 % 256).toUInt8

/-- A sponge state: the lanes `fw(i, 12)`. -/
def sampleState : KeccakState := Vector.ofFn fun i : Fin 25 ↦ (fw i 12).toUInt64

/-- `Sponge::duplex` from `sampleState` with these scalars waiting, and the challenge
`sample` reads off the result. -/
def duplexProbe (pending : List (E × ℕ)) : List UInt64 × E :=
  let s := keccakF1600 (duplexInput ⟨sampleState, pending, none⟩)
  (s.toList, challengeOf s)

/-- `Sponge::absorb_nonce` from `sampleState` with these scalars waiting: the proof of work, the
state, and the challenge it leaves for the next `sample`. -/
def nonceProbe (pending : List (E × ℕ)) (nonce : E) : UInt64 × List UInt64 × Option E :=
  let (pow, sponge) := Id.run (absorbNonce keccakF1600 ⟨sampleState, pending, none⟩ nonce)
  (pow, sponge.state.toList, sponge.ground)

/-- The `(j, k)` pairs `along` is probed at. -/
def alongPairs : List (ℕ × ℕ) :=
  [(0, 1), (63, 4), (64, 2), (255, 3), (1000, 1), (1599, 4), (1280, 0)]

/-- `linear_transpose` on the weights `fes 1000 1600`: its length, its first two entries,
and all of it batched by powers of `fe 501`. -/
def transposeProbe : ℕ × List E × E :=
  let t := keccakLinearTranspose (fes 1000 1600)
  (t.length, t.take 2, dot (powers (fe 501) 1600) t)

/-- A Keccak claim at `log_steps = 9`: a five-coordinate pack index and a segment index. -/
def sampleClaim : KeccakClaim := ⟨fe 609, fes 640 16, fes 610 6, fes 1000 1600⟩

/-- `slot_row` at `log_steps = 9` of `sampleClaim` on `count` segments from `first`, at the slots'
equality weights of the point `fes 620 6`: its length and all of it batched by powers of
`fe 630`. -/
def slotProbe (first count : ℕ) : ℕ × E :=
  let w := keccakSlotRow 9 sampleClaim first count (eqKernel (fes 620 6))
  (w.length, dot (powers (fe 630) 64) w)

/-- `output_weights` of the words' weights `fes 660 64`: its length and all of it batched by powers of `fe 501`. -/
def outputWeightsProbe : ℕ × E :=
  let w := keccakOutputWeights (fes 660 64)
  (w.length, dot (powers (fe 501) 1600) w)

/-- `input_slice_weights` of the words' weights `fes 660 100` at the slots' equality weights of
the point `fes 620 6`: its length and all of it batched by powers of `fe 630`. -/
def inputSliceProbe : ℕ × E :=
  let w := keccakInputSliceWeights (fes 660 100) (eqKernel (fes 620 6))
  (w.length, dot (powers (fe 630) 64) w)

/-- The pairs the carry-less product is probed at: a 20-bit and a 12-bit polynomial. -/
def carrylessInputs : List (ℕ × ℕ) :=
  (List.range 4).map fun i ↦ (fw i 13 % 2 ^ 20, fw i 14 % 2 ^ 12)

/-- The Keccak reduction's and the layout's constants, in the driver's order. -/
def keccakConstants : List ℕ :=
  [keccakDepth, keccakSegments, keccakSegmentBits, qkeccakSlotBits, keccakMinStepsLog, keccakBits,
    keccakLocalBits, kBits, pack, embedBits, productBits, globalColumnCount,
    busBits, Whir.minLogStack, Whir.maxLogStack]

/-! ### Constants and conventions -/

/- `y`, the generator of `E` over `K`, is a root of its modulus `y^3 + y + 1`. -/
#guard yE * yE * yE = yE + 1
#guard gen = ofK (K.ofBits 2)
#guard (buildLayout sampleBytecode 16 sampleRows).isSome
#guard sampleLayout.push.all fun b ↦ b.rows == sampleRows.getD b.owner 0
#guard sampleLayout.placements.length = globalColumnCount + tableWidths.sum

/- Every column a table's flushes name exists (`cols`'s `expect`, `layout.rs`): a missing
name would be `columnIndexByName`'s out-of-range index, the table's width. -/
#guard tables.all fun t ↦ (t.flushes.push ++ t.flushes.pull).all fun tuple ↦
  tuple.all fun f ↦ f.terms.all fun (m, _) ↦ m.all (· < t.width)

/-! ### `build_layout` rejects what the verifier rejects

On each input the driver ran `build_layout` and recorded whether it rejected. -/

/- A bytecode length that is not a power of two; one shorter than `2^BUS_BITS`; exactly
`2^BUS_BITS`. -/
#guard (buildLayout (sampleBytecode.take 24) 16 sampleRows).isNone
#guard (buildLayout (sampleBytecode.take 8) 16 sampleRows).isNone
#guard (buildLayout (sampleBytecode.take 16) 16 sampleRows).isSome
/- The memory window `[1, 30]`. -/
#guard (buildLayout sampleBytecode 0 sampleRows).isNone
#guard (buildLayout sampleBytecode 1 sampleRows).isSome
#guard (buildLayout sampleBytecode 31 sampleRows).isNone
#guard (buildLayout sampleBytecode 30 sampleRows).isSome
/- The row cap `2^30`, on any table. -/
#guard (buildLayout sampleBytecode 16 [2 ^ 30 + 1, 2, 2, 4, 3, 5]).isNone
#guard (buildLayout sampleBytecode 16 [2 ^ 30, 2, 2, 4, 3, 5]).isSome
#guard (buildLayout sampleBytecode 16 [3, 2, 2, 4, 3, 2 ^ 30]).isSome
#guard (buildLayout sampleBytecode 16 [3, 2, 2, 4, 3, 2 ^ 30 + 1]).isNone
/- No `KECCAK` row is no rejection: the table's height is its floor. Past the floor it grows. -/
#guard ((buildLayout sampleBytecode 16 [3, 2, 2, 4, 3, 0]).map (·.tableLogHeights)) =
  some [2, 1, 1, 2, 2, 9]
#guard ((buildLayout sampleBytecode 16 [3, 2, 2, 4, 3, 600]).map (·.tableLogHeights)) =
  some [2, 1, 1, 2, 2, 10]
/- Not one row count per table (the Rust verifier reads exactly `N_TABLES`, `lib.rs`). -/
#guard (buildLayout sampleBytecode 16 [3, 2, 2, 4, 3, 5, 0]).isNone
#guard (buildLayout sampleBytecode 16 [3, 2, 2, 4, 3]).isNone

/-! ### `derive_config` outside the window -/

#guard (Whir.ladder 15 1).isNone ∧ (Whir.ladder 33 1).isNone
#guard (Whir.ladder 20 0).isNone ∧ (Whir.ladder 20 5).isNone

/-! ### Field and multilinear arithmetic (`field.rs`, `multilinear.rs`, `layout.rs`;
`transcript.rs`) -/

#guard (powers (fe 1) 6) =
    [(e 0x1 0x0 0x0), (e 0x9f9ad90ed849d843 0x71502341a9dcc546 0x43056d747b6fb249),
     (e 0x8d41cdea3c9b1743 0xa53215ff9e6ed6ea 0x2669efafa20976fe),
     (e 0xa4fb932c8c6005f5 0x12e1091c975015a3 0xfc6d64707160a1e0),
     (e 0xc23af15976790af3 0x29d9da9d0e15fe53 0xc526b9a545adaa4a),
     (e 0x2d1ea809ca35b247 0x46ab55d456449e8f 0x3d619d6840f9ce6d)]

#guard (eqKernel [fe 2, fe 3, fe 4]) =
    [(e 0x7487318548636ffa 0x104be15054f9c970 0x9838154b1a7217e),
     (e 0xe19ce463199bbeab 0x3d97c60a62a2663f 0xbe54a33bf161b600),
     (e 0x1e37011ff0590bf5 0x417ccde534ddbc7e 0x9f56dd4601895e41),
     (e 0xf16d92c2f7889627 0x27567ad1253a2ab4 0x352a2589b800efb7),
     (e 0x8801dc0423f74bd4 0x4a42f1c429ad748d 0x3b75987221284df6),
     (e 0xc113c563a4d14ae9 0xca21c02ab78766b2 0xf3d6dafa1bea70fb),
     (e 0xdf63be56cc597b82 0x14f2418a60ae40d8 0x4c9c234d6bbc1c97),
     (e 0xec30e10a1d56363d 0xdf67e00ad9386b62 0x9994bb65a8310712)]

#guard (multilinearEval ((List.range 8).map fe) [fe 10, fe 11, fe 12]) =
    (e 0xbca1256ff477f64b 0x625ffcf5f0075399 0x1af46b1ee1f7415d)

#guard (multilinearEval kTable (fes 13 4)) =
    (e 0x34ffd6cb8e8988f1 0xca8604399a32af81 0xfb923ada57162173)

#guard (eqEval [fe 20, fe 21, fe 22] [fe 23, fe 24, fe 25]) =
    (e 0xc0f2b18b0773cd0f 0x326bbc9c17ea3be0 0x1b82601b0a7f7e26)

#guard (dot [fe 26, fe 27, fe 28] [fe 29, fe 30, fe 31]) =
    (e 0xbdb04ddfb1e0a46e 0xeb3249201502d601 0x585ea508c62854b7)

#guard (indexMle [fe 32, fe 33, fe 34, fe 35]) =
    (e 0x132494cb3bc463b2 0x3624558675c28ed0 0x9111de27755aab6)

#guard (polyEval [fe 40, fe 41, fe 42, fe 43, fe 44] (fe 45)) =
    (e 0x135b962c7eb72a4d 0xa624b34b0383f4b8 0xdcf22a0b0f465e2e)

#guard (Verifier.gpow 5) =
    (e 0x20 0x0 0x0)

#guard (Verifier.gpow (2 ^ 32 - 1)) =
    (e 0xae3111b3bb81428f 0x0 0x0)

#guard ([0, 5, 11, 16].map (paddingWeight (fes 120 4))) =
    [(e 0x1 0x0 0x0), (e 0x640f7f969c5b2061 0x90deeb5bf84036c7 0xd25ce47a63bd7fdc),
     (e 0xa2ae4697e637e700 0x2ae7b1c3c637f562 0xb87a7de37e6c85f9), (e 0x0 0x0 0x0)]

#guard ([0, 1, 2, 3, 5, 64, 65, 2 ^ 20].map LeanVM.log2Ceil) =
    [0, 0, 1, 2, 3, 6, 7, 20]

#guard ([16, 15, 17, 1, 0, 2 ^ 20].map log2Strict) =
    [some 4, none, none, some 0, none, some 20]

#guard (selectorPoint 13 6) =
    [(e 0x1 0x0 0x0), (e 0x0 0x0 0x0), (e 0x1 0x0 0x0), (e 0x1 0x0 0x0), (e 0x0 0x0 0x0),
     (e 0x0 0x0 0x0)]

/-! ### WHIR helpers (`whir.rs`) -/

#guard ((subspaceRoots 12).map kToNat) =
    [0x1, 0x6, 0x168, 0x1166880, 0x11616686880801b, 0x726b6e3c6e39234e, 0x796adf34d64462c2,
     0xf1060866be6fa9c, 0x6a06f1b0a76acb05, 0xd2d14e471a7186d9, 0x6d55ab94bb5f9605,
     0xd08c5570c6423a2a, 0xa0ca298b954731]

#guard ((subspaceAt 5 samplePoint).map kToNat) =
    [0x97fed3e591e34b82, 0x820abeab5326f91b, 0xa114ae0175dc5efb, 0xbe64d74b712dcf9b,
     0x78e3eabfdbd2fc1f, 0xbbb44a699f093317]

#guard (novelEval (fes 50 7) (subspaceAt 5 samplePoint)) =
    (e 0xb6f010b2bcb2ddf3 0x4ea90edd296a3d9 0x7473dafc9c3d7c2)

/- `2^5 + 1` coefficients: the last weighs `What_5`. -/
#guard (novelEval (fes 50 33) (subspaceAt 5 samplePoint)) =
    (e 0x87e252e36d1b76a7 0xe08d5e4b4a5b7a2e 0xadd8171cb81c28a2)

#guard (foldRow (fes 900 8) (fes 910 3)) =
    (e 0x2d8e4d0a1d3ac974 0xc26bae58cb9810e7 0xf3964ee422d15d5e)

#guard (inducedWeight 5 [3, 17, 30, 0] (powers (fe 60) 4) [fe 61, fe 62, fe 63, fe 64, fe 65]) =
    (e 0x2ac3fadca39d4b81 0x1629ae443f03334e 0x4f97f27d36b81fbf)

#guard (extRow ((List.range 6).map fun i ↦ K.ofBits (fw i 6))) =
    [(e 0xeba31c864270ea40 0x89da963fc1bb6655 0x28120ff94105e26a),
     (e 0xc64989b2c0505e7f 0x6481036c3f9ada94 0x2b87d25bee556a9)]

/- A word short of a lane is dropped. -/
#guard (extRow ((List.range 7).map fun i ↦ K.ofBits (fw i 6))) =
    [(e 0xeba31c864270ea40 0x89da963fc1bb6655 0x28120ff94105e26a),
     (e 0xc64989b2c0505e7f 0x6481036c3f9ada94 0x2b87d25bee556a9)]

/-! ### Ring switching (`ring_switch.rs`) -/

#guard (ringCoefficients (fes 80 8) (fes 88 8)) =
    [(e 0x2e2faff9d6d8908e 0x33b91968d13fd89a 0xcd4f69aaab455c54),
     (e 0xafbb31d805002c63 0x4fdc4f78eef8ae69 0x290dc9aabe7184dc),
     (e 0xf45344ca8c1229b2 0x7c1da5cfa47633ae 0xff73500bbcf6e962),
     (e 0x7ba37b18efcebf68 0x3e478d4354861365 0x566c9d4939b9be8f),
     (e 0x56fe54f2e7af5dd7 0xae4f043b1b164a8c 0x2f74cc70240fb0cc),
     (e 0xf0108fda506641e6 0xb0a5bdb05ffeb1dc 0x93734c21ea147f71),
     (e 0x25afefa8aa501bbd 0xe7d1af71ff243d24 0xdeff30edc35b6e6f),
     (e 0x38dcc31d293c14be 0x48f39a4f2b7eb9aa 0x43cd9159521b4bb0),
     (e 0x34520e8cc1dd9651 0xcf3cfdaeb8abdb8b 0x9dddaa17a85372bb),
     (e 0x1688fc0737bb6b73 0xd8ad5a4fe70b21af 0x1dd81b0f2f02a75d),
     (e 0x67d4ab9fa43588ca 0x7a93ed3b5780a4a3 0xe7bb45d6eaf692b3),
     (e 0xc533353b2f65bd07 0x7c105ecfcdb75a23 0xd4431d279d671b30),
     (e 0x8a594f63fdb9126c 0xc3630dcbc1a22842 0xe07fd310a1c6eccc),
     (e 0xa428362e8cc498a 0x30b3095d428d00de 0x89262ba491fa2abe),
     (e 0x62d68cb27a1bb255 0x3705427054828684 0x7234473ce7f4ca3e),
     (e 0xbb462b41cfc1693b 0x19f904734b18bc3a 0x195c0dca64d23406),
     (e 0x144cffd9bade3e91 0x14fb2b107a450908 0xd7f6f4f84e4dd776),
     (e 0x8c025cd79758b4e6 0x50899ed832d86cbd 0x23ad387c39c1574),
     (e 0x6a289a42532d16d7 0xc49758f5f724df53 0x69cc5199c7f54e33),
     (e 0xcb0191db3ccccf8a 0xae63ff4b3ade46ce 0x858c26170a742564),
     (e 0xb4f810a5da0ee0fc 0x78d5ca8cf57cee08 0x72ee2791ebcaae9e),
     (e 0xeb201e2e28b708d3 0x2b080cb366bb2ed8 0x56328a59387a1ace),
     (e 0x2380184141471e8f 0xeebddf5da93209e0 0x2b815ee09ab58c31),
     (e 0x6c1fdaf72347e7a4 0x5dcca9dd25b85158 0xe01a27711df1ed3c),
     (e 0x87de5cc7e8c05c65 0x3c2dc15614ab980c 0x30e85b5a97e4fafd),
     (e 0xe58734ac25a65ea 0xf34029b6e3cb377b 0xd0eea2f4da108e57),
     (e 0x2f3784da7514b49f 0xf697ba4ac7aad998 0x862d09e8fd585f21),
     (e 0x5a7dff2f1d7fabeb 0xc15f34cca4caf1d3 0x987ab0413045d721),
     (e 0xffa82525428f9327 0xf4a6f3b34fdf47cc 0x1ccc55d65504bdc7),
     (e 0x99dfe921a3038b01 0xb4fa7ae9ac274293 0x5b1a013ee2e11e8e),
     (e 0xb23f9c71fbfda549 0xd392f87b13a3da99 0xab1bbbb87b6008f6),
     (e 0x5083e29d9efdb980 0x545d08b896a2fae3 0x4b9d0ee7c101eec5),
     (e 0x40f33764a768ef56 0x622aa52dfd0fffe 0xf04d357a7ed6af78),
     (e 0xbee5c78d93334efa 0x3b089d08288f95ef 0xef34c4ff6a76a115),
     (e 0xe0029642c2a58f2c 0x279737c707db2bb2 0x9b8e19035b4e3eaa),
     (e 0x557fcd8594677a34 0xb74a37f1eb01187a 0x9be8a3b3e29d1672),
     (e 0x76485100b952004d 0x2072efa5fa9d4bb 0xd099a1640d276fa0),
     (e 0x7a6af89eb75f48dc 0x311c42cce61246a7 0xc1042d5e8e83e9e1),
     (e 0xa349b280959b98fb 0x4176f140bab0f975 0x6d0370719480c625),
     (e 0xd734b92e27ecd667 0xf05238431643dfd8 0x4355e793e07acead),
     (e 0xea7b0834fa2ac83c 0x7088057a67d74cdd 0x5366cca2b2fcb2a1),
     (e 0x82eb9176039c293b 0xbdb69ed086f1aade 0xa758145406da7b3b),
     (e 0x786f6e1d1f487453 0x565a658c233bde98 0x819bd25ff16c70cd),
     (e 0xa6aac13a8a7f3f09 0xdc16cc50a39d1139 0x134bcf37e2bc5010),
     (e 0xb0ab4dc010083214 0xa361b2cd4ff7888b 0xae6cc3b6e1f03fe0),
     (e 0x63fe4cb483b82c8e 0x74b0a77322ace5e 0x71b798b57c36c4da),
     (e 0x3b784000304ac199 0xb7ffd8998b48b1cc 0xaec89d59f4b27987),
     (e 0xdd0e502c3ef47ddf 0xe80c77d8a9a24311 0xfbaf174407a90954),
     (e 0xc143de832b83f60c 0x2bbe30dcd73711dc 0x29c85da0e66495e4),
     (e 0x7fa5989e31546b10 0x6906bad6d46dcc29 0xf6d0f0a2cd62e507),
     (e 0xbf35d67e6b7ee6a 0x2cb0f637bb9f0548 0x1728264df623a8c8),
     (e 0x4ef70bc47caedbc 0x97f5f171fb54fd6 0x88e3ffd28c3d7f3a),
     (e 0x68052fc52d2ae3eb 0x688ed5e44b271f46 0x148279efa82de996),
     (e 0x17871ea9c22a7cda 0xa090bbf59b188f69 0xc1b6dbab8ba22187),
     (e 0x5259a1c96a08efe6 0x8d9f8d18268bb9e0 0xe91de602847c6d23),
     (e 0xd3eb4e779e401f14 0x52d4b6bf538b26f4 0x56c20bf420c7589c),
     (e 0x5f932586024a2c11 0x7f5ea835bd29c838 0xb36e2349a543bae7),
     (e 0x27901c1ffb8c42e3 0x68dd32e8c22bf8b4 0xcf24ef17000e3b66),
     (e 0xdb8c50fbb9a25be7 0xe6aae41df9cead9e 0xf5021d4420250539),
     (e 0xa1c60d298c8a3a32 0x7655a5822770723c 0x32d88bda41594aaa),
     (e 0xeb26b8ac4808b475 0x464048378a4e3843 0x88acaf6913072ef),
     (e 0xa537218b900f0241 0x6688e3586d0e7dac 0x5cf600f4a7354903),
     (e 0x47ae4d8748a346d8 0x9ff7ce5e46898316 0xf03eb9ba64994432),
     (e 0x16a3980cfc34eec1 0xcb72a14455fd0290 0xcd6d9407064b4949)]

#guard (ringPsi (fe 86) (fes 88 8)) =
    (e 0x32bdddb3e1f8f9a0 0x4aa5da0c05790a2f 0x9b88002af8f3fc8f)

#guard (ringTarget (fes 130 64) (fes 80 8) (fes 88 8)) =
    (e 0x93dd43d7b72b5ab6 0x270baf0cc5ce1757 0x261e845f8c052e7a)

#guard (ringWeight (fes 71 4) (fes 75 4) (fes 100 64)) =
    (e 0x6f0eb6aeec94b739 0xa58b39c32b7e22f6 0x7a7dd4c24feb966a)

/- `ring_switch`'s weight `W` at `r' = fes 75 4` -/
#guard (ringWeight (fes 71 4) (fes 75 4) (ringCoefficients (fes 80 8) (fes 88 8))) =
    (e 0xcd2606a243a921c1 0x225377d6e0925353 0x5a93987fe527d13a)

#guard (frobenius8 (fe 87) 3) =
    (e 0xd26d2ca93b08b58d 0x824c8ace66ecf3fd 0x7f865d21a518ace5)

/-! ### Placements (`multilinear.rs`) -/

#guard (stackOffsets [3, 5, 5, 0, 2, 5, 1]) =
    ([96, 0, 32, 110, 104, 64, 108], 7)

#guard (samplePlacement.stackPoint [fe 90, fe 91, fe 92] 9) =
    [(e 0xa0e42a8c192efb90 0x729974beeac1e893 0x444ebef1bc54d596),
     (e 0x3f1ba445987977a5 0x10d0ee786a0c64a8 0xe28638ab3b9f51ab),
     (e 0xdd531dff17c3f3ba 0xaf086831e956e0bd 0x80bdb264bae9cdc0), (e 0x1 0x0 0x0), (e 0x1 0x0 0x0),
     (e 0x0 0x0 0x0), (e 0x1 0x0 0x0), (e 0x0 0x0 0x0), (e 0x0 0x0 0x0)]

#guard (samplePlacement.eqAbove (fes 93 9)) =
    (e 0xb55551000c96060f 0x491ccd354400b340 0x66d12dcfc1d3da0a)

/-! ### The tables (`layout.rs`) -/

-- The Rust numbers `KECCAK`'s words, lanes and counts (`out_17`, `cnt_bc`); here columns alike share a name.

#guard (tables.map Table.columns) =
    [["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "va_2", "vb_0", "vb_1", "vb_2", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"],
     ["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "va_2", "vb_0", "vb_1", "vb_2", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"],
     ["pc", "fp", "o", "k_0", "k_1", "k_2", "cnt", "cnt_bc"],
     ["pc", "fp", "o1", "o2", "o3", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"],
     ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w", "b"],
     List.replicate 64 "out" ++ List.replicate 61 "inw" ++ List.replicate 25 "in" ++
       ["pc", "fp", "F", "o_0", "o_1", "o_2", "o_3", "o_4", "o_5", "o_6", "o_7", "o_8", "o_cap", "o_out"] ++
       List.replicate 27 "cnt"]

#guard (tableWidths) =
    [15, 15, 8, 13, 14, 191]

#guard (globalColumnBases) =
    [6, 21, 36, 44, 57, 71]

#guard (tableLogFloors) =
    [0, 0, 0, 0, 0, 9]

#guard (tables.map Table.countColumns) =
    [[11, 12, 13, 14], [11, 12, 13, 14], [6, 7], [9, 10, 11, 12], [8, 9, 10, 11], List.range' 164 27]

#guard (tables.map fun t ↦ t.padding.map eToNat) =
    [15, 15, 8, 13, 14].map (List.replicate · 0) ++
      [[17376452488221285863, 9571781953733019530, 15391093639620504046, 13624874521033984333, 10027350355371872343,
       18417369716475457492, 10448040663659726788, 10113917136857017974, 12479658147685402012, 3500241080921619556,
       16959053435453822517, 12224711289652453635, 9342009439668884831, 4879704952849025062, 140226327413610143,
       424854978622500449, 7259519967065370866, 7004910057750291985, 13293599522548616907, 10105770293752443592,
       10668034807192757780, 1747952066141424100, 1654286879329379778, 8500057116360352059, 16929593379567477321,
       2407088353, 1200288037, 3438883776, 2850981077, 639542874, 1229837720, 1194356608, 3495410965, 1308975699,
       1876200232, 2754445198, 1204092823, 3852510278, 779522302, 3658274329, 94145627, 2801212185, 4234456368,
       1521995919, 3593810067, 2839487255, 553904986, 3861253489, 1432332710, 2081872847, 3357966757, 835519303,
       1453278136, 790237605, 2925593074, 1666851289, 1894909413, 4277308617, 25790, 56807, 18314, 43502, 53335,
       42586] ++
        List.replicate 127 0]

/- `build_layout`'s virtual columns: `KECCAK`'s output words and input words (`outputs`) -/
#guard (keccakVirtualColumns) =
    List.range' 71 164

/-! ### `build_layout` on the sample (`bus.rs`, `layout.rs`) -/

#guard (sampleLayout.tableLogHeights) =
    [2, 1, 1, 2, 2, 9]

#guard (sampleLayout.stackLog) =
    19

#guard (sampleLayout.logBytecode) =
    1

#guard (sampleLayout.placements.map (·.map fun p ↦ (p.variableCount, p.index))) =
    [some (16, 0), some (16, 65536), some (16, 131072), some (16, 196608), some (1, 308904), some (15, 262144),
     some (2, 308736), some (2, 308740), some (2, 308744), some (2, 308748), some (2, 308752), some (2, 308756),
     some (2, 308760), some (2, 308764), some (2, 308768), some (2, 308772), some (2, 308776), some (2, 308780),
     some (2, 308784), some (2, 308788), some (2, 308792), some (1, 308906), some (1, 308908), some (1, 308910),
     some (1, 308912), some (1, 308914), some (1, 308916), some (1, 308918), some (1, 308920), some (1, 308922),
     some (1, 308924), some (1, 308926), some (1, 308928), some (1, 308930), some (1, 308932), some (1, 308934),
     some (1, 308936), some (1, 308938), some (1, 308940), some (1, 308942), some (1, 308944), some (1, 308946),
     some (1, 308948), some (1, 308950), some (2, 308796), some (2, 308800), some (2, 308804), some (2, 308808),
     some (2, 308812), some (2, 308816), some (2, 308820), some (2, 308824), some (2, 308828), some (2, 308832),
     some (2, 308836), some (2, 308840), some (2, 308844), some (2, 308848), some (2, 308852), some (2, 308856),
     some (2, 308860), some (2, 308864), some (2, 308868), some (2, 308872), some (2, 308876), some (2, 308880),
     some (2, 308884), some (2, 308888), some (2, 308892), some (2, 308896), some (2, 308900)] ++
    List.replicate 164 none ++
    [some (9, 294912), some (9, 295424), some (9, 295936), some (9, 296448), some (9, 296960), some (9, 297472),
     some (9, 297984), some (9, 298496), some (9, 299008), some (9, 299520), some (9, 300032), some (9, 300544),
     some (9, 301056), some (9, 301568), some (9, 302080), some (9, 302592), some (9, 303104), some (9, 303616),
     some (9, 304128), some (9, 304640), some (9, 305152), some (9, 305664), some (9, 306176), some (9, 306688),
     some (9, 307200), some (9, 307712), some (9, 308224)]

#guard (blockProbe sampleLayout.push) =
    [(2, 0, 3, (e 0x295f303850cc44ae 0x2a75f12fa9759b1f 0x8d1125d19e1d7bb9)),
     (2, 0, 9, (e 0xedf31ca2a5aeb794 0xc5f4f6cee8ff67c4 0xe528ff9c358a2f2e)),
     (2, 0, 6, (e 0xc075807cea5391e6 0x45b4d3b13324285f 0x37a448cdfa07b1e8)),
     (2, 0, 6, (e 0x8e56ac23c73d6fad 0xe71e806358deb151 0xe10275b0cef82904)),
     (2, 0, 6, (e 0xae07e3f503f3500d 0x557572d8f9b4c066 0x43beb1b37255bfd1)),
     (1, 1, 3, (e 0x295f303850cc44ae 0x2a75f12fa9759b1f 0x8d1125d19e1d7bb9)),
     (1, 1, 9, (e 0xa961aa7f6e20ddeb 0x5548538ed22c297b 0xb012a9933dca2dc7)),
     (1, 1, 6, (e 0xc075807cea5391e6 0x45b4d3b13324285f 0x37a448cdfa07b1e8)),
     (1, 1, 6, (e 0x8e56ac23c73d6fad 0xe71e806358deb151 0xe10275b0cef82904)),
     (1, 1, 6, (e 0x428c6b7038d05f6b 0xa7b0a0e69f961918 0x4d7d8041bbefec3c)),
     (1, 2, 3, (e 0x295f303850cc44ae 0x2a75f12fa9759b1f 0x8d1125d19e1d7bb9)),
     (1, 2, 9, (e 0xdd943ffb420a88b3 0x9bb7754d3264ee59 0x24601c10e20f984d)),
     (1, 2, 6, (e 0x667ebdf7f01724dd 0xd09e2e1ecdea85b9 0x7e8169447f73cf3b)),
     (2, 3, 3, (e 0x295f303850cc44ae 0x2a75f12fa9759b1f 0x8d1125d19e1d7bb9)),
     (2, 3, 9, (e 0x7061e13c578aa6da 0x448732fe70f01d09 0xaa997924453d00a2)),
     (2, 3, 6, (e 0x1dccf6acc3bc3a52 0xe5010b0ca4552830 0xad506e6347d96bae)),
     (2, 3, 6, (e 0xe384405986ae6db3 0x2509554199b0263a 0xd58c7f0e2362eabc)),
     (2, 3, 6, (e 0xd47564a87c2ea1ef 0x175469e735a07beb 0xe6bb138c8cf55add)),
     (2, 4, 3, (e 0x2a620b88289f92f9 0xa356282ef1076929 0x4c3a74498ad38e95)),
     (2, 4, 9, (e 0x2f105080de04647c 0x8e57d5862349c84c 0xa98f8689116eb156)),
     (2, 4, 6, (e 0xe830f8eef2f6ad55 0xc08ddeba64d34674 0xc55a4021e18ecaca)),
     (2, 4, 6, (e 0xaa491a07c444d14a 0x487ed1b20d9c060e 0x44f2c76fa9f7bf5a)),
     (2, 4, 6, (e 0x828ba7871753914 0x36c4c4d664bde020 0xceee367e0f161c65)),
     (2, 4, 3, (e 0x50c22baf12b54e26 0xc1efbcf0de012bb8 0xf014d9b218d9cbc0)),
     (9, 5, 3, (e 0x6e7f8bcdaa620531 0x63a87afdc26307d0 0x8c9becc6664199d9)),
     (9, 5, 16, (e 0xcf33a5da68e83082 0x41e1f878da4423f6 0x5e9f80d168187f08)),
     (9, 5, 6, (e 0xf42047a71b6a98ba 0xbc051ddb23eb1087 0x34265205dc06be81)),
     (9, 5, 6, (e 0x8ba9196ffc4735e7 0xb5f0e144ff9fc992 0xe141fcc618f9782b)),
     (9, 5, 6, (e 0x4dfe5dd45bc7fbb3 0x41ddb1d69d54015c 0x4883b4a0fdd8511f)),
     (9, 5, 6, (e 0x6fd716a7c088f545 0x73de6ffc0491dbf2 0x2a1ba4af41588279)),
     (9, 5, 6, (e 0xeafd26ee1ffbec5e 0xff5ad62be4693025 0xc9bac4af7796e0cd)),
     (9, 5, 6, (e 0xbc40987bc032287b 0x7ce8e74c80b712df 0xa2f4e96051f3fe59)),
     (9, 5, 6, (e 0x57e93ae652a4491c 0x19bc68ae1247c617 0xe3d97edea417076e)),
     (9, 5, 6, (e 0xc58134c4bdd74d29 0x4571f128e7df2021 0x5ce6cbb40d4130f0)),
     (9, 5, 6, (e 0x7a31a105c08c4f73 0x48eea6854e69a4a1 0xd5611d8f595b801a)),
     (9, 5, 6, (e 0xe28accab31db2a19 0x86f67e18adc7df40 0xcb9f44399fea2762)),
     (9, 5, 6, (e 0xc8e0f1355be627bc 0xa3b1977dfd3aba30 0xcea6926d1ab22c3d)),
     (9, 5, 6, (e 0xc5f59891ae568e06 0xe72c067094046c08 0x40221f7a2b390ded)),
     (9, 5, 6, (e 0xbe11802e0a72e570 0x11784475c97ac87b 0xc36e1026ee6e9767)),
     (9, 5, 6, (e 0x49694314d8c9edcb 0xfd30b7f11868bbdd 0x85c553014445c84f)),
     (9, 5, 6, (e 0x2921f7ca5477d78 0x6eaf207fc2c212dc 0xc7eea681b55f495f)),
     (9, 5, 6, (e 0xdbfe39ec31bb2f97 0x5c024ad1a8e197b0 0x212daec9755528c)),
     (9, 5, 6, (e 0xac5997bc30ae158c 0xb99355f8089a7e2a 0x4cda290d46db9856)),
     (9, 5, 6, (e 0x4f7585210834755f 0x9b2415f05ee120f4 0xab83c9a3ff9f0fd5)),
     (9, 5, 6, (e 0xe39a06a5719479a7 0x67114cb2e1e5a25e 0x29325a2942f0b923)),
     (9, 5, 6, (e 0x51074e70f62d82c8 0x29304f7a9de37c89 0x48c05054399446e0)),
     (9, 5, 6, (e 0x8284397f30982fdc 0x766ee652acbb6c 0xfccf7a2e3c5c7bf6)),
     (9, 5, 6, (e 0xd7dc1890ae654f23 0x41b192f6ac4f40dd 0xd74f994e46a2d6b1)),
     (9, 5, 6, (e 0xa4f57852c8a60a28 0x5e31399116ad293f 0xe86db986f9eda920)),
     (9, 5, 6, (e 0xfb2e48091f0dbef7 0xc94fa92ecb972e0 0x9298ac22d5a00286)),
     (9, 5, 6, (e 0x4e85675e7205fbd5 0xa800c7a753ebd4d0 0x454fe3cc69fe694a)),
     (9, 5, 6, (e 0x36531e7241531a3c 0x5748efb7dce81999 0x6dbfa84efec206f))]

#guard (blockProbe sampleLayout.pull) =
    [(2, 0, 3, (e 0xa2064c999c552c7a 0xa625e23b836e1f30 0x3a85996546700198)),
     (2, 0, 9, (e 0x8a39d21e2195222f 0xa8381fa57bf3cb14 0x58b1482211f54409)),
     (2, 0, 6, (e 0x82f1497391a3d8bd 0xbb1f097c5b6ae05 0xe386a193aece1d8c)),
     (2, 0, 6, (e 0x8ac461d703ce7f2a 0x41b48880e9fe47bf 0xca86f4d1074bf0af)),
     (2, 0, 6, (e 0x50223f593589df6d 0x1001e52c4f785b4a 0xab78958c806477a4)),
     (1, 1, 3, (e 0xa2064c999c552c7a 0xa625e23b836e1f30 0x3a85996546700198)),
     (1, 1, 9, (e 0xceab64c3ea1b4850 0x3884bae5412085ab 0xd8b1e2d19b546e0)),
     (1, 1, 6, (e 0x82f1497391a3d8bd 0xbb1f097c5b6ae05 0xe386a193aece1d8c)),
     (1, 1, 6, (e 0x8ac461d703ce7f2a 0x41b48880e9fe47bf 0xca86f4d1074bf0af)),
     (1, 1, 6, (e 0xbca9b7dc0eaad00b 0xe2c43712295a8234 0xa5bba47e49de2449)),
     (1, 2, 3, (e 0xa2064c999c552c7a 0xa625e23b836e1f30 0x3a85996546700198)),
     (1, 2, 9, (e 0x9f65390701977326 0x9a150c936b0b672f 0x2ed2de50fe4a1858)),
     (1, 2, 6, (e 0xd6c08b719f317415 0x7b76af9bc85d3bf1 0xaad7604cf772c3ba)),
     (2, 3, 3, (e 0xa2064c999c552c7a 0xa625e23b836e1f30 0x3a85996546700198)),
     (2, 3, 9, (e 0x74f32cc89379b65d 0xe22d3a1dc1d0ebe7 0x811df8458c8ed909)),
     (2, 3, 6, (e 0xfad82c8dd4b2532a 0x57bd33dae51cacf9 0x37372f0bb588649e)),
     (2, 3, 6, (e 0xf15317149f4eda8e 0xaf18ece42f3c2c2d 0x722bcf5ff7e8a4ec)),
     (2, 3, 6, (e 0x96f1ada707dee8b4 0x59514ac1c332fdb1 0x3299fad2d83cf6b9)),
     (2, 4, 3, (e 0xa2064c999c552c7a 0xa625e23b836e1f30 0x3a85996546700198)),
     (2, 4, 9, (e 0x6d94998fa5f42d27 0xc052f6a0d5db4e16 0x7dad6fd745a71d32)),
     (2, 4, 6, (e 0x262baccc1718a4 0x457b5901855f9bdb 0x332382ae6a3b42c)),
     (2, 4, 6, (e 0x4d5dc026d34ab832 0xfac2e9644cd582c7 0xde9586075ba6b06a)),
     (2, 4, 6, (e 0x1affed3568958e29 0xbcd57d73d231ea37 0x6949862fdb9c5235)),
     (2, 4, 3, (e 0x8 0x0 0x0)),
     (9, 5, 3, (e 0x80efd381e7ec9f87 0x5b26d7781904d440 0xb178399480c3a1d3)),
     (9, 5, 16, (e 0xd53b1d5230102558 0x9d8306974be70146 0x7d6ed044000b2366)),
     (9, 5, 6, (e 0x224a9beb213dfc25 0x3b1ec56189d00da0 0xe863efa20d5fdd24)),
     (9, 5, 6, (e 0x504bc2708ab35a2d 0x5b26447d899f8345 0x364deb2cdfbf164c)),
     (9, 5, 6, (e 0x3dec9f6868b08eb2 0xc5c0d1b115e32e50 0x5780badecc2985d2)),
     (9, 5, 6, (e 0xc91bfb3ede7e3c7f 0x75625dd467e349d4 0x5bc1ba3a46394c33)),
     (9, 5, 6, (e 0x4befc2a532a47e35 0xd3e72b44b47b0d99 0x326601d5985b2ca3)),
     (9, 5, 6, (e 0x8c3373be7c467d75 0x6c31dcb195f760d7 0x818c36d2f1fab4cf)),
     (9, 5, 6, (e 0x1678b0118fff8ca2 0x80fd2598637d5dd1 0x7cb4329126484970)),
     (9, 5, 6, (e 0xe449e4315ef8d5f7 0x29befcab36fb41c5 0x3749e35d2e8f6ef5)),
     (9, 5, 6, (e 0xa27c39d6424bf96d 0x3d4f971fd783a26d 0x8c940dca79320c59)),
     (9, 5, 6, (e 0xa953efd20da69f47 0x68c1cae0dac6481e 0x8e2894061751fbd8)),
     (9, 5, 6, (e 0x59a8f3a8a48e25a5 0x9e5f79adb7a404e2 0x555ec923bb869bae)),
     (9, 5, 6, (e 0x5461c0a8fa181069 0x94a1b04720f3906b 0x787f621cbd098b72)),
     (9, 5, 6, (e 0xf4c392ff07c0dfc9 0x1e636b962697728f 0x20459dd70edbad77)),
     (9, 5, 6, (e 0x5a2206aee8ba3182 0x875741cbd9cf54a6 0x69ac2b74cdd82831)),
     (9, 5, 6, (e 0x53fc5a3c43f347e6 0xeeb504755f69373d 0x2c3d04c582a2099d)),
     (9, 5, 6, (e 0x1bae1e5398f29d3 0x33d9cd2f3b467b75 0xb2fec8d84fe2608f)),
     (9, 5, 6, (e 0xdca24cd0fde6a388 0x301fa28a35a9e0bf 0xaf4e83db8065b2f4)),
     (9, 5, 6, (e 0x92072b2ba4c535e7 0xacab65e52871f28e 0xa52a49b67c36be79)),
     (9, 5, 6, (e 0x8f36793c1598ad6b 0x185ab1f032318bc8 0xb90d66e8bafe0047)),
     (9, 5, 6, (e 0x22ba1b3a80d8898a 0x137237f714c3ac9a 0xfc6dc9ff60dbc3a0)),
     (9, 5, 6, (e 0xc1c8b659c2c1edd6 0x47cf53920d83edb4 0x4bdf3a1cfa52bff9)),
     (9, 5, 6, (e 0xf50b294847a4cf5 0x1fbf8cc1e6683f15 0x3b7f4debb17e615d)),
     (9, 5, 6, (e 0x86ff5c48e76261d1 0x344d077b574eea59 0x8a27d0f2c05d9305)),
     (9, 5, 6, (e 0x9e00ac29e7709992 0xd98bf609f0a2f5e7 0x2fe587735c4d2106)),
     (9, 5, 6, (e 0x1fe903b74c87ddc5 0xa7d5dfa0a51a14a6 0xeae09082b96a0870)),
     (9, 5, 6, (e 0xdf8d54a421ce7351 0x9d3b7e6c9bb62f1d 0x8726bf626258162c))]

#guard (blockProbe sampleLayout.count) =
    [(2, 0, 1, (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80 0xc87479ee6897b83)),
     (2, 0, 1, (e 0x7542cf2c2ae1d92 0xd909772594410a95 0xaabec15865d3f798)),
     (2, 0, 1, (e 0xa58ba6ac41f899a7 0x7740f0df138b86aa 0x48f63b11e51e73ad)),
     (2, 0, 1, (e 0x43c32065c14315bc 0x15786a9892d602bf 0xe72db4cb6468efc2)),
     (1, 1, 1, (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80 0xc87479ee6897b83)),
     (1, 1, 1, (e 0x7542cf2c2ae1d92 0xd909772594410a95 0xaabec15865d3f798)),
     (1, 1, 1, (e 0xa58ba6ac41f899a7 0x7740f0df138b86aa 0x48f63b11e51e73ad)),
     (1, 1, 1, (e 0x43c32065c14315bc 0x15786a9892d602bf 0xe72db4cb6468efc2)),
     (1, 2, 1, (e 0x52075299c6ef3514 0x23bc9ccc98822217 0xf571e6ff6a150f1a)),
     (1, 2, 1, (e 0xf03ecc534639b129 0xc1f4168617cc9e2c 0x93a960b8e95f8b2f)),
     (2, 3, 1, (e 0x2cadbfc644cea953 0xfe6309f916619656 0xd018542be7f48359)),
     (2, 3, 1, (e 0xcae5397fc4192568 0x9c9a83b295ac126b 0x6e4fcde5673eff6e)),
     (2, 3, 1, (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80 0xc87479ee6897b83)),
     (2, 3, 1, (e 0x7542cf2c2ae1d92 0xd909772594410a95 0xaabec15865d3f798)),
     (2, 4, 1, (e 0x8e76460cc5842d3e 0x602b903f97171a41 0x31e0da7268aa0744)),
     (2, 4, 1, (e 0x2cadbfc644cea953 0xfe6309f916619656 0xd018542be7f48359)),
     (2, 4, 1, (e 0xcae5397fc4192568 0x9c9a83b295ac126b 0x6e4fcde5673eff6e)),
     (2, 4, 1, (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80 0xc87479ee6897b83)),
     (9, 5, 1, (e 0xf844731656e7ca0a 0xc9f9bd49287ab70d 0x9baf077bfa0da410)),
     (9, 5, 1, (e 0x967beccfd632461f 0x68313702a7c53322 0x39e6813579582025)),
     (9, 5, 1, (e 0x34b36689557cc234 0x668b0bc270faf37 0xd81dfaeef8a29c3a)),
     (9, 5, 1, (e 0xd2eae042d4c73e49 0xa4a02a75a65a2b4c 0x765574a877ed184f)),
     (9, 5, 1, (e 0x712259fc5411ba5e 0x42d7a42f25a4a761 0x148cee61f7379464)),
     (9, 5, 1, (e 0xf59d3b5d35c3673 0xe10f1de8a4ef2376 0xb2c4681b76821079)),
     (9, 5, 1, (e 0xad914d6f52a6b288 0x7f4697a224399f8b 0x50fbe1d4f5cc8c8e)),
     (9, 5, 1, (e 0x4bc8c728d1f12e9d 0x1d7e115ba3841ba0 0xef335b8e751708a3)),
     (9, 5, 1, (e 0xea0040e2513baab2 0xbbb58b1522ce97b5 0x8d6ad547f46184b8)),
     (9, 5, 1, (e 0x8837ba9bd08626c7 0x59ed04cea21913ca 0x2ba24f0173ac00cd)),
     (9, 5, 1, (e 0x266f34554fd0a2dc 0xf8247e8821638fdf 0xc9d9c8baf2f67ce2)),
     (9, 5, 1, (e 0xc4a6ae0ecf1b1ef1 0x965bf841a0ae0bf4 0x681142747240f8f7)),
     (9, 5, 1, (e 0x62de27c84e659b06 0x349371fb1ff88809 0x648bc2df18b750c)),
     (9, 5, 1, (e 0x115a181cdb0171b 0xd2caebb49f43041e 0xa48035e770d5f121)),
     (9, 5, 1, (e 0x9f4d1b3b4cfa9330 0x7102656e1e8d8033 0x42b7afa0f0206d36)),
     (9, 5, 1, (e 0x3d8494f4cc450f45 0xf39df279dd7fc48 0xe0ef295a6f6ae94b)),
     (9, 5, 1, (e 0xdbbc0eae4b8f8b5a 0xad7158e11d22785d 0x7f26a313eeb56560)),
     (9, 5, 1, (e 0x79f38867cada076f 0x4ba8d29a9c6cf472 0x1d5e1ccd6dffe175)),
     (9, 5, 1, (e 0x182b02214a248384 0xe9e04c541bb77087 0xbb959686ed4a5d8a)),
     (9, 5, 1, (e 0xb6627bdac96eff99 0x8817c60d9b01ec9c 0x59cd10406c94d99f)),
     (9, 5, 1, (e 0x5499f59448b97bae 0x264f3fc71a4c68b1 0xf80489f9ebdf55b4)),
     (9, 5, 1, (e 0xf2d16f4dc803f7c3 0xc486b9809996e4c6 0x963c03b36b29d1c9)),
     (9, 5, 1, (e 0x9108e907474e73d8 0x62be333a18e160db 0x34737d6cea744dde)),
     (9, 5, 1, (e 0x2f4062c0c698efed 0xf5acf3982bdcf0 0xd2aaf72669bec9f3)),
     (9, 5, 1, (e 0xcd77dc7a45e36c02 0x9f2d26ad17765905 0x70e270dfe9094608)),
     (9, 5, 1, (e 0x6baf5633c52de817 0x3d64a06696c0d51a 0xf19ea996853c21d)),
     (9, 5, 1, (e 0x9e6cfed4478642c 0xdb9c1a20160b512f 0xad516452e79e3e32))]

#guard (busProbe [0, 1, 16, 1] sampleLayout.push) =
    (17,
     [(0, 79956), (1, 79936), (16, 0), (1, 79938), (2, 79872), (2, 79876), (2, 79880), (2, 79884), (2, 79888),
      (1, 79940), (1, 79942), (1, 79944), (1, 79946), (1, 79948), (1, 79950), (1, 79952), (1, 79954), (2, 79892),
      (2, 79896), (2, 79900), (2, 79904), (2, 79908), (2, 79912), (2, 79916), (2, 79920), (2, 79924), (2, 79928),
      (2, 79932), (9, 65536), (9, 66048), (9, 66560), (9, 67072), (9, 67584), (9, 68096), (9, 68608), (9, 69120),
      (9, 69632), (9, 70144), (9, 70656), (9, 71168), (9, 71680), (9, 72192), (9, 72704), (9, 73216), (9, 73728),
      (9, 74240), (9, 74752), (9, 75264), (9, 75776), (9, 76288), (9, 76800), (9, 77312), (9, 77824), (9, 78336),
      (9, 78848), (9, 79360)])

#guard (busProbe [0, 1, 16, 1] sampleLayout.pull) =
    (17,
     [(0, 79956), (1, 79936), (16, 0), (1, 79938), (2, 79872), (2, 79876), (2, 79880), (2, 79884), (2, 79888),
      (1, 79940), (1, 79942), (1, 79944), (1, 79946), (1, 79948), (1, 79950), (1, 79952), (1, 79954), (2, 79892),
      (2, 79896), (2, 79900), (2, 79904), (2, 79908), (2, 79912), (2, 79916), (2, 79920), (2, 79924), (2, 79928),
      (2, 79932), (9, 65536), (9, 66048), (9, 66560), (9, 67072), (9, 67584), (9, 68096), (9, 68608), (9, 69120),
      (9, 69632), (9, 70144), (9, 70656), (9, 71168), (9, 71680), (9, 72192), (9, 72704), (9, 73216), (9, 73728),
      (9, 74240), (9, 74752), (9, 75264), (9, 75776), (9, 76288), (9, 76800), (9, 77312), (9, 77824), (9, 78336),
      (9, 78848), (9, 79360)])

#guard (busProbe [] sampleLayout.count) =
    (14,
     [(2, 13824), (2, 13828), (2, 13832), (2, 13836), (1, 13872), (1, 13874), (1, 13876), (1, 13878), (1, 13880),
      (1, 13882), (2, 13840), (2, 13844), (2, 13848), (2, 13852), (2, 13856), (2, 13860), (2, 13864), (2, 13868),
      (9, 0), (9, 512), (9, 1024), (9, 1536), (9, 2048), (9, 2560), (9, 3072), (9, 3584), (9, 4096), (9, 4608),
      (9, 5120), (9, 5632), (9, 6144), (9, 6656), (9, 7168), (9, 7680), (9, 8192), (9, 8704), (9, 9216), (9, 9728),
      (9, 10240), (9, 10752), (9, 11264), (9, 11776), (9, 12288), (9, 12800), (9, 13312)])

/-! ### `derive_config` (`whir.rs`) -/

/-- `derive_config(log_n, rate)` for every admissible pair: folds, rates, queries. -/
def refConfigs : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) :=
  [(16, 1, [6, 4, 4], [1, 4, 7], [222, 56, 30]),
   (16, 2, [6, 4, 4], [2, 5, 8], [111, 45, 27]),
   (16, 3, [6, 4, 4], [3, 6, 9], [74, 37, 24]),
   (16, 4, [6, 4, 4], [4, 7, 10], [56, 32, 22]),
   (17, 1, [6, 4, 4], [1, 4, 7], [222, 56, 31]),
   (17, 2, [6, 4, 4], [2, 5, 8], [111, 45, 28]),
   (17, 3, [6, 4, 4], [3, 6, 9], [74, 37, 25]),
   (17, 4, [6, 4, 4], [4, 7, 10], [56, 32, 22]),
   (18, 1, [6, 4, 4], [1, 4, 7], [222, 56, 32]),
   (18, 2, [6, 4, 4], [2, 5, 8], [112, 45, 28]),
   (18, 3, [6, 4, 4], [3, 6, 9], [75, 37, 25]),
   (18, 4, [6, 4, 4], [4, 7, 10], [56, 32, 22]),
   (19, 1, [6, 4, 4], [1, 4, 7], [222, 56, 32]),
   (19, 2, [6, 4, 4], [2, 5, 8], [112, 45, 28]),
   (19, 3, [6, 4, 4], [3, 6, 9], [75, 37, 25]),
   (19, 4, [6, 4, 4], [4, 7, 10], [56, 32, 23]),
   (20, 1, [6, 4, 4, 4], [1, 4, 7, 10], [222, 56, 32, 22]),
   (20, 2, [6, 4, 4, 4], [2, 5, 8, 11], [112, 45, 28, 20]),
   (20, 3, [6, 4, 4, 4], [3, 6, 9, 12], [75, 37, 25, 18]),
   (20, 4, [6, 4, 4, 4], [4, 7, 10, 13], [56, 32, 23, 17]),
   (21, 1, [6, 4, 4, 4], [1, 4, 7, 10], [223, 56, 32, 22]),
   (21, 2, [6, 4, 4, 4], [2, 5, 8, 11], [112, 45, 28, 20]),
   (21, 3, [6, 4, 4, 4], [3, 6, 9, 12], [75, 37, 25, 19]),
   (21, 4, [6, 4, 4, 4], [4, 7, 10, 13], [56, 32, 23, 17]),
   (22, 1, [6, 4, 4, 4], [1, 4, 7, 10], [223, 56, 32, 22]),
   (22, 2, [6, 4, 4, 4], [2, 5, 8, 11], [112, 45, 28, 21]),
   (22, 3, [6, 4, 4, 4], [3, 6, 9, 12], [75, 37, 25, 19]),
   (22, 4, [6, 4, 4, 4], [4, 7, 10, 13], [56, 32, 23, 17]),
   (23, 1, [6, 4, 4, 4], [1, 4, 7, 10], [223, 56, 32, 23]),
   (23, 2, [6, 4, 4, 4], [2, 5, 8, 11], [112, 45, 28, 21]),
   (23, 3, [6, 4, 4, 4], [3, 6, 9, 12], [75, 38, 25, 19]),
   (23, 4, [6, 4, 4, 4], [4, 7, 10, 13], [56, 32, 23, 18]),
   (24, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [223, 56, 32, 23, 17]),
   (24, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [112, 45, 28, 21, 16]),
   (24, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [75, 38, 25, 19, 15]),
   (24, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [56, 32, 23, 18, 14]),
   (25, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [223, 56, 32, 23, 17]),
   (25, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [112, 45, 28, 21, 16]),
   (25, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [75, 38, 25, 19, 15]),
   (25, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [56, 32, 23, 18, 14]),
   (26, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [223, 56, 32, 23, 17]),
   (26, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [112, 45, 28, 21, 16]),
   (26, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [75, 38, 25, 19, 15]),
   (26, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [56, 32, 23, 18, 14]),
   (27, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [223, 56, 32, 23, 18]),
   (27, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [112, 45, 28, 21, 16]),
   (27, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [75, 38, 25, 19, 15]),
   (27, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [56, 32, 23, 18, 14]),
   (28, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [223, 56, 32, 23, 18, 14]),
   (28, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [112, 45, 28, 21, 16, 13]),
   (28, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [75, 38, 25, 19, 15, 13]),
   (28, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [56, 32, 23, 18, 14, 12]),
   (29, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [223, 56, 32, 23, 18, 14]),
   (29, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [112, 45, 28, 21, 16, 13]),
   (29, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [75, 38, 25, 19, 15, 13]),
   (29, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [56, 32, 23, 18, 14, 12]),
   (30, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [223, 56, 32, 23, 18, 14]),
   (30, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [112, 45, 28, 21, 16, 13]),
   (30, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [75, 38, 25, 19, 15, 13]),
   (30, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [56, 32, 23, 18, 14, 12]),
   (31, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [223, 56, 32, 23, 18, 14]),
   (31, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [112, 45, 28, 21, 16, 14]),
   (31, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [75, 38, 25, 19, 15, 13]),
   (31, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [56, 32, 23, 18, 14, 12]),
   (32, 1, [6, 4, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16, 19], [223, 56, 32, 23, 18, 14, 12]),
   (32, 2, [6, 4, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17, 20], [112, 45, 28, 21, 16, 14, 11]),
   (32, 3, [6, 4, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18, 21], [75, 38, 25, 19, 15, 13, 11]),
   (32, 4, [6, 4, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19, 22], [56, 32, 23, 18, 14, 12, 10])]

#guard refConfigs.length = 68
#guard refConfigs.all fun (n, r, folds, rates, queries) ↦
  decide ((Whir.ladder n r).map (fun ls ↦
    (ls.map (·.fold), ls.map (·.logInvRate), ls.map (·.queries))) = some (folds, rates, queries))

/-! ### Keccak GKR and the RMFE (`keccak.rs`) -/

#guard (alongPairs.map fun (j, k) ↦ keccakAlong j k) =
    [64, 319, 192, 127, 1064, 1535, 1280]

#guard (transposeProbe) =
    (1600,
     [(e 0xca8abc6d967083b1 0x23e90670f9332354 0xf6e220ad94161c47), (e 0xe18c283116a57e56 0x3d63a0587881af69 0xc54b99b0a60ab8c)],
     (e 0x9957ef50a4776ca3 0x29facd4353569cf0 0xa17e5a9bd314d8c4))

#guard (keccakInstanceWeights (fe 600)) =
    [(e 0xabf76e47f0538fe3 0x25c59b093b738419 0xa078d3a21966422f),
     (e 0xaa15ec70e967a4f9 0x90baaedf5703239d 0x52289def6d60ee2e),
     (e 0x12fe76f613f4585f 0xf937853a55de468b 0x25c93ea9b9df7e59),
     (e 0x1dc48c30a766e0fe 0xb53d94e9881cdaad 0x4c1957abaf45ba7f),
     (e 0xb7efb58bfffb136b 0xb1905f6529f0cc14 0x11d24bf6d67b619d),
     (e 0xd7a307cede31f29a 0x50df91ec5e0d0252 0xf4d77942c78a6beb),
     (e 0x97cb741f6b59cadd 0x87779aa014ec0dd1 0x851772f64f90c6da),
     (e 0x77fbb2d0cedf2b37 0x70e2253e144298ed 0xffbabe05fc4c8caf),
     (e 0x8d43b725fccc5d3d 0xf897c5d8a269a8a2 0x53cc92cf4f9e50a0),
     (e 0x1a7d105c173d0fdd 0x4f761d7fb86338d7 0x12bba7e7208a6c62),
     (e 0xb804dcd11bb21a98 0xd2bfc0917515037 0xbac7572c28cdd784),
     (e 0xefd10d90052a38a1 0xbfe33fb9531accc0 0xb7c17643504a6bdc),
     (e 0x5038636ecfaa2cb0 0x7e32c36af721e9 0x751c4d914b60f03f),
     (e 0x7ce5a398eacfaa54 0xad8c86a7032429d1 0xd9486452839663fd),
     (e 0xd972d9438d33a47b 0x7f303cbb60543024 0xbb95675af8f83f41),
     (e 0xe715d527918f04f1 0x706dda4850a86d5b 0x21e60ce9386aa849)]

#guard [keccakLayerPoint (fe 600), keccakLayerPoint (fe 601)] =
    [(e 0xae89eba8f042edbd 0x4ca60837254571fb 0xdc4b31d5016f23f4),
     (e 0x9a13b62bf747779d 0xeed30067b9cfa1a3 0x92e9de8106edd73e)]

-- Two probes in one evaluation, which computes the powers of `fe 620` once.
#guard [slotProbe 0 2, slotProbe 1 1] =
    [(64, (e 0xf5d50668b4073cd1 0xb5ec06f4b64e4d6c 0xde6010ea49e4c3ed)),
     (64, (e 0xa1c1435a83e2bf7f 0x9da8e581e6a0cd7c 0x1b0aafd21bcb846))]

#guard (inputSliceProbe) =
    (64, (e 0x4724e363795b25df 0x33debc326dc39430 0x76ba5b2ddb1b554d))

#guard (outputWeightsProbe) =
    (1600, (e 0xbee2dfe1113d805c 0xc28f88d07c080f14 0x810b497391877b8c))

#guard (rmfeEmbed) =
    [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x4be6e, 0x785246, 0x97cdc,
     0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

#guard (rmfeProject) =
    [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9, 0x5cb972e5cb97,
     0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750,
     0xad0c9f715a1, 0x64fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]

#guard (carrylessInputs.map fun (a, b) ↦ LeanVM.CostMachine.carryless a b) =
    [0xbee80b8, 0x5d073452, 0x436b037e, 0x18ea27ac]

#guard (keccakConstants) =
    [12, 2, 1, 6, 9, 1600, 11, 64, 16, 24, 47, 6, 4, 16, 32]

#guard (ringMapWidth) = 8

/-! ### Keccak-f, Keccak-256 and the sponge (`hash.rs`, `transcript.rs`) -/

#guard (keccakRC) =
    [0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081,
     0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b,
     0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a,
     0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]

#guard (keccakRho) =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

#guard ((List.range 25).map keccakPi) =
    [0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4]

#guard ((keccakF1600 (Vector.replicate 25 0)).toList) =
    [0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d,
     0x8b284e056253d057, 0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76,
     0xad30a6f71b19059c, 0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
     0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x1f22f1a11a5569f, 0x5e5635a21d9ae61,
     0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
     0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b,
     0xeaf1ff7b5ceca249]

#guard ((keccakF1600 sampleState).toList) =
    [0xbbe1405ddfd4d06, 0x7f37a0e9b1a487eb, 0x195143c6ce53241d, 0xb8a443fd55d7d522,
     0x89514f07bdba7312, 0xca68843d05b5aac6, 0x802928c9e382be60, 0xe4bb1d37351316a2,
     0xed82178ba36c6c44, 0x668e7096d504c916, 0xb1ac7a0875df7f9b, 0x3e479b5291050c73,
     0xb1573b6dd3be8144, 0x74420236af80cfa3, 0x2769a953a41029d6, 0x1f86b6fbc1404d8e,
     0xccbe7b0f314596d9, 0xfe2296c7376aa897, 0xb16409a354083080, 0xcd78dd9c6eeca6bd,
     0xf02b5b250b1d4ac0, 0x6b047a98a5cb1964, 0x2bcbc7b0dfad862a, 0x9e0ba50e8f8fae6f,
     0xe7d070bfdd49fed4]

#guard ((keccak256 (sampleBytes 0)).toList) =
    [0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]

#guard ((keccak256 (sampleBytes 1)).toList) =
    [0x6b6b97284816509f, 0x748c719ca39e47aa, 0xfd7db621250dbc5b, 0x571071c9bd4c47e8]

#guard ((keccak256 (sampleBytes 135)).toList) =
    [0x4c3a6cdb4861e7b4, 0x8e3fb7d478522d60, 0xd0abd178b425d805, 0xf6683088fdcbb3bf]

#guard ((keccak256 (sampleBytes 136)).toList) =
    [0x2459abe9e2ad4dc9, 0xcc4da5f34f87f824, 0xf5a2b9fc81c9e5ec, 0x722aa2b67cb704de]

#guard ((keccak256 (sampleBytes 137)).toList) =
    [0xb8195730b3e8b689, 0x1913cb375b2aeda0, 0x7ee5d01df31a5914, 0xe16d946a453d8461]

#guard ((keccak256 (sampleBytes 300)).toList) =
    [0xf25b66e14591a877, 0x90835b86e8868d1, 0xbc3230d92c88bc08, 0x7aeb3db2a1ec8e09]

/- `Sponge::duplex` from `sampleState`, and `sample`'s challenge -/
#guard (duplexProbe []) =
    ([0xd85b3e2fd2e1eb4f, 0xd3d1d5831bc8efcd, 0xa4056d0625b721fd, 0xddd7a11d7b68e7fe, 0x9c33be148cdcabe2, 0x6c3a5f7fef476758, 0x1ab2897d42fb581f, 0xeb832fbbd7f4b214, 0x141607deb5d4b3fa, 0x8844798c929486fe, 0x39555ca203fd1aa6, 0x5de5afd0072b7e9c, 0x35e50f807d9e647b, 0x1f806ab5f98c1db7, 0x9d3e256d10db6635, 0x3f030c8a70795ae6, 0xb236683aae5f33ca, 0xe3b607cb1d995ac1, 0xfd8ef7d66bf2cef9, 0x337a8960ca3f21fa, 0xeef74e55ee09f48d, 0x87c2c8cfa1a748a9, 0x8184d72c67c99ec0, 0x39e027c8d413076, 0x163dcd923875c144],
     (e 0x58c9f32a9890cb1 0xe06749e60a00833 0xa4056d0625b721fd))

#guard (duplexProbe [(fe 800, 1), (fe 801, 4), (fe 802, 1)]) =
    ([0x5c65f06a8c48e5d3, 0xff98d475e0ca11de, 0x888cb567449790e7, 0xc26fc20e304badc6, 0xfbcca4fdafb56689, 0xad71ffb0d635248f, 0x1c03491988471785, 0x8045e33617757193, 0xc34c4ef70674131d, 0xd7d7f87d41b52f94, 0xc6a681c2b319e6f9, 0x6e88eff078527160, 0x4424be1e66f80f08, 0xb129d190df13c0c9, 0xe0eb32fac77fc508, 0x27f09328b09c2a10, 0xec26a77f057643d6, 0x9aa83a127f5c1c1c, 0x5299d3d57892f07f, 0xa4efda258e20c562, 0xe13a109ff887969, 0xe3199f10eedfe092, 0xdd3fa52d85b383f3, 0xee14430390d231b4, 0xa4f3f800c9b0f4f3],
     (e 0x9e0a3264bc034815 0x3df7167bd081bc18 0x888cb567449790e7))

#guard (duplexProbe [(fe 803, 1), (fe 804, 1), (fe 805, 4), (fe 806, 1)]) =
    ([0x64dc67f1e0409331, 0x2bbdabde4d11810f, 0x5f84b465ed2dc183, 0x47597d7327c5f9df, 0xb023c216dd9aed4e, 0x3b0209d2863f6875, 0xac5249717127864e, 0xea4b63efef6a7362, 0x56e1e947403c0534, 0x876fac31329f0048, 0x89e1c37ead2e965a, 0x906e6d8b2cfe8182, 0xe55326f9923f04ab, 0x949494d9c721c805, 0xfd1ebfedd92744a8, 0xe367df91e05da0f1, 0x7b1f895158f02429, 0x18a4a56f3336a459, 0xc200fd5d1f7ff09, 0xb4821d1e596ee97d, 0xc423cd04d2d6b248, 0x2e89040fcc61f189, 0x75c84d5504e01c28, 0xbf54aece417c3beb, 0x4d44fe1a93147d07],
     (e 0x23851a82c7856aee 0x6ce4d6ad6ad478d0 0x5f84b465ed2dc183))

/- `Sponge::absorb_nonce` after one waiting scalar, and after four (the nonce's absorb permutes
them first) -/
#guard (nonceProbe [(fe 808, 1)] (fe 809)) =
    (16155168881530671455,
     [0xc65e0210542e3657, 0xa4343b62b35f126d, 0x19a3a53a915308ee, 0xe032b0810614915f, 0x3c5e633230201c29, 0xb295a2b0a91fad8b, 0x6478cb809b9909a5, 0x7078a195f0d8c818, 0x55252d936cf3a7dd, 0xb90015f310c6d0dc, 0x35e467c2e4ccfbaf, 0xa3d183f0866aeb91, 0x7ae3f1252254de7, 0x8d425763c7f6f589, 0x1b43523d5b45a087, 0x20c10b0c6aa92f4, 0xd244ff1f1798087e, 0xeb165b8f2bc9de70, 0x73726ac08bdab2c9, 0x7a90d817f043f163, 0x1d59b1b37068a6dd, 0xce06ef383c0d36c1, 0x6ff3544d8b0584a1, 0xc33ea5fc196ca526, 0xda331ac5a6141b5a],
     some (e 0x266cb291523aa708 0x44068be3b54b8332 0x19a3a53a915308ee))

#guard (nonceProbe [(fe 810, 1), (fe 811, 1), (fe 812, 1), (fe 813, 1)] (fe 814)) =
    (7204245031396403323,
     [0x2e41f80a281b4dd7, 0xb058ec3014b33e97, 0x5c8191b6caa4012e, 0x63fa9eafb341687b, 0x7db00f36dcac657c, 0x4ec8979c28b8bab4, 0x5001f52f1242c920, 0x9a8de094a23c7ebc, 0x3da512aab5d4d09a, 0x2b453c3b94a6f179, 0xe0c5046d0f72d691, 0xa6e6df2d6f6049a7, 0xf468aaa000da1b3b, 0x2bc2dd9c7a767ee5, 0xd1b1771e9459f3d5, 0xb6510b47b390f80e, 0x9ddfa6dfda729c34, 0x841b0f85d4e32c7d, 0x47b6cccfbe728e4d, 0x4eccad51da29ab64, 0xe39e41b33eda11ae, 0x1a85b012e8eb120, 0x2116e3789eddf7ee, 0xf6ddbec01238845a, 0xbd83ac5996febcd],
     some (e 0x4dbb66a59b5a25ac 0xd3a2729fa7f256ec 0x5c8191b6caa4012e))

/-! ### The tag, the IV and the seed (`layout.rs`, `bytecode.rs`, `transcript.rs`) -/

#guard (versionTag) =
    [108, 101, 97, 110, 118, 109, 45, 118, 49]

#guard ((keccak256 (sampleBytecode.flatMap K.toBytes)).toList) =
    [0x5ee1b7ed85bd7f40, 0xe30f235e90f241ba, 0x2c5175ed6d0af92b, 0x99aaaff5bf8937b8]

#guard ((fiatShamirIv sampleBytecode).toList) =
    [0x388a48ed64bdc88, 0xc56fdc9a5bbfc60b, 0x9177eb91e2b31ac9, 0x60b15bff515ffc9a]

#guard (samplePublicInput.toList) =
    [0xdfcab5a08b76614c, 0x87725d48331e09f4, 0x2f1a05f0dbc6b19c, 0xd7c2ad98836e5944]

#guard ([(digestHalves samplePublicInput).1, (digestHalves samplePublicInput).2]) =
    [(e 0xdfcab5a08b76614c 0x87725d48331e09f4 0x0), (e 0x2f1a05f0dbc6b19c 0xd7c2ad98836e5944 0x0)]

#guard ((seed sampleBytecode samplePublicInput).toList) =
    [0x9d7d4eb7cc97e374, 0xb724b7ba8b1c3421, 0x14d14d64d9182a28, 0x1c1a4bc2a316a26c,
     0xe410600d8d0706c8, 0x4dd78f280a2db761, 0x50dc9d77b0f34b74, 0x2d2743bc3e4da033,
     0xf266f7f60648d489, 0xa55b889e0f5c5da7, 0x2f671d6a94b8c6aa, 0xcda35ca721ea79e1,
     0xbbcb869a8f7e0386, 0xa00ae0785cf727df, 0xd9b984d1efc0d523, 0x354259a0706ebaeb,
     0x7fa694082e9b86c0, 0xe22eb021ce923a65, 0x43dc097da59a77b9, 0xa5084af5f4153506,
     0xb1ced25d740086b4, 0x26aaa2d4102a5604, 0x60ee864b6821e0aa, 0x8f239df976d3a9ef,
     0x6d5f9ca9bf33253e]

end LeanVMTests.Protocol.Verifier.Helpers

/-!
## The compiled verifier: the Fiat-Shamir sponge pinned, and garbage rejected

`verify` is the compiled reading of `leanVmVerifierProgram` with Keccak-256 and Keccak-f[1600]. The
honest proofs are the fixtures `tests/fixtures/verifier/*` (accepted by the compiled verifier
`leanvm-verify`, `scripts/fuzz-verifier.py`); this file checks the compiled reading where it runs
without a proof, on the bytes `stream rate n`: the eight announced sizes (memory `2^16`,
the row counts `4, 2, 2, 4, 4, 8`, the rate exponent), the root's 32 bytes, then `n` scalars
`fe(10 + k)`.

* The seed and the sponge: the first two steps of the program (`readAnnouncedSizes`, `commitStack`)
  and five challenges, in the compiled reading, give the challenges and the sponge state pinned
  here, the Lean verifier's own (a regression pin, as the sponge's probes above), the reading of
  the verifier's `Transcript` after `next_scalars(8)`, `next_digest()` and `samples(5)`. This binds the IV's preimage (the version tag, then the bytecode), the seed
  permutation of the IV and the public input, the duplex absorbs, the squeezes, the order of the
  reads, and the stack root's shape.
* Garbage proofs run to a rejection: the empty proof and the stream cut after the root (the
  verifier: `proof stream exhausted`), a hundred scalars after it (rejected at the bus's first GKR
  check), and a rate exponent of `5` (`invalid PCS inverse rate`).
-/

namespace LeanVMTests.Protocol.Verifier.Compiled

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-- The driver's 64-bit word generator. -/
def fw (k lane : ℕ) : ℕ :=
  ((k + 1) * 0x9E3779B97F4A7C15 + lane * 0xD1B54A32D192ED03 + 0x632BE59BD9B4E019) % 2 ^ 64

/-- An `E` element from its three limbs. -/
def e (c0 c1 c2 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2)

/-- The driver's `fe(k)`. -/
def fe (i : ℕ) : E := e (fw i 0) (fw i 1) (fw i 2)

/-- The bytecode: 32 words. -/
def sampleBytecode : List K := (List.range 32).map fun i ↦ K.ofBits (fw i 9)

/-- The public input: the 32 bytes `fw(i, 10) mod 256`. -/
def samplePublicInput : Digest256 :=
  digestOfBytes ((List.range 32).map fun i ↦ (fw i 10 % 256).toUInt8)

/-- The sample row counts: `xor, mul, set, deref, jump, keccak`. -/
def sampleRows : List ℕ := [4, 2, 2, 4, 4, 8]

/-- The sizes' scalars, the root's 32 bytes, then `n` scalars. -/
def stream (rate n : ℕ) : Bytes :=
  (([eOfNat 16] ++ sampleRows.map eOfNat ++ [eOfNat rate]).flatMap E.toBytes) ++
    ([fw 8 0, fw 8 1, fw 9 0, fw 9 1].flatMap fun w ↦ K.toBytes (K.ofBits w)) ++
    ((List.range n).map fun k ↦ fe (10 + k)).flatMap E.toBytes

/-- The first two steps of the program, then five challenges. -/
def prefixProgram : VerifierProgram (List E) := do
  let (layout, rate) ← readAnnouncedSizes sampleBytecode
  commitStack layout.stackLog rate layout.stackLanes
  VerifierProgram.sampleChallenges 5

/-- The compiled reading of `prefixProgram` on a proof, from the deployed seed. -/
def prefixRun (s : Bytes) : Option (List E × VerifierProgramState) :=
  Id.run (Compile.run (m := Id) keccakF1600 prefixProgram
    ⟨⟨seed sampleBytecode samplePublicInput, [], none⟩, s, [], {}⟩)

/-! ### The sponge's pinned state -/

#guard ((prefixRun (stream 4 0)).map (·.1)) =
    some [(e 0x499a32bf952e3009 0xa04899b01b44e35b 0xa299f132fa7fe5e1),
     (e 0x8140b96b27ab562b 0x3e5eeaecc72872a 0xad36a57c0987b12a),
     (e 0xb811b498d2177907 0xf1755ad8a99c4f4c 0x92e08d928c2e528b),
     (e 0x871ecbb853260031 0xe5849e92c18867f2 0x11a90a9b4f271b5),
     (e 0x2a7a4e5ba6f39384 0xd3f12bb3459cadd4 0xf57085b9e4651c61)]

#guard ((prefixRun (stream 4 0)).map fun r ↦ (r.2.sponge.state.toList, r.2.sponge.pending.length)) =
    some ([0x9b3200d078d47019, 0x62b965389bbb4e49, 0xf57085b9e4651c61, 0xb1484e8bde27e39d, 0x44efeab650789cde, 0x4e27247d2d610549, 0xd92c47fef3c79ed, 0xc9d261e57715fe8b, 0x42ee445bb8e2f3a6, 0xf3fa10fa300924da, 0xb0b97f2d3e92fdb4, 0xf7639b34004e4baf, 0xf3859d8e9a8fe3db, 0x34f02e7a301daeee, 0x80ee193a1c62fd5, 0x515009f201dd757c, 0xe622fa19cca68986, 0xf79fd1193220fca4, 0x7e46e300dc243e6c, 0x8acc56faa906dbee, 0xb7008d591670d327, 0x6130e0da364e4521, 0x31b93326d2b0ddcc, 0x8d2b0d0b07870a40, 0xbfc73c4740cd253e],
     0)

/- The stack root is commitment `0`, of `2^(19 - 6 + 4)` leaves of the `38` committed lanes, the
lanes of `2^13` words up to the last placed one. -/
#guard ((prefixRun (stream 4 0)).map fun r ↦ r.2.roots.map fun c ↦ (c.2.1, c.2.2)) =
    some [(17, 38)]

/-! ### Garbage is rejected -/

#guard verify sampleBytecode samplePublicInput [] = false
#guard verify sampleBytecode samplePublicInput (stream 4 0) = false
#guard verify sampleBytecode samplePublicInput (stream 4 100) = false
#guard verify sampleBytecode samplePublicInput (stream 5 100) = false

/-- The deployed verifier is the one over a permutation, at `Id` and Keccak-f[1600]. -/
example (π : Proof) :
    Id.run (verifyWith (m := Id) keccakF1600 sampleBytecode samplePublicInput π) =
      verify sampleBytecode samplePublicInput π := by
  rw [verifyWith_eq_withHash, keccak256With_keccakF1600]
  rfl

end LeanVMTests.Protocol.Verifier.Compiled
