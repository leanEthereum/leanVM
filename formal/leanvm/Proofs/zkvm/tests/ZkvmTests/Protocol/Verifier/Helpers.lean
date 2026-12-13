import Security.CostMachine
import Zkvm.Verifier.Cost
import Zkvm.FiatShamir.WithHash
import Zkvm.Verifier.DeferredShape
import Zkvm.Verifier
import Security.CostMachine
import Isa.Semantics.Lemmas
import Theory.Pcs.Scheme
import Zkvm.FiatShamir.WithHashBridge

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

Regression and negative tests for `Snark.Rom.Cost` and
`Zkvm.Verifier.Cost`.

* The calculus, in quarters of a query: a small program with a commitment and an opening has
  the cost the accounting gives, and the conditions doing the work are load-bearing: a
  commitment taller than the height bound, an opening charged per position and level, and a
  budget one short are refuted.
* The leanVM constants: the bound is `13780`; the height bound is attained by an admissible
  ladder (`μ = 30` at rate `4`), and the WHIR bound by the ladder at `μ = 28`, rate `1`.
* The seed: the leanVM seeding has three hash steps.
* An executed run: the compiled leanVM verifier, its hash and permutation counting their calls,
  rejects a garbage proof at the stack's out-of-domain grind after exactly the queries the sponge
  makes, within the bound.
-/

namespace LeanVMTests.Protocol.Verifier.Cost

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol.Compile Iop Snark Common Common.Parameters Common.Transcript
open Snark.Rom Common.KeccakHash LeanVM.Semantics Common

/-! ### The calculus -/

/-- A read, a commitment of height `3`, and an opening of two positions. -/
def small : VerifierProgram Bool := do
  let _ ← VerifierProgram.readScalar
  VerifierProgram.readCommitment 3 1 1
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
example (n : ℕ) : ¬ (VerifierProgram.readCommitment 5 1 1).CostLE 4 n := fun h ↦ absurd h.1
    (by decide)

/-- An opening is charged one leaf and one level per position: two positions at height `3` cost
`8` queries, `32` quarters, not `31`. -/
example : ¬ (VerifierProgram.queryOpenings 0 [0, 1]).CostLE 3 31 := fun h ↦ absurd h.1 (by decide)

/-! ### The leanVM constants -/

example : leanVmQueryBound = 13776 := leanVmQueryBound_eq

/-- The WHIR bound is attained, by the ladder at `μ = 28`, rate `1`. -/
example : whirCost costHeight 28 ((Whir.ladder 28 1).getD []) = whirBound := by
  decide +kernel

/-- The height bound is attained: the stack's commitment at `μ = 30`, rate `4`, has height
`30 - 6 + 4 = 28`. -/
example : stackHeightLE (costHeight - 1) 30 ((Whir.ladder 30 4).getD []) = false := by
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

/-- An `E` element from its two limbs. -/
def e (c0 c1 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1)

/-- The bytecode: 32 words. -/
def sampleBytecode : List K := (List.range 32).map fun i ↦ K.ofBits (fw i 9)

/-- The public input. -/
def samplePublicInput : Digest256 := Vector.ofFn fun j : Fin 4 ↦ (fw j 10).toUInt64

/-- The sizes (memory `2^16`, small tables, rate `4`), two root halves, then `n` scalars. -/
def stream (n : ℕ) : List E :=
  [eOfNat 16] ++ [2, 1, 1, 2, 2, 3, 3].map eOfNat ++ [eOfNat 4] ++
    [e (fw 8 0) (fw 8 1), e (fw 9 0) (fw 9 1)] ++
    (List.range n).map fun k ↦ e (fw (10 + k) 0) (fw (10 + k) 1)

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
    ((stream n).flatMap E.toBytes)).run 0

-- Rejected at the stack commitment's out-of-domain proof of work (the garbage nonce fails its
-- `15` bits), after the IV's hash and the seed's permutation, then the sponge's permutations: the
-- fifth and the ninth of the `9` sizes (four scalars waiting each time), and the nonce's own.
#guard countedRun 100 = (false, 1 + 1 + 1 + 1 + 1)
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

open LeanVM.Parameters LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Common.Parameters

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
WHIR, ring-map, RMFE, carry-less and Keccak helpers, the IV and the seed are the Rust verifier's
(`crates/verifier`), printed by a driver that mirrors `fw` exactly (the verifier crate's sources
with their items made crate-visible and a module printing each probe, kept outside the
repository). Those of the tables, the sample layout and its bus, the sponge's `duplex` and
`absorb_nonce` are the Lean verifier's own, pinned as regressions: the differential tests on the
fixtures (`scripts/fuzz-verifier.py`) run the Lean verifier on the Rust prover's proofs, which
exercise them. The line citations are to `crates/verifier/src/`. Compiled checks (`#guard`): `E` multiplication does not reduce
in the kernel from module files.

Covered: `powers`, `eq_kernel`, `multilinear_eval` (on `E` and on lifted `K` tables), `eq_eval`,
`dot`, `index_mle`, `poly_eval`, `gpow`, `padding_weight`, `log2_ceil`, `log2_strict`,
`selector_point`, `grinding_bits`; `subspace_roots`, `Subspace::at`, `novel_eval`, `fold_row`,
`induced_weight`, `ext_row`; the ring map's `ring_coefficients`, `ring_psi`, `ring_target`,
`ring_weight` and `frobenius_8`; `stack_offsets`, `Placement::stack_point` and `eq_above`; the
tables' columns, widths, global bases, log-height floors, constraint counts, count columns and
padding rows, `jump_constraints`, `keccak_cell_lanes`, `layout_limb`, the `q_keccak` slots
(`qkeccak_slot`) and output columns; `build_layout` on a sample bytecode and sizes (log-heights,
stack log-size, every placement, every bus block's shape and flushed tuple at a sample row),
`bus_layout` of the three sides; `derive_config` on all 56 admissible pairs; `along`,
`linear_transpose`, `instance_weights`, `slot_row`, `input_slice_weights`,
`RMFE_EMBED`, `RMFE_PROJECT`, the carry-less product and the Keccak reduction's
constants; `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI`, `keccak_f`, `keccak_hash` across the block
boundary, the sponge's `duplex`, `sample` and `absorb_nonce`; `TAG` (`versionTag`), the IV
(`fiatShamirIv`), the public input's halves, and the Fiat-Shamir seed (`Sponge::new`: Keccak-f of
`iv ‖ pi ‖ 0`). `build_layout`'s rejections are checked against what the verifier rejects on the
same inputs.
-/

namespace LeanVMTests.Protocol.Verifier.Helpers

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier Iop
  Pcs.Verifier Common Common.Parameters
open Common.KeccakHash LeanVM.Protocol.Compile Common.Grinding Common.Transcript

/-! ### Inputs, as the driver draws them -/

/-- The driver's 64-bit word generator. -/
def fw (k lane : ℕ) : ℕ :=
  ((k + 1) * 0x9E3779B97F4A7C15 + lane * 0xD1B54A32D192ED03 + 0x632BE59BD9B4E019) % 2 ^ 64

/-- An `E` element from its two limbs. -/
def e (c0 c1 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1)

/-- The driver's `fe(k)`. -/
def fe (i : ℕ) : E := e (fw i 0) (fw i 1)

/-- `fe(a), …, fe(a + n - 1)`. -/
def fes (a n : ℕ) : List E := (List.range n).map fun i ↦ fe (a + i)

/-- A lifted `K` table of sixteen entries. -/
def kTable : List E := (List.range 16).map fun i ↦ ofK (K.ofBits (fw i 5))

/-- Three fold rounds, `α, β` the elements `fe(910 + 2r), fe(911 + 2r)`. -/
def sampleRounds : List FoldRound :=
  (List.range 3).map fun r ↦ ⟨fe (910 + 2 * r), fe (911 + 2 * r)⟩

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

/-- `input_slice_weights` of the words' weights `fes 660 41` at the slots' equality weights of
the point `fes 620 6`: its length and all of it batched by powers of `fe 630`. -/
def inputSliceProbe : ℕ × E :=
  let w := keccakInputSliceWeights (fes 660 41) (eqKernel (fes 620 6))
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

/- `y`, the generator of `E` over `K`, is a root of its modulus `y^2 + x·y + 1`. -/
#guard yE * yE = gen * yE + 1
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
    [(e 0x1 0x0), (e 0x9f9ad90ed849d843 0x71502341a9dcc546),
     (e 0xe1a37ba00fcb757 0x6b7f4a078cf4033), (e 0xa8122ee46f0a5aa9 0x207e9faa54d4477e),
     (e 0x1386ae69256209bc 0x2935cd2a2d6d520a), (e 0x75aabec44b6c29e4 0x149ffcea20068577)]

#guard (eqKernel [fe 2, fe 3, fe 4]) =
    [(e 0xbead2bd434e75d5f 0xda6b629b43525dbe), (e 0x3d20be3cf61a211 0x4fcc71c241dada95),
     (e 0x59418220818cc34 0x21a6e468f3306334), (e 0xc2aa7e2ea5b77ff9 0xfff7675fd604dd9a),
     (e 0x425c891d2a16dba4 0xa5ca2492f4f2a42b), (e 0x232a65ab074ef486 0x9dd2217f5e0b9e70),
     (e 0xc4b7e823417d1e96 0x51803e9a6db7dbfa), (e 0xdf8042ae3a0c7d36 0x226eab19e0f2d824)]

#guard (multilinearEval ((List.range 8).map fe) [fe 10, fe 11, fe 12]) =
    (e 0x3e614120d15a4536 0xcd07a5dac74e097a)

#guard (multilinearEval kTable (fes 13 4)) =
    (e 0x1dc3a1c24ded43f0 0xf8b7ffe93761c398)

#guard (eqEval [fe 20, fe 21, fe 22] [fe 23, fe 24, fe 25]) =
    (e 0x82bd01e07f82614f 0x7851b73699908985)

#guard (dot [fe 26, fe 27, fe 28] [fe 29, fe 30, fe 31]) =
    (e 0x51628321ce552fa1 0x8fa5c83b4a6033d3)

#guard (indexMle [fe 32, fe 33, fe 34, fe 35]) =
    (e 0x76b748ec823a93fb 0xf9c17010b7cf0a2c)

#guard (polyEval [fe 40, fe 41, fe 42, fe 43, fe 44] (fe 45)) =
    (e 0x9ad61792f8d1c662 0xe7ba24ba7baefa70)

#guard (Iop.gpow 5) =
    (e 0x20 0x0)

#guard (Iop.gpow (2 ^ 32 - 1)) =
    (e 0xae3111b3bb81428f 0x0)

#guard ([0, 5, 11, 16].map (paddingWeight (fes 120 4))) =
    [(e 0x1 0x0), (e 0xfe088f14baad8355 0x396e02003469a810),
     (e 0x36fb865ece8ef208 0x83f8ca436afff1ea), (e 0x0 0x0)]

#guard ([0, 1, 2, 3, 5, 64, 65, 2 ^ 20].map Common.log2Ceil) =
    [0, 0, 1, 2, 3, 6, 7, 20]

#guard ([16, 15, 17, 1, 0, 2 ^ 20].map log2Strict) =
    [some 4, none, none, some 0, none, some 20]

#guard (selectorPoint 13 6) =
    [(e 0x1 0x0), (e 0x0 0x0), (e 0x1 0x0), (e 0x1 0x0), (e 0x0 0x0), (e 0x0 0x0)]

/- `grinding_bits`, at the inputs of `fiat_shamir_prover`'s own test -/
#guard ([0, 1, 2, 8, 9, 31, 46, 64, 65, 2 ^ 20].map grindingBits) =
    [0, 0, 0, 0, 1, 2, 3, 3, 4, 17]

/-! ### WHIR helpers (`whir.rs`) -/

#guard ((subspaceRoots 12).map kToNat) =
    [0x1, 0x6, 0x168, 0x1166880, 0x11616686880801b, 0x726b6e3c6e39234e, 0x796adf34d64462c2,
     0xf1060866be6fa9c, 0x6a06f1b0a76acb05, 0xd2d14e471a7186d9, 0x6d55ab94bb5f9605,
     0xd08c5570c6423a2a, 0xa0ca298b954731]

#guard ((subspaceAt 5 samplePoint).map kToNat) =
    [0x97fed3e591e34b82, 0x820abeab5326f91b, 0xa114ae0175dc5efb, 0xbe64d74b712dcf9b,
     0x78e3eabfdbd2fc1f, 0xbbb44a699f093317]

#guard (novelEval (fes 50 7) (subspaceAt 5 samplePoint)) =
    (e 0xb6f010b2bcb2ddf3 0x4ea90edd296a3d9)

/- `2^5 + 1` coefficients: the last weighs `What_5`. -/
#guard (novelEval (fes 50 33) (subspaceAt 5 samplePoint)) =
    (e 0x87e252e36d1b76a7 0xe08d5e4b4a5b7a2e)

#guard (foldRow (fes 900 8) (K.ofBits 23) sampleRounds) =
    (e 0xb8d373c1d29ea65a 0xba103fe1bfbd4c47)

#guard (inducedWeight 5 [3, 17, 30, 0] (powers (fe 60) 4) [fe 61, fe 62, fe 63, fe 64, fe 65]) =
    (e 0x1f414c84d37628a1 0xfc45dc207f904f40)

#guard (extRow ((List.range 6).map fun i ↦ K.ofBits (fw i 6))) =
    [(e 0xeba31c864270ea40 0x89da963fc1bb6655), (e 0x28120ff94105e26a 0xc64989b2c0505e7f),
     (e 0x6481036c3f9ada94 0x2b87d25bee556a9)]

/- An odd word is dropped. -/
#guard (extRow ((List.range 7).map fun i ↦ K.ofBits (fw i 6))) =
    [(e 0xeba31c864270ea40 0x89da963fc1bb6655), (e 0x28120ff94105e26a 0xc64989b2c0505e7f),
     (e 0x6481036c3f9ada94 0x2b87d25bee556a9)]

/-! ### Ring switching (`ring_switch.rs`) -/

#guard (ringCoefficients (fes 80 8) (fes 88 8)) =
    [(e 0x50a3732d98b25847 0x485783167b605da4), (e 0x6abb07138c18f0f9 0xeac0f214fe325859),
     (e 0xd611ecc1cc4d7387 0x4c9e9d11365c1009), (e 0x12259a8cb8ab8986 0xcc029a2a82c1df76),
     (e 0xe567e0c2e347c200 0xd1433bb6c65b3eef), (e 0x69ffd590d5ce4d57 0x7c4f1ab7870c6460),
     (e 0x8c4f9c70125ac3f5 0xb8f6fe4a0ec0f6b8), (e 0x37cbf2331969ec0d 0xb3130f3790a148b4),
     (e 0x6b37f06cee3af49e 0xa2731ed82dc1ca60), (e 0xf7efb79f9c3f4b85 0x8f015b52604972b1),
     (e 0xde572696c46b9d4f 0xa4545fa66490a55d), (e 0x1452537f52385cca 0x342dea07aacf85b5),
     (e 0xe134b152c370c9ca 0x27cf634c9ea7e054), (e 0xe99dfd5eefc375ad 0xb97246efb1831500),
     (e 0xc9e0fa00f3e10266 0x7e8374871f70dcc7), (e 0x4830007e983476f1 0x83a07c3a3ce4c8fc),
     (e 0x31998518d78293e 0xc70177ed1621782), (e 0x665719ec07847cf5 0x161e89c73e72a776),
     (e 0xf677b54994c01f5f 0x3ef09127b630250f), (e 0x6b18eedae39b86b8 0xa781a1b9af8e17ce),
     (e 0x140e5c59be8ffc1c 0xc212ca142beea2b1), (e 0xccc99e8f38368d8d 0xa22ff0ef6cf6971e),
     (e 0xf981c0f6300698ec 0xc38bd33b406d1e8b), (e 0x601f24f47b8b4b98 0x2d1e568a5efc6a89),
     (e 0xe4cd38e05ed82c32 0x8743589f25c0c4d2), (e 0xa21982c467a0e41 0x6de2080435fad976),
     (e 0x27245558a61e31a3 0x37aed79f9f48980b), (e 0xa6737ae9057e6d48 0x21e6aee3abdfcb4f),
     (e 0xad83ad6089574a19 0x907b2785d8cb8ba), (e 0x2a96e6a8a92f269c 0x2a3d3963c4c6338e),
     (e 0x5618cf20676d722f 0x9c9ff4efdfb18922), (e 0x5260511768780187 0xb65099e25fa961a4),
     (e 0x57717a286aae26df 0x54f6dd51432bfc56), (e 0x9bbd0bb06816822c 0xf87b83080eaf117d),
     (e 0xd1cba5a6ca17829a 0xd1029176ba5f290), (e 0x94478543effd4a5f 0x982e46b42467c97e),
     (e 0x2c9a2089ca3ef389 0x27025004df19c53a), (e 0xeb3b1bc451ebdb52 0x678ffd8eeaa46d9b),
     (e 0x2633586dd089f9f0 0xea6c9a4ffeed6340), (e 0x3ce88fd4eafdadb5 0x2a2461e73fe5f42c),
     (e 0xe610862aa209e590 0x6ee7470aa8a54db4), (e 0xfb05cf13c32e8dd6 0xc382dceeb934ef62),
     (e 0xe274fac9a3d02b03 0x8ea64c0fe553be15), (e 0x704d785f0f74af52 0x3543596cc84b8279),
     (e 0x18954d11d787dbe1 0x690318d6b15d7c1f), (e 0x66ac6c02d71561cf 0x6fc5b31d9837a89d),
     (e 0xc56eb4882a99e0f3 0x28cea2759a37504d), (e 0x22cbbfd05d23ef9f 0xa3dc0e8c508898b4),
     (e 0xf4abe83726c2a35e 0x20609568eba0870d), (e 0x5f8b3250b8cb068e 0x9074e1ad5bf4d69b),
     (e 0xc3c0e4e98922d4dc 0xb8c6e9ad428ada02), (e 0x1c3c14cb7e00faf8 0x1feaddd455ec9a8d),
     (e 0x2cfc85a970655be1 0xf3ecab42599a8a7f), (e 0x3a4ea0cd9267e037 0xd282f0ec3fab5310),
     (e 0xd1fe62fbcd70f92b 0x86848a0a6de29968), (e 0xc66219c21c0d31ab 0x1fddc983bd14871a),
     (e 0xee238a1ddcb4cc62 0x1076e966ccf1012c), (e 0xaa3447cda6a54d 0x7c102d47a198ac87),
     (e 0x697b03fdc18b2c1f 0xb63a1b13bb08eb27), (e 0x60be2559a1170a21 0x6df0832ec7cee6dd),
     (e 0x802a0b932c334ecc 0x29b24e4ec9fc781c), (e 0xee98666e19e50c19 0x85fc104d06ba77ff),
     (e 0x3638fa1b4cf435c2 0x883f3ea488e72c88), (e 0xfb74e1c597a32a29 0x649b0ee661d7fa42)]

#guard (ringPsi (fe 86) (fes 88 8)) =
    (e 0xb254215a0dad7123 0xa6def745624dd0b9)

#guard (ringTarget (fes 130 64) (fes 80 8) (fes 88 8)) =
    (e 0x9a2f7a8e451a7d5e 0x92fdd92ed9c8d7c3)

#guard (ringWeight (fes 71 4) (fes 75 4) (fes 100 64)) =
    (e 0x3f0a017409b44f2b 0xfd9d5985b95b676d)

/- `ring_switch`'s weight `W` at `r' = fes 75 4` -/
#guard (ringWeight (fes 71 4) (fes 75 4) (ringCoefficients (fes 80 8) (fes 88 8))) =
    (e 0xd929f3139f6cb600 0xa9c0309d15183135)

#guard (frobenius8 (fe 87) 3) =
    (e 0x6d621675ade71890 0xc961818aa4701716)

/-! ### Placements (`multilinear.rs`) -/

#guard (stackOffsets [3, 5, 5, 0, 2, 5, 1]) =
    ([96, 0, 32, 110, 104, 64, 108], 7)

#guard (samplePlacement.stackPoint [fe 90, fe 91, fe 92] 9) =
    [(e 0xa0e42a8c192efb90 0x729974beeac1e893), (e 0x3f1ba445987977a5 0x10d0ee786a0c64a8),
     (e 0xdd531dff17c3f3ba 0xaf086831e956e0bd), (e 0x1 0x0), (e 0x1 0x0), (e 0x0 0x0), (e 0x1 0x0),
     (e 0x0 0x0), (e 0x0 0x0)]

#guard (samplePlacement.eqAbove (fes 93 9)) =
    (e 0x8e1ca664b6991f1a 0xcae2304f3a4d6e6e)

/-! ### The tables (`layout.rs`) -/

#guard (tables.map Table.columns) =
    [["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "vb_0", "vb_1", "cnt_a", "cnt_b", "cnt_c",
     "cnt_bc"], ["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "vb_0", "vb_1", "cnt_a", "cnt_b",
     "cnt_c", "cnt_bc"], ["pc", "fp", "o", "k_0", "k_1", "cnt", "cnt_bc"], ["pc", "fp", "o1", "o2",
     "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"],
     ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f",
     "cnt_bc", "w", "b"], ["pc", "fp", "F", "fill1", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail",
     "o_b8", "o_cap", "o_out", "o_x0", "o_x1", "fill", "fill0", "in_0", "in_1", "in_2", "in_3",
     "in_4", "in_5", "in_6", "in_7", "in_8", "in_9", "in_10", "in_11", "in_12", "in_13", "in_14",
     "in_15", "in_16", "in_17", "in_18", "in_19", "in_20", "in_21", "in_22", "in_23", "in_24",
     "out_0", "out_1", "out_2", "out_3", "out_4", "out_5", "out_6", "out_7", "out_8", "out_9",
     "out_10", "out_11", "out_12", "out_13", "out_14", "out_15", "out_16", "out_17", "out_18",
     "out_19", "out_20", "out_21", "out_22", "out_23", "out_24", "out_25", "out_26", "out_27",
     "out_28", "out_29", "out_30", "out_31", "out_32", "out_33", "out_34", "inw_0", "inw_1",
     "inw_2", "inw_3", "inw_4", "inw_5", "inw_6", "inw_7", "inw_8", "inw_9", "inw_10", "inw_11",
     "inw_12", "inw_13", "inw_14", "inw_15", "inw_16", "inw_17", "inw_18", "inw_19", "inw_20",
     "cnt_0", "cnt_1", "cnt_2", "cnt_3", "cnt_4", "cnt_5", "cnt_6", "cnt_7", "cnt_8", "cnt_9",
     "cnt_10", "cnt_11", "cnt_12", "cnt_13", "cnt_14", "cnt_15", "cnt_16", "cnt_17", "cnt_18",
     "cnt_19", "cnt_20", "cnt_21", "cnt_22", "cnt_23", "cnt_24", "cnt_25", "cnt_26", "cnt_27",
     "cnt_28", "cnt_29", "cnt_bc"]]

#guard (tableWidths) =
    [13, 13, 7, 14, 14, 128]

#guard (globalColumnBases) =
    [5, 18, 31, 38, 52, 66]

#guard (tableLogFloors) =
    [0, 0, 0, 0, 0, 9]

#guard (tables.map Table.nConstraints) =
    [0, 0, 0, 0, 2, 0]

#guard (tables.map Table.countColumns) =
    [[9, 10, 11, 12], [9, 10, 11, 12], [5, 6], [10, 11, 12, 13], [8, 9, 10, 11], [97, 98, 99, 100,
     101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
     120, 121, 122, 123, 124, 125, 126, 127]]

#guard (tables.map fun t ↦ t.padding.map eToNat) =
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0,
     0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17376452488221285863, 9571781953733019530,
     15391093639620504046, 13624874521033984333, 10027350355371872343, 18417369716475457492,
     10448040663659726788, 10113917136857017974, 12479658147685402012, 3500241080921619556,
     16959053435453822517, 12224711289652453635, 9342009439668884831, 4879704952849025062,
     140226327413610143, 424854978622500449, 7259519967065370866, 7004910057750291985,
     13293599522548616907, 10105770293752443592, 10668034807192757780, 1747952066141424100,
     1654286879329379778, 8500057116360352059, 16929593379567477321, 43502, 15989749002002235392,
     4675261872394469376, 10338365758440407040, 5155197867102126305, 3729059153539600249,
     14769893353865277733, 12244870490668741568, 186841895914745, 2850981077, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

#guard (jumpConstraints (fes 400 14)) =
    [(e 0x81ab9cd5332cf16a 0xc9caef27e887674d), (e 0x7344c6060c9320ca 0x987a8c1955c70dee)]

#guard ([false, true].map fun odd ↦ (List.range 9).map (LeanVM.Semantics.cellLanes odd)) =
    [[(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, some 7), (some 8, some 9),
     (some 10, some 11), (some 12, some 13), (some 14, some 15), (some 16, none)], [(none, some 0),
     (some 1, some 2), (some 3, some 4), (some 5, some 6), (some 7, some 8), (some 9, some 10),
     (some 11, some 12), (some 13, some 14), (some 15, some 16)]]

#guard ((layoutLimb (some 3) (some 5) 7 (some 9)).evaluate fun i ↦ fe (150 + i)) =
    (e 0xd51b5df9c3a2114e 0xaed8f199a2d42f42)

#guard ((layoutLimb none (some 5) 7 (some 9)).evaluate fun i ↦ fe (150 + i)) =
    (e 0x82a6265599796dc4 0xb572cac242f27e3b)

#guard ((layoutLimb (some 3) none 7 none).evaluate fun i ↦ fe (150 + i)) =
    (e 0xd0b726c353e61095 0xbe9f7b339d0c5441)

#guard ((layoutLimb none none 7 none).evaluate fun i ↦ fe (150 + i)) =
    (e 0x0 0x0)

#guard ((layoutLimb none none 7 (some 9)).evaluate fun i ↦ fe (150 + i)) =
    (e 0x45d7f98b68426d39 0x178d43be39d55a3c)

#guard ((layoutLimb (some 4) (some 4) 7 none).evaluate fun i ↦ fe (150 + i)) =
    (e 0x2ec298ebebce00d0 0x77e31ebd60edd3)

#guard ((layoutLimb none (some 9) 7 (some 9)).evaluate fun i ↦ fe (150 + i)) =
    (e 0x45d7f98b68426d39 0x178d43be39d55a3c)

/- `build_layout`'s `q_keccak` slots (`qkeccak_slot`), and the virtual columns (`outputs`) -/
#guard ((List.range 250).filterMap fun c ↦ (keccakSlot c).map (c, ·)) =
    [(66, 50), (67, 51), (68, 52), (69, 53), (70, 54), (71, 55), (72, 56), (73, 57), (74, 58), (75,
     59), (76, 60), (77, 61), (78, 62), (79, 63), (82, 0), (83, 1), (84, 2), (85, 3), (86, 4), (87,
     5), (88, 6), (89, 7), (90, 8), (91, 9), (92, 10), (93, 11), (94, 12), (95, 13), (96, 14), (97,
     15), (98, 16), (99, 17), (100, 18), (101, 19), (102, 20), (103, 21), (104, 22), (105, 23),
     (106, 24)]

#guard (keccakVirtualColumns) =
    [107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125,
     126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
     145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162]

/-! ### `build_layout` on the sample (`bus.rs`, `layout.rs`) -/

#guard (sampleLayout.tableLogHeights) =
    [2, 1, 1, 2, 2, 9]

#guard (sampleLayout.stackLog) =
    18

#guard (sampleLayout.logBytecode) =
    1

#guard (sampleLayout.placements.map (·.map fun p ↦ (p.variableCount, p.index))) =
    [some (16, 0), some (16, 65536), some (16, 131072), some (1, 246436), some (15, 196608), some
     (2, 246272), some (2, 246276), some (2, 246280), some (2, 246284), some (2, 246288), some (2,
     246292), some (2, 246296), some (2, 246300), some (2, 246304), some (2, 246308), some (2,
     246312), some (2, 246316), some (2, 246320), some (1, 246438), some (1, 246440), some (1,
     246442), some (1, 246444), some (1, 246446), some (1, 246448), some (1, 246450), some (1,
     246452), some (1, 246454), some (1, 246456), some (1, 246458), some (1, 246460), some (1,
     246462), some (1, 246464), some (1, 246466), some (1, 246468), some (1, 246470), some (1,
     246472), some (1, 246474), some (1, 246476), some (2, 246324), some (2, 246328), some (2,
     246332), some (2, 246336), some (2, 246340), some (2, 246344), some (2, 246348), some (2,
     246352), some (2, 246356), some (2, 246360), some (2, 246364), some (2, 246368), some (2,
     246372), some (2, 246376), some (2, 246380), some (2, 246384), some (2, 246388), some (2,
     246392), some (2, 246396), some (2, 246400), some (2, 246404), some (2, 246408), some (2,
     246412), some (2, 246416), some (2, 246420), some (2, 246424), some (2, 246428), some (2,
     246432), some (9, 222208), some (9, 222720), some (9, 223232), some (9, 223744), some (9,
     224256), some (9, 224768), some (9, 225280), some (9, 225792), some (9, 226304), some (9,
     226816), some (9, 227328), some (9, 227840), some (9, 228352), some (9, 228864), some (9,
     229376), some (9, 229888), some (9, 196608), some (9, 197120), some (9, 197632), some (9,
     198144), some (9, 198656), some (9, 199168), some (9, 199680), some (9, 200192), some (9,
     200704), some (9, 201216), some (9, 201728), some (9, 202240), some (9, 202752), some (9,
     203264), some (9, 203776), some (9, 204288), some (9, 204800), some (9, 205312), some (9,
     205824), some (9, 206336), some (9, 206848), some (9, 207360), some (9, 207872), some (9,
     208384), some (9, 208896), none, none, none, none, none, none, none, none, none, none, none,
     none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
     none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
     none, none, none, none, none, none, none, none, none, none, none, none, none, some (9, 230400),
     some (9, 230912), some (9, 231424), some (9, 231936), some (9, 232448), some (9, 232960), some
     (9, 233472), some (9, 233984), some (9, 234496), some (9, 235008), some (9, 235520), some (9,
     236032), some (9, 236544), some (9, 237056), some (9, 237568), some (9, 238080), some (9,
     238592), some (9, 239104), some (9, 239616), some (9, 240128), some (9, 240640), some (9,
     241152), some (9, 241664), some (9, 242176), some (9, 242688), some (9, 243200), some (9,
     243712), some (9, 244224), some (9, 244736), some (9, 245248), some (9, 245760)]

#guard (blockProbe sampleLayout.push) =
    [(2, 0, 3, (e 0xc77f4d63a694c8bc 0x49db39674d2a61ac)), (2, 0, 9,
     (e 0x5477aa853dfdf47f 0xda20611594aca9aa)), (2, 0, 5,
     (e 0x14787529efbe2405 0x8a32441475ba3804)), (2, 0, 5,
     (e 0x30bf17c5c69d8f19 0x7203d24986d6705)), (2, 0, 5,
     (e 0x82f66e6c811d1319 0xe6685e0342accb44)), (1, 1, 3,
     (e 0xc77f4d63a694c8bc 0x49db39674d2a61ac)), (1, 1, 9,
     (e 0x48b8b39d507e266e 0x5946a5b3d81f5847)), (1, 1, 5,
     (e 0x14787529efbe2405 0x8a32441475ba3804)), (1, 1, 5,
     (e 0x30bf17c5c69d8f19 0x7203d24986d6705)), (1, 1, 5,
     (e 0xdee72ec8999b27f2 0xe6083333e99f7fe4)), (1, 2, 3,
     (e 0xc77f4d63a694c8bc 0x49db39674d2a61ac)), (1, 2, 9,
     (e 0xfcffafbd8028aa77 0x2445999093296cc2)), (1, 2, 5,
     (e 0x3d6d8e988a2b26ae 0x4429d17ccb80f1ed)), (2, 3, 3,
     (e 0xc77f4d63a694c8bc 0x49db39674d2a61ac)), (2, 3, 9,
     (e 0xcf687a2e5165cb37 0xcafce0693b18d671)), (2, 3, 5,
     (e 0xf373c23aeb590ca9 0x226ac29cac305ae3)), (2, 3, 5,
     (e 0x999a50d4e8ff6a30 0xc9bdb27b2921d093)), (2, 3, 5,
     (e 0x30f51b189cf98456 0xfec3a2fa2f62e170)), (2, 4, 3,
     (e 0xf0b42a7910c706ef 0x145db5d09a7db01c)), (2, 4, 9,
     (e 0x20dbcd4330881f33 0x8ff272ed83641a2c)), (2, 4, 5,
     (e 0xfde1a663790b2da6 0x9d459073bc457344)), (2, 4, 5,
     (e 0x466fea2f5d4b4377 0xf4b61427e33572e6)), (2, 4, 5, (e 0xcee82f496bdc6693 0xd47cfb53f5060b)),
     (9, 5, 3, (e 0xc77f4d63a694c8bc 0x49db39674d2a61ac)), (9, 5, 15,
     (e 0x236b51032e8a2851 0xe7646b3faef6520c)), (9, 5, 5,
     (e 0xbb358b994a87e09d 0x76c8bbb032362f90)), (9, 5, 5,
     (e 0xc4e12c25a5fcd1fa 0x88e77a0ce62aae11)), (9, 5, 5,
     (e 0x4d4e248a801300ba 0x4fb3e505f1923189)), (9, 5, 5,
     (e 0xb3b8d5591679e7ba 0x71a6e9b864867a57)), (9, 5, 5,
     (e 0x7b3b448c42607dc2 0x8bbf8c75b93e41da)), (9, 5, 5,
     (e 0x337f8776adf89265 0x20851842b1c65b45)), (9, 5, 5,
     (e 0x7e64acfa44308e30 0x819c14d84f988079)), (9, 5, 5,
     (e 0x3a3cc6c31b84484a 0x413c18a0958505c5)), (9, 5, 5, (e 0x27b78bebff627984 0x8373fdd49c236e)),
     (9, 5, 5, (e 0xa9e1453e19318248 0xb3debd8b9c42116)), (9, 5, 5,
     (e 0x7bde8cd401e8f06e 0x4669d1ee0371c480)), (9, 5, 5,
     (e 0x206a6a8e4ff1e85f 0xfd502f3d0552a8d5)), (9, 5, 5,
     (e 0x6ba474de4369be78 0x7317a308566234ba)), (9, 5, 5,
     (e 0xa38b8b4f89720fc4 0x3422427efe0f4d7e)), (9, 5, 5,
     (e 0x64a17f90fc3b54a7 0xc95d917df227d9b2)), (9, 5, 5,
     (e 0xace98d5d040fa10d 0x327faf5ef397c80d)), (9, 5, 5,
     (e 0xf4955cb3804f8a0e 0xea7130510af017ed)), (9, 5, 5,
     (e 0x2bb80fe8aa6fd28b 0x916075f818bebee9)), (9, 5, 5,
     (e 0xd6972d4ba02ba236 0x9c5393be2448dbe1)), (9, 5, 5,
     (e 0x34e995b1ca4f8c52 0xbb1ea0ee6b36c1e3)), (9, 5, 5,
     (e 0xe3fba126c47185d0 0x4d7a952cc378f976)), (9, 5, 5,
     (e 0x4211854e9b32f6df 0xb4a768e0490a4919)), (9, 5, 5,
     (e 0xb490c448716edf85 0xf7e48c1575a07af8)), (9, 5, 5,
     (e 0xabef71c0d9145fc8 0x68f5fdd70730f1c0)), (9, 5, 5,
     (e 0x7d8f5f9145fd3728 0x1e616cfea2dfcca2)), (9, 5, 5,
     (e 0x38fd1f307e48bea 0x5ed135e28712b009)), (9, 5, 5,
     (e 0xf0f4d9061ce1870d 0x505315b160125f16)), (9, 5, 5,
     (e 0x10c8017458bf8a01 0x7f437705135ef67f)), (9, 5, 5, (e 0xc89360647ced340 0xcdb7c11d29720af)),
     (9, 5, 5, (e 0xee94690798230b4b 0x6b3a7251af7fd2d7))]

#guard (blockProbe sampleLayout.pull) =
    [(2, 0, 3, (e 0x480baa0adf35c21e 0x2b89c30f85e10827)), (2, 0, 9,
     (e 0x8b4db1992bd45ffb 0x93b6b34d9809e2b)), (2, 0, 5,
     (e 0x7446233a1ce2fd65 0xe4b76e41aa5f1ae8)), (2, 0, 5,
     (e 0x34e116e043806f3d 0x55c576ca9492b3e6)), (2, 0, 5,
     (e 0x7b29651ac624dffa 0x90cd0947506a617f)), (1, 1, 3,
     (e 0x480baa0adf35c21e 0x2b89c30f85e10827)), (1, 1, 9,
     (e 0x9782a88146578dea 0x8a5daf9295336fc6)), (1, 1, 5,
     (e 0x7446233a1ce2fd65 0xe4b76e41aa5f1ae8)), (1, 1, 5,
     (e 0x34e116e043806f3d 0x55c576ca9492b3e6)), (1, 1, 5,
     (e 0x273825bedea2eb11 0x90ad6477fb59d5df)), (1, 2, 3,
     (e 0x480baa0adf35c21e 0x2b89c30f85e10827)), (1, 2, 9,
     (e 0x68f00db998f8bdd8 0xb1777c69e57c67a5)), (1, 2, 5,
     (e 0xb2fcad3840a4ebc1 0x686f8833c6ea25d6)), (2, 3, 3,
     (e 0x480baa0adf35c21e 0x2b89c30f85e10827)), (2, 3, 9,
     (e 0x164e7aa31a4f6484 0x80e63fd47251d312)), (2, 3, 5,
     (e 0xf72dc31f6e44ec8d 0x708f8972a0cf8e00)), (2, 3, 5,
     (e 0x60455ba2afc6a6d3 0xbf18e53f3be77aa8)), (2, 3, 5,
     (e 0xefcf00048ad02fd2 0x2dd8a8db624ed6f1)), (2, 4, 3,
     (e 0x480baa0adf35c21e 0x2b89c30f85e10827)), (2, 4, 9,
     (e 0xd904c63577b1d3d0 0xf95725a991a2b017)), (2, 4, 5,
     (e 0x8bf0a9d5ec04167 0xa1776b229380be6e)), (2, 4, 5,
     (e 0x2651bc3cae179a17 0x9a333e723cd0500a)), (2, 4, 5,
     (e 0xcab62e6ceec186b7 0x523137155f0ad2e8)), (9, 5, 3,
     (e 0x480baa0adf35c21e 0x2b89c30f85e10827)), (9, 5, 15,
     (e 0x1949e3fc43ce2d77 0x8e9d4c04138fa57d)), (9, 5, 5,
     (e 0x7ef0828923c59a4c 0x743705e64486d42)), (9, 5, 5,
     (e 0x7383e3df4860540d 0x1b674fc24a67cf29)), (9, 5, 5,
     (e 0xc87930904e033239 0xf94c49b58020dae7)), (9, 5, 5,
     (e 0xaf77cc417bfa35ab 0xf2c02d1e28358bba)), (9, 5, 5,
     (e 0x37440069580920bd 0xb3e0ba6c885db089)), (9, 5, 5,
     (e 0x1167456d54b21019 0x3a9f02a34736c7a1)), (9, 5, 5,
     (e 0xe9cb889d87e7bf48 0xb1e146071718a806)), (9, 5, 5,
     (e 0xfbc914cce0ea2e4e 0xb0470785aaf8576c)), (9, 5, 5,
     (e 0x895db33bad5e9db5 0xd4cc60855555ef4)), (9, 5, 5,
     (e 0x8dad6bff33e036b1 0xe1d3a30d4c0a317c)), (9, 5, 5,
     (e 0x462b38207fa69265 0x764bfa6d97956a64)), (9, 5, 5,
     (e 0xf6b3403ebcb28674 0x7190d0e12f2fb08c)), (9, 5, 5,
     (e 0xf5a76b8e440d84ce 0x930799956369e2a9)), (9, 5, 5,
     (e 0x55292c6836d74f83 0xfe9141941c8fc353)), (9, 5, 5,
     (e 0x807caf9df8ced713 0xbde347058f59c712)), (9, 5, 5,
     (e 0x878288aad46fb653 0xe8f9f0d791a9da6c)), (9, 5, 5,
     (e 0x13a0d5607666bd87 0x7ef62124ca38b9ed)), (9, 5, 5,
     (e 0xaef021a1d562eac 0x713496815351db3e)), (9, 5, 5,
     (e 0x366959a33eecd36b 0x3685754f26a7bfcb)), (9, 5, 5,
     (e 0x9755057759ae8287 0xf758ac05e426e9dc)), (9, 5, 5,
     (e 0x5c7619f4d23d77ba 0xd8a33017919ca802)), (9, 5, 5,
     (e 0x8303e1ccd8e7b464 0xff501d1094037833)), (9, 5, 5,
     (e 0x241be11f943a0b56 0x882592e32f094d4)), (9, 5, 5,
     (e 0x4c40c35cbb872d70 0x73fd0bbdf8e1dffc)), (9, 5, 5,
     (e 0xaeeed84cb5764d01 0xa70aed3b1c4e3f6)), (9, 5, 5,
     (e 0xe31be79606135922 0xd6db4ff74034937b)), (9, 5, 5,
     (e 0xb9c58d4a1668af58 0xee0b444043cf28e7)), (9, 5, 5,
     (e 0x137d7d6fa5b735f5 0x9d3f3f15f2727dde)), (9, 5, 5,
     (e 0xcd39c03923801356 0xb232433694a3309e)), (9, 5, 5,
     (e 0xde43960cdd2e24d 0x441fda1185a8bc9c))]

#guard (blockProbe sampleLayout.count) =
    [(2, 0, 1, (e 0x2cadbfc644cea953 0xfe6309f916619656)), (2, 0, 1,
     (e 0xcae5397fc4192568 0x9c9a83b295ac126b)), (2, 0, 1,
     (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80)), (2, 0, 1,
     (e 0x7542cf2c2ae1d92 0xd909772594410a95)), (1, 1, 1,
     (e 0x2cadbfc644cea953 0xfe6309f916619656)), (1, 1, 1,
     (e 0xcae5397fc4192568 0x9c9a83b295ac126b)), (1, 1, 1,
     (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80)), (1, 1, 1,
     (e 0x7542cf2c2ae1d92 0xd909772594410a95)), (1, 2, 1,
     (e 0xb3cfd8e047a4b8ff 0x858523131937a602)), (1, 2, 1,
     (e 0x52075299c6ef3514 0x23bc9ccc98822217)), (2, 3, 1,
     (e 0xcae5397fc4192568 0x9c9a83b295ac126b)), (2, 3, 1,
     (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80)), (2, 3, 1,
     (e 0x7542cf2c2ae1d92 0xd909772594410a95)), (2, 3, 1,
     (e 0xa58ba6ac41f899a7 0x7740f0df138b86aa)), (2, 4, 1,
     (e 0x8e76460cc5842d3e 0x602b903f97171a41)), (2, 4, 1,
     (e 0x2cadbfc644cea953 0xfe6309f916619656)), (2, 4, 1,
     (e 0xcae5397fc4192568 0x9c9a83b295ac126b)), (2, 4, 1,
     (e 0x691cb3394363a17d 0x3ad1fd6c14f68e80)), (9, 5, 1,
     (e 0x8fbf978a0669508b 0x6174e1bcd7fc3d8e)), (9, 5, 1,
     (e 0x2df7114385b3cca0 0xffac5b765746b9a3)), (9, 5, 1,
     (e 0xcc2e8afd04fe48b5 0x9de3d52fd69135b8)), (9, 5, 1,
     (e 0x6a6604b68448c4ca 0x3c1b4ee955dbb1cd)), (9, 5, 1,
     (e 0x89d7e70039340df 0xda52c8a2d5262de2)), (9, 5, 1,
     (e 0xa6d4f82982ddbcf4 0x788a425c5470a9f7)), (9, 5, 1,
     (e 0x450c71e302283909 0x16c1bc15d3bb260c)), (9, 5, 1,
     (e 0xe343eb9c8172b51e 0xb4f935cf5305a221)), (9, 5, 1,
     (e 0x817b655600bd3133 0x5330af88d2501e36)), (9, 5, 1,
     (e 0x1fb2df0f8007ad48 0xf1682942519a9a4b)), (9, 5, 1,
     (e 0xbdea58c8ff52295d 0x8f9fa2fbd0e51660)), (9, 5, 1,
     (e 0x5c21d2827e9ca572 0x2dd71cb5502f9275)), (9, 5, 1,
     (e 0xfa594c3bfde72187 0xcc0e966ecf7a0e8a)), (9, 5, 1,
     (e 0x9890c5f57d319d9c 0x6a4610284ec48a9f)), (9, 5, 1,
     (e 0x36c83faefc7c19b1 0x87d89e1ce0f06b4)), (9, 5, 1,
     (e 0xd4ffb9687bc695c6 0xa6b5039b4d5982c9)), (9, 5, 1,
     (e 0x73373321fb1111db 0x44ec7d54cca3fede)), (9, 5, 1,
     (e 0x116eacdb7a5b8df0 0xe323f70e4bee7af3)), (9, 5, 1,
     (e 0xafa62694f9a60a05 0x815b70c7cb38f708)), (9, 5, 1,
     (e 0x4ddda04e78f0861a 0x1f92ea814a83731d)), (9, 5, 1,
     (e 0xec151a07f83b022f 0xbdca643ac9cdef32)), (9, 5, 1,
     (e 0x8a4c93c177857e44 0x5c01ddf449186b47)), (9, 5, 1,
     (e 0x28840d7af6cffa59 0xfa3957adc862e75c)), (9, 5, 1,
     (e 0xc6bb8734761a766e 0x9870d16747ad6371)), (9, 5, 1,
     (e 0x64f300edf564f283 0x36a84b20c6f7df86)), (9, 5, 1,
     (e 0x32a7aa774af6e98 0xd4dfc4da46425b9b)), (9, 5, 1,
     (e 0xa161f460f3f9eaad 0x73173e93c58cd7b0)), (9, 5, 1,
     (e 0x3f996e1a734466c2 0x114eb84d44d753c5)), (9, 5, 1,
     (e 0xddd0e7d3f28ee2d7 0xaf863206c421cfda)), (9, 5, 1,
     (e 0x7c08618d71d95eec 0x4dbdabc0436c4bef)), (9, 5, 1,
     (e 0x1a3fdb46f123db01 0xebf52579c2b6c804))]

#guard (busProbe [0, 16, 1, 16] sampleLayout.push) =
    (18, [(0, 147534), (16, 0), (1, 147516), (16, 65536), (2, 147456), (2, 147460), (2, 147464), (2,
     147468), (2, 147472), (1, 147518), (1, 147520), (1, 147522), (1, 147524), (1, 147526), (1,
     147528), (1, 147530), (1, 147532), (2, 147476), (2, 147480), (2, 147484), (2, 147488), (2,
     147492), (2, 147496), (2, 147500), (2, 147504), (2, 147508), (2, 147512), (9, 131072), (9,
     131584), (9, 132096), (9, 132608), (9, 133120), (9, 133632), (9, 134144), (9, 134656), (9,
     135168), (9, 135680), (9, 136192), (9, 136704), (9, 137216), (9, 137728), (9, 138240), (9,
     138752), (9, 139264), (9, 139776), (9, 140288), (9, 140800), (9, 141312), (9, 141824), (9,
     142336), (9, 142848), (9, 143360), (9, 143872), (9, 144384), (9, 144896), (9, 145408), (9,
     145920), (9, 146432), (9, 146944)])

#guard (busProbe [0, 16, 1, 16] sampleLayout.pull) =
    (18, [(0, 147534), (16, 0), (1, 147516), (16, 65536), (2, 147456), (2, 147460), (2, 147464), (2,
     147468), (2, 147472), (1, 147518), (1, 147520), (1, 147522), (1, 147524), (1, 147526), (1,
     147528), (1, 147530), (1, 147532), (2, 147476), (2, 147480), (2, 147484), (2, 147488), (2,
     147492), (2, 147496), (2, 147500), (2, 147504), (2, 147508), (2, 147512), (9, 131072), (9,
     131584), (9, 132096), (9, 132608), (9, 133120), (9, 133632), (9, 134144), (9, 134656), (9,
     135168), (9, 135680), (9, 136192), (9, 136704), (9, 137216), (9, 137728), (9, 138240), (9,
     138752), (9, 139264), (9, 139776), (9, 140288), (9, 140800), (9, 141312), (9, 141824), (9,
     142336), (9, 142848), (9, 143360), (9, 143872), (9, 144384), (9, 144896), (9, 145408), (9,
     145920), (9, 146432), (9, 146944)])

#guard (busProbe [] sampleLayout.count) =
    (14, [(2, 15872), (2, 15876), (2, 15880), (2, 15884), (1, 15920), (1, 15922), (1, 15924), (1,
     15926), (1, 15928), (1, 15930), (2, 15888), (2, 15892), (2, 15896), (2, 15900), (2, 15904), (2,
     15908), (2, 15912), (2, 15916), (9, 0), (9, 512), (9, 1024), (9, 1536), (9, 2048), (9, 2560),
     (9, 3072), (9, 3584), (9, 4096), (9, 4608), (9, 5120), (9, 5632), (9, 6144), (9, 6656), (9,
     7168), (9, 7680), (9, 8192), (9, 8704), (9, 9216), (9, 9728), (9, 10240), (9, 10752), (9,
     11264), (9, 11776), (9, 12288), (9, 12800), (9, 13312), (9, 13824), (9, 14336), (9, 14848), (9,
     15360)])

/-! ### `derive_config` (`whir.rs`) -/

/-- `derive_config(log_n, rate)` for every admissible pair: folds, rates, queries. -/
def refConfigs : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) :=
  [(16, 1, [6, 4, 4], [1, 4, 7], [230, 60, 42]),
   (17, 1, [6, 4, 4], [1, 4, 7], [225, 58, 38]),
   (18, 1, [6, 4, 4], [1, 4, 7], [222, 57, 35]),
   (19, 1, [6, 4, 4], [1, 4, 7], [220, 56, 34]),
   (20, 1, [6, 4, 4, 4], [1, 4, 7, 10], [219, 55, 33, 27]),
   (21, 1, [6, 4, 4, 4], [1, 4, 7, 10], [218, 55, 32, 25]),
   (22, 1, [6, 4, 4, 4], [1, 4, 7, 10], [218, 55, 32, 24]),
   (23, 1, [6, 4, 4, 4], [1, 4, 7, 10], [218, 55, 32, 23]),
   (24, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [218, 55, 32, 23, 20]),
   (25, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [218, 55, 32, 23, 19]),
   (26, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [218, 55, 32, 23, 18]),
   (27, 1, [6, 4, 4, 4, 4], [1, 4, 7, 10, 13], [218, 55, 32, 23, 18]),
   (28, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [218, 55, 32, 23, 18, 16]),
   (29, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [218, 55, 32, 23, 18, 15]),
   (30, 1, [6, 4, 4, 4, 4, 4], [1, 4, 7, 10, 13, 16], [218, 55, 32, 23, 18, 15]),
   (16, 2, [6, 4, 4], [2, 5, 8], [112, 47, 35]),
   (17, 2, [6, 4, 4], [2, 5, 8], [111, 46, 32]),
   (18, 2, [6, 4, 4], [2, 5, 8], [110, 45, 31]),
   (19, 2, [6, 4, 4], [2, 5, 8], [110, 45, 29]),
   (20, 2, [6, 4, 4, 4], [2, 5, 8, 11], [109, 44, 29, 24]),
   (21, 2, [6, 4, 4, 4], [2, 5, 8, 11], [109, 44, 28, 23]),
   (22, 2, [6, 4, 4, 4], [2, 5, 8, 11], [109, 44, 28, 22]),
   (23, 2, [6, 4, 4, 4], [2, 5, 8, 11], [109, 44, 28, 21]),
   (24, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [109, 44, 28, 21, 18]),
   (25, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [109, 44, 28, 21, 17]),
   (26, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [109, 44, 28, 21, 17]),
   (27, 2, [6, 4, 4, 4, 4], [2, 5, 8, 11, 14], [109, 44, 28, 21, 17]),
   (28, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [109, 44, 28, 21, 17, 15]),
   (29, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [109, 44, 28, 21, 17, 15]),
   (30, 2, [6, 4, 4, 4, 4, 4], [2, 5, 8, 11, 14, 17], [109, 44, 28, 21, 17, 15]),
   (16, 3, [6, 4, 4], [3, 6, 9], [74, 39, 30]),
   (17, 3, [6, 4, 4], [3, 6, 9], [74, 38, 28]),
   (18, 3, [6, 4, 4], [3, 6, 9], [73, 37, 27]),
   (19, 3, [6, 4, 4], [3, 6, 9], [73, 37, 26]),
   (20, 3, [6, 4, 4, 4], [3, 6, 9, 12], [73, 37, 25, 22]),
   (21, 3, [6, 4, 4, 4], [3, 6, 9, 12], [73, 37, 25, 20]),
   (22, 3, [6, 4, 4, 4], [3, 6, 9, 12], [73, 37, 25, 20]),
   (23, 3, [6, 4, 4, 4], [3, 6, 9, 12], [73, 37, 25, 19]),
   (24, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [73, 37, 25, 19, 17]),
   (25, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [73, 37, 25, 19, 16]),
   (26, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [73, 37, 25, 19, 16]),
   (27, 3, [6, 4, 4, 4, 4], [3, 6, 9, 12, 15], [73, 37, 25, 19, 16]),
   (28, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [73, 37, 25, 19, 16, 15]),
   (29, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [73, 37, 25, 19, 16, 14]),
   (30, 3, [6, 4, 4, 4, 4, 4], [3, 6, 9, 12, 15, 18], [73, 37, 25, 19, 16, 15]),
   (16, 4, [6, 4, 4], [4, 7, 10], [56, 33, 27]),
   (17, 4, [6, 4, 4], [4, 7, 10], [55, 32, 25]),
   (18, 4, [6, 4, 4], [4, 7, 10], [55, 32, 24]),
   (19, 4, [6, 4, 4], [4, 7, 10], [55, 32, 23]),
   (20, 4, [6, 4, 4, 4], [4, 7, 10, 13], [55, 32, 23, 20]),
   (21, 4, [6, 4, 4, 4], [4, 7, 10, 13], [55, 32, 23, 19]),
   (22, 4, [6, 4, 4, 4], [4, 7, 10, 13], [55, 32, 23, 18]),
   (23, 4, [6, 4, 4, 4], [4, 7, 10, 13], [55, 32, 23, 18]),
   (24, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [55, 32, 23, 18, 16]),
   (25, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [55, 32, 23, 18, 15]),
   (26, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [55, 32, 23, 18, 15]),
   (27, 4, [6, 4, 4, 4, 4], [4, 7, 10, 13, 16], [55, 32, 23, 18, 15]),
   (28, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [55, 32, 23, 18, 15, 14]),
   (29, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [55, 32, 23, 18, 16, 14]),
   (30, 4, [6, 4, 4, 4, 4, 4], [4, 7, 10, 13, 16, 19], [55, 32, 23, 18, 16, 14])]

#guard refConfigs.length = 60
#guard refConfigs.all fun (n, r, folds, rates, queries) ↦
  decide ((Whir.ladder n r).map (fun ls ↦
    (ls.map (·.fold), ls.map (·.logInvRate), ls.map (·.queries))) = some (folds, rates, queries))

/-! ### Keccak GKR and the RMFE (`keccak.rs`) -/

#guard (alongPairs.map fun (j, k) ↦ keccakAlong j k) =
    [64, 319, 192, 127, 1064, 1535, 1280]

#guard (transposeProbe) =
    (1600, [(e 0xca8abc6d967083b1 0x23e90670f9332354), (e 0xe18c283116a57e56 0x3d63a0587881af69)],
     (e 0x18512301d3bb1def 0x58f71514239c1028))

#guard (keccakInstanceWeights (fe 600)) =
    [(e 0xa52fefc1ac0d7a0 0xaafd3b9a726acd34), (e 0xacfe43ba7bb6e9bd 0x5a7f7f3b1a274ba),
     (e 0x2332778e532fc3ec 0xf6d55c6b09decc68), (e 0x171aadeba89d3bfe 0xc46ffcbc452f4842),
     (e 0x1884961b9484a0b3 0xe15bd89b05d5a7aa), (e 0x7a84ab7916508023 0x940a4d7330a93a0b),
     (e 0x3a8e63c129aa464a 0x3bc6c1f50e7c6af2), (e 0x159f64052fdb06ca 0x6f9caf57bf95618c),
     (e 0xc289527a4cd91db7 0xe3ffa88c291323a4), (e 0x2452c1cde88ed6f0 0x632e5b58ef41269a),
     (e 0xa45b3f2a2c038545 0xed0ae5a668a1567c), (e 0x1795531c103995e4 0x1ff11c0eb8ee98ca),
     (e 0xfc501772b3dd0922 0x4086d18d1e79f0f7), (e 0xa3ccb4106931fc89 0x7249f88792352b6a),
     (e 0x3356022b7c67f956 0xaf170f5564911e72), (e 0xb6c9bb9d329b71bd 0x65a3d0bc80700cb7)]

-- Two probes in one evaluation, which computes the powers of `fe 620` once.
#guard [slotProbe 0 2, slotProbe 1 1] =
    [(64, (e 0x3139c5d0ba382a96 0xe92439149be3cbcd)), (64,
     (e 0x2119d9c6e2505591 0xa148bf897b940a3b))]

#guard (inputSliceProbe) =
    (64, (e 0x82f31582bb44016b 0x50e19b1592892793))

#guard (rmfeEmbed) =
    [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x4be6e, 0x785246, 0x97cdc,
     0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

#guard (rmfeProject) =
    [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9, 0x5cb972e5cb97,
     0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750,
     0xad0c9f715a1, 0x64fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]

#guard (carrylessInputs.map fun (a, b) ↦ Cost.Machine.carryless a b) =
    [0xbee80b8, 0x5d073452, 0x436b037e, 0x18ea27ac]

#guard (keccakConstants) =
    [12, 2, 1, 6, 9, 1600, 11, 64, 16, 24, 47, 5, 4, 16, 30]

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
    ([0xd85b3e2fd2e1eb4f, 0xd3d1d5831bc8efcd, 0xa4056d0625b721fd, 0xddd7a11d7b68e7fe,
     0x9c33be148cdcabe2, 0x6c3a5f7fef476758, 0x1ab2897d42fb581f, 0xeb832fbbd7f4b214,
     0x141607deb5d4b3fa, 0x8844798c929486fe, 0x39555ca203fd1aa6, 0x5de5afd0072b7e9c,
     0x35e50f807d9e647b, 0x1f806ab5f98c1db7, 0x9d3e256d10db6635, 0x3f030c8a70795ae6,
     0xb236683aae5f33ca, 0xe3b607cb1d995ac1, 0xfd8ef7d66bf2cef9, 0x337a8960ca3f21fa,
     0xeef74e55ee09f48d, 0x87c2c8cfa1a748a9, 0x8184d72c67c99ec0, 0x39e027c8d413076,
     0x163dcd923875c144], (e 0xd85b3e2fd2e1eb4f 0xd3d1d5831bc8efcd))

#guard (duplexProbe [(fe 800, 1), (fe 801, 4), (fe 802, 1)]) =
    ([0xf0717f39d6afa2cc, 0x9cecec659afe4d18, 0xbfd3c7ad7e7bfe0f, 0x9a10c4a913fff9fa,
     0x61da3ae809ee3543, 0x802f2580b48b90a5, 0xf5df65913686d948, 0x8f33a0dc707c8189,
     0x904235e575cf25d3, 0x55a7cacf41897802, 0x7e027766f7a7c70b, 0xc955060de4248bd4,
     0x3a354b2564540357, 0x6e86585b19ea95c7, 0x827d6359de30c158, 0x235777594084262c,
     0x11b945aab9196735, 0xef21aeb8dfa01499, 0xfb54ef2b21e2d600, 0xa356dd21cd02c0fe,
     0x74059c856f05cecd, 0xc9357a096f17c098, 0x49765849639dd2c2, 0xabba0d79f75283f2,
     0xc05eee3800036462], (e 0xf0717f39d6afa2cc 0x9cecec659afe4d18))

#guard (duplexProbe [(fe 803, 1), (fe 804, 1), (fe 805, 4), (fe 806, 1)]) =
    ([0xebeedba924c61115, 0x8cef96123e1e8fc3, 0xebdb8ec315092f44, 0x647a3a0fd5194aed,
     0xc07a703d5877f22e, 0x69c9e1e1c31e1603, 0xc47d361e8e9439a4, 0x6b49f9ff062fb999,
     0x3cfca783247dde82, 0x66e191543392af8e, 0xae8eb3980bd2a81a, 0x3d4539159a206168,
     0xa63b1163d3fb8b76, 0x81deb06e326f0747, 0xbb6dd3aca9d675e6, 0xc8e113c0ee5ae16,
     0x8c810e5cb255fb21, 0xf961b8d5430035e4, 0xb0f63460d37e3300, 0x7420bc4681ec058b,
     0x22641ca1b086370e, 0xcc1ea014cc013c50, 0x9f9607c115a452af, 0x3524e4d53dd759d3,
     0x4c018208d2a28b5c], (e 0xebeedba924c61115 0x8cef96123e1e8fc3))

/- `Sponge::absorb_nonce` after one waiting scalar, and after four (the nonce's absorb permutes
them first) -/
#guard (nonceProbe [(fe 808, 1)] (fe 809)) =
    (11267212643571098196, [0xec443f4173e43f31, 0xaf4f713894ff670a, 0x9c5d2e33fcd86254,
     0x795249884078a412, 0x9edc32a503c1e727, 0xe49dfa22c35f016a, 0x993f66ce8008b63e,
     0x10900e1cf0a00d3f, 0x6a0bdf664bc2ffb3, 0xeca1d084da04273b, 0x4e8354571163e60c,
     0x3f0be7f5005cf7c5, 0x11c65905c6043e49, 0x3f577fcf0e4ba908, 0xbde80a5fcf417d36,
     0x6c4833d43ed1b03e, 0x4bf94068f683554, 0x1ef3ded7f55f5788, 0x4022bc21004c55a4,
     0x7162a415c46111a1, 0xc2abd0b1b85088ce, 0xb8c4faaf94944e89, 0x21fdc980fdc3c695,
     0xb313e520d5f653fd, 0x348e1631cac8b971], some (e 0xec443f4173e43f31 0xaf4f713894ff670a))

#guard (nonceProbe [(fe 810, 1), (fe 811, 1), (fe 812, 1), (fe 813, 1)] (fe 814)) =
    (13811278119758024393, [0x12c2014d119c4383, 0xd30e6b61a8acbea6, 0xbfab84464e4d4ec9,
     0xde53fd3050428bea, 0x24cd3c07ea6c879, 0x22df8b7a3d14a47f, 0x11e565a0d9904513,
     0xd5bd00d7165a4b3b, 0xac25ea648b2bb85d, 0x7bd4bb1675d189d6, 0x189f284ecc1cb5a9,
     0x960571e8adf5b966, 0x2813dc00fafdee8, 0xd7c7913f4fe07f99, 0xcb67407e583cc273,
     0x7ee0262f734d2241, 0x57ff37dda9bc7a33, 0xccb8fb6dc40e9827, 0x48d91e433375b538,
     0x3894a1e093b47fa9, 0x3c6a117f5daa1975, 0x31c4a9d7468387bd, 0x1b1c4426ba8af87d,
     0x2fbc9cb1d64538c, 0xbfc7c9b13da31fc0], some (e 0x12c2014d119c4383 0xd30e6b61a8acbea6))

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
    [(e 0xdfcab5a08b76614c 0x87725d48331e09f4), (e 0x2f1a05f0dbc6b19c 0xd7c2ad98836e5944)]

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
without a proof, on the scalar stream `stream rate n`: the eight announced sizes (memory `2^16`,
the row counts `4, 2, 2, 4, 4, 8`, the rate exponent), two root halves, then `n` scalars
`fe(10 + k)`.

* The seed and the sponge: the first two steps of the program (`readAnnouncedSizes`, `commitStack`)
  and five challenges, in the compiled reading, give the challenges and the sponge state pinned
  here, the Lean verifier's own (a regression pin, as the sponge's probes above), the reading of
  the verifier's `Transcript` after `next_scalars(8)`, `Digest::from_halves` of `next_scalars(2)`
  and `samples(5)`. This binds the IV's preimage (the version tag, then the bytecode), the seed
  permutation of the IV and the public input, the duplex absorbs, the squeezes, the order of the
  reads, and the stack root's shape.
* Garbage proofs run to a rejection: the empty proof and the stream cut after the root (the
  verifier: `proof stream exhausted`), a hundred scalars after it (the verifier: `invalid grinding
  nonce`, the stack's out-of-domain grind), and a rate exponent of `5` (`invalid PCS inverse
  rate`).
-/

namespace LeanVMTests.Protocol.Verifier.Compiled

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Snark LeanVM.Protocol.Verifier Pcs.Verifier
  Common Common.Parameters
open LeanVM.Protocol.Compile Iop Common.KeccakHash

/-- The driver's 64-bit word generator. -/
def fw (k lane : ℕ) : ℕ :=
  ((k + 1) * 0x9E3779B97F4A7C15 + lane * 0xD1B54A32D192ED03 + 0x632BE59BD9B4E019) % 2 ^ 64

/-- An `E` element from its two limbs. -/
def e (c0 c1 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1)

/-- The driver's `fe(k)`. -/
def fe (i : ℕ) : E := e (fw i 0) (fw i 1)

/-- The bytecode: 32 words. -/
def sampleBytecode : List K := (List.range 32).map fun i ↦ K.ofBits (fw i 9)

/-- The public input: the 32 bytes `fw(i, 10) mod 256`. -/
def samplePublicInput : Digest256 :=
  digestOfBytes ((List.range 32).map fun i ↦ (fw i 10 % 256).toUInt8)

/-- The sample row counts: `xor, mul, set, deref, jump, keccak`. -/
def sampleRows : List ℕ := [4, 2, 2, 4, 4, 8]

/-- The sizes, the root halves, then `n` scalars. -/
def stream (rate n : ℕ) : List E :=
  [eOfNat 16] ++ sampleRows.map eOfNat ++ [eOfNat rate] ++
    [e (fw 8 0) (fw 8 1), e (fw 9 0) (fw 9 1)] ++ (List.range n).map fun k ↦ fe (10 + k)

/-- The first two steps of the program, then five challenges. -/
def prefixProgram : VerifierProgram (List E) := do
  let (layout, rate) ← readAnnouncedSizes sampleBytecode
  commitStack layout.stackLog rate layout.stackLanes
  VerifierProgram.sampleChallenges 5

/-- The compiled reading of `prefixProgram` on a stream, from the deployed seed. -/
def prefixRun (s : List E) : Option (List E × VerifierProgramState) :=
  Id.run (Iop.run (m := Id) keccakF1600 prefixProgram
    ⟨⟨seed sampleBytecode samplePublicInput, [], none⟩, s.flatMap E.toBytes, [], {}⟩)

/-! ### The sponge's pinned state -/

#guard ((prefixRun (stream 4 0)).map (·.1)) =
    some [(e 0x76cab5c46908a6e3 0x9f181ecbe76275b1), (e 0xf9194a2a1e2d0d6c 0x7bbc1deff5f4dc6d),
     (e 0xfb6dc5c12b3900be 0xb2092b8150b236f5), (e 0x73259fba69ae5358 0x11bfca90fb00349b),
     (e 0x9b3200d078d47019 0x62b965389bbb4e49)]

#guard ((prefixRun (stream 4 0)).map fun r ↦ (r.2.sponge.state.toList, r.2.sponge.pending.length)) =
    some ([0x9b3200d078d47019, 0x62b965389bbb4e49, 0xf57085b9e4651c61, 0xb1484e8bde27e39d,
     0x44efeab650789cde, 0x4e27247d2d610549, 0xd92c47fef3c79ed, 0xc9d261e57715fe8b,
     0x42ee445bb8e2f3a6, 0xf3fa10fa300924da, 0xb0b97f2d3e92fdb4, 0xf7639b34004e4baf,
     0xf3859d8e9a8fe3db, 0x34f02e7a301daeee, 0x80ee193a1c62fd5, 0x515009f201dd757c,
     0xe622fa19cca68986, 0xf79fd1193220fca4, 0x7e46e300dc243e6c, 0x8acc56faa906dbee,
     0xb7008d591670d327, 0x6130e0da364e4521, 0x31b93326d2b0ddcc, 0x8d2b0d0b07870a40,
     0xbfc73c4740cd253e], 0)

/- The stack root is commitment `0`, of `2^(18 - 6 + 4)` leaves of `2^6` words, the proof carrying
the `61` lanes of `2^12` words up to the last placed one, the bytecode's two words at `246436`. -/
#guard ((prefixRun (stream 4 0)).map fun r ↦ r.2.roots.map fun c ↦ (c.2.1, c.2.2.1, c.2.2.2)) =
    some [(16, 64, 61)]

/-! ### Garbage is rejected -/

#guard verify sampleBytecode samplePublicInput [] = false
#guard verify sampleBytecode samplePublicInput ((stream 4 0).flatMap E.toBytes) = false
#guard verify sampleBytecode samplePublicInput ((stream 4 100).flatMap E.toBytes) = false
#guard verify sampleBytecode samplePublicInput ((stream 5 100).flatMap E.toBytes) = false

/-- The deployed verifier is the one over a permutation, at `Id` and Keccak-f[1600]. -/
example (π : Proof) :
    Id.run (verifyWith (m := Id) keccakF1600 sampleBytecode samplePublicInput π) =
      verify sampleBytecode samplePublicInput π := by
  rw [verifyWith_eq_withHash, keccak256With_keccakF1600]
  rfl

end LeanVMTests.Protocol.Verifier.Compiled
