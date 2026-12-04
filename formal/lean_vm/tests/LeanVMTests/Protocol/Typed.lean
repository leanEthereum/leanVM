import LeanVM.Protocol.ToArkLib.Typed.Batch
import LeanVM.Protocol.ToArkLib.Oracles
import LeanVM.Protocol.Field
import Mathlib.Data.ZMod.Defs
import LeanVM.Protocol.ToClean.ComponentPolynomial
import LeanVM.Arithmetization.Statement
import LeanVM.Protocol.KeccakHash
import Statement.Fast.Keccak
import Statement.LeanVmGuest
import LeanVM.Guest.AcceptableChild
import LeanVM.Facts.MerkleLeaf
import LeanVM.Protocol.LeanIsa
import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
import LeanVM.Protocol.LeanIsa.Sound
import LeanVM.Protocol.LeanVM
import LeanVM.Prover.EndChild
import LeanVM.Protocol.KnowledgeSoundness
import LeanVM.Protocol.LeanVMSound
import LeanVM.Protocol.ErrorBounds
import LeanVM.Protocol.LeanVMSoundAS
import LeanVM.Protocol.WithHash
import LeanVM.Protocol.ToCompPoly.PowerBatching
import LeanVM.Protocol.Spine.Seams
import LeanVM.Protocol.ToCompPoly.ProductTree
import LeanVM.Protocol.ToCompPoly.PartialSum
import LeanVM.Protocol.Fingerprint
import LeanVM.Protocol.ToArkLib.Typed.SendChecked
import LeanVM.Protocol.ToArkLib.Typed.SampleChallenge
import LeanVM.Protocol.ToArkLib.Typed.Append
import LeanVM.Protocol.ToVCVio.Rom.Potential
import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle
import LeanVM.Wire.Spec
import Statement.Corollaries
import LeanVM.Protocol.EndToEnd.Complete.Fixed
import LeanVM.Parameters.CleanField
import LeanVM.Parameters.Whir
import LeanXmss.Scheme
import Statement.LeanSphincs
import LeanDa.Scheme
import FastFields.QuadExt
import FastFields.FieldWords
import LeanVM.Facts.Verifier
import LeanVM.Guest.Batch.Def
import LeanVM.Facts.DaWith
import LeanVMTests.Spec.NodeVectors
import LeanVM.Facts.BytecodeShape

-- tests/LeanVMTests/Protocol/Batch.lean
section

/-!
# Batching tests

* **The component.** `batch` draws `ρ` and records `Σ_j v_j ρ^j` (the claimed values combined by
  the powers of `ρ`, the power `ρ^0 = 1` on the first): the honest combination of true values is
  the combination of the true values at every challenge.
* **The count.** Over `ZMod 5`, a false family of two values collides with the true one at exactly
  one challenge (the root of the difference, degree one), a false singleton at none; equal
  families at every challenge; true values that depend on the witness collide at more
  challenges than one family's.
* **Completeness and knowledge soundness** have inhabitants over `E`, the security a plain
  definition that computes, at `(k - 1) / |E|`.

A plain file, so `#guard` evaluates the compiled definitions.
-/

namespace LeanVMTests.Protocol.Batch

open LeanVM.Parameters LeanVM.Protocol
open scoped NNReal

/-! ## The component -/

/-- The statement: three claimed values; the output: the challenge and the combined value. -/
abbrev Out : Type := E × E

/-- Three values of `E`. -/
def v₃ : Fin 3 → E := ![y, y + 1, y * y]

/-- Batching three claims; the output records the challenge and the combination. -/
def batch3 : Typed.Def NoOracle (Fin 3 → E) Unit Out Unit (Typed.drawSlot E) :=
  Typed.batch NoOracle E id fun _ ρ c ↦ (ρ, c)

/-- The challenge. -/
def ρ₀ : E := y + y * y

-- The combined claim weighs value `j` by `ρ^j`, `ρ^0 = 1` on the first.
#guard powerBatch v₃ ρ₀ = v₃ 0 + v₃ 1 * ρ₀ + v₃ 2 * (ρ₀ * ρ₀)

/-- The input relation: the claimed values are the true ones, `v₃`. -/
def relIn : Set (((Fin 3 → E) × ∀ i, NoOracle i) × Unit) := {p | p.1.1 = v₃}

/-- The output relation: the combined value is the combination of the true values. -/
def relOut : Set ((Out × ∀ i, NoOracle i) × Unit) := {p | p.1.1.2 = powerBatch v₃ p.1.1.1}

/-- Completeness: true claims combine into a true claim at every challenge. -/
theorem batchComplete3 : Typed.Complete batch3 relIn relOut :=
  Typed.batchComplete fun s _ _ h ρ ↦ by
    show powerBatch (id s) ρ = powerBatch v₃ ρ
    rw [show id s = v₃ from h]

/-- Knowledge soundness at `2 / |E|`: a false claim combines into the true combination at two
challenges at most. -/
def batchSecurity3 :
    Typed.Security batch3 relIn relOut
      (Typed.drawErrors E (((3 - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0))) :=
  Typed.batchSecurity fun _ _ ↦
    ⟨v₃, fun _ _ hs hρ ↦ ⟨fun h ↦ hs h.symm, hρ⟩⟩

/-! ## The count -/

#guard (Finset.univ.filter fun ρ : ZMod 5 ↦
  powerBatch (![1, -1] : Fin 2 → ZMod 5) ρ = powerBatch ![0, 0] ρ).card = 1
#guard (Finset.univ.filter fun ρ : ZMod 5 ↦
  powerBatch (![2] : Fin 1 → ZMod 5) ρ = powerBatch ![3] ρ).card = 0
#guard (Finset.univ.filter fun ρ : ZMod 5 ↦
  powerBatch (![1, 2] : Fin 2 → ZMod 5) ρ = powerBatch ![1, 2] ρ).card = 5

-- Why the true values are fixed before the witness: against the claim `(0, 0)`, two witnesses
-- with true values `(1, -1)` and `(2, -1)` each collide at one challenge, but at two between
-- them, above `k - 1 = 1`.
#guard (Finset.univ.filter fun ρ : ZMod 5 ↦
  powerBatch (![1, -1] : Fin 2 → ZMod 5) ρ = powerBatch ![0, 0] ρ ∨
    powerBatch (![2, -1] : Fin 2 → ZMod 5) ρ = powerBatch ![0, 0] ρ).card = 2

end LeanVMTests.Protocol.Batch

end

-- tests/LeanVMTests/Protocol/ComponentPolynomial.lean
section

/-!
# Tests: Clean components as polynomials

A classic test for kernel evaluation. An expression with a degree-two constraint is translated
and evaluated on a satisfying and a failing row, and is Clean's polynomial of it; a variable at
the width reads `0`, as Clean reads a missing cell; the syntactic degree bounds but need not
equal the degree.

The six opcode tables and the two blocks of leanISA are translated with leanISA's separators,
directions and counted channels (the memory and bytecode pulls), and the result is checked
against the pinned Rust (`crates/leanvm_core/src/tables.rs` at
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`): the widths are the committed column counts `N` of
the tables' implementations (`XOR` and `MUL` share `arith`), the count columns are
`count_columns()`, and only `JUMP` has constraints,
its two of degree two (`n_constraints`; the default is none). Every
constraint and message coordinate has syntactic degree at most two, the bound `d = 2` of the M3
instance; the kernel decides it. Every read count is a column (`CountsAreVariables`, which a
constant count fails) and every message has at most fifteen coordinates, so a tuple determines
its message.
-/

namespace LeanVMTests.Protocol.ComponentPolynomial

open LeanVM.Parameters LeanVM.Arithmetization LeanVM.Protocol Air.Flat CPoly

/-! ## One expression -/

/-- The constraint `x · y` on a row of two cells. -/
def xy : Expression K := .mul (.var ⟨0⟩) (.var ⟨1⟩)

example : xy.degreeBound = 2 := rfl

-- The polynomial vanishes where Clean's evaluation does, and not elsewhere.
#guard (xy.toCMvPolynomial 2).eval ![0, 5] = 0
#guard (xy.toCMvPolynomial 2).eval ![3, 5] ≠ 0

/-- The translation evaluates as Clean does, on every row and data. -/
example (row : Fin 2 → K) (data : ProverData K) :
    (xy.toCMvPolynomial 2).eval row = xy.eval (Environment.fromArray (Array.ofFn row) data) :=
  Expression.eval_toCMvPolynomial row data xy

/-- Within the width, the translation is Clean's polynomial of the expression. -/
example : fromCMvPolynomial (xy.toCMvPolynomial 2) = xy.toBoundedPolynomial 2 (by decide) :=
  Expression.fromCMvPolynomial_toCMvPolynomial xy _

/-- A variable at the width is `0`, as Clean reads a missing cell. -/
example : (Expression.var ⟨2⟩ : Expression K).toCMvPolynomial 2 = 0 := rfl

-- The degree bound is an upper bound: `x·y + x·y` is `2·x·y = 0` in characteristic two.
example : (Expression.add xy xy).degreeBound = 2 := rfl
#guard (Expression.add xy xy).toCMvPolynomial 2 = 0

/-! ## leanISA's tables -/

/-- The channels whose coordinate `1` is a read count: the memory and bytecode pulls. -/
def counted (c : RawChannel K) : Bool := c.name = MemPull.name || c.name = BytecodePull.name

/-- A one-slot program: the components' circuits do not depend on the program or the
memory's size, only the blocks' fixed columns do. -/
def prog0 : LeanVM.Semantics.LeanIsaProgram := ⟨0, by decide, fun _ ↦ .jump 1 1 1⟩

/-- The ensemble's eight components, in its order. -/
def components : List (Component K) := (leanIsaEnsemble prog0 2).tables

-- The widths are the Rust's committed column counts, and the blocks' row widths.
example : components.map Component.width = [13, 13, 7, 14, 14, 92, 4, 15] := by decide +kernel

-- The facts that read the eight components' messages, in one kernel evaluation, which builds each
-- component's messages once:
example :
    -- the count columns are `count_columns()`, in its order; the memory block's finalize count is
    -- its column `3` (after the word's two limbs and the address), the bytecode block's its
    -- column `1`;
    components.map (fun c ↦ (c.toM3 channelSep channelDir counted).count.map (·.val)) =
        [[9, 10, 11, 12], [9, 10, 11, 12], [5, 6], [10, 11, 12, 13], [8, 9, 10, 11],
          (List.range 27).map (65 + ·), [3], [1]] ∧
    -- every message coordinate has syntactic degree at most two;
    (components.all fun c ↦ c.rowOperations.interactions.all fun i ↦
      i.msg.toList.all fun e ↦ e.degreeBound ≤ 2) ∧
    -- every read count of the eight components is a column: no count column is lost;
    (components.all fun c ↦ decide (CountsAreVariables c counted)) ∧
    -- every expression of the eight components is within its width.
    (components.all fun c ↦ (c.rowOperations.constraints.all fun e ↦
      decide (e.WithinWidth c.width)) && c.rowOperations.interactions.all fun i ↦
        i.msg.toList.all fun e ↦ decide (e.WithinWidth c.width)) := by
  decide +kernel

-- Only `JUMP` has constraints: two, of degree two. No component has a lookup.
example : components.map (fun c ↦ c.rowOperations.constraints.map Expression.degreeBound) =
    [[], [], [], [], [2, 2], [], [], []] := by
  decide +kernel
example : components.map (fun c ↦ c.rowOperations.lookups.length) = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- The `JUMP` table's flushes: ten interactions, the state pull and push first; the push is
-- on the push side of the bus.
#guard ((opcodeComponent jumpTable).toM3 channelSep channelDir counted).flushes.map (·.1) =
  [.pull, .push, .pull, .push, .pull, .push, .pull, .push, .pull, .push]

-- Every multiplicity of the components but `KECCAK`'s is `1` or `-1`, so the tables drop none. A
-- pull's is Clean's constant `1`, its direction `.pull` (where it was `-1` before Clean's
-- directed interactions), which has a value; a variable has none.
example : [opcodeComponent xorTable, opcodeComponent mulTable, opcodeComponent setTable,
    opcodeComponent derefTable, opcodeComponent jumpTable, memComponent 2,
    bytecodeComponent prog0].all fun c ↦ decide (UnitMultiplicities c) := by
  decide +kernel

-- `KECCAK`'s are too, but for the twelve gated pulls of its output cells `1 … 12` (Clean's
-- `pullIf`, multiplicity `flag`): the M3 table flushes them unconditionally, as the Rust does
-- (`memory_coords_if`, `memory_if`), the push's counter `count·(1 + flag·(g + 1))`
-- cancelling the pair at `flag = 0`.
example : ((opcodeComponent keccakTable).rowOperations.interactions.filter fun i ↦
    !decide (∃ m, i.mult.constValue = some m ∧ (m = 1 ∨ m = -1))).length = 12 := by
  decide +kernel
example : (opcodeComponent xorTable).rowOperations.interactions.all fun i ↦
    decide (i.mult.constValue = some 1) := by
  decide +kernel
example : (Expression.var ⟨0⟩ : Expression K).constValue = none := rfl

-- Every message has at most fifteen coordinates, so its tuple determines it.
example : components.all fun c ↦ c.rowOperations.interactions.all fun i ↦
    decide (i.channel.arity ≤ 15) := by
  decide +kernel

-- A constant count is no count column: the predicate rejects it.
example : ¬ CountsAreVariables (memComponent 2) fun c ↦
    c.name = MemPush.name := by
  decide +kernel

end LeanVMTests.Protocol.ComponentPolynomial

end

-- tests/LeanVMTests/Protocol/KeccakHash.lean
section

/-!
# Keccak tests

`keccak256` against known answers: the empty message and `"abc"` (Ethereum's Keccak-256,
`c5d24601…` and `4e03657a…`), and the byte ramps of lengths 135, 136, 137, 272 and 300, which
sit on both sides of the 136-byte block boundary and cover the one-byte padding `0x81` (135
bytes), a padding block of its own (136, 272) and the multi-block path. The digests are the
verifier's `keccak_hash` at leanVM `4af2cdddd7cd41b9df2cc7e123e314a91b0b4462` (at the pin
`40f877dc`, `crates/verifier/src/hash.rs`), whose permutation is checked
independently: run with FIPS 202's padding `0x06` it gives `hashlib.sha3_256` on the same ramps
(script `vectors.py` of the port). Then `keccakF1600` on the zero state (Keccak-f[1600]'s
well-known `f1258f79…`) and on the lanes `0 … 24`; `hash_pair` and `hash_words` on known
inputs; a 64-byte message as one permutation of its padded block; a hash chain
(eight `hash_pair(d, d)` steps from the zero digest); and
the digest encoding's round trip.

`Statement.Fast.Keccak` compiles the hash here (`@[csimp]`); the `"abc"` vector and the zero
state's permutation are also decided in the kernel, in their scalar forms (`keccakF_eq_keccakFScalar`,
`keccak256_eq_keccak256Blocks`).
-/

namespace LeanVMTests.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The bytes `0, 1, …, n - 1`, modulo `256`. -/
def ramp (n : ℕ) : List UInt8 := (List.range n).map Nat.toUInt8

/-- Keccak-256 of `"abc"`. -/
def abcDigest : Digest256 :=
  #v[0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec]

/-! ## Keccak-256 -/

#guard keccak256 [] =
  #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]

#guard keccak256 [0x61, 0x62, 0x63] = abcDigest

example : keccak256 [0x61, 0x62, 0x63] = abcDigest := by
  rw [LeanVM.Fast.Keccak.keccak256_eq_keccak256Blocks]
  simp only [LeanVM.Fast.Keccak.keccak256Blocks, List.length_cons, List.length_nil, Nat.reduceAdd,
    show 3 / rate = 0 from rfl, LeanVM.Fast.Keccak.absorbBlocks, LeanVM.Fast.Keccak.absorbBlockArray,
    LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
  decide +kernel

/- The digest's bytes are Ethereum's `4e03657a…6c45`. -/
#guard digestBytes abcDigest = [0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f, 0xc7, 0xd4, 0x7b,
  0xa8, 0x26, 0xc8, 0xd6, 0x67, 0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36, 0xec, 0x44, 0xf5,
  0x8f, 0xa1, 0x2d, 0x6c, 0x45]

#guard keccak256 (ramp 135) =
  #v[0x38adfae5ded9dfcb, 0xfd19a2956fb0d618, 0x2ea8f606170e0b29, 0x62cafae99c5b595a]

#guard keccak256 (ramp 136) =
  #v[0xe49c7fabf159e77c, 0x660a6bc270997137, 0xf87de1383efe11ff, 0x7e807f7d9cd2f59c]

#guard keccak256 (ramp 137) =
  #v[0x53848be6fad473ac, 0x95ce201a7c0064f7, 0x27320c1f86874199, 0xdbb1a3739ae9a8a3]

#guard keccak256 (ramp 272) =
  #v[0x0d9649e749ecf2fd, 0xd0f89a21a021853c, 0x16bd19bfb3e2303e, 0x6ed633f1eae00e15]

#guard keccak256 (ramp 300) =
  #v[0x0c30afa649e779a6, 0x8620d25522ffe736, 0xdccff982b327ab4e, 0xff36ba6335d1a45a]

-- Mutation: one byte changed.
#guard keccak256 [0x61, 0x62, 0x64] ≠ abcDigest

/-! ## Keccak-f[1600] -/

/-- The zero state's image. -/
def keccakFZero : KeccakState :=
  #v[0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d,
    0x8b284e056253d057, 0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76,
    0xad30a6f71b19059c, 0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
    0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f, 0x05e5635a21d9ae61,
    0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
    0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b,
    0xeaf1ff7b5ceca249]

#guard keccakF1600 (Vector.replicate 25 0) = keccakFZero

example : keccakF1600 (Vector.replicate 25 0) = keccakFZero := by
  rw [LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
  decide +kernel

#guard keccakF1600 (Vector.ofFn fun i ↦ i.val.toUInt64) =
  #v[0x8374b05252ed8115, 0x1df7a676b6569400, 0xf765194b8a51797d, 0x20477b43d1760545,
    0xd15f8ba4f3f6606a, 0xa1d7144f7c8dd493, 0x30d193965138fd3f, 0x487e9472951be3be,
    0x0cf3a858cbda7a5a, 0x2fe54e389bb17f88, 0x0b7338de0d9f268f, 0x55efdff58b256d7f,
    0xc8353e94eb2c3e6a, 0x2e2af6948c901f11, 0xe873de0cca309da6, 0xf7afc26c944d31e2,
    0xa0f5ea808cc415d7, 0x53f531437e3ed8cf, 0x777f1f3b43a4d221, 0xfd0ca63cb499e985,
    0xd4c055c0c5d12330, 0xa72fe58aa6e0a7df, 0x421af5937c9948a3, 0x5e16103071340888,
    0xd153f43a297e4a33]

/-! ## The Merkle hashes -/

/- `hash_pair` of the `"abc"` digest with itself. -/
#guard hashPair abcDigest abcDigest =
  #v[0x636d75ec618368e1, 0xc26e8d4a118b3934, 0x2448b5435754c4d1, 0xa07b67492ed968c7]

/- A node is one permutation of its children's 64 bytes, padded, from the zero state. -/
#guard hashPair abcDigest abcDigest =
  let s := absorbBlock (Vector.replicate 25 0) (padBlock (digestBytes abcDigest ++ digestBytes abcDigest))
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

/- `hash_words` of the words `1, 2`: the sixteen bytes `01 00 … 00 02 00 … 00`. -/
#guard Id.run (LeanVM.Protocol.Compile.merkleLeafDigestWith (m := Id) LeanVM.Semantics.keccakF1600
    [K.ofBits 1, K.ofBits 2]) =
  #v[0x7f99c7cdf41edaab, 0xfd627cf8bdca2ecd, 0x82f07915d8dc54b2, 0x3a8f3df9f4f1347b]

/- A hash chain: `hash_pair(d, d)` eight times from the zero digest. -/
#guard (List.range 8).foldl (fun d _ ↦ hashPair d d) (Vector.replicate 4 0) =
  #v[0x936b197f5fcc6798, 0x247420637ee2e1ba, 0x49273826f290d245, 0xaf56f739c5fe548b]

/-! ## The digest encoding -/

/- The first half of the `"abc"` digest: its words `0` and `1` as the two low limbs. -/
#guard (digestHalves abcDigest).1 =
  E.ofLimbs (K.ofBits 0x4fa945ea7a65034e) (K.ofBits 0x67d6c826a87bd4c7)

#guard (digestHalves abcDigest).2 =
  E.ofLimbs (K.ofBits 0x36a0643ae3e6d1c0) (K.ofBits 0x456c2da18ff544ec)

#guard digestFromHalves (digestHalves abcDigest) = abcDigest

end LeanVMTests.Protocol.KeccakHash

end

-- tests/LeanVMTests/Protocol/LeanIsa.lean
section

/-!
# Tests: the leanISA instance

* **The stack against the pinned verifier.** For two announced size vectors, the stacked size and
  every column's offset (a `KECCAK` input lane or a column riding a spare slot: `QKECCAK`'s offset
  plus its slot times the table's height; an output lane, derived: none) equal the placement indices
  of the verifier's `build_layout` as the statement transcribes it (`placementsOf`,
  `crates/verifier/src/layout.rs`), for a program of four `XOR` instructions; the first
  offsets are pinned too. The first has a table as tall
  as the memory and three more, and a `KECCAK` table of `2^16` rows: ties go to the lower global
  index, the shared columns first. The second mixes heights and has a `KECCAK` table of eight rows,
  which takes the floor height `2^9`. Both announce full tables (`2^τ` rows); a table's height is
  the least power of two holding its rows (and at least the table's floor), so the stack is the
  same for any row count of the same height.
* **Admissible sizes.** The first vector is admissible, and so is one with row counts that are
  not powers of two, an empty table among them, and a `KECCAK` table of five rows (below its
  floor), and a memory of two cells (no floor but the public input's); a memory above `2^30`, a
  table above `2^30` rows and a stack above `2^30` are rejected, and so is the WHIR rate `5`.
* **The public lines and the bus.** Two lines, `MEMORY_0` and `MEMORY_1`, not sent; six boundary
  blocks, three per side; the Keccak region is `QKECCAK` with `2^τ_KECCAK` steps.
* **The relation is decidable, and the instance meets the bus phase's conditions.**
* **Not evaluated: a witness stacked and read back.** Even the smallest shape is too slow to
  evaluate: the stacking and the column reads are written for proofs, not for speed. The
  read-back is a theorem of the adaptor instead.
-/

namespace LeanVMTests.Protocol.LeanIsa

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front

/-- Four `XOR` instructions: a bytecode of log-size `2`. -/
def prog4 : LeanIsaProgram := ⟨2, by decide, fun _ ↦ .xor 0 0 0⟩

/-- A table as tall as the memory, and three more. -/
def s₁ : Sizes := ⟨16, by decide, ![2 ^ 16, 2 ^ 3, 2 ^ 16, 2 ^ 4, 2 ^ 16, 2 ^ 16]⟩

/-- Mixed heights, the `KECCAK` table of eight rows. -/
def s₂ : Sizes := ⟨18, by decide, ![2 ^ 2, 2 ^ 18, 2 ^ 5, 2 ^ 0, 2 ^ 7, 2 ^ 3]⟩

/-- The heights of `s₂`, from row counts that are not powers of two, an empty table among them,
and a `KECCAK` table of five rows. -/
def s₃ : Sizes := ⟨18, by decide, ![3, 2 ^ 17 + 1, 17, 0, 100, 5]⟩

-- A table's height is the least power of two holding its rows, `KECCAK`'s at least `2^9`; an
-- empty table has one row, a padding row.
#guard (List.finRange 6).map s₃.τ = (List.finRange 6).map s₂.τ
#guard (List.finRange 6).map s₂.τ = [2, 18, 5, 0, 7, 9]

/-- Every column's offset in the stack, in global order: its block's; a `KECCAK` input lane's or
spare column's, `QKECCAK`'s offset plus its slot times the table's height (the column is the
column of `QKECCAK`'s block at that slot); `none` for an output lane, which is derived. -/
def offsets (prog : LeanIsaProgram) (s : Sizes) : List (Option ℕ) :=
  let bs := blocks prog s
  let kb := bs.offset (keccakBlock prog s)
  columns.map fun c ↦
    if IsOut c then none
    else if h : IsVirtual c then
      some (kb + (qSlot c).val * 2 ^ s.τ 5)
    else some (bs.offset (blockOf c h))

/-- The pinned verifier's offsets (`build_layout`, `placementsOf` of the statement's
transcription): a placement's index, `none` for an output lane. -/
def verifierOffsets (s : Sizes) : List (Option ℕ) :=
  (placementsOf (refKappas prog4 s)).1.map (·.map (·.index))

#guard leanIsaμ prog4 s₁ = 24
#guard (placementsOf (refKappas prog4 s₁)).2 = 24
#guard offsets prog4 s₁ = verifierOffsets s₁
#guard (offsets prog4 s₁).take 6 =
  [some 4194304, some 4259840, some 4325376, some 8454472, some 0, some 4390912]

#guard leanIsaμ prog4 s₂ = 23
#guard (placementsOf (refKappas prog4 s₂)).2 = 23
#guard offsets prog4 s₂ = verifierOffsets s₂
#guard (offsets prog4 s₂).take 6 =
  [some 0, some 262144, some 524288, some 4243424, some 4194304, some 4243428]

/-! ## Admissible sizes -/

#guard decide (s₁.Admissible prog4)
#guard decide (s₂.Admissible prog4)
#guard decide (s₃.Admissible prog4)
#guard leanIsaμ prog4 s₃ = leanIsaμ prog4 s₂
#guard decide (Sizes.Admissible prog4 ⟨1, by decide, ![2 ^ 16, 8, 2 ^ 16, 16, 2 ^ 16, 2 ^ 16]⟩)
#guard !decide (Sizes.Admissible prog4 ⟨31, by decide, ![2 ^ 16, 8, 2 ^ 16, 16, 2 ^ 16, 2 ^ 16]⟩)
#guard !decide (Sizes.Admissible prog4 ⟨16, by decide, ![2 ^ 30 + 1, 8, 1, 1, 1, 1]⟩)
#guard decide (Sizes.Admissible prog4 ⟨28, by decide, ![2 ^ 16, 8, 2 ^ 16, 16, 2 ^ 16, 2 ^ 16]⟩)
#guard !decide (Sizes.Admissible prog4 ⟨29, by decide, ![2 ^ 16, 8, 2 ^ 16, 16, 2 ^ 16, 2 ^ 16]⟩)
#guard leanIsaμ prog4 ⟨29, by decide, ![2 ^ 16, 8, 2 ^ 16, 16, 2 ^ 16, 2 ^ 16]⟩ = 31
#guard (List.range 6).map (fun ρ ↦ decide (validRate ρ)) = [false, true, true, true, true, false]

/-! ## The public lines, the bus, the Keccak region -/

#guard ((publicLines prog4 s₁ ⟨![1, 2, 3, 4]⟩).toList.map fun l ↦
    (l.col == memCol 0, l.col == memCol 1, l.cell0, l.cell1, l.sent)) =
  [(true, false, 1, 3, false), (false, true, 2, 4, false)]

-- In the kernel, which reads the blocks' sizes and sides alone (the compiled code would build their
-- index columns, `2^16` powers of `g`).
example : (boundary prog4 s₁).map (fun b ↦ (b.κ, b.side)) =
    [(0, .push), (16, .push), (2, .push), (0, .pull), (16, .pull), (2, .pull)] := by
  decide +kernel

#guard (keccakRegion prog4 s₂).logSteps = 9
#guard (keccakRegion prog4 s₂).col == keccakCol

-- The instance's count columns are the opcode tables' read counts.
#guard (List.finRange 9).map (fun j ↦ (counts j).length) = [0, 0, 0, 4, 4, 2, 4, 4, 27]

/-- The instance meets the bus phase's conditions and the degree bound at every size. -/
example (prog : LeanIsaProgram) (s : Sizes) :
    Bus.Conditions (leanIsaInstance prog s) ∧ (leanIsaInstance prog s).d ≤ 2 :=
  ⟨leanIsa_conditions prog s, le_rfl⟩

/-- The relation is decidable, by instance search. -/
example (prog : LeanIsaProgram) (s : Sizes) (input : PublicInput)
    (q : Column (leanIsaInstance prog s).μ) :
    Decidable (M3Holds (leanIsaInstance prog s) input q) :=
  inferInstance

end LeanVMTests.Protocol.LeanIsa

end

-- tests/LeanVMTests/Protocol/LeanIsaSound.lean
section

/-!
# Tests: the adaptor, soundness

* **The statement, by type**: admissible sizes and `M3Holds` of the leanISA instance give
  `SatisfiedBy` of the witness read off the stack, with no other hypothesis. Its `KECCAK` conjunct
  alone needs only the Keccak clause (the output lanes, derived as the second twelve rounds of the
  committed middle state, are Keccak-f[1600] of the input lanes when the middle state is the first
  twelve rounds of them).
* **The bus as one bus.** On any witness of the ensemble, the two sides' tuples are one multiset
  exactly when the three channel pairs balance, and the instance's balance is that of a witness
  agreeing with the stack.
* **The relation's clauses are equivalences**, the direction this module does not use included:
  the counts, on a stack and a witness that agree.
* **The input lanes are read at the deployed cells.** At a size vector of the instance tests, the
  pinned verifier's `build_layout` places `QKECCAK` at offset `4194304` with a `KECCAK` table of
  `2^9` rows, and input lane `l` of row `x` is read at the stack's cell
  `4194304 + 512 l + x` (checked at every lane and every bit of `x`) (the lane is `QKECCAK`'s column at slot `l`, `slot << kappa`,
  `crates/verifier/src/layout.rs`);
  a read with the slot in the low coordinates would fail this.
-/

namespace LeanVMTests.Protocol.LeanIsaSound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa
open Air.Flat (EnsembleWitness)

/-- The adaptor's soundness. -/
example (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) (input : PublicInput)
    (hs : s.Admissible prog) (h : M3Holds (leanIsaInstance prog s) input q) :
    SatisfiedBy prog input (witnessOf prog s q) :=
  satisfiedBy_witnessOf prog s q hs h

/-- The `KECCAK` validity needs the Keccak clause alone. -/
example (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (h : (leanIsaInstance prog s).aux q) : KeccakRowsValid (witnessOf prog s q) :=
  keccakRowsValid_witnessOf prog s q h

/-- The bus as one bus, on any witness. -/
example (prog : LeanIsaProgram) (κ : ℕ) (w : EnsembleWitness (leanIsaEnsemble prog κ)) :
    (sideTuples w .push).Perm (sideTuples w .pull) ↔
      BalancedPair w StatePull.toRaw StatePush.toRaw ∧ BalancedPair w MemPull.toRaw MemPush.toRaw ∧
        BalancedPair w BytecodePull.toRaw BytecodePush.toRaw := by
  rw [balanced_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun h k ↦ by fin_cases k; exacts [h.1, h.2.1, h.2.2]⟩

/-- The counts, both ways, on a stack and a witness that agree. -/
example (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) (κ : ℕ)
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (h : Agrees s q w) :
    CountsNonzero w ↔ (leanIsaInstance prog s).CountsNonzero q :=
  countsNonzero_iff h

/-! ## The input lanes' cells -/

/-- Four `XOR` instructions. -/
def prog4 : LeanIsaProgram := ⟨2, by decide, fun _ ↦ .xor 0 0 0⟩

/-- The second size vector of the instance tests, the `KECCAK` table at its floor `2^9`. -/
def s₂ : Sizes := ⟨18, by decide, ![2 ^ 2, 2 ^ 18, 2 ^ 5, 2 ^ 0, 2 ^ 7, 2 ^ 3]⟩

#guard s₂.τ 5 = 9
-- Every lane, at the rows `0` and `2^k` and the last: each bit of the row index.
#guard (List.finRange 25).all fun l ↦
  ((List.finRange (2 ^ s₂.τ 5)).filter fun x ↦ (0 :: 511 :: (List.range 9).map (2 ^ ·)).contains x.val).all
    fun x ↦ (boolIndex ((layout prog4 s₂).extend (inCol l) (boolVec x))).val == 4194304 + 512 * l.val + x.val

end LeanVMTests.Protocol.LeanIsaSound

end

-- tests/LeanVMTests/Protocol/LeanVM.lean
section

/-!
# The leanVM front page, locked: completeness

Statement locks of `LeanVM/Protocol/LeanVM.lean`: completeness in the two-oracle random-oracle
model (a step of the proof of `LeanVM.Completeness`, locked in `LeanVMTests.Protocol.Typed`)
and its numbers, with the axioms each depends on. Knowledge soundness is locked in
`LeanVMTests.Protocol.Typed`.
-/

open LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.LeanIsa LeanVM

example {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hbudget : t.committedSize ≤ 2 ^ 30) {ρ : ℕ}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let z ← experiment (honestProver prog input t ρ fuel)}[z.1.2 = false] ≤
      completenessError fuel :=
  completenessRom hv hbudget hρ hfuel

example : completenessError (2 ^ 35) ≤ (2 : ENNReal)⁻¹ ^ 257 := completenessError_le

/-- info: 'LeanVM.completenessRom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms completenessRom

/--
info: 'LeanVM.completenessError_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms completenessError_le

/-! ## The statement of `LeanVM/Protocol/Rom/Statement.lean` -/

example : CompletenessRom := completenessRom_holds

/--
info: 'LeanVM.completenessRom_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms completenessRom_holds

end

-- tests/LeanVMTests/Protocol/LeanVMRpm.lean
section

/-!
# leanVM's statements, locked

Statement locks of `LeanVM/Protocol/KnowledgeSoundness.lean` and `LeanVM/Protocol/LeanVMRpm.lean`:
knowledge soundness and completeness in the
random-permutation model (`Statement/LeanVm.lean`), the statements of the specification, and their
numbers, with the axioms each depends on.
-/

open LeanVM.Semantics LeanVM

example {A : RandomPermutationAdversary} {Q : ℕ}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← knowledgeSoundnessExperiment A}[z.accepted = true ∧
      ¬ ∃ t, transcriptExtractor z.program z.input z.transcript z.proof = some t ∧
        ValidExecution z.program z.input t] ≤
      (Q + 2 ^ 14 : ENNReal) * (2 : ENNReal)⁻¹ ^ 125 +
        5 * (Q + 2 ^ 14 : ENNReal) ^ 2 * (2 : ENNReal)⁻¹ ^ 256 :=
  knowledgeSoundness_holds A Q hA

/-- The numbers: `13708 · 2^30` permutation calls of the verifier, the transfer's `q² / 2^508`. -/
example (q : ℕ) : rpmError q = (q ^ 2 : ENNReal) / 2 ^ 508 := rfl

example : verifierPermCalls = 13708 * 2 ^ 30 := rfl

example : KnowledgeSoundness transcriptExtractor := knowledgeSoundness_holds

/--
info: 'LeanVM.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms knowledgeSoundness_holds

/--
info: 'LeanVM.Guest.Budget.guest_child_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LeanVM.Guest.Budget.guest_child_complete

/--
info: 'LeanVM.Prover.prove_eq_honestComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LeanVM.Prover.prove_eq_honestComp

end

-- tests/LeanVMTests/Protocol/LeanVMSound.lean
section

/-!
# leanVM in the random-oracle model, locked

Statement locks of `LeanVM/Protocol/LeanVMSound.lean`: the verifier for any hash and permutation,
the deployed verifier, and the numbers of the two-oracle random-oracle model (a step of the proof
of `LeanVM.KnowledgeSoundness`, locked in `LeanVMTests.Protocol.Typed`), with the axioms each
depends on.
-/

open LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.LeanIsa LeanVM
open LeanVM.Protocol.KeccakHash

example (prog : LeanIsaProgram) (input : PublicInput) (proof : LeanVM.Protocol.Compile.Proof) :
    verify prog input proof = Id.run (verifierWithHash (m := Id) keccak256 keccakF1600 prog input proof) :=
  rfl

/-- The query positions' proofs of work have `17` bits. -/
example : LeanVM.Parameters.Whir.queryGrindingBits = 17 := rfl

/--
info: 'LeanVM.soundnessRpmAS_le_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms soundnessRpmAS_le_statement

end

-- tests/LeanVMTests/Protocol/PowerBatching.lean
section

/-!
# Power-batching controls

Zero challenge detects the exponent origin. Two false components may cancel at one challenge,
while a singleton has no such challenge. Empty batching is the zero claim.
-/

namespace LeanVMTests.Protocol

open LeanVM.Protocol

#guard powerBatch (fun _ : Fin 1 ↦ (1 : ZMod 5)) 0 = 1
#guard (∑ j : Fin 1, (1 : ZMod 5) * 0 ^ (j.val + 1)) = 0
#guard powerBatch (![1, -1] : Fin 2 → ZMod 5) 1 = 0
#guard powerBatch (![1, -1] : Fin 2 → ZMod 5) 0 = 1
#guard powerBatch (Fin.elim0 : Fin 0 → ZMod 5) 3 = 0

example (ρ : ZMod 5) : powerBatch (fun _ : Fin 1 ↦ (1 : ZMod 5)) ρ ≠
    powerBatch (fun _ : Fin 1 ↦ (0 : ZMod 5)) ρ :=
  singleton_batch_ne _ _ (by decide) ρ

/-! ## Mixed-field pairing and off-cube evaluation

These use the existing `Weight.pair` inner-product definition. A phase-facing batched `Weight`
constructor remains the opening phase's responsibility.
-/

open LeanVM.Parameters CompPoly CMlPolynomialEval OracleComp
open scoped NNReal ENNReal

private def u : E := E.ofLimbs 0 1
private def q : Column 1 := ⟨#v[K.ofBits 2, K.ofBits 3]⟩
private def weights : Fin 2 → Weight E 1 := ![eqWeight #v[u], eqWeight #v[u + 1]]
private def tables : Fin 2 → CMlPolynomialEval E 1 := fun j ↦ (weights j).onCube

-- The column is over K, while both the weights and challenge are over E.
#guard u ≠ 0 ∧ u ≠ 1
#guard sumCube (hadamard (batchWeight tables u) (CMlPolynomialEval.map (algebraMap K E) q.values)) =
  powerBatch (fun j ↦ (weights j).pair (algebraMap K E) q.values) u
#guard sumCube (hadamard (batchWeight tables 0) (CMlPolynomialEval.map (algebraMap K E) q.values)) =
  (weights 0).pair (algebraMap K E) q.values
-- A positive-power mutation erases the first pairing at zero; the intended batch does not.
#guard (weights 0).pair (algebraMap K E) q.values ≠ 0

#guard evalMle (batchWeight tables u) #v[u + 1] =
  powerBatch (fun j ↦ (weights j).mle #v[u + 1]) u
#guard evalMle (batchWeight tables 0) #v[u + 1] = (weights 0).mle #v[u + 1]
#guard evalMle (batchWeight (Fin.elim0 : Fin 0 → CMlPolynomialEval E 1) u) #v[u] = 0

-- The same bridge works for arbitrary weights and columns, without a new pairing definition.
example {J μ : ℕ} (w : Fin J → Weight E μ) (c : Column μ) (ρ : E) :
    sumCube (hadamard (batchWeight (fun j ↦ (w j).onCube) ρ)
      (CMlPolynomialEval.map (algebraMap K E) c.values)) =
      powerBatch (fun j ↦ (w j).pair (algebraMap K E) c.values) ρ := by
  rw [pairing_batchWeight]
  congr 1
  funext j
  unfold sumCube Weight.pair
  apply Finset.sum_congr rfl
  intro i _
  rw [hadamard_getElem]
  congr 1
  exact Vector.getElem_map _ _

example {J μ : ℕ} (w : Fin J → Weight E μ) (ρ : E) (r : Vector E μ) :
    evalMle (batchWeight (fun j ↦ (w j).onCube) ρ) r =
      powerBatch (fun j ↦ (w j).mle r) ρ := by
  simp_rw [Weight.mle_eq]
  exact evalMle_batchWeight _ _ _

-- A nonempty false family is essential. Equal families pass every challenge.
#guard (Finset.univ.filter fun ρ : ZMod 5 ↦
  powerBatch (![1, -1] : Fin 2 → ZMod 5) ρ = powerBatch ![0, 0] ρ).card = 1
#guard (Finset.univ.filter fun ρ : ZMod 5 ↦
  powerBatch (![0, 0] : Fin 2 → ZMod 5) ρ = powerBatch ![0, 0] ρ).card = 5

end LeanVMTests.Protocol

end

-- tests/LeanVMTests/Protocol/ProductTree.lean
section

/-!
# Product tree and partial sum tests

Over the integers, where every value is legible.

* **The tree.** `contract` multiplies adjacent entries; `layerTable` reaches the leaves at `μ`,
  the root at `0`, and each level is the contraction of the one below. The root is the product of
  the leaves.
* **The descendants.** `childIndex ρ c x` is `c + 2^ρ x`, and `childPoint` puts the descendant's
  bits in the low coordinates: the point `(1, 1, 9)` and not `(9, 1, 1)`. A node two levels up is
  the product of its four descendants, and the layer identity holds at a non-Boolean point.
* **Partial sums.** With nothing fixed, the partial sum is the extension of the table; fixing a
  coordinate splits it by `1 - r_j` and `r_j`; with everything fixed it is the value.
A plain file, so `#guard` evaluates the compiled definitions.
-/

namespace LeanVMTests.Protocol.ProductTree

open LeanVM.Protocol CompPoly CMlPolynomialEval

/-! ## The tree -/

/-- Four leaves. -/
def leaves : CMlPolynomialEval ℤ 2 := #v[2, 3, 5, 7]

#guard (contract leaves).toList = [6, 35]
#guard (layerTable leaves 2).toList = [2, 3, 5, 7]
#guard (layerTable leaves 1).toList = [6, 35]
#guard (layerTable leaves 0).toList = [210]
-- Past the leaves the level is a table of ones: the definition is total.
#guard (layerTable leaves 3).toList = [1, 1, 1, 1, 1, 1, 1, 1]
-- The root is the product of every leaf.
#guard (layerTable leaves 0)[0] = 2 * 3 * 5 * 7

/-! ## The descendants -/

/-- Eight leaves. -/
def eight : CMlPolynomialEval ℤ 3 := #v[2, 3, 5, 7, 11, 13, 17, 19]

-- `childIndex ρ c x = c + 2^ρ x`: the descendants of node `1`, two levels down, are `4, 5, 6, 7`.
#guard (List.ofFn fun c : Fin 4 ↦ (childIndex 2 (n := 1) c 1).val) = [4, 5, 6, 7]
-- The descendant's bits come first, low bit first: descendant `3 = (1, 1)` of the point `9`.
#guard (childPoint 2 (3 : Fin 4) (#v[9] : Vector ℤ 1)).toList = [1, 1, 9]
#guard (childPoint 2 (3 : Fin 4) (#v[9] : Vector ℤ 1)).toList ≠ [9, 1, 1]
#guard (childPoint 2 (1 : Fin 4) (#v[9] : Vector ℤ 1)).toList = [1, 0, 9]
-- Two levels up, node `1` is the product of leaves `4, 5, 6, 7`.
#guard (contractPow 2 eight).toList = [2 * 3 * 5 * 7, 11 * 13 * 17 * 19]
#guard (contractPow 2 eight)[1] = ∏ c : Fin 4, eight[childIndex 2 (n := 1) c 1]

/-- A non-Boolean point. -/
def r : Vector ℤ 1 := #v[4]

-- The layer identity at `r`: the contracted level's extension is the eq-weighted sum of the
-- products of the descendants.
#guard evalMle (contractPow 2 eight) r =
  ∑ x : Fin (2 ^ 1), (lagrangeBasis r)[x] * ∏ c : Fin 4, evalMle eight (childPoint 2 c (boolVec x))
-- With the descendants' bits in the high coordinates instead, the identity fails.
#guard evalMle (contractPow 2 eight) r ≠
  ∑ x : Fin (2 ^ 1), (lagrangeBasis r)[x] * ∏ c : Fin 4,
    evalMle eight ((boolVec x : Vector ℤ 1) ++ (boolVec c : Vector ℤ 2))

/-! ## Partial sums -/

/-- A function of two coordinates. -/
def g (v : Vector ℤ 2) : ℤ := v[0] * 10 + v[1] + 100

/-- The eq point. -/
def rr : Vector ℤ 2 := #v[3, 5]

-- Nothing fixed: the extension of the table of `g` at `rr`.
#guard partialSum g rr 0 #v[] = evalMle (Vector.ofFn fun x ↦ g (boolVec x)) rr
#guard partialSum g rr 0 #v[] =
  (1 - 3) * (1 - 5) * 100 + 3 * (1 - 5) * 110 + (1 - 3) * 5 * 101 + 3 * 5 * 111
-- One coordinate fixed: the split by `1 - r_0` and `r_0`.
#guard partialSum g rr 0 #v[] = (1 - 3) * partialSum g rr 1 #v[0] + 3 * partialSum g rr 1 #v[1]
#guard partialSum g rr 1 #v[7] = (1 - 5) * g #v[7, 0] + 5 * g #v[7, 1]
-- Everything fixed: the value.
#guard partialSum g rr 2 #v[7, 8] = g #v[7, 8]
-- Too much fixed: zero, by convention.
#guard partialSum g rr 3 #v[7, 8, 9] = 0

end LeanVMTests.Protocol.ProductTree

end

-- tests/LeanVMTests/Protocol/SideProduct.lean
section

/-!
# Fingerprint and side-product tests

Over `E`, on concrete tuples:

* **One weight per slot.** At the indicator of slot `k` the fingerprint reads coordinate `k`.
* **The separator enters.** Two tuples equal but at slot 0 have different fingerprints: the
  fingerprint reads slot 0, where the bus puts the domain separator.
* **Multiplicities.** The product counts a tuple pushed twice twice, in characteristic two too:
  `{t}` and `{t, t}` give different products at a challenge, and different polynomials
  (`sideProduct_poly_eq_iff`). A sum of fingerprints, the shape a balance summed in the field
  takes, gives `0` for `{t, t}` and for `∅` alike.
* **Order.** The product of a list of tuples does not depend on its order.
* **The collision bound** applies to `{t}` and `{t, t}` with `N = 2`: at most `2·|E|^16`
  challenges collide.
* **The bound is attained.** The zero tuple and `e₀`, whose fingerprint is `α₀`, collide exactly
  where `α₀ = 0`, at `|E|^16` challenges: the bound `N·|E|^16` at `N = 1`.

A plain file, so `#guard` evaluates the compiled definitions. Values of `E` written with numerals
are named as definitions before a guard uses them.
-/

namespace LeanVMTests.Protocol.SideProduct

open LeanVM.Parameters LeanVM.Protocol CompPoly.Extension

/-- A tuple with distinct coordinates: coordinate `i` is the polynomial whose bits are `i + 1`. -/
def t : Vector K 16 := Vector.ofFn fun i ↦ K.ofBits (i.val + 1)

/-- The same tuple with another separator. -/
def t' : Vector K 16 := t.set 0 (K.ofBits 100)

/-- `0` and `1` in `E`. -/
def e0 : E := 0
def e1 : E := 1

/-- A challenge off `K`: slot `i`'s weight is `x^(3i + 7)`-ish plus `y` times another word. -/
def α : Fin 16 → E := fun i ↦ ofK (K.ofBits (3 * i.val + 7)) + Ext.gen * ofK (K.ofBits (i.val + 1))
def β : E := Ext.gen * Ext.gen + ofK (K.ofBits 5)

/-- The indicator of slot `k`. -/
def ind (k : Fin 16) : Fin 16 → E := fun i ↦ if i = k then 1 else 0

-- At the indicator of slot `k` the fingerprint reads coordinate `k`.
#guard fingerprint (ind 5) t = ofK t[5]
#guard fingerprint (ind 1) t ≠ ofK t[8]

-- The separator is read: tuples differing only at slot 0 have different fingerprints.
#guard t'[1] = t[1] ∧ t'[15] = t[15]
#guard fingerprint α t ≠ fingerprint α t'

-- A tuple pushed twice is not a tuple pushed once.
#guard sideProduct α β {t} ≠ sideProduct α β {t, t}
#guard sideProduct α β {t, t} = (β - fingerprint α t) * (β - fingerprint α t)

-- A sum of fingerprints in characteristic two forgets the pair.
#guard fingerprint α t + fingerprint α t = e0

-- An honest padding row's leaf is `1`, whatever `β`.
#guard β - fingerprint α t + (1 - (β - fingerprint α t)) = e1

-- The polynomials differ: the product polynomial determines the multiset.
example : grandProductPoly ({t} : Multiset (Vector K 16)) ≠
    grandProductPoly ({t, t} : Multiset (Vector K 16)) := fun h ↦ by
  have := congrArg Multiset.card ((sideProduct_poly_eq_iff _ _).mp h)
  simp at this

-- The product does not depend on the order of the tuples.
example (a : Fin 16 → E) (b : E) (u v : Vector K 16) :
    sideProduct a b ↑[u, v] = sideProduct a b ↑[v, u] := by
  rw [Multiset.coe_eq_coe.mpr (List.Perm.swap v u [])]

-- The collision bound on `{t}` and `{t, t}`: at most `2·|E|^16` challenges collide.
example : Nat.card {ab : (Fin 16 → E) × E //
      sideProduct ab.1 ab.2 {t} = sideProduct ab.1 ab.2 {t, t}} ≤ 2 * Nat.card E ^ 16 :=
  card_sideProduct_collision_le (by simp) (by simp) (by simp)

/-! ## The bound is attained -/

/-- The tuple with `1` at slot 0 and `0` elsewhere. -/
def e₀ : Vector K 16 := Vector.ofFn fun i ↦ if i.val = 0 then 1 else 0

/-- The zero tuple. -/
def zero16 : Vector K 16 := Vector.replicate 16 0

theorem fingerprint_e₀ (a : Fin 16 → E) : fingerprint a e₀ = a 0 := by
  simp only [fingerprint, fingerprintWeights]
  rw [Finset.sum_eq_single (0 : Fin 16)]
  · have h0 : (e₀[(0 : Fin 16)] : K) = 1 := by simp [e₀]
    rw [h0, show ofK (1 : K) = 1 from _root_.map_one (algebraMap K E), mul_one]
    simp
  · intro i _ hi
    have : (e₀[i] : K) = 0 := by simp [e₀, hi]
    simp [this]
  · simp

theorem fingerprint_zero16 (a : Fin 16 → E) : fingerprint a zero16 = 0 := by
  simp [fingerprint, zero16]

/-- The colliding challenges of `{0}` and `{e₀}` are those where `α₀ = 0`. -/
theorem collide_iff (ab : (Fin 16 → E) × E) :
    sideProduct ab.1 ab.2 {zero16} = sideProduct ab.1 ab.2 {e₀} ↔ ab.1 0 = 0 := by
  simp only [sideProduct, Multiset.map_singleton, Multiset.prod_singleton, fingerprint_zero16,
    fingerprint_e₀, sub_zero]
  constructor
  · intro h
    exact sub_eq_self.mp h.symm
  · intro h
    rw [h, sub_zero]

/-- The challenges with `α₀ = 0` are the other coordinates. -/
def zeroFirst : {ab : (Fin 16 → E) × E // ab.1 0 = 0} ≃ (Fin 15 → E) × E where
  toFun ab := (Fin.tail ab.1.1, ab.1.2)
  invFun p := ⟨(Fin.cons 0 p.1, p.2), rfl⟩
  left_inv ab := by
    obtain ⟨⟨a, b⟩, h⟩ := ab
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl)
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact h.symm
    · rfl
  right_inv p := Prod.ext (by simp) rfl

-- Exactly `1·|E|^16` challenges collide: the bound at `N = 1`.
example : Nat.card {ab : (Fin 16 → E) × E //
    sideProduct ab.1 ab.2 {zero16} = sideProduct ab.1 ab.2 {e₀}} = 1 * Nat.card E ^ 16 := by
  rw [Nat.card_congr ((Equiv.subtypeEquivRight collide_iff).trans zeroFirst), Nat.card_prod,
    Nat.card_fun, Nat.card_fin, one_mul]
  ring

end LeanVMTests.Protocol.SideProduct

end

-- tests/LeanVMTests/Protocol/Typed.lean
section

/-!
# The typed one-round components

* **A checked message** over `ℕ`: the statement is a target, the witness the value the prover
  sends, the check that the message is the target, the verdict its successor. Completeness, and
  knowledge soundness at no error with the extractor that keeps the witness, have inhabitants;
  the verdict and the extractor compute. Without its check the same message has no security:
  a message carries a statement with no witness into the output relation.
* **A checked challenge** over `E`: the statement is a claimed value, true when zero, and the
  challenge scales it. Completeness, and knowledge soundness at `1 / |E|` (a nonzero claim scales
  to zero at one challenge), have inhabitants. Scaling by nothing (the verdict zero at every
  challenge) has no security below error one.
* **In sequence**: a checked message that the claim is zero, then the challenge that scales it.
  Completeness and knowledge soundness compose (`Complete.append`, `Security.append`, at the two
  errors side by side), the composed verdict and extractor compute.

A plain file, so `#guard` evaluates the compiled definitions.
-/

namespace LeanVMTests.Protocol.Typed

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Typed
open scoped NNReal

/-- No oracles. -/
abbrev NoO : Fin 0 → Type := fun _ ↦ Unit

/-- The empty family of oracles. -/
def noO : ∀ i, NoO i := fun i ↦ i.elim0

/-! ## A checked message -/

/-- The prover sends its witness; the verifier checks it is the target and outputs its
successor. -/
def say1 : Def NoO ℕ ℕ ℕ ℕ (saySlot ℕ) :=
  sendChecked NoO ℕ (fun p ↦ p.2) (fun s m ↦ s == m) (fun _ m ↦ m + 1)

/-- The input relation: the target is the witness. -/
def sayIn : Set ((ℕ × ∀ i, NoO i) × ℕ) := {p | p.1.1 = p.2}

/-- The output relation: the statement is the witness's successor. -/
def sayOut : Set ((ℕ × ∀ i, NoO i) × ℕ) := {p | p.1.1 = p.2 + 1}

/-- Completeness. -/
theorem say1Complete : Complete say1 sayIn sayOut :=
  sendCheckedComplete fun s _ w h ↦ ⟨by simp [show s = w from h], rfl⟩

/-- Knowledge soundness at no error. -/
def say1Security : Security say1 sayIn sayOut (sayErrors ℕ) :=
  sendCheckedSecurity fun s _ w m hc hout ↦ by
    have hm : s = m := by simpa using hc
    have hw : m + 1 = w + 1 := hout
    show s = w
    omega

-- The verdict: the successor of the target when the message is the target, a rejection
-- otherwise.
#guard say1.verdict 3 ⟨3, PUnit.unit⟩ == some 4
#guard say1.verdict 3 ⟨2, PUnit.unit⟩ == none

/-- The extractor's backward map at the message `3`. -/
def sayBack (w : ℕ) : ℕ := ((say1Security.extractor 3 noO) 3).2.1 w

-- The extractor computes, and keeps the witness.
#guard sayBack 7 == 7

/-- Without the check, a message carries a statement with no witness (none is related to the
target in the empty relation) into the output relation: there is no security. -/
theorem say1_unchecked_no_security {err : Errors (sayTree ℕ) (sayRoles ℕ)}
    (S : Security (sendChecked NoO ℕ (fun p ↦ p.2) (fun _ _ ↦ true) (fun _ m ↦ m + 1))
      (∅ : Set ((ℕ × ∀ i, NoO i) × ℕ)) sayOut err) : False :=
  sendChecked_no_security S 3 noO (fun _ h ↦ h) 5 rfl 5 rfl

/-! ## A checked challenge -/

/-- The verifier scales the claim by the challenge. -/
def draw1 : Def NoO E Unit E Unit (drawSlot E) :=
  sampleChallenge NoO E (fun _ ↦ true) fun a c ↦ a * c

/-- The claim is true when zero. -/
def zeroRel : Set ((E × ∀ i, NoO i) × Unit) := {p | p.1.1 = 0}

/-- Completeness: zero scales to zero. -/
theorem draw1Complete : Complete draw1 zeroRel zeroRel :=
  sampleChallengeComplete fun s _ _ h ↦ ⟨rfl, fun c ↦ by
    show s * c = 0
    rw [show s = 0 from h, zero_mul]⟩

/-- A nonzero claim scales to zero at one challenge only, zero. -/
theorem draw1_bad (s : E) (o : ∀ i, NoO i) :
    Nat.card {c // badChallenge (f := fun a c ↦ a * c) (relIn := zeroRel) (relOut := zeroRel)
      s o c} ≤ 1 := by
  have h : ∀ c : {c // badChallenge (f := fun a c ↦ a * c) (relIn := zeroRel)
      (relOut := zeroRel) s o c}, c.1 = 0 := by
    rintro ⟨c, w, hs, hc⟩
    have hs : s ≠ 0 := hs
    have hc : s * c = 0 := hc
    exact (mul_eq_zero.mp hc).resolve_left hs
  calc Nat.card {c // badChallenge (f := fun a c ↦ a * c) (relIn := zeroRel)
          (relOut := zeroRel) s o c}
      ≤ Nat.card Unit :=
        Nat.card_le_card_of_injective (fun _ ↦ ()) fun x y _ ↦
          Subtype.ext ((h x).trans (h y).symm)
    _ = 1 := by simp

/-- Knowledge soundness at `1 / |E|`. -/
def draw1Security :
    Security draw1 zeroRel zeroRel (drawErrors E ((1 : ℕ) / (Nat.card E : ℝ≥0))) :=
  sampleChallengeSecurity 1 fun s o _ ↦ draw1_bad s o

/-- The extractor's backward map at the challenge `0`. -/
def drawBack (w : Unit) : Unit := ((draw1Security.extractor 1 noO) 0).2.1 w

-- The extractor computes.
#guard drawBack () == ()

/-- Scaling by nothing carries the nonzero claim `1` to zero at every challenge: no security is
below error one. -/
theorem drawZero_one_le {e : ℝ≥0}
    (S : Security (sampleChallenge NoO E (fun _ ↦ true) fun (_ _ : E) ↦ (0 : E)) zeroRel zeroRel
      (drawErrors E e)) : 1 ≤ e :=
  sampleChallenge_one_le S 1 noO (fun _ h ↦ one_ne_zero (h : (1 : E) = 0)) rfl
    fun _ ↦ ⟨(), rfl⟩

/-! ## In sequence -/

/-- The prover sends the claim; the verifier checks it is the statement and records it. -/
def sayZero : Def NoO E Unit E Unit (saySlot E) :=
  sendChecked NoO E (fun p ↦ p.1.1) (fun a m ↦ a == m) fun _ m ↦ m

/-- The message's security: a message equal to the claim, recorded as zero, means a zero
claim. -/
def sayZeroSecurity : Security sayZero zeroRel zeroRel (sayErrors E) :=
  sendCheckedSecurity fun a _ _ m hc hout ↦ by
    have hm : a = m := by simpa using hc
    have h0 : m = 0 := hout
    show a = 0
    rw [hm, h0]

/-- The message, then the challenge. -/
def twoSteps : Def NoO E Unit E Unit ((saySlot E).append (drawSlot E)) := sayZero.append draw1

/-- Completeness in sequence. -/
theorem twoStepsComplete : Complete twoSteps zeroRel zeroRel :=
  (sendCheckedComplete fun s _ _ h ↦ ⟨by simp, h⟩).append draw1Complete

/-- Knowledge soundness in sequence, at no error on the message and `1 / |E|` on the
challenge. -/
def twoStepsSecurity :
    Security twoSteps zeroRel zeroRel (Errors.append sayZero.tree sayZero.roles (sayErrors E)
      (drawErrors E ((1 : ℕ) / (Nat.card E : ℝ≥0)))) :=
  sayZeroSecurity.append draw1Security

/-- The composed verdict on the path that sends `m` and draws `c`. -/
def twoVerdict (a m c : E) : Option E := twoSteps.verdict a ⟨m, c, PUnit.unit⟩

-- A message equal to the claim is accepted and scaled; another is rejected before the challenge.
#guard twoVerdict 1 1 1 == some 1
#guard twoVerdict 1 0 1 == none

/-- The composed extractor's backward map at the message `0`. -/
def twoBack (w : Unit) : Unit := ((twoStepsSecurity.extractor 0 noO) 0).2.1 w

-- The composed extractor computes.
#guard twoBack () == ()

end LeanVMTests.Protocol.Typed

end

-- tests/LeanVMTests/Protocol/Rom/Potential.lean
section

/-!
# Random-oracle potential tests

Statement locks for the potential bounds over lazy samplers, VCVio's `randomOracle`, and the
logged oracle `loggedRO` for two oracles; the inhabitants of `IsLazySampler` for both
implementations; first-match log lookup on concrete logs, each oracle reading its own entries.
-/

namespace LeanVMTests.Protocol.Rom

open OracleComp OracleSpec MeasureTheory LeanVM.Protocol LeanVM.Protocol.Rom
open scoped ENNReal

/-! ## Statement locks -/

example {ι : Type} {spec : OracleSpec.{0, 0} ι} [∀ t, SampleableType (spec.Range t)]
    [∀ t, Fintype (spec.Range t)] {σ : Type}
    {lookup : σ → (t : spec.Domain) → Option (spec.Range t)}
    {record : σ → (t : spec.Domain) → spec.Range t → σ}
    {impl : QueryImpl spec (StateT σ ProbComp)} (himpl : IsLazySampler lookup record impl)
    {α : Type} {Φ : σ → ℝ≥0∞} {δ : ℝ≥0∞} (hΦ : LazyFreshStepBound lookup record Φ δ)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q) (s₀ : σ) (ev : α → σ → Prop)
    (hev : ∀ z ∈ support ((simulateQ impl oa).run s₀), ev z.1 z.2 → 1 ≤ Φ z.2) :
    Pr{let z ← (simulateQ impl oa).run s₀}[ev z.1 z.2] ≤ Φ s₀ + Q * δ :=
  prEvent_run_le_of_freshStepBound himpl hΦ oa Q hQ s₀ ev hev

example {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    [∀ t, SampleableType (spec.Range t)] [∀ t, Fintype (spec.Range t)] {α : Type}
    [MeasurableSpace (α × spec.QueryCache)] [DiscreteMeasurableSpace (α × spec.QueryCache)]
    {Φ : spec.QueryCache → ℝ≥0∞} {δ : ℝ≥0∞} (hΦ : FreshStepBound Φ δ)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q) (c₀ : spec.QueryCache) :
    ∫⁻ z, Φ z.2 ∂𝒟[(simulateQ spec.randomOracle oa).run c₀] ≤ Φ c₀ + Q * δ :=
  lintegral_potential_run_randomOracle_le hΦ oa Q hQ c₀

example {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    [∀ t, SampleableType (spec.Range t)] [∀ t, Fintype (spec.Range t)] {α : Type}
    {Φ : spec.QueryCache → ℝ≥0∞} {δ : ℝ≥0∞} (hΦ : FreshStepBound Φ δ) (hΦ₀ : Φ ∅ = 0)
    (A : OracleComp spec α) (V : α → OracleComp spec Bool) (Q_A Q_V : ℕ)
    (hA : IsTotalQueryBound A Q_A) (hV : ∀ a, IsTotalQueryBound (V a) Q_V)
    (bad : α → spec.QueryCache → Prop)
    (hbad : ∀ z ∈ support (romExperiment A V), z.1.2 = true → bad z.1.1 z.2 → 1 ≤ Φ z.2) :
    Pr{let z ← romExperiment A V}[z.1.2 = true ∧ bad z.1.1 z.2] ≤ (Q_A + Q_V : ℕ) * δ :=
  prEvent_romExperiment_le hΦ hΦ₀ A V Q_A Q_V hA hV bad hbad

example {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁]
    [SampleableType R₂] [Fintype R₁] [Fintype R₂] {α : Type}
    {Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} {δ : ℝ≥0∞} (N : ℕ) (hΦ : LogStepBelow N Φ δ)
    (hΦ₀ : Φ [] = 0) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) (Q_A Q_V : ℕ)
    (hA : IsTotalQueryBound A Q_A) (hV : ∀ a, IsTotalQueryBound (V a) Q_V)
    (hN : Q_A + Q_V ≤ N) (bad : α → (Spec₂ D₁ R₁ D₂ R₂).QueryCache → Prop)
    (hbad : ∀ z ∈ support (logExperiment A V), z.1.2 = true → bad z.1.1 (cacheOf z.2) →
      1 ≤ Φ z.2) :
    Pr{let z ← romExperiment A V}[z.1.2 = true ∧ bad z.1.1 z.2] ≤ (Q_A + Q_V : ℕ) * δ :=
  prEvent_romExperiment_le_of_logFreshStepBelow N hΦ hΦ₀ A V Q_A Q_V hA hV hN bad hbad

example {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁]
    [SampleableType R₂] {α : Type} (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) :
    (fun z ↦ (z.1, cacheOf z.2)) <$> (simulateQ loggedRO oa).run [] =
      (simulateQ (Spec₂ D₁ R₁ D₂ R₂).randomOracle oa).run ∅ :=
  map_run_simulateQ_loggedRO_nil oa

/-! ## Inhabitants -/

example : IsLazySampler (fun (c : (Bool →ₒ Bool).QueryCache) t ↦ c t)
    (fun c t u ↦ c.cacheQuery t u) (Bool →ₒ Bool).randomOracle :=
  randomOracle_isLazySampler

example : IsLazySampler (spec := Spec₂ Bool Bool Bool Bool) logLookup logRecord
    (loggedRO (D₁ := Bool) (R₁ := Bool) (D₂ := Bool) (R₂ := Bool)) :=
  loggedRO_isLazySampler

/-! ## First-match lookup -/

#guard pairLookup [(1, 2), (1, 3)] (1 : ℕ) = some (2 : ℕ)
#guard pairLookup [(0, 5), (1, 3)] (1 : ℕ) = some (3 : ℕ)
#guard pairLookup [(0, 5), (1, 3)] (2 : ℕ) = (none : Option ℕ)
#guard pairLookup ([(0, 5)] ++ [(2, 7)]) (2 : ℕ) = some (7 : ℕ)

/-- A log of both oracles: each lookup reads its own oracle's entries. -/
def mixed : List (LogEntry ℕ ℕ ℕ ℕ) := [.inr (1, 9), .inl (1, 2), .inr (1, 4)]

#guard lookL mixed 1 = some 2
#guard lookR mixed 1 = some 9
#guard lookL mixed 0 = none

end LeanVMTests.Protocol.Rom

end

-- tests/LeanVMTests/Wire/RustVector.lean
section

/-!
# The wire encoding on the Rust test's vector

The vector of `proof_round_trips_through_its_one_encoding` (`crates/verifier/src/wire.rs`,
leanVM): a tree of four rows `[0, 0, 1]`, `[0, 2, 3]`, `[0, 0, 4]`,
`[0, 5, 0]`, opened at the queries `3, 1, 3` with leaves of `3` words (built by the test: the sibling at level `l` of query `q` is the node
`(q >> l) ^ 1`), and the stream `[E::new(1, 2)]`. As the Rust asserts: the encoding is
`(4 + 16) + 4 + (4 + 3·4) + 3·4 + 2·2·8 + 2·32 = 148` bytes (the stream; the phase count; the
queries; three sizes; two rows of two words, the common zero word dropped; two siblings); it
decodes, with Keccak-256 over Keccak-f[1600], to the proof, whose encoding is the bytes; and one
more byte is refused.

Each check is run compiled (`#guard`, the hash compiled by `Statement.Fast.Keccak`). The kernel
does not reduce the encoding or the decoding themselves: both sort the positions with core's
`List.mergeSort`, defined by well-founded recursion.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVMTests.Wire.RustVector

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- The rows, `F64` words as their bits. -/
def rows : List (List K) := [[0, 0, 1], [0, 2, 3], [0, 0, 4], [0, 5, 0]].map (·.map K.ofBits)

/-- `hash_leaf` (`crates/verifier/src/merkle.rs`): Keccak-256 of the words' bytes. -/
def hashWords (words : List K) : Digest256 := keccak256 (words.flatMap K.toBytes)

/-- `hash_pair`: Keccak-256 of the two digests' bytes. -/
def hashPair (left right : Digest256) : Digest256 := keccak256 (digestBytes left ++ digestBytes right)

/-- The test's `node level i`: the leaf's digest at level `0`, the parent of two leaves above. -/
def node : ℕ → ℕ → Digest256
  | 0, i => hashWords (rows.getD i [])
  | _, i => hashPair (hashWords (rows.getD (2 * i) [])) (hashWords (rows.getD (2 * i + 1) []))

/-- `open(4, …, 3, node, row)` at the query `q`: height `2`. -/
def opening (q : ℕ) : Opening :=
  ⟨q, rows.getD q [], (List.range 2).map fun level ↦ node level ((q >>> level) ^^^ 1)⟩

/-- The test's proof. -/
def proof : Proof :=
  ⟨[E.ofLimbs (K.ofBits 1) (K.ofBits 2)], [[3, 1, 3].map opening]⟩

/-- A proof's fields, comparable. -/
def fields (p : Proof) : List (List UInt8) × List (List (ℕ × List K × List Digest256)) :=
  (p.stream.map E.toBytes, p.openings.map (·.map fun o ↦ (o.leafIndex, o.leaf, o.path)))

/-- Decoding with Keccak-256 over Keccak-f[1600], as the deployed verifier does. -/
def decode (bytes : Bytes) : Option Proof :=
  Proof.fromBytes (m := Id) (fun s ↦ pure (keccakF1600 s)) bytes

#guard proof.toBytes.length = (4 + 16) + 4 + (4 + 3 * 4) + 3 * 4 + 2 * 2 * 8 + 2 * 32

#guard (decode proof.toBytes).map fields == some (fields proof)

#guard (decode (proof.toBytes ++ [0])).isNone

/- One encoding: the decoded proof's encoding is the bytes. -/
#guard (decode proof.toBytes).map Proof.toBytes == some proof.toBytes

end LeanVMTests.Wire.RustVector

end

-- tests/LeanVMTests/Guest/ProverComplete.lean
section

/-!
# The guest's prover's completeness on a fixed choice

`GuestProverComplete` at the adversary that outputs a choice without a query, at `Q = 0`: on a
choice in scope, the guest's prover makes no proof, or the verifier rejects it, with probability at
most `2^-256`.
-/

namespace LeanVMTests.Guest.ProverComplete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Node LeanVM.Guest LeanVM.Guest.Completeness
open Common (runWithRandomPermutation queryPermutation)
open OracleComp
open scoped ENNReal

/-- **On a fixed choice in scope, the guest's proof is rejected with probability at most
`2^-256`.** -/
theorem fixed (h : GuestProverComplete) {c : GuestChoice} (hc : c.Valid) :
    Pr{let accepted ← runWithRandomPermutation (proveAndVerify guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
        (guestProve queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35)))}[
        accepted = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hexp : guestCompletenessExperiment (pure c) = (fun v ↦ (c, v)) <$> runWithRandomPermutation
      (proveAndVerify guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
        (guestProve queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))) := by
    unfold guestCompletenessExperiment runWithRandomPermutation
    rw [pure_bind, bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
      Functor.map_map, Functor.map_map]
  have h0 := h (pure c) 0 trivial
  rw [hexp, prEvent_map] at h0
  refine le_trans (le_of_eq ?_) (h0.trans Rpm.completenessBound_zero_le)
  simp only [hc, true_and]

end LeanVMTests.Guest.ProverComplete

end

-- tests/LeanVMTests/Parameters/CleanField.lean
section

/-!
# Tests: Clean's field interface, and what a plain file can decide

A classic test for kernel evaluation. Guards on `instFiniteFieldK`; the check that instance
search for `Field K` still finds CompPoly's structure now that Clean's `FiniteField.toField` is
in scope; and kernel checks of `E` arithmetic that only a plain file can run.
-/

namespace LeanVMTests.Parameters

open LeanVM.Parameters

/-! ## Clean's interface -/

#guard FiniteField.val (K.ofBits 0x2a : K) = 42
#guard (FiniteField.fromNat 42 : K) = K.ofBits 0x2a

/-- The size Clean sees is `2^64`. -/
example : FiniteField.size K = 2 ^ 64 := rfl

/-- With Clean's `FiniteField.toField` in scope, instance search still finds CompPoly's field. -/
example : (inferInstance : Field K) = BF64.instField := rfl

/-- `fromNat` inverts `val`, through the interface's own lemma. -/
example (x : K) : FiniteField.fromNat (FiniteField.val x) = x := FiniteField.fromNat_val x

/-! ## Kernel reduction in a plain file -/

/-- `y^2 = x·y + 1` computes in the kernel to the word with limbs `(1, g)`; in a `module` the
same `decide` is stuck on CompPoly's `Ext.ofFn`. -/
example : y ^ 2 = E.ofLimbs 1 g := by decide +kernel

/-- The predicate decides on words built through `ofK` and `y`. -/
example : IsInK (ofK (K.ofBits 5)) ∧ ¬ IsInK y := by
  decide +kernel

end LeanVMTests.Parameters

end

-- tests/LeanVMTests/Parameters/Whir.lean
section

/-!
# WHIR parameter tests

The ladder against the deployed verifier's (`WHIR_QUERIES` and `derive_config`,
`crates/verifier/src/whir.rs`): the smallest stack at rate 1/2, `(28, 4)`, and the largest at
rate 1/16; the window's four edges rejected; the table's shape; and a nearby false statement, the
rate exponent of level 1 under a wrong domain reduction.
-/

namespace LeanVMTests.Parameters.Whir

open LeanVM.Parameters.Whir

/-- `(55, 32, 23, 18, 15, 14)` at `μ = 28`, rate 1/16: six levels, the exponent rising by three
once and then by one per level, and two variables remain. -/
example : ladder 28 4 =
    some [⟨6, 4, 55⟩, ⟨4, 7, 32⟩, ⟨4, 10, 23⟩, ⟨4, 13, 18⟩, ⟨4, 16, 15⟩, ⟨4, 19, 14⟩] := by
  decide

/-- `(230, 60, 42)` at `μ = 16`, the smallest stack, rate 1/2: level 0 folds six variables at
rate exponent 1, level 1 four at exponent `1 + 6 - 3 = 4`; six variables after level 1 are more
than five, so a third level folds four more, and two remain. -/
example : ladder 16 1 = some [⟨6, 1, 230⟩, ⟨4, 4, 60⟩, ⟨4, 7, 42⟩] := by decide

/-- `(55, 32, 23, 18, 16, 14)` at `μ = 30`, the largest stack, rate 1/16: six levels, and four
variables remain. -/
example : ladder 30 4 =
    some [⟨6, 4, 55⟩, ⟨4, 7, 32⟩, ⟨4, 10, 23⟩, ⟨4, 13, 18⟩, ⟨4, 16, 16⟩, ⟨4, 19, 14⟩] := by
  decide

/-! ## Outside the window -/

example : ladder 15 1 = none := by decide
example : ladder 31 1 = none := by decide
example : ladder 16 0 = none := by decide
example : ladder 16 5 = none := by decide

/-! ## The table -/

/-- Four rates, fifteen stack sizes. -/
example : queryTable.length = 4 ∧ ∀ row ∈ queryTable, row.length = 15 := by decide

/-! ## A nearby false statement -/

/-- With the initial domain reduction applied as the subsequent one (one bit), level 1 would sit
at exponent `1 + 6 - 1 = 6`; with no reduction at all, at `7`. The pinned ladder has `4`. -/
example : ladder 16 1 ≠ some [⟨6, 1, 230⟩, ⟨4, 6, 60⟩, ⟨4, 9, 42⟩] ∧
    ladder 16 1 ≠ some [⟨6, 1, 230⟩, ⟨4, 7, 60⟩, ⟨4, 11, 42⟩] := by decide

end LeanVMTests.Parameters.Whir

end

-- tests/LeanVMTests/Spec/Node.lean
section

/-!
# The deferring verifier and the node's statement: inhabitants, known answers and mutations

* `claimedBytecodeValue` answers with the claimed value at the claimed point and rejects
  elsewhere, and the deferring verifier's seed is the deployed verifier's.
* The deferring verifier rejects garbage, and so does the deployed one on the same proof.
* `BytecodeClaim.HasBytecodeShape` rejects a bytecode point one coordinate short (whose cells, hashed
  unpadded, also change the digest).
* Known answers for the claim lists' digests (`claimListDigest` of each scheme's claims) and the
  batching transcript's seed (`batchSeed`), computed by an independent transcription of
  `claim_list_digest` and `FiatShamirState` (`crates/rec_aggregation/src/aggregation.rs`,
  `crates/fiat_shamir/src/lib.rs` at leanVM `4af2cdddd7cd41b9df2cc7e123e314a91b0b4462`), which the
  field change left as they were.
* `batch` on no children is inhabited; the outer verifier's membership challenge
  (`membershipChallengeOf`) of a root is not zero.
* The Rust vectors (`NodeVectors.lean`, written by `scripts/guest-export` from the deployed
  `crates/aggregation/src/` at the guest's shape, `bytecode_vars = 23`): the
  statement's encodings and the batching of two children's true claims on the guest's stacked
  bytecode are the Spec's; a batching hint off
  by one, the children swapped, and another IV or no DA claim in the statement change the
  outcome. What is slow in the
  interpreter, `lake exe node-vectors` (`cli/NodeVectors.lean`) checks compiled: that their IV
  is `deployedIv guest` (the Keccak-256 IV of the guest's `2^23` bytecode words), and the DA
  root's vector digest.
-/

namespace LeanVMTests.Spec.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Batch

/-- The UTF-8 bytes of a string. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.toList

/-- An IV. -/
def iv0 : Digest256 := keccak256 (utf8 "seed")

/-! ## The deferring verifier -/

/-- A claim on the fixed polynomial. -/
def c : BytecodeClaim := ⟨[1, 0], 1⟩

example (words : List K) :
    claimedBytecodeValue c words c.bytecodePoint c.bytecodeValue = .ret () := by
  simp [claimedBytecodeValue, VerifierProgram.require]

-- Mutation: at another point the claimed evaluation rejects.
example (words : List K) : claimedBytecodeValue c words [0, 0] c.bytecodeValue = .fail := by
  simp [claimedBytecodeValue, VerifierProgram.require, c]

/-- The deferring verifier's seed is the deployed verifier's, from the deployed IV. -/
example (bytecode : List K) (publicInput : Digest256) :
    seed bytecode publicInput = keccakF1600 (seedInput (fiatShamirIv bytecode) publicInput) := rfl

/-- A bytecode of 32 words. -/
def bytecode : List K := (List.range 32).map K.ofBits

#guard verifyDeferred bytecode (fiatShamirIv bytecode) default c ⟨[], []⟩ = false
#guard verify bytecode default ⟨[], []⟩ = false

/-! ## The deferred claim's shape -/

/-- A deferred claim of the bytecode's shape, at zero. -/
def zeroClaim : BytecodeClaim := ⟨List.replicate 5 0, 0⟩

/-- A deferred claim one coordinate short. -/
def shortClaim : BytecodeClaim := ⟨List.replicate 4 0, 0⟩

example : zeroClaim.HasBytecodeShape bytecode ∧ zeroClaim.HasZeroPoint bytecode := by
  simp [BytecodeClaim.HasBytecodeShape, BytecodeClaim.HasZeroPoint, zeroClaim, bytecode]

/-- No claims. -/
def noClaims : NodeClaims := ⟨[], [], zeroDigest⟩

-- Mutation: a bytecode point one coordinate short; its cells, hashed unpadded, change the digest,
-- and `HasBytecodeShape` rejects it.
#guard statementDigest default ⟨noClaims, zeroClaim⟩ ≠ statementDigest default ⟨noClaims, shortClaim⟩

example : ¬ shortClaim.HasBytecodeShape bytecode := by
  simp [BytecodeClaim.HasBytecodeShape, shortClaim, bytecode]

/-- The digest is Keccak-256 of the preimage the collision candidates name. -/
example (iv : Digest256) (s : NodeStatement) :
    statementDigest iv s = keccak256 (statementPreimage iv s) := rfl

/-! ## The statement's encodings: known answers -/

/-- The leanXMSS claims. -/
def xmss : List LeanXmssClaim :=
  [(⟨BitVec.ofNat 128 0x0123456789abcdef0011223344556677,
      BitVec.ofNat 128 0x8899aabbccddeeff0f1e2d3c4b5a6978⟩,
    BitVec.ofNat 256 0xdeadbeef00112233445566778899aabbccddeeff102132435465768798a9bacb),
   (⟨BitVec.ofNat 128 0x77665544332211000123456789abcdef,
      BitVec.ofNat 128 0x0f0e0d0c0b0a09080706050403020100⟩, BitVec.ofNat 256 1)]

/-- The leanSPHINCS claims. -/
def sphincs : List LeanSphincsClaim :=
  [(⟨BitVec.ofNat 128 0xfedcba98765432100123456789abcdef, BitVec.ofNat 128 1⟩,
    BitVec.ofNat 256 (2 ^ 256 - 1))]

#guard claimListDigest HashSig.PublicKey.toBytes xmss =
  #v[0x414fd0b2c209e3b8, 0x6538b0954fa462a9, 0xe56f9cc0c9d4fdc7, 0xa490bc2e93724856]

#guard claimListDigest Sphincs.PublicKey.toBytes sphincs =
  #v[0xe8d78086d65bb925, 0x7ace3a6c82dbaf4e, 0xbf24729b60a19887, 0xc1ffa4b8c5dee59e]

/- An empty list hashes the empty string. -/
#guard claimListDigest HashSig.PublicKey.toBytes [] =
  #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]

/-! ## The batching's seed -/

/- `FiatShamirState::from_label(RECURSION_AGG_LABEL)`'s state, whose lanes `16..25` the guest
bakes as `AGG_SEED_*`. -/
#guard batchSeed = #v[0x870d207a806c795a, 0xb4b4ddd8d965e271, 0xf4d25a66d674ca27,
  0xd58527e821d50d69, 0xe8b3b32bc6b41ca0, 0x1ac6405ae5e1c26c, 0x25100272f63a0add,
  0xddac48119a39ccbb, 0x2f557d8fdc241fb9, 0xb03075526083a5c6, 0x0ae457bd1e0fd49d,
  0xa690dfcc98cbc36e, 0xc8bc6a708f4be81f, 0xaf078f39833eded4, 0xfca5d5aea8d67de1,
  0x160ed37a53dc979a, 0x15afc20f66b0d5b9, 0x6a647807f52d7266, 0xa5800c0973e6ab80,
  0xc99f802c9aef9edd, 0xd2dc01646a279b0e, 0x5d0c9da7c6a96b8d, 0x971016a864ec6d1a,
  0x92ef5eb709b9fa89, 0x02359fac99c1f265]

/- No children: the empty sumcheck closes on the zero claim, the nonce `0` passing the proof of
work. -/
#guard (batch 0 [] ⟨0, [], 0⟩).isSome

/-! ## The Rust vectors -/

#guard claimListDigest HashSig.PublicKey.toBytes NodeVectors.xmss = NodeVectors.xmssListDigest
#guard claimListDigest Sphincs.PublicKey.toBytes NodeVectors.sphincs = NodeVectors.sphincsListDigest
#guard daClaimDigest NodeVectors.daClaim = NodeVectors.daDigest
#guard zeroDigest = NodeVectors.daNone

/-- The statement of the vectors' claims, deferring their claim. -/
def vectorStatement : NodeStatement :=
  ⟨⟨NodeVectors.xmss, NodeVectors.sphincs, NodeVectors.daDigest⟩, NodeVectors.defer⟩

#guard statementDigest NodeVectors.iv vectorStatement = NodeVectors.statementDigest

-- Mutation: another IV, another digest.
#guard statementDigest iv0 vectorStatement ≠ NodeVectors.statementDigest

/- The batching of the two children, with the Rust's hints, defers the Rust's claim. -/
#guard (batch 23 NodeVectors.children NodeVectors.hints).map (·.bytecodePoint) =
  some NodeVectors.batched.bytecodePoint
#guard (batch 23 NodeVectors.children NodeVectors.hints).map (·.bytecodeValue) =
  some NodeVectors.batched.bytecodeValue

-- Mutation: a final value one off.
#guard (batch 23 NodeVectors.children { NodeVectors.hints with
  finalBytecodeValue := NodeVectors.hints.finalBytecodeValue + 1 }).isNone

-- Mutation: one variable fewer than the hints' rounds.
#guard (batch 22 NodeVectors.children NodeVectors.hints).isNone

-- Mutation: the children swapped, the same hints.
#guard (batch 23 NodeVectors.children.reverse NodeVectors.hints).isNone

-- Mutation: no DA claim, the zero digest in its place.
#guard statementDigest NodeVectors.iv { vectorStatement with
  claims := { vectorStatement.claims with daDigest := zeroDigest } } ≠ NodeVectors.statementDigest

/-! ## The DA claim -/

/-- A root. -/
def root : Digest256 := keccak256 []

#guard LeanVM.Da.membershipChallengeOf root != 0

end LeanVMTests.Spec.Node

end
