import LeanVM.Prover.Advice
import LeanVM.Guest.Data.Advice
import Statement.Data.AdviceHints
import LeanVM.Guest.Batch.Children
import LeanVM.Guest.Batch.Rpm
import LeanVM.Guest.Bytecode
import LeanVM.Guest.Data.Names
import LeanVM.Guest.EndFinal
import LeanVM.Guest.EndRpm
import LeanVM.Guest.Hints
import LeanVM.Guest.AcceptableChild
import LeanVM.Facts.BytecodeShape
import LeanVM.Guest.Packed.NatLit
import LeanVM.Guest.Packed.PTree
import LeanVM.Guest.Packed.Chunks
import LeanVM.Guest.B1.Merkle.CapLinks
import LeanVM.Guest.B1.Sig.SpWotsRef
import LeanVM.Guest.B1.Sig.SpWotsCompleteStmt
import LeanVM.Core.Renumber
import LeanVMTests.Guest.Manifest

-- tests/LeanVMTests/Guest/AdviceData.lean
section

/-!
# The guest's advice text against its data

`scripts/guest-export` writes the guest's advice twice: as the text the executor parses
(`Data.adviceText`, `parseAdvice`) and as data (`Statement.Data.AdviceHints`), which the alignment's
hints are proved to be (`KEval.guestAssembled_hints_ok`). The text parses to the data.
-/

open LeanVM.Guest.Data

deriving instance DecidableEq for LeanVM.Prover.Exec.BitsDest
deriving instance DecidableEq for LeanVM.Prover.Exec.Hint

#guard match LeanVM.Prover.parseAdvice adviceText with
  | .ok a => a.mainFrame = adviceMainFrame && decide (a.hints = adviceHints) && a.streams.isEmpty
  | .error _ => false

end

-- tests/LeanVMTests/Guest/Batch.lean
section

/-!
# Tests: the batching's soundness

* `rounds_sound`, `batch_sound`, `children_sound`, `runProof_batchAny`, `batch_rom`,
  `batch_rom_bits`, and in the random-permutation model `batch_rpm`, `batch_rpm_bits` and the
  transfer they use, `LeanVM.Rpm.detRun_le_rom`, rest on Lean's three standard axioms.
* The random-oracle theorem's seeding is the batching's seed (`FiatShamirState::from_label`), and
  has no hash answer carried by a later hash step (so `failBound` is `5N / 2^256`).
* The count is absorbed as `g^n` and three zeros, a whole rate.
* **The condition doing the work.** `rounds_sound` needs the final claim to be `f` at the
  challenges: with no round, a false first claim (`1`, the cube sum of `0` being `0`) leaves no
  bad round, and it is the final check that fails.
* **The bound is attained.** A round's gap has at most two roots (`quadratic_roots`), and
  `x² + x` has exactly two, `0` and `1`, in characteristic two.
-/

namespace LeanVMTests.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Batch

/-- info: 'LeanVM.Guest.Batch.rounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.rounds_sound

/-- info: 'LeanVM.Guest.Batch.batch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_sound

/-- info: 'LeanVM.Guest.Batch.children_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.children_sound

/-- info: 'LeanVM.Guest.Batch.runProof_batchAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.runProof_batchAny

/-- info: 'LeanVM.Guest.Batch.batch_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_rom

/-- info: 'LeanVM.Guest.Batch.batch_rom_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_rom_bits

/-- info: 'LeanVM.Guest.Batch.batch_rpm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_rpm

/-- info: 'LeanVM.Guest.Batch.batch_rpm_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_rpm_bits

/-- info: 'LeanVM.Rpm.detRun_le_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.detRun_le_rom

/-- The seeding, deployed, is `batchSeed`; no hash answer is carried by a later step. -/
example : Id.run (batchSeedOf.run keccak256 keccakF1600) = LeanVM.Guest.Batch.batchSeed ∧
    batchSeeds.offs = [] :=
  ⟨batchSeedOf_run, rfl⟩

/-- The count is a whole rate: `g^n`, then three zeros. -/
example (n : ℕ) : childCountCells n = [Verifier.gpow n, 0, 0, 0] ∧ (childCountCells n).length = rateScalars :=
  ⟨rfl, rfl⟩

/-- Without rounds, a false first claim leaves no bad round: the final check is what fails. -/
example (sp : Sponge) :
    (1 : E) ≠ cubeSum 0 (fun _ ↦ 0) [] ∧ (¬ ∃ j < 0, BadRound 0 (fun _ ↦ 0) [] 1 sp j) ∧
      (rsRun [] 1 sp).1.2 ≠ (fun _ ↦ (0 : E)) (roundChallenges [] 1 sp) := by
  refine ⟨by simp [cubeSum], by simp, ?_⟩
  simp [rsRun]

/-- `x² + x` has exactly two roots, `0` and `1`. -/
example : {x : E | x ^ 2 + x = 0}.ncard = 2 := by
  have : {x : E | x ^ 2 + x = 0} = {0, 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : x * (x + 1) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.mp h' with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by
          have := congrArg (· + 1) h1
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this)
    · rintro (rfl | rfl) <;> simp [CharTwo.add_self_eq_zero]
  rw [this, Set.ncard_pair zero_ne_one]

end LeanVMTests.Guest.Batch

end

-- tests/LeanVMTests/Guest/Bytecode.lean
section

/-!
# The guest bytecode against the Rust's manifest

`scripts/guest-export` writes the compiled guest (`Statement/Data/Bytecode*.lean`, its function table
`Data/Functions.lean`) and what the Rust reports of the deployed guest (`Manifest.lean`). Recomputed here
from the Lean data: the log size, the code length, the function count, the instructions of each opcode;
and the last slot is padding.
-/

namespace LeanVMTests.Guest.Bytecode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

example : Data.functions.length = fn_count% := by decide +kernel

example : Data.codeLen = (Data.functions.map (·.instructionCount)).sum := by decide +kernel

/-- The opcode index of an instruction: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`. -/
def opIdx : OffsetInstruction → Nat
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The instructions of each opcode in the padded bytecode. -/
def opcodeCounts : List Nat :=
  let code := Data.functions.flatMap (·.chunks.flatten)
  let pad := 2 ^ Data.logSize - Data.codeLen
  (List.range 6).map fun i ↦ (code.filter (opIdx · == i)).length + if i == 2 then pad else 0

#guard Data.logSize = Manifest.logSize
#guard Data.codeLen = Manifest.codeLen
#guard Data.functions.length = Manifest.functionCount
#guard opcodeCounts = Manifest.opcodeCounts

/-- The last slot is padding. -/
example : guestProgram.fetch (addressOfIndex (2 ^ 19 - 1)) = some
    OffsetInstruction.padding.toLeanIsaInstruction :=
  guest_fetch_pad (by decide) (by decide)

end LeanVMTests.Guest.Bytecode

end

-- The decoder chooses nothing
section

/-!
# Tests: the decoder chooses nothing and runs no verifier

`LeanVM.Guest.End.decode` reads its witness off the memory, through the sorted table of its
addresses, and off the frames the replayed run entered. The traversal below follows every definition
`decode` unfolds to (its value, not the proofs it carries) through this repository and the
schemes it imports (`LeanVM`, `LeanXmss`, `Sphincs`, `LeanDa`).

* **Classical constructs.** No definition `decode` unfolds to mentions `Classical.choose`,
  `Classical.epsilon`, `Exists.choose`, `Classical.indefiniteDescription`,
  `Classical.propDecidable`, `Classical.choice` or `Nat.find`. In particular it reaches neither
  `Semantics.addressIndex?` (the address index by `Classical.choose`, the specification's), nor
  `MemoryImage.read` or `LeanIsaProgram.fetch`, which use it: the memory and the bytecode are read
  through the sorted tables of their addresses (`Located.readTable`, `Extraction.Fast.gLogTable`),
  and B1's exponent of a power of `g` by a search (`B1.Main.indexSearch`).
* **Positive controls.** The traversal reaches the replay through the extractor's address tables
  (`Located.statesTable`, `Extraction.Fast.stepTable`, the machine's step `Semantics.executeWith`),
  the entries' table (`Located.entryTable`), the decided self test `Located.selfTest`, and
  B1-d's child proof `VerifySub.piOfW`, not the replay through the hash-map index
  (`Located.statesIn`, `Extraction.powIndex`), which the proofs use; and it flags a definition that does choose (`Semantics.addressIndex?`, the
  address index by `Classical.choose`, which `decode` does not use).
* **No verifier.** No definition `decode` unfolds to mentions a signature scheme's verifier, the
  deferring verifier, the DA opening or the batching. (It runs the machine, whose `KECCAK`
  instruction checks Keccak-f[1600], the guest's own in-circuit check.)
-/

open Lean Meta Elab Command

/-- The prefixes the traversals follow. -/
def followed : List Name := [`LeanVM, `LeanXmss, `Sphincs, `LeanDa]

/-- A name ends with one of the suffixes. -/
def endsWithAny (n : Name) (suffixes : List String) : Bool :=
  suffixes.any fun s ↦ n.toString.endsWith s

/-- The definitions reachable from `root` through values, following `followed`, and the pairs
(definition, constant) for every constant a visited definition's value mentions that `bad`
flags. -/
def traverse (root : Name) (bad : Name → Bool) : MetaM (NameSet × Array (Name × Name)) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut hits : Array (Name × Name) := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    -- follow definitions (and instances), not theorems: a proof is not part of the decoder
    let some v := ci.value? | continue
    if ci matches .thmInfo _ then continue
    if ← isProp ci.type then continue
    for c in v.getUsedConstants do
      if bad c then hits := hits.push (n, c)
      else if followed.any (·.isPrefixOf c) && !seen.contains c then todo := todo.push c
  return (seen, hits)

/-- The classical constructs that could pick a witness. -/
def classical : NameSet :=
  [``Classical.choose, ``Classical.epsilon, ``Exists.choose, ``Classical.indefiniteDescription,
    ``Classical.propDecidable, ``Classical.choice, ``Nat.find].foldl NameSet.insert {}

/-- The hits, sorted, as a string. -/
def showHits (hits : Array (Name × Name)) : String :=
  toString ((hits.map fun p ↦ s!"{p.1} uses {p.2}").qsort (· < ·)).toList

/-- info: [] -/
#guard_msgs in
run_meta do
  let (_, hits) ← traverse ``LeanVM.Guest.End.decode classical.contains
  logInfo (showHits hits)

/-- info: [] -/
#guard_msgs in
run_meta do
  let reads : List Name := [``LeanVM.Semantics.addressIndex?, ``LeanVM.Semantics.MemoryImage.read,
    ``LeanVM.Semantics.LeanIsaProgram.fetch, ``LeanVM.Guest.Located.frameOf]
  let (_, hits) ← traverse ``LeanVM.Guest.End.decode (reads.contains ·)
  logInfo (showHits hits)

/-! ## Positive controls -/

/-- info: statesTable: true, stepTable: true, executeWith: true, entryTable: true, selfTest: true, piOfW: true, powIndex: false, statesIn: false -/
#guard_msgs in
run_meta do
  let (seen, _) ← traverse ``LeanVM.Guest.End.decode classical.contains
  logInfo s!"statesTable: {seen.contains ``LeanVM.Guest.Located.statesTable}, stepTable: {seen.contains ``LeanVM.Extraction.Fast.stepTable}, executeWith: {seen.contains ``LeanVM.Semantics.executeWith}, entryTable: {seen.contains ``LeanVM.Guest.Located.entryTable}, selfTest: {seen.contains ``LeanVM.Guest.Located.selfTest}, piOfW: {seen.contains ``LeanVM.Guest.B1.VerifySub.piOfW}, powIndex: {seen.contains ``LeanVM.Extraction.powIndex}, statesIn: {seen.contains ``LeanVM.Guest.Located.statesIn}"

/-- info: [LeanVM.Semantics.addressIndex? uses Classical.choose] -/
#guard_msgs in
run_meta do
  let (_, hits) ← traverse ``LeanVM.Semantics.addressIndex? classical.contains
  logInfo (showHits hits)

/-! ## No verifier -/

/-- info: [] -/
#guard_msgs in
run_meta do
  let forbidden := ["xmssVerify", "sphincsVerify", "LeanXmss.verify", "Sphincs.verify",
    "verifyDeferred", "verifyDeferredWith", "Verifier.verify", "verifyWith",
    "MatrixWitness.Opens", "Batch.batch", "Batch.batchWith"]
  let (_, hits) ← traverse ``LeanVM.Guest.End.decode (endsWithAny · forbidden)
  logInfo (showHits hits)

end

-- tests/LeanVMTests/Guest/End.lean
section

/-!
# Tests: the end theorems' axioms

The guest's soundness theorems for the deployed bytecode (`LeanVM.Guest.EndFinal`, and in the
random-permutation model `LeanVM.Guest.EndRpm`) and the pieces
they rest on, B2 from the back end's soundness and B1's statements, rest on Lean's three standard axioms only.
-/

open LeanVM LeanVM.Guest LeanVM.Guest.End LeanVM.Node LeanVM.Semantics

/-- info: 'LeanVM.Guest.B1.VerifySub.verify_sub_sound_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.B1.VerifySub.verify_sub_sound_w

/-- info: 'LeanVM.Guest.End.aggregate_knowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_knowledge

/-- info: 'LeanVM.Guest.End.guest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_sound

/-! ## The statements, as the specification states them -/

example : MemoryGuestKnowledge decode := guest_knowledge

example : MemoryAggregateSound decode transcriptExtractor := aggregate_sound_outer

/-- The decoder reads the IV and the statement off `main`'s frame, through the index of the
memory's addresses (on fewer than `2^64` words, the memory's own reads). -/
example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).iv = B1.Main.decIv (mainValWith L.read) := by rw [decode_eq hκ]

example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).statement = B1.Main.decStmt (mainValWith L.read) L.read := by
  rw [decode_eq hκ]

/-- The decoder's witness: `main`'s, each callee's read off the frame the replayed run entered it
at, each child's proof by `VerifySub.vsPiOf`. -/
example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).witness = B1.Main.decWitV (mainValWith L.read) L.read (Located.replayFrameV L)
      B1.VerifySub.vsPiOf := by
  rw [decode_eq hκ]

end

-- tests/LeanVMTests/Guest/Hints.lean
section

/-!
# The honest hint generator on a raw-signature leaf

A leaf holding one leanXMSS claim by a signature: the streams it pops and the number of entries
of each, the node's own entries in full, and the signature's entries as `lean_xmss_hints` lays
them out (its leaf index shifted by each multiple of 8 and those windows, then per layer the 16
siblings on its path, the randomizer, its 15 digit groups in one push and 58 chain values). The signature is not a valid one: the generator computes what an honest
run pops, whatever it is given. And the coverage planner on claims held twice: by a raw signature
and two children, and by both children. `lake exe guest-diff` checks the generator against Rust
aggregations.
-/

namespace LeanVMTests.Guest.Hints

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest
open LeanVM.Guest.Hints LeanVM.Guest.Coverage
open LeanVM.Core (word)

def key : HashSig.PublicKey := ⟨BitVec.ofNat 128 0x1234, BitVec.ofNat 128 0x5678⟩

def message : HashSig.Message := BitVec.ofNat 256 0x9abc

def signature : LeanXmss.Signature :=
  ⟨⟨0x10002, by decide⟩, fun l ↦ ⟨BitVec.ofNat 128 (l.val + 7), fun i ↦ BitVec.ofNat 128 i.val,
    fun i ↦ BitVec.ofNat 128 (100 + i.val)⟩⟩

def iv : Digest256 := keccak256 [1, 2, 3]

def leaf : NodeStatement := ⟨⟨[(key, message)], [], zeroDigest⟩, ⟨List.replicate 23 0, 5⟩⟩

def witness : NodeWitness := ⟨[], [((key, message), signature)], [], none, ⟨0, [], 0⟩⟩

def streams : Streams := honestStreams [] iv leaf witness

/- The streams, in the order of their first push, and their entry counts. -/
#guard streams.map (fun s ↦ (s.1, s.2.length)) ==
  [("meta", 1), ("fiat_shamir_iv", 1), ("signers_split", 1), ("claims", 1), ("raw_index", 1),
    ("lx_index", 1), ("lx_windows", 1), ("lx_path", 32), ("randomizer", 2), ("lx_digits", 2),
    ("chain_starts", 116), ("leaf_defer", 1), ("da_pick", 1)]

def get (n : String) : List Entry := (streams.lookup n).getD []

#guard get "meta" == [[count 1, count 0, count 1, count 0, count 0, count 0, count 0, count 0]]
#guard get "fiat_shamir_iv" == [digestCells iv]
#guard get "signers_split" == [[count 0, count 0, count 1]]
#guard get "claims" == [claimCells key.root key.parameter message]
#guard get "raw_index" == [[count 0]]
#guard get "leaf_defer" == [[5]]
/- No blob matrix and no child: the node publishes its own slot, zeros. -/
#guard get "da_pick" == [[count 0]]

/- The leaf index `2^16 + 2` shifted right by `0, 8, 16, 24`, and those shifts' low bytes in the
exponent. -/
#guard get "lx_index" == [[word 0x10002 0, word 0x100 0, word 1 0, word 0 0]]
#guard get "lx_windows" == [[count 2, count 0, count 1, count 0]]

/- The randomizers and the chain values, bottom layer first. -/
#guard get "randomizer" == [[cell128 (BitVec.ofNat 128 7)], [cell128 (BitVec.ofNat 128 8)]]
#guard get "chain_starts" == (List.range 116).map fun i ↦ [cell128 (BitVec.ofNat 128 (i % 58))]

/- The sibling of every node on the path, bottom first: at level `l` of the bottom tree, `100 + l`
(the guest orders each pair by the index's bit, which its window's dispatch arm fixes). -/
#guard ((get "lx_path").take 16).zipIdx.all fun (e, l) ↦
  e == [cell128 (BitVec.ofNat 128 (100 + l))]

/- Each layer's digits in one push, 15 groups of 4 (58 digits): an entry of 15 cells. -/
#guard (get "lx_digits").map List.length == [15, 15]

/- A digit group's index: its digits little endian in base 4, in the exponent; leanXMSS's groups of
4, leanSPHINCS's of 3, one push each. -/
#guard digitHints lxDigitGroup [1, 2, 3, 0, 1] == [[count 57], [count 1]]
#guard digitGroups [1, 2, 3, 0] == [("digits", [count 57]), ("digits", [count 0])]

/- A list of `n` claims splits into `n / 136` whole frames of eight groups, then the rest's whole
groups of 17 and the claims after them; `exponent_bytes` puts each byte in the exponent. -/
#guard listSplit 40 == [count 0, count 2, count 6]
#guard listSplit 300 == [count 2, count 1, count 11]
#guard exponentBytes [1, 2, 3] == [count 1, count 2, count 3]

/-! ## Coverage -/

/- `b` is held by the raw signature, then by both children, which take duplicate slots after the
declared `a, b, c`; `d`, undeclared, takes one too. -/
#guard let r := coveragePlan ["a", "b", "c"] ["b"] [["a", "b"], ["b", "c", "d"]]
  (r.duplicates, r.directSlots, r.childSlots) == (["b", "b", "d"], [1], [[0, 3], [4, 2, 5]])

end LeanVMTests.Guest.Hints

end

-- tests/LeanVMTests/Guest/Knowledge.lean
section

/-!
# Tests: the guest's soundness, its witness named

* The end theorems from their hypotheses rest on Lean's three standard axioms only.
* The decoder reads the IV and the statement off `main`'s frame, by definition, and the witness
  off `main`'s valuation, the memory and the memory's frame map.
* The named form implies the existential one (`∃ w, NodeRelation …` at the input's digest).
* Why the existential one says little: the empty statement holds under any IV and any deferred
  value (`∃ w, NodeRelation …` of a statement with no claims, no children and the point at zero), so a digest
  of it exists for almost every public input.
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core
open LeanVM.Guest.End LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

/-- info: 'LeanVM.Guest.End.guest_knowledge_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_knowledge_of

/-- info: 'LeanVM.Guest.End.aggregate_knowledge_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_knowledge_of

/-- info: 'LeanVM.Guest.End.aggregate_sound_outer_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_sound_outer_of

/-- info: 'LeanVM.Guest.End.decode_binds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.decode_binds_of

/-- info: 'LeanVM.Guest.End.guest_knowledge_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_knowledge_V

/-- info: 'LeanVM.Guest.End.aggregate_sound_outer_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_sound_outer_V

/-- info: 'LeanVM.Guest.End.decode_binds_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.decode_binds_V

/-- info: 'LeanVM.Guest.Binding.statementDigest_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Binding.statementDigest_binds

/-- info: 'LeanVM.Guest.Located.unfoldsV_RL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Located.unfoldsV_RL

/-! ## The decoder reads `main`'s frame -/

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).iv = B1.Main.decIv (Located.mainVal L) := rfl

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).statement = B1.Main.decStmt (Located.mainVal L) L.read := rfl

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).witness = W (Located.mainVal L) L.read (Located.frameV L) := rfl

/-- A call's valuation in the frame map is the valuation of the call's frame. -/
example {κ : ℕ} (L : MemoryImage κ) (f : FnId) (args rets : List E) :
    Located.frameV L f args rets = Located.valAt L f (Located.frameOf L f args rets) :=
  rfl

/-! ## The named form implies the existential one -/

example (W : Val → Reader → FrameMap → NodeWitness) (h : SoundHyps W) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge_of h input t hv
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

/-! ## The existential one is nearly vacuous -/

/-- The statement with no claims and its deferred claim at the zero point, value `v`. -/
def emptyStatement (v : E) : NodeStatement :=
  ⟨⟨[], [], zeroDigest⟩, ⟨List.replicate 23 0, v⟩⟩

/-- A witness holds the empty statement, whatever the IV and the deferred value: its digest
ranges over an IV and a field element, so almost every public input is one's. -/
example (iv : Digest256) (v : E) (hints : BatchingHints) :
    ∃ w, NodeRelation bytecode iv (emptyStatement v) w := by
  have hlog : Nat.log2 bytecode.length = 23 := by rw [bytecode_length, Nat.log2_two_pow]
  refine ⟨⟨[], [], [], none, hints⟩, ?_⟩
  unfold NodeRelation SignatureClaimsHeld DaDigestHeld ChildrenProven DeferredClaimBatched
  refine ⟨⟨by simp, by simp, by simp [emptyStatement], by simp [emptyStatement]⟩,
    by simp [emptyStatement], by simp, ?_⟩
  simp [emptyStatement, BytecodeClaim.HasZeroPoint, hlog]

end

-- tests/LeanVMTests/Guest/Packed.lean
section

/-!
# Packed vectors and maps

`nat_hex%` against Lean's numerals, and the whole-vector tests and the packed map evaluated by the
kernel, on small cases and on vectors of `2^18` lanes of 32 bits built by the kernel; the trees
of packed maps and the chunked vectors on small cases.
-/

namespace LeanVMTests.Guest.Packed

open LeanVM.Guest.Packed LeanVM.Guest.Packed.PMap

example : (nat_hex% "0" : ℕ) = 0 := rfl
example : (nat_hex% "fF" : ℕ) = 255 := rfl
example : (nat_hex% "123456789abcdef0123456789ABCDEF0f" : ℕ) =
    0x123456789abcdef0123456789ABCDEF0f := by decide

-- Long enough to be read in halves.
#guard (nat_hex% "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd" : ℕ) =
    16 ^ 96 - 3

/-- error: nat_hex%: not a string of hexadecimal digits -/
#guard_msgs in
example : (nat_hex% "1_0" : ℕ) = 16 := rfl

/-- error: nat_hex%: not a string of hexadecimal digits -/
#guard_msgs in
example : (nat_hex% "1é" : ℕ) = 16 := rfl

example : lane 0x9a3c 4 2 = 0xa := by decide +kernel
example : fits 4 2 0xff = true := by decide +kernel
example : fits 4 2 0x100 = false := by decide +kernel
example : eqOn 4 1 3 0x1234 0x9235 = true := by decide +kernel
example : eqOn 4 1 3 0x1234 0x9225 = false := by decide +kernel
example : shiftEq 4 3 0x123 0x412 = true := by decide +kernel
example : guarded 4 3 0x777 = true := by decide +kernel
example : guarded 4 3 0x787 = false := by decide +kernel
example : le 4 3 0x123 0x323 = true := by decide +kernel
example : le 4 3 0x124 0x323 = false := by decide +kernel
example : addEq 0x123 0x456 0x579 = true := by decide +kernel
example : rep 8 3 5 = 0x050505 := by decide +kernel
example : mask 4 1 3 = 0xff0 := by decide +kernel
example : nonzero 4 3 0x302 = 0x808 := by decide +kernel

example : get 8 (set 8 (set 8 empty 3 7) 5 9) 3 = some 7 := by decide +kernel
example : get 8 (set 8 (set 8 empty 3 7) 3 9) 3 = some 9 := by decide +kernel
example : get 8 (set 8 empty 3 7) 4 = none := by decide +kernel
example : sub 8 6 (set 8 empty 3 7) (set 8 (set 8 empty 3 7) 5 9) = true := by decide +kernel
example : sub 8 6 (set 8 empty 3 7) (set 8 empty 3 8) = false := by decide +kernel
example : inter 8 6 (set 8 (set 8 empty 3 7) 5 9) (set 8 (set 8 empty 3 7) 5 8) >>> 64 =
    set 8 empty 3 7 >>> 64 := by decide +kernel

example : PTree.get 8 (PTree.set 8 (PTree.set 8 (PTree.full 3) 13 7) 5 9) 13 = some 7 := by decide +kernel
example : PTree.get 8 (PTree.set 8 (PTree.set 8 (PTree.full 3) 13 7) 5 9) 5 = some 9 := by decide +kernel
example : PTree.get 8 (PTree.set 8 (PTree.full 3) 13 7) 21 = none := by decide +kernel
example : PTree.get 8 (.node (.leaf (nat_hex% "50000000000000000")) (.leaf 0)) 0 = some 4 := by decide +kernel

example : Chunks.lane [0x1234, 0x5678] 4 4 5 = 7 := by decide +kernel
example : Chunks.all (guarded 4 4) [0x1234, 0x5677] = true := by decide +kernel
example : Chunks.all (guarded 4 4) [0x1234, 0x5687] = false := by decide +kernel
example : Chunks.all2 (eqOn 4 0 4) [0x1234, 0x5678] [0x1234, 0x5678] = true := by decide +kernel
example : Chunks.all2 (eqOn 4 0 4) [0x1234, 0x5678] [0x1234] = false := by decide +kernel
example : Chunks.all2 (le 4 4) [0x1234, 0x5677] [0x1234, 0x5777] = true := by decide +kernel

/-! At scale: `2^18` lanes of 32 bits, a megabyte each. -/

def n : ℕ := 2 ^ 18
def a : ℕ := rep 32 n 0x1234567
def b : ℕ := a + rep 32 n 0x89

example : fits 32 n b && guarded 32 n a && guarded 32 n b && le 32 n a b &&
    addEq a (rep 32 n 0x89) b && eqOn 32 0 n a a && shiftEq 32 n b b = true := by decide +kernel

example : le 32 n b a = false := by decide +kernel

end LeanVMTests.Guest.Packed

end

-- tests/LeanVMTests/Guest/RefLink.lean
section

/-!
# The link check rejects

`Linked` (`LeanVM.Guest.Ref.Link`) is `false` on a core function and a reference function that
differ: `verify_merkle_cap__L2` against the reference function at another depth, with a read
dropped, with a hash's input cells swapped, with one name for two cells, and with the branch's
blocks exchanged; `verify_merkle_cap__L4` against it without the zero branch's pins. A miniature
with an assertion, a range check, a `KECCAK` and a `match` against its reference function: its
mutants (the arms exchanged, dropped or repeated, the scrutinee, the range check's bound and
operands, the assertion dropped or changed, a `KECCAK`'s layout flags, read cells and outputs, a
wrong map, two owners of one name, a core assignment added, a value read after the join that
defines it in one arm or block, a value not `V.n k`), a name pinned at a value that does not own
it, the changes the check accepts, and the check in pieces with wrong cuts and boundaries.
`keccak_cells` of nine cells into two (`sponge`) is linked to a function lowered as the compiler
lowers it, whose second block reads the state's cells where the padding is zero, and not to that
function with a zero cell added or its outputs swapped.
`sp_wots`'s meaning (`MeaningSpWots`) rejects arguments of the wrong shape and a fourth word whose
digits do not sum to `128`, and its completeness contract's hypotheses are satisfiable.
-/

namespace LeanVMTests.Guest.RefLink

open LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Ref

/-- `verify_merkle_cap__L2`, the function the mutants are checked against. -/
noncomputable abbrev f := Fn.«verify_merkle_cap__L2».core

example : Linked f (capRef 2) = true := by decide +kernel

example : Linked f (capRef 3) = false := by decide +kernel

/-- The reference function at depth `d` (2 unless given), its commands changed by `g`. -/
def mutant (g : List (Cmd CapName) → List (Cmd CapName)) (d : ℕ := 2) : Func CapName :=
  { capRef d with body := g (capRef d).body }

/-- A name moved by `r` in a term. -/
def renameTm (r : CapName → CapName) : Tm CapName → Tm CapName
  | .v x => .v (r x)
  | .const w => .const w
  | .add a b => .add (renameTm r a) (renameTm r b)
  | .mul a b => .mul (renameTm r a) (renameTm r b)

/-- A command changed where it stands at the top of the body. -/
def mapCmd (g : Cmd CapName → Cmd CapName) : List (Cmd CapName) → List (Cmd CapName) := List.map g

example : Linked f (mutant List.tail) = false := by decide +kernel

example : Linked f (mutant (mapCmd fun
    | .hash2 l0 l1 r0 r1 o0 o1 => .hash2 r0 r1 l0 l1 o0 o1
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (mapCmd fun
    | .load d p off => .load (renameTm (fun x => if x = .runs 1 then .runs 0 else x) d) p off
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (mapCmd fun
    | .ifNz c z n => .ifNz c n z
    | c => c)) = false := by decide +kernel

example : Linked Fn.«verify_merkle_cap__L4».core (mutant (mapCmd fun
    | .ifNz c _ n => .ifNz c [] n
    | c => c) 4) = false := by decide +kernel

/-! ## Assertions, range checks, `KECCAK` and `match` -/

namespace Mini

open LeanVM.Core

/-- The names of a function `(a, b)`: a hinted `x` with `log x < 2`, `m` the argument it selects,
`o` the first cell of a `KECCAK` of `m` and `a`, asserted to be `b`. -/
inductive N where
  | a | b | x | y | t1 | t2 | m | o
  deriving DecidableEq

instance : Coded N where
  code n := match n with
    | .a => 0 | .b => 1 | .x => 2 | .y => 3 | .t1 => 4 | .t2 => 5 | .m => 6 | .o => 7

/-- The core function. -/
def f : Fn where
  id := 0
  params := [.n 0, .n 1]
  body := [.atom (.hint (.witness "w" (.stack [.n 2]))), .atom (.const (.n 3) (word 2 0)),
    .atom (.rangeCheck (.n 2) (.n 4) (.n 5) (.n 6) (.n 3)),
    .match_ (.n 2) [[.atom (.copy (.n 7) (.n 0))], [.atom (.copy (.n 7) (.n 1))]],
    .atom (.keccak (.n 7 :: List.replicate 12 (.n 0)) [.n 8] false false),
    .atom (.assertEq (.n 8) (.n 1)), .ret [.n 8]]

/-- Its reference function. -/
def r : Func N where
  params := [.a, .b]
  body := [.range (.v .x) (.v .y) (.v .t1) (.v .t2) (.const (word 2 0)),
    .match_ (.v .x) [[.eq (.v .m) (.v .a)], [.eq (.v .m) (.v .b)]],
    .keccak (.v .m :: List.replicate 12 (.v .a)) [.v .o] false false, .eq (.v .o) (.v .b)]
  rets := [.v .o]

/-- `r`, its commands changed by `g`. -/
def mutant (g : List (Cmd N) → List (Cmd N)) : Func N := { r with body := g r.body }

/-- `f`, its body changed by `g`. -/
def fm (g : List Stmt → List Stmt) : Fn := { f with body := g f.body }

/-- The inferred map. -/
def m : Map N := infer f r

example : Linked f r = true := by decide +kernel

example : ownersAt m [(2, .x), (7, .m)] = true := by decide +kernel

example : ownersAt m [(7, .x)] = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .match_ c [z, n] => .match_ c [n, z]
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .match_ c [z, _] => .match_ c [z]
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .match_ c [z, n] => .match_ c [z, n, n]
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .match_ _ as => .match_ (.v .a) as
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .range x y t1 t2 _ => .range x y t1 t2 (.const (word 4 0))
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .range x y t1 t2 k => .range y x t1 t2 k
    | c => c)) = false := by decide +kernel

example : Linked f (mutant List.dropLast) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .keccak ins outs i _ => .keccak ins outs i true
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .keccak (i :: ins) outs a b => .keccak (i :: ins.map fun _ => .v .b) outs a b
    | c => c)) = false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .keccak ins outs a b => .keccak ins (outs ++ outs) a b
    | c => c)) = false := by decide +kernel

example : (Map.ofList (m.ent.set 7 (.v .m, false)) : Map N).check f r = false := by decide +kernel

example : (Map.ofList (m.ent.set 3 (.const (word 4 0), false)) : Map N).check f r = false := by
  decide +kernel

/-- A core `const` before the `ret`, pinning the parameter `a`. -/
example : Linked (fm fun b => b.take 6 ++ [.atom (.const (.n 0) (word 7 0))] ++ b.drop 6) r =
    false := by decide +kernel

example : Linked f (mutant (List.map fun
    | .keccak ins outs _ o => .keccak ins outs true o
    | c => c)) = false := by decide +kernel

/-- The assertion's second operand changed. -/
example : Linked f (mutant (List.map fun
    | .eq x _ => .eq x (.v .a)
    | c => c)) = false := by decide +kernel

/-- A hint at value `k`. -/
def hintS (k : Nat) : Stmt := .atom (.hint (.witness "w" (.stack [.n k])))

/-- Two values owning one name: `two` returns any two words, its reference function two equal
ones. -/
def two : Fn := ⟨0, [.n 0], [hintS 1, hintS 2, .ret [.n 1, .n 2]]⟩

example : (Map.ofList [(.v .a, true), (.v .x, true), (.v .x, true)] : Map N).check two
    ⟨[.a], [], [.v .x, .v .x]⟩ = false := by decide +kernel

/-- A value defined in one arm of a `match`, or one block of a branch, read after the join. -/
example : Linked ⟨0, [.n 0], [.match_ (.n 0) [[.atom (.const (.n 1) (word 1 0))], []],
    .ret [.n 1]]⟩ (⟨[.a], [.match_ (.v .a) [[], []]], [.const (word 1 0)]⟩ : Func N) = false := by
  decide +kernel

example : Linked ⟨0, [.n 0], [.ite (.n 0) [.atom (.const (.n 1) (word 1 0))] [],
    .ret [.n 1]]⟩ (⟨[.a], [.ifNz (.v .a) [] []], [.const (word 1 0)]⟩ : Func N) = false := by
  decide +kernel

/-- A core value that is not `V.n k`. -/
example : Linked ⟨0, [.n 0], [.ret [⟨[], 1, 0⟩]]⟩ (⟨[.a], [], [.v .a]⟩ : Func N) = false := by
  decide +kernel

/-- A hint first read by an assertion is named there. -/
example : Linked ⟨0, [.n 0], [hintS 1, .atom (.assertEq (.n 1) (.n 0)), .ret [.n 1]]⟩
    (⟨[.a], [.eq (.v .x) (.v .a)], [.v .x]⟩ : Func N) = true := by decide +kernel

/-! Accepted, and equal in meaning: the range check's two read words exchanged (both are names
the check binds), the hint dropped (it constrains nothing), statements after the `ret`. -/

example : Linked f (mutant (List.map fun
    | .range x y t1 t2 k => .range x y t2 t1 k
    | c => c)) = true := by decide +kernel

example : Linked (fm List.tail) r = true := by decide +kernel

example : Linked (fm (· ++ [.atom (.const (.n 9) (word 7 0))])) r = true := by decide +kernel

/-! ## In pieces -/

/-- The known values after the parameters. -/
def K0 : Nat := (m.uses 0 f.params).getD 0

/-- The body cut after the range check, the commands after theirs. -/
def P : List (List Stmt) := cutAt [3] f.body
def Q : List (List (Cmd N)) := cutAt [1] r.body

example : (m.segOk K0 15 (P.getD 0 []) (Q.getD 0 []) &&
    m.body 15 (P.getD 1 []) (Q.getD 1 []) r.rets) = true := by decide +kernel

/-- A boundary claiming value `7` known, which the first piece does not define. -/
example : m.segOk K0 255 (P.getD 0 []) (Q.getD 0 []) = false := by decide +kernel

/-- The commands cut one late, and one early. -/
example : m.segOk K0 15 (P.getD 0 []) ((cutAt [2] r.body).getD 0 []) = false := by decide +kernel

example : m.segOk K0 15 (P.getD 0 []) ((cutAt [0] r.body).getD 0 []) = false := by decide +kernel

/-- The body cut one late. -/
example : m.segOk K0 15 ((cutAt [4] f.body).getD 0 []) (Q.getD 0 []) = false := by decide +kernel

/-- A function whose second piece reads a value the boundary drops: defined, but not an owner. -/
def f2 : Fn where
  id := 0
  params := [.n 0, .n 1]
  body := [.atom (.const (.n 3) (word 2 0)), .atom (.hint (.witness "w" (.stack [.n 2]))),
    .atom (.rangeCheck (.n 2) (.n 4) (.n 5) (.n 6) (.n 3)), .ret [.n 2]]

/-- Its reference function. -/
def r2 : Func N where
  params := [.a, .b]
  body := [.range (.v .x) (.v .y) (.v .t1) (.v .t2) (.const (word 2 0))]
  rets := [.v .x]

example : Linked f2 r2 = true := by decide +kernel

example : (infer f2 r2).segOk 3 3 ((cutAt [1] f2.body).getD 0 []) [] = true := by decide +kernel

example : (infer f2 r2).body 3 ((cutAt [1] f2.body).getD 1 []) r2.body r2.rets = false := by
  decide +kernel

end Mini

/-! ## `keccak_cells` into two cells -/

namespace Sponge

open LeanVM.Core

/-- The names: the argument, nine message cells, the state before block `b`, the two outputs. -/
inductive SN where
  | a
  | msg (i : ℕ)
  | st (b c : ℕ)
  | o (j : ℕ)
  deriving DecidableEq

instance : Coded SN where
  code n := match n with
    | .a => 0 | .msg i => 3 * i + 1 | .st b c => 3 * (13 * b + c) + 2 | .o j => 3 * j + 3

/-- `keccak_cells(msg, out)`, nine hinted cells into two, lowered as the compiler lowers it: block
`1` XORs cells `0`, `1` and `8` (the message's last cell, the padding's `0x01` and `0x80`) and reads
cells `2` to `7`. -/
def f (zero : List Stmt := []) (c2 : V := .n 14) : Fn where
  id := 0
  params := [.n 0]
  body := [.atom (.hint (.witness "w" (.stack ((List.range 9).map (.n <| · + 1))))),
    .atom (.const (.n 10) (word 1 0)), .atom (.const (.n 11) (word 0 0)),
    .atom (.keccak ((List.range 9).map (.n <| · + 1) ++ List.replicate 4 (.n 11))
      ((List.range 13).map (.n <| · + 12)) false true),
    .atom (.add (.n 25) (.n 12) (.n 9)), .atom (.add (.n 26) (.n 13) (.n 10)),
    .atom (.const (.n 27) (word 0 9223372036854775808)), .atom (.add (.n 28) (.n 20) (.n 27))] ++
    zero ++
    [.atom (.keccak ([.n 25, .n 26, c2] ++ (List.range 5).map (.n <| · + 15) ++
      .n 28 :: (List.range 4).map (.n <| · + 21)) [.n 29, .n 30] true false),
    .ret [.n 29, .n 30]]

/-- Its reference function, the outputs `o0`, `o1`. -/
def r (o0 : Tm SN := .v (.o 0)) (o1 : Tm SN := .v (.o 1)) : Func SN where
  params := [.a]
  body := sponge (fun b c => .v (.st b c)) ((List.range 9).map (.v <| .msg ·)) 9 [o0, o1]
  rets := [.v (.o 0), .v (.o 1)]

example : Linked f r = true := by decide +kernel

/-- Cell `2` of block `1` XORed with the zero padding cell. -/
example : Linked (f [.atom (.add (.n 31) (.n 14) (.n 11))] (.n 31)) r = false := by decide +kernel

/-- The outputs swapped. -/
example : Linked f (r (.v (.o 1)) (.v (.o 0))) = false := by decide +kernel

end Sponge

/-! ## `sp_wots`'s meaning is not vacuous -/

namespace SpWots

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1.Sig
open LeanVM.Protocol.Verifier

example (rd : Reader) : ¬ MeaningSpWots rd [] [] := by
  rintro ⟨_, _, _, _, _, h, -⟩
  simp at h

/-- A zero fourth word encodes digits of sum `0`, not `128`. -/
example (rd : Reader) (pp a0 a1 l : E) : ¬ MeaningSpWots rd [pp, a0, a1, 0] [l] := by
  rintro ⟨_, _, _, d, _, h, -, hd, hsum, -⟩
  have h0 : (0 : E) = eOfNat128 (spX d 64) := (List.cons.inj (List.cons.inj (List.cons.inj
    (List.cons.inj h).2).2).2).1
  let d' : ℕ → ℕ := fun j => if j < 64 then d j else 0
  have hd' : ∀ j, d' j < 4 := fun j => by
    simp only [d']; split_ifs with hj; exacts [hd j hj, by norm_num]
  have hx : spX d 64 = spX d' 64 := spX_congr fun i hi => by simp [d', hi]
  have e := congrArg eToNat h0
  rw [← eOfNat128_zero, eToNat_eOfNat128, eToNat_eOfNat128, hx,
    Nat.mod_eq_of_lt (spX_lt hd' le_rfl)] at e
  have hz : ∀ i ∈ Finset.range 64, d i = 0 := fun i hi => by
    have hi := Finset.mem_range.mp hi
    rw [show d i = d' i by simp [d', hi], ← spX_digit hd' hi, ← e]
    simp
  rw [Finset.sum_congr rfl hz] at hsum
  simp at hsum

/-- The completeness contract's hypotheses hold of the digits all `2`. -/
example {C : CallRel} {rd : Reader} (hm : MemOK rd 64) :
    ∃ σ : Val, σ (.n 0) = 0 ∧ σ (.n 1) = 0 ∧ σ (.n 2) = 0 ∧
      σ (.n 3) = eOfNat128 (spX (fun _ => 2) 64) ∧
      Stmt.HoldsList C rd σ (Fn.«sp_wots».core).body False
        (fun rs => rs = [spLeafCell 0 0 0 (fun _ => 2) fun _ => 0]) :=
  sp_wots_complete_cells (fun _ => by norm_num) (by simp) hm

end SpWots

end LeanVMTests.Guest.RefLink

end
