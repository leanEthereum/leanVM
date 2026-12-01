import LeanVM.Prover.Advice
import LeanVM.Guest.Data.Advice
import Statement.Data.AdviceHints
import LeanVM.Guest.Mode.Hints
import LeanVM.Guest.Batch.Children
import LeanVM.Guest.Batch.Rpm
import LeanVM.Guest.Bytecode
import LeanVM.Guest.Data.Names
import LeanVM.Guest.Mode.JumpTables
import LeanVM.Guest.EndFinal
import LeanVM.Guest.EndRpm
import LeanVM.Facts.BytecodeShape
import LeanVM.Guest.Exec
import LeanVM.Guest.Check
import LeanVM.Guest.Hints
import LeanVM.Guest.AcceptableChild
import LeanVM.Facts.BytecodeShape
import LeanVM.Guest.Logic
import LeanVM.Guest.Packed.NatLit
import LeanVM.Guest.Packed.PTree
import LeanVM.Guest.Packed.Chunks
import LeanVM.Guest.B1.Merkle.CapLinks
import LeanVM.Guest.B1.Sig.SpWotsRef
import LeanVM.Guest.B1.Sig.SpWotsCompleteStmt
import LeanVM.Guest.VcTactic
import LeanVM.Guest.Renumber

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanes)

-- tests/LeanVMTests/Guest/AdviceData.lean
section

/-!
# The guest's advice text against its data

`scripts/guest-export` writes the guest's advice twice: as the text the executor parses
(`Data.adviceText`, `parseAdvice`) and as data (`Statement.Data.AdviceHints`), which the alignment's
hints are proved to be (`EndExec.advAl_alignA`). The text parses to the data.
-/

open LeanVM.Guest.Data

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
  transfer they use, `LeanVM.Rpm.runAdversaryThen_le_rom`, rest on Lean's three standard axioms.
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

/-- info: 'LeanVM.Rpm.runAdversaryThen_le_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.runAdversaryThen_le_rom

/-- The seeding, deployed, is `batchSeed`; no hash answer is carried by a later step. -/
example : Id.run (batchSeedOf.run (fun b ↦ keccak256ToLanes ⟨b.toArray⟩) keccakF)
  = LeanVM.Guest.Batch.batchSeed ∧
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
# The guest bytecode

`guest_fetch_of` at the first and last pcs of the largest compiled function after `__loop2_main`
(`sp_wots`, over chunks in three modules), at a `KECCAK` of each layout, at the first and last pcs
of `verify_sig_lean_sphincs` and its first `KECCAK`, at `main`'s entry, at pc `0`, and the padding;
each side condition is one `decide +kernel`. The expected instructions are those of the guest's
`DBG_DISASM` dump. The functions are named by their stable names (`fn_idx%`) and the pcs are
offsets from their entries, so another function's change moves none. And the offset form of
`KECCAK`'s cells.
-/

namespace LeanVMTests.Guest.Bytecode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

example : Data.functions.length = fn_count% := by decide +kernel

example : Data.codeLen = (Data.functions.map (·.instructionCount)).sum := by decide +kernel

/-- `sp_wots`, the largest function after `__loop2_main`. -/
abbrev spWots : CompiledFunction := Data.functions[fn_idx% «sp_wots»]'(by decide +kernel)

theorem spWots_mem : spWots ∈ Data.functions := List.getElem_mem _

example : spWots.name = "sp_wots" ∧ spWots.instructionCount = 23650 ∧ spWots.chunks.length = 12 := by
  decide +kernel

/-- Its first instruction, `SET fp[9] = 1`. -/
example : guestProgram.fetch (addressOfIndex spWots.entryPc) = some (OffsetInstruction.set 9 1
    0).toLeanIsaInstruction :=
  guest_fetch_of spWots_mem (i := 0) (by decide +kernel) rfl (by decide +kernel)

/-- Its last, the return `JUMP if fp[9] ≠ 0: pc = fp[0], fp = fp[1]`. -/
example : guestProgram.fetch (addressOfIndex (spWots.entryPc + 23649)) = some (OffsetInstruction.jump 9 0
    1).toLeanIsaInstruction :=
  guest_fetch_of spWots_mem (i := 23649) (by decide +kernel) rfl (by decide +kernel)

/-- A `KECCAK` writing the odd layout, all thirteen cells, `KECCAK fp[974..+13] odd =
keccak_f(fp[987], fp[988], fp[989], fp[990], tail = fp[991..+4], b8 = fp[995],
cap = fp[961..+4]) even`. -/
example : guestProgram.fetch (addressOfIndex (spWots.entryPc + 23636)) =
    some (OffsetInstruction.keccak 987 988 989 990 991 995 961 974 false
        true .all).toLeanIsaInstruction :=
  guest_fetch_of spWots_mem (i := 23636) (by decide +kernel) rfl (by decide +kernel)

/-- The next, reading the odd layout and writing one cell, the 16-byte digest,
`KECCAK fp[844..+1] even = keccak_f(fp[996], fp[997], fp[998], fp[999], tail = fp[1000..+4],
b8 = fp[1005], cap = fp[983..+4]) odd`. -/
example : guestProgram.fetch (addressOfIndex (spWots.entryPc + 23647)) =
    some (OffsetInstruction.keccak 996 997 998 999 1000 1005 983 844 true
        false .one).toLeanIsaInstruction :=
  guest_fetch_of spWots_mem (i := 23647) (by decide +kernel) rfl (by decide +kernel)

/-- `verify_sig_lean_sphincs`, the function after `sp_wots`. -/
abbrev sphincs : CompiledFunction := Data.functions[fn_idx% «verify_sig_lean_sphincs»]'(by decide +kernel)

theorem sphincs_mem : sphincs ∈ Data.functions := List.getElem_mem _

example : sphincs.name = "verify_sig_lean_sphincs" ∧ sphincs.entryPc = spWots.entryPc + spWots.instructionCount ∧
    sphincs.instructionCount = 3882 := by
  decide +kernel

/-- Its first instruction, `DEREF *(fp[2]·g^0) = fp[4]`. -/
example : guestProgram.fetch (addressOfIndex sphincs.entryPc) = some (OffsetInstruction.deref 2 0 4
    .cell).toLeanIsaInstruction :=
  guest_fetch_of sphincs_mem (i := 0) (by decide +kernel) rfl (by decide +kernel)

/-- Its last, the return `JUMP if fp[15] ≠ 0: pc = fp[0], fp = fp[1]`. -/
example : guestProgram.fetch (addressOfIndex (sphincs.entryPc + 3881)) = some (OffsetInstruction.jump 15 0
    1).toLeanIsaInstruction :=
  guest_fetch_of sphincs_mem (i := 3881) (by decide +kernel) rfl (by decide +kernel)

/-- Its first `KECCAK`, `H_msg`'s first call, writing the two-cell digest, `KECCAK fp[8..+2] =
keccak_f(fp[7], fp[4], fp[5], fp[6], tail = fp[11..+4], b8 = fp[16], cap = fp[18..+4])`, both
layouts even. -/
example : guestProgram.fetch (addressOfIndex (sphincs.entryPc + 14)) =
    some (OffsetInstruction.keccak 7 4 5 6 11 16 18 8 false
        false .two).toLeanIsaInstruction :=
  guest_fetch_of sphincs_mem (i := 14) (by decide +kernel) rfl (by decide +kernel)

/-- `main`'s first instruction, `DEREF *(fp[2]·g^0) = fp[10]`. -/
example : guestProgram.fetch (addressOfIndex Data.f1.entryPc) = some (OffsetInstruction.deref 2 0 10
    .cell).toLeanIsaInstruction :=
  guest_fetch_of (f := Data.f1) (mem_functions (j := 1) rfl) (i := 0) (by decide +kernel) rfl
    (by decide +kernel)

/-- `main`'s `KECCAK`, both layouts even: the digest of the DA claim it checks directly
(`keccak([root_0, root_1], [z_0, z_1], own_da[0:2])`), written in place, two cells,
`KECCAK fp[384..+2] even = keccak_f(fp[379], fp[380], fp[381], fp[387], tail = fp[386..+4],
b8 = fp[391], cap = fp[387..+4]) even`. -/
example : guestProgram.fetch (addressOfIndex (Data.f1.entryPc + 726)) =
    some (OffsetInstruction.keccak 379 380 381 387 386 391 387 384 false
        false .two).toLeanIsaInstruction :=
  guest_fetch_of (f := Data.f1) (mem_functions (j := 1) rfl) (i := 726) (by decide +kernel) rfl
    (by decide +kernel)

/-- The first instruction of the program, in `__jump_tables`: `SET fp[Data.mainCells]`, the jump
table's first slot, to its target's power of `g`. -/
example : ∃ k t, guestProgram.fetch (addressOfIndex 0) = some (OffsetInstruction.set Data.mainCells
    k 0).toLeanIsaInstruction ∧ Data.jtTrie.get Data.mainCells = some t ∧ Data.powTree.find k = some t := by
  obtain ⟨k, t, h, hj, hp⟩ := Mode.f0_slot (i := 0) (by decide +kernel)
  exact ⟨k, t, guest_fetch_of (f := Data.f0) (mem_functions (j := 0) rfl) (i := 0) (by decide +kernel) rfl h,
    hj, hp⟩

/-- The last slot is padding. -/
example : guestProgram.fetch (addressOfIndex (2 ^ 19 - 1)) = some
    OffsetInstruction.padding.toLeanIsaInstruction :=
  guest_fetch_pad (by decide) (by decide)

/-- The code list agrees with `instructionAt`. -/
example : sphincs.code[3881]? = some (OffsetInstruction.jump 15 0 1) := by
  rw [CompiledFunction.getElem?_code (CompiledFunction.wellChunked_of_mem sphincs_mem)
      (by decide +kernel)]
  decide +kernel

/-! ## `KECCAK`'s cells in offset form -/

example : keccakIns 139 140 141 142 143 147 29 =
    [139, 140, 141, 142, 143, 144, 145, 146, 147, 29, 30, 31, 32] := by decide

example : keccakOuts 3296 13 = (List.range 13).map (3296 + ·) := rfl

example : keccakOuts 844 1 = [844] := rfl

/-- The instruction's read addresses are the offsets `keccakIns`, its written ones `keccakOuts`. -/
example (c : Fin 13) :
    keccakInputCellOffset ![addressOfIndex 139, addressOfIndex 140, addressOfIndex 141,
        addressOfIndex 142] (addressOfIndex 143) (addressOfIndex 147) (addressOfIndex 29) c =
      addressOfIndex ((keccakIns 139 140 141 142 143 147 29).getD c 0) := by
  rw [keccakInOffset_gpow, keccakIns_getD _ _ _ _ _ _ _ c.isLt]

example (k : Fin 13) : g ^ k.val * addressOfIndex 3296 = addressOfIndex ((keccakOuts 3296 13).getD k
    0) := by
  rw [keccakOutOffset_gpow, keccakOuts_getD _ _ k.isLt]

end LeanVMTests.Guest.Bytecode

end

-- The decoder chooses nothing
section

/-!
# Tests: the decoder chooses nothing and runs no verifier

`LeanVM.Guest.End.decode` reads its witness off the memory, through the sorted table of its
addresses, and off the frames the replayed run entered. The traversal below follows every definition
`decode` unfolds to (its value, not the proofs it carries) through this repository and the
schemes it imports (`LeanVM`, `LeanXmss`, EthLib's leanXMSS and leanSPHINCS, `LeanSphincs`,
`LeanDa`).

* **Classical constructs.** No definition `decode` unfolds to mentions `Classical.choose`,
  `Classical.epsilon`, `Exists.choose`, `Classical.indefiniteDescription`,
  `Classical.propDecidable`, `Classical.choice` or `Nat.find`. In particular it reaches neither
  `Semantics.addressIndex?` (the address index by `Classical.choose`, the specification's), nor
  `MemoryImage.read` or `LeanIsaProgram.fetch`, which use it: the memory and the bytecode are read
  through the sorted tables of their addresses (`Located.readTable`, `Extraction.Fast.gLogTable`),
  and B1's exponent of a power of `g` by a search (`B1.Main.indexSearch`).
* **Positive controls.** The traversal reaches the replay through the extractor's address tables
  (`Located.statesTable`, `Extraction.Fast.stepTable`, the machine's step `Semantics.executeWith`),
  the entries' table (`Located.entryTable`), the decided precondition `Located.preTest`, and
  B1-d's child proof `VerifySub.piOfW`, not the replay through the hash-map index
  (`Located.statesIn`, `Extraction.powIndex`), which the proofs use; and it flags a definition that does choose (`Semantics.addressIndex?`, the
  address index by `Classical.choose`, which `decode` does not use).
* **No verifier.** No definition `decode` unfolds to mentions a signature scheme's verifier, the
  deferring verifier, the DA opening or the batching. (It runs the machine, whose `KECCAK`
  instruction checks Keccak-f[1600], the guest's own in-circuit check.)
-/

open Lean Meta Elab Command

/-- The prefixes the traversals follow. -/
def followed : List Name :=
  [`LeanVM, `LeanXmss, `EthLib.Cryptography.Xmss, `EthLib.Cryptography.Sphincs, `LeanSphincs,
    `LeanDa]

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

/-- info: statesTable: true, stepTable: true, executeWith: true, entryTable: true, preTest: true, piOfW: true, powIndex: false, statesIn: false -/
#guard_msgs in
run_meta do
  let (seen, _) ← traverse ``LeanVM.Guest.End.decode classical.contains
  logInfo s!"statesTable: {seen.contains ``LeanVM.Guest.Located.statesTable}, stepTable: {seen.contains ``LeanVM.Extraction.Fast.stepTable}, executeWith: {seen.contains ``LeanVM.Semantics.executeWith}, entryTable: {seen.contains ``LeanVM.Guest.Located.entryTable}, preTest: {seen.contains ``LeanVM.Guest.Located.preTest}, piOfW: {seen.contains ``LeanVM.Guest.B1.VerifySub.piOfW}, powIndex: {seen.contains ``LeanVM.Extraction.powIndex}, statesIn: {seen.contains ``LeanVM.Guest.Located.statesIn}"

/-- info: [LeanVM.Semantics.addressIndex? uses Classical.choose] -/
#guard_msgs in
run_meta do
  let (_, hits) ← traverse ``LeanVM.Semantics.addressIndex? classical.contains
  logInfo (showHits hits)

/-! ## No verifier -/

/-- info: [] -/
#guard_msgs in
run_meta do
  let forbidden := ["xmssVerify", "sphincsVerify", "LeanXmss.verifyWithKeccak", "Xmss.verify",
    "Sphincs.verify", "LeanSphincs.verifyWithKeccak",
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
they rest on, B2 from the kernel-checked certificates (`LeanVM.Guest.EndSound`) and B1's
statements, rest on Lean's three standard axioms only.
-/

open LeanVM LeanVM.Guest LeanVM.Guest.End LeanVM.Node LeanVM.Semantics

/-- info: 'LeanVM.Guest.End.expTablesSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.expTablesSound

/-- info: 'LeanVM.Guest.End.vsKnown_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.vsKnown_proved

/-- info: 'LeanVM.Guest.End.b2SoundL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.b2SoundL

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

/-- The decoder reads the seed and the statement off `main`'s frame, through the index of the
memory's addresses (on fewer than `2^64` words, the memory's own reads). -/
example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).seed = B1.Main.decSeed (Check.valG L 1 (certOf 1)) := by rw [decode_eq hκ]

example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).statement = B1.Main.decStmt (Check.valG L 1 (certOf 1)) L.read := by
  rw [decode_eq hκ]

/-- The decoder's witness: `main`'s, each callee's read off the frame the replayed run entered it
at, each child's proof by `VerifySub.vsPiOf`. -/
example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).witness = B1.Main.decWitV (Check.valG L 1 (certOf 1)) L.read (Located.replayFrameV L)
      B1.VerifySub.vsPiOf := by
  rw [decode_eq hκ]

end

-- tests/LeanVMTests/Guest/Exec.lean
section

/-!
# The symbolic executor and the checker's bounds on guest functions

`exec` evaluated by the kernel on compiled functions of the guest:

* `claim_list_last__L0`, straight code with a `KECCAK`: its one segment, and its contract by
  `exec_sound`, the run returning in fewer steps, gives `KeccakCellsRelation` of the
  thirteen cells it reads (`m0..m3`, the runs from `tail` and `cap`, `b8`) and the two it writes,
  the digest;
* the selectors bounded by booleanity (`Check.selBound`): `r_g` of `shared_selector_tables`
  (`(1 + b₀(1 + g))(1 + b₁(1 + g²))`, below `g^4`) and `rem_g` of `verify_keccak`
  (`(1 + b₀(1 + g))(1 + b₁(1 + g²))(1 + b₂(1 + g⁴))`, below `g^8`), from the atoms of the
  functions' paths.
-/

namespace LeanVMTests.Guest.Exec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

def F0 : Facts := {}

/-! ## A `KECCAK`: `claim_list_last__L0` -/

/-- Its `KECCAK`: the thirteen cells `fp[26], fp[9], fp[10], fp[11]`, `fp[12..15]`, `fp[28]`,
`fp[17..20]`, in the even layout, to the two cells `fp[6..7]`, in the even layout. -/
def hashIns : OffsetInstruction := .keccak 26 9 10 11 12 28 17 6 false false .two

/-- `claim_list_last__L0`, compiled. -/
abbrev hashFn : CompiledFunction := Data.functions[fn_idx% «claim_list_last__L0»]'(by decide +kernel)

theorem hash_mem : hashFn ∈ Data.functions := List.getElem_mem _

theorem hash_name : hashFn.name = "claim_list_last__L0" := by
  decide +kernel

theorem hash_shape : (exec F0 hashFn).segs.map (fun s ↦ (s.start, s.env.sub Sym.beq .nil,
    (branchExits s.items).isEmpty, (s.items.filterMap Item.atom?).contains (.instr (hashFn.entryPc + 21) hashIns),
      s.exit.kind)) = [(0, true, true, true, .ret)] := by
  decide +kernel

/-- **`claim_list_last__L0`'s contract**: a halting run entering it, on the run from `(g^0, 1)`,
returns, in fewer steps, with its `KECCAK` holding: the cells it reads hold a state whose
Keccak-f[1600]'s first two cells the cells it writes hold. -/
theorem hash_spec {κ : ℕ} {L : MemoryImage κ} (hκ : κ ≤ 32) :
    FunSpecReached guestProgram L hashFn.entryPc (fun _ ↦ True) (fun fp ↦ ∃ input output : Fin 13 → E,
      (∀ c : Fin 13, L.read (fp * addressOfIndex (keccakInOff 26 9 10 11 12 28 17 c.val)) = some
          (input c)) ∧
      (∀ c : Fin 13, c.val < KeccakOutputCells.two.cellCount →
        L.read (fp * addressOfIndex (6 + c.val)) = some (output c)) ∧
      KeccakCellsRelation input false output false .two) := by
  intro fp k _ h
  obtain ⟨s, hs, he⟩ := List.mem_map.mp (hash_shape ▸ List.mem_singleton_self _)
  simp only [Prod.mk.injEq] at he
  obtain ⟨h0, henv, hb, hmem, hkind⟩ := he
  have hctx : Ctx F0 κ fp := ⟨trivial, fun h ↦ absurd h (by decide), hκ⟩
  have hentry : hashFn.entryPc + s.start = hashFn.entryPc := by rw [h0]; rfl
  have hrun := exec_sound hctx (guest_fetches hash_mem) hs
    (EnvHolds.nil.sub henv) (hentry ▸ h)
  obtain ⟨hall, k', -, hlt, -, -, r, hr, hsafe⟩ :=
    RunK.straight (List.isEmpty_iff.mp hb) hrun
  rw [hkind] at hr
  exact ⟨k', hlt, r, hr, hall _ (List.elem_iff.mp hmem), hsafe⟩

/-! ## Selectors bounded by booleanity -/

open LeanVM.Guest.Check in
/-- The atoms of every path of a function, filed in one book. -/
noncomputable def bookOf (f : CompiledFunction) : Book :=
  ((exec F0 f).segs.flatMap fun s ↦ s.items.filterMap Item.atom?).foldl addFact .nil

/-- `shared_selector_tables`, compiled. -/
abbrev selTabs : CompiledFunction := Data.functions[fn_idx% «shared_selector_tables»]'(by decide +kernel)

/-- `verify_keccak`, compiled. -/
abbrev verifyKeccak : CompiledFunction := Data.functions[fn_idx% «verify_keccak»]'(by decide +kernel)

theorem names : selTabs.name = "shared_selector_tables" ∧ verifyKeccak.name = "verify_keccak" := by
  decide +kernel

open LeanVM.Guest.Check in
/-- `r_g = (1 + b₀(1 + g))(1 + b₁(1 + g²))` in `fp[21]`, the selector of the dispatch on
`log(r_g)` over four arms: `g^e` with `e < 4`. -/
theorem r_g_bound : selBound (bookOf selTabs) selFuel 21 = some 4 := by decide +kernel

open LeanVM.Guest.Check in
set_option maxRecDepth 100000 in
/-- `verify_keccak`'s three selector bounds in one kernel evaluation, which files its book once. -/
private theorem rem_g_bounds :
    selBound (bookOf verifyKeccak) selFuel 52 = some 8 ∧
      selBound (bookOf verifyKeccak) selFuel 45 = some 2 ∧
      selBound (bookOf verifyKeccak) selFuel 44 = none := by
  decide +kernel

open LeanVM.Guest.Check in
/-- `rem_g = (1 + b₀(1 + g))(1 + b₁(1 + g²))(1 + b₂(1 + g⁴))` in `fp[52]`, the remainder of a
layer's rounds that `verify_keccak` passes to `keccak_layer`: `g^e` with `e < 8`. -/
theorem rem_g_bound : selBound (bookOf verifyKeccak) selFuel 52 = some 8 := rem_g_bounds.1

open LeanVM.Guest.Check in
/-- Its first factor `1 + b₀(1 + g)` in `fp[45]`: `g^e` with `e < 2`. -/
theorem rem_g_factor_bound : selBound (bookOf verifyKeccak) selFuel 45 = some 2 := rem_g_bounds.2.1

open LeanVM.Guest.Check in
/-- A selector bound is only claimed of such a selector: `fp[44] = b₀·(1 + g)` is none. -/
theorem rem_g_scaled_none : selBound (bookOf verifyKeccak) selFuel 44 = none := rem_g_bounds.2.2

end LeanVMTests.Guest.Exec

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

def key : EthLib.Cryptography.Xmss.PublicKey := ⟨⟨0x1234, 0⟩, ⟨0x5678, 0⟩⟩

def message : HashSig.Message := BitVec.ofNat 256 0x9abc

def layerSignature (randomizer : Nat) : EthLib.Cryptography.Xmss.LayerSignature :=
  ⟨⟨randomizer.toUInt64, 0⟩, Vector.ofFn fun i ↦ ⟨i.val.toUInt64, 0⟩,
    Vector.ofFn fun i ↦ ⟨(100 + i.val).toUInt64, 0⟩⟩

def signature : EthLib.Cryptography.Xmss.Signature := ⟨0x10002, layerSignature 7, layerSignature 8⟩

def seed : Lanes4 := (fun b ↦ keccak256ToLanes ⟨b.toArray⟩) [1, 2, 3]

def leaf : NodeStatement := ⟨⟨[(key, message)], [], zeroDigest⟩, ⟨List.replicate 23 0, 5⟩⟩

def witness : NodeWitness := ⟨[], [((key, message), signature)], [], none, ⟨0, [], 0⟩⟩

def streams : Streams := honestStreams [] seed leaf witness

/- The streams, in the order of their first push, and their entry counts. -/
#guard streams.map (fun s ↦ (s.1, s.2.length)) ==
  [("meta", 1), ("fs_seed", 1), ("signers_split", 1), ("claims", 1), ("raw_index", 1),
    ("lx_index", 1), ("lx_windows", 1), ("lx_path", 32), ("randomizer", 2), ("lx_digits", 2),
    ("chain_starts", 116), ("leaf_defer", 1), ("da_pick", 1)]

def get (n : String) : List Entry := (streams.lookup n).getD []

#guard get "meta" == [[count 1, count 0, count 1, count 0, count 0, count 0, count 0, count 0]]
#guard get "fs_seed" == [digestCells seed]
#guard get "signers_split" == [[count 0, count 0, count 1]]
#guard get "claims" ==
  [claimCells (BitVec.ofNat 128 0x1234) (BitVec.ofNat 128 0x5678) message]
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
* The decoder reads the seed and the statement off `main`'s frame, by definition, and the witness
  off `main`'s valuation, the memory and the memory's frame map.
* The named form implies the existential one (`∃ w, NodeRelation …` at the input's digest).
* Why the existential one says little: the empty statement holds under any seed and any deferred
  value (`∃ w, NodeRelation …` of a statement with no claims, no children and the point at zero), so a digest
  of it exists for almost every public input.
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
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
    (decodeWith W L).seed = B1.Main.decSeed (valG L 1 (certOf 1)) := rfl

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).statement = B1.Main.decStmt (valG L 1 (certOf 1)) L.read := rfl

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).witness = W (valG L 1 (certOf 1)) L.read (Located.frameV L) := rfl

/-- A call's valuation in the frame map is the valuation of the call's frame. -/
example {κ : ℕ} (L : MemoryImage κ) (f : FnId) (args rets : List E) :
    Located.frameV L f args rets = frameVal L certOf f (addressOfIndex (Located.frameOf L f args
        rets)) :=
  rfl

/-! ## The named form implies the existential one -/

example (W : Val → Reader → FrameMap → NodeWitness) (h : SoundHyps W) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) :
    ∃ seed s, statementDigest seed s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode seed s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge_of h input t hv
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

/-! ## The existential one is nearly vacuous -/

/-- The statement with no claims and its deferred claim at the zero point, value `v`. -/
def emptyStatement (v : E) : NodeStatement :=
  ⟨⟨[], [], zeroDigest⟩, ⟨List.replicate 23 0, v⟩⟩

/-- A witness holds the empty statement, whatever the seed and the deferred value: its digest
ranges over a seed and a field element, so almost every public input is one's. -/
example (seed : Lanes4) (v : E) (hints : BatchingHints) :
    ∃ w, NodeRelation bytecode seed (emptyStatement v) w := by
  have hlog : Nat.log2 bytecode.length = 23 := by rw [bytecode_length, Nat.log2_two_pow]
  refine ⟨⟨[], [], [], none, hints⟩, ?_⟩
  unfold NodeRelation SignatureClaimsHeld DaDigestHeld ChildrenProven DeferredClaimBatched
  refine ⟨⟨by simp, by simp, by simp [emptyStatement], by simp [emptyStatement]⟩,
    by simp [emptyStatement], by simp, ?_⟩
  simp [emptyStatement, BytecodeClaim.HasZeroPoint, hlog]

end

-- tests/LeanVMTests/Guest/Logic.lean
section

/-!
# The program logic on a hand-built program

`tiny` lays out three functions the way the compiler does, in `2^5` slots:

```text
main   0  SET fp[3] = 1                     seven  7  SET fp[2] = 7
       1  SET fp[4] = g^7                          8  SET fp[3] = 1
       2  DEREF *(fp[2]·g^1) = fp   [Fp]           9  JUMP fp[3]: fp[0], fp[1]
       3  DEREF *(fp[2]·g^0) = g²pc [Pc]   loop  10  JUMP fp[2]: fp[0], fp[1]
       4  JUMP fp[3]: fp[4], fp[2]                11  DEREF *(fp[3]·g^0) = fp[0]
       5  SET fp[5] = g^31                        12  DEREF *(fp[3]·g^1) = fp[1]
       6  JUMP fp[3]: fp[5], fp[3]                13  SET fp[4] = g^10
                                                  14  SET fp[5] = 1
                                                  15  JUMP fp[5]: fp[4], fp[3]
```

`main` calls `seven` at the frame `fp[2]`, which sets its `fp[2]` to `7` and returns; `loop`
returns when `fp[2] ≠ 0` and otherwise tail calls itself at the frame `fp[3]`. Soundness:
`seven`'s contract, `main` through the call, and `loop`'s contract by strong induction. Completeness:
on a memory holding the cells an honest run writes, `main` reaches the final registers.
-/

namespace LeanVMTests.Guest.Logic

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

def mainFn : CompiledFunction :=
  ⟨"main", 0, 7, [[.set 3 1 0, .set 4 0x80 0, .deref 2 1 0 .fp, .deref 2 0 0 .pc,
    .jump 3 4 2, .set 5 0x80000000 0, .jump 3 5 3]]⟩

def sevenFn : CompiledFunction := ⟨"seven", 7, 3, [[.set 2 7 0, .set 3 1 0, .jump 3 0 1]]⟩

def loopFn : CompiledFunction :=
  ⟨"loop", 10, 6, [[.jump 2 0 1, .deref 3 0 0 .cell, .deref 3 1 1 .cell, .set 4 0x400 0,
    .set 5 1 0, .jump 5 4 3]]⟩

def fns : List CompiledFunction := [mainFn, sevenFn, loopFn]

def tiny : LeanIsaProgram := assemble fns 5 (by decide)

theorem fns_consecutive : consecutive 0 fns 16 = true := by decide

theorem tiny_fetch {f : CompiledFunction} (hf : f ∈ fns) (pc : ℕ) (ins : OffsetInstruction) (hlo :
    f.entryPc ≤ pc)
    (hhi : pc - f.entryPc < f.instructionCount) (hins : f.instructionAt (pc - f.entryPc) = ins) :
    tiny.fetch (addressOfIndex pc) = some ins.toLeanIsaInstruction :=
  assemble_fetch_of fns_consecutive (by decide) hf hhi (by omega) hins

theorem main_mem : mainFn ∈ fns := by simp [fns]
theorem seven_mem : sevenFn ∈ fns := by simp [fns]
theorem loop_mem : loopFn ∈ fns := by simp [fns]

/-- `fetch% f pc ins`: instruction `pc` of `tiny`, in function `f`, is `ins`. -/
macro "fetch% " mem:term:max pc:term:max ins:term:max : term =>
  `(tiny_fetch $mem $pc $ins (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem tiny_pc {pc : ℕ} (h : pc < 31) : pc < 2 ^ tiny.logSize - 1 := h

/-! ## Constants -/

theorem limb_imm_one : (OffsetInstruction.immediateWord 1 0).limb 0 = addressOfIndex 0 :=
    by decide +kernel
theorem imm_one_ne_zero : OffsetInstruction.immediateWord 1 0 ≠ 0 := by decide +kernel
theorem limb_imm_seven : (OffsetInstruction.immediateWord 0x80 0).limb 0 = addressOfIndex 7 :=
    by decide +kernel
theorem limb_imm_ten : (OffsetInstruction.immediateWord 0x400 0).limb 0 = addressOfIndex 10 :=
    by decide +kernel
theorem limb_imm_final : (OffsetInstruction.immediateWord 0x80000000 0).limb 0 = tiny.pcFinal :=
    by decide +kernel
theorem isInK_imm (k : ℕ) : IsInK (OffsetInstruction.immediateWord k 0) := by
  have : K.ofBits 0 = 0 := by decide
  simp [IsInK, OffsetInstruction.immediateWord, this]

section

variable {κ : ℕ} {L : MemoryImage κ}

/-! ## Soundness -/

/-- `seven` returns with `fp[2] = 7`. -/
theorem seven_spec :
    FunSpec tiny L 7 (fun _ ↦ True) (fun fp ↦ L.read (fp * addressOfIndex 2) = some
        (OffsetInstruction.immediateWord 7 0)) := by
  intro fp k _ h
  obtain ⟨k, rfl, h7, h⟩ := h.fallThrough (fetch% seven_mem 7 (.set 2 7 0))
      (tiny_pc (by decide)) rfl
  obtain ⟨k, rfl, h3, h⟩ := h.fallThrough (fetch% seven_mem 8 (.set 3 1 0))
      (tiny_pc (by decide)) rfl
  obtain ⟨k, rfl, r, hr, h⟩ := h.ret (fetch% seven_mem 9 (.jump 3 0 1))
      (tiny_pc (by decide)) h3 imm_one_ne_zero
  exact ⟨k, by omega, r, hr, h7, h⟩

/-- `main` calls `seven` at the frame `fp[2]`, whose `fp[2]` is then `7`. -/
theorem main_sound {k : ℕ} (h : Safe tiny L k ⟨addressOfIndex 0, 1⟩) :
    ∃ p, L.read (1 * addressOfIndex 2) = some p ∧ L.read (p.limb 0 * addressOfIndex 2) = some
        (OffsetInstruction.immediateWord 7 0) := by
  obtain ⟨k, rfl, h3, h⟩ := h.fallThrough (fetch% main_mem 0 (.set 3 1 0))
      (tiny_pc (by decide)) rfl
  obtain ⟨k, rfl, h4, h⟩ := h.fallThrough (fetch% main_mem 1 (.set 4 0x80 0))
      (tiny_pc (by decide)) rfl
  obtain ⟨k, rfl, ⟨p, _, hp, -, -, hfp⟩, h⟩ :=
    h.fallThrough (fetch% main_mem 2 (.deref 2 1 0 .fp)) (tiny_pc (by decide)) rfl
  obtain ⟨k, rfl, ⟨p', _, hp', -, -, hpc⟩, h⟩ :=
    h.fallThrough (fetch% main_mem 3 (.deref 2 0 0 .pc)) (tiny_pc (by decide)) rfl
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  obtain ⟨k, r, rfl, ⟨c, d, f, hc, hd, hf, -, -, -, rfl⟩, h⟩ :=
    h.jump (fetch% main_mem 4 (.jump 3 4 2)) (tiny_pc (by decide))
  obtain rfl : c = _ := Option.some.inj (hc.symm.trans h3)
  obtain rfl : d = _ := Option.some.inj (hd.symm.trans h4)
  obtain rfl : p = f := Option.some.inj (hp.symm.trans hf)
  rw [ite_eq_right imm_one_ne_zero, limb_imm_seven] at h
  rw [derefSource_pc] at hpc
  have hret := retRegs_of_ofK hpc hfp
  obtain ⟨_, _, h7, -⟩ := seven_spec.call trivial hret h
  exact ⟨p, hp, h7⟩

/-- A dispatch-shaped jump whose target comes from a precondition, not from the code before. -/
example {fp p : K} {k : ℕ} (h3 : L.read (fp * addressOfIndex 3) = some
    (OffsetInstruction.immediateWord 1 0))
    (h4 : L.read (fp * addressOfIndex 4) = some (ofK (addressOfIndex 7))) (h2 : L.read (fp *
        addressOfIndex 2) = some (ofK p))
    (h : Safe tiny L k ⟨addressOfIndex 4, fp⟩) : ∃ k', k = k' + 1 ∧ Safe tiny L k' ⟨addressOfIndex
        7, p⟩ :=
  h.jumpTo (fetch% main_mem 4 (.jump 3 4 2)) (tiny_pc (by decide)) h3 imm_one_ne_zero h4 h2

/-- `loop` returns from every frame, by strong induction through its tail call. -/
theorem loop_spec : FunSpec tiny L 10 (fun _ ↦ True) (fun _ ↦ True) := by
  refine funSpec_induction (ι := Unit) (entry := fun _ ↦ 10) (P := fun _ _ ↦ True)
    (Q := fun _ _ ↦ True) (fun n ih _ fp k hk _ h ↦ ?_) ()
  obtain ⟨k, r, rfl, ⟨c, d, f, hc, hd, hf, -, -, -, rfl⟩, h⟩ :=
    h.jump (fetch% loop_mem 10 (.jump 2 0 1)) (tiny_pc (by decide))
  by_cases hc0 : c = 0
  · rw [ite_eq_left hc0] at h
    obtain ⟨k, rfl, ⟨q, v0, hq, -, h0, hq0⟩, h⟩ :=
      h.fallThrough (fetch% loop_mem 11 (.deref 3 0 0 .cell)) (tiny_pc (by decide)) rfl
    obtain ⟨k, rfl, ⟨q', v1, hq', -, h1, hq1⟩, h⟩ :=
      h.fallThrough (fetch% loop_mem 12 (.deref 3 1 1 .cell)) (tiny_pc (by decide)) rfl
    obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
    obtain ⟨k, rfl, h4, h⟩ := h.fallThrough (fetch% loop_mem 13 (.set 4 0x400 0))
        (tiny_pc (by decide)) rfl
    obtain ⟨k, rfl, h5, h⟩ := h.fallThrough (fetch% loop_mem 14 (.set 5 1 0))
        (tiny_pc (by decide)) rfl
    obtain ⟨k, r, rfl, ⟨c, d, f, hc, hd, hf, -, -, -, rfl⟩, h⟩ :=
      h.jump (fetch% loop_mem 15 (.jump 5 4 3)) (tiny_pc (by decide))
    obtain rfl : c = _ := Option.some.inj (hc.symm.trans h5)
    obtain rfl : d = _ := Option.some.inj (hd.symm.trans h4)
    obtain rfl : q = f := Option.some.inj (hq.symm.trans hf)
    rw [ite_eq_right imm_one_ne_zero, limb_imm_ten] at h
    have hret : retRegs L (q.limb 0) = retRegs L fp := by
      simp only [retRegs, hq0, hq1, h0, h1, derefSource]
    obtain ⟨k', hk', r, hr, -, hs⟩ := (ih ()).tail (by omega) trivial hret h
    exact ⟨k', by omega, r, hr, trivial, hs⟩
  · rw [ite_eq_right hc0] at h
    exact ⟨k, by omega, _, retRegs_eq_some_iff.mpr ⟨d, f, hd, hf, rfl⟩, trivial, h⟩

/-! ## Completeness -/

/-- On a memory holding what an honest run writes (`main`'s frame `1`, `seven`'s frame `p`),
`main` reaches the final registers. -/
theorem main_complete {p : K} {w : E} (h0 : L.read (1 * addressOfIndex 0) = some w)
    (h2 : L.read (1 * addressOfIndex 2) = some (ofK p)) (h3 : L.read (1 * addressOfIndex 3) = some
        (OffsetInstruction.immediateWord 1 0))
    (h4 : L.read (1 * addressOfIndex 4) = some (OffsetInstruction.immediateWord 0x80 0))
    (h5 : L.read (1 * addressOfIndex 5) = some (OffsetInstruction.immediateWord 0x80000000 0))
    (hp0 : L.read (p * addressOfIndex 0) = some (ofK (addressOfIndex 5))) (hp1 : L.read (p *
        addressOfIndex 1) = some (ofK 1))
    (hp2 : L.read (p * addressOfIndex 2) = some (OffsetInstruction.immediateWord 7 0))
    (hp3 : L.read (p * addressOfIndex 3) = some (OffsetInstruction.immediateWord 1 0)) :
    Reach tiny L ⟨addressOfIndex 0, 1⟩ (Registers.final tiny) := by
  have hK : ∀ a : K, IsInK (ofK a) := fun a ↦ (isInK_iff _).mpr ⟨a, rfl⟩
  have hseven : Returns tiny L 7 p := by
    refine ⟨⟨addressOfIndex 5, 1⟩, retRegs_of_ofK hp0 hp1, ?_⟩
    refine (reach_fallThrough (fetch% seven_mem 7 (.set 2 7 0))
        (tiny_pc (by decide)) rfl hp2).trans ?_
    refine (reach_fallThrough (fetch% seven_mem 8 (.set 3 1 0))
        (tiny_pc (by decide)) rfl hp3).trans ?_
    exact reach_ret (fetch% seven_mem 9 (.jump 3 0 1))
        (tiny_pc (by decide)) hp3 (isInK_imm 1) imm_one_ne_zero hp0
      (hK _) hp1 (hK _) (retRegs_of_ofK hp0 hp1)
  refine (reach_fallThrough (fetch% main_mem 0 (.set 3 1 0))
      (tiny_pc (by decide)) rfl h3).trans ?_
  refine (reach_fallThrough (fetch% main_mem 1 (.set 4 0x80 0))
      (tiny_pc (by decide)) rfl h4).trans ?_
  refine (reach_fallThrough (fetch% main_mem 2 (.deref 2 1 0 .fp)) (tiny_pc (by decide)) rfl
    ⟨ofK p, w, h2, hK p, h0, by simpa [derefSource] using hp1⟩).trans ?_
  refine (reach_fallThrough (fetch% main_mem 3 (.deref 2 0 0 .pc)) (tiny_pc (by decide)) rfl
    ⟨ofK p, w, h2, hK p, h0, by simpa [derefSource_pc] using hp0⟩).trans ?_
  refine (reach_jump (fetch% main_mem 4 (.jump 3 4 2)) (tiny_pc (by decide))
    ⟨_, _, _, h3, h4, h2, isInK_imm 1, isInK_imm _, hK p, rfl⟩).trans ?_
  have hpl : (ofK p).limb 0 = p := by simp
  rw [ite_eq_right imm_one_ne_zero, limb_imm_seven, hpl]
  refine (hseven.reach (retRegs_of_ofK hp0 hp1)).trans ?_
  refine (reach_fallThrough (fetch% main_mem 5 (.set 5 0x80000000 0))
      (tiny_pc (by decide)) rfl h5).trans ?_
  refine (reach_jump (fetch% main_mem 6 (.jump 3 5 3)) (tiny_pc (by decide))
    ⟨_, _, _, h3, h5, h3, isInK_imm 1, isInK_imm _, isInK_imm 1, rfl⟩).trans ?_
  rw [ite_eq_right imm_one_ne_zero, limb_imm_final, limb_imm_one, addressOfIndex, pow_zero]
  exact Reach.refl _

end

end LeanVMTests.Guest.Logic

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

open LeanVM.Guest.Core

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

open LeanVM.Guest.Core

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1.Sig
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

-- tests/LeanVMTests/Guest/Vc.lean
section

/-!
# The `vc` tactic's conditions

A function with every kind of statement and of atom, and the condition `vc` gives it, matched up
to reducible unfolding: a read of a defined value its word, a value an equation defines (a
constant, a copy, a product, the product a range check names, the inverse an assertion pins, a
`KECCAK`'s two written cells) substituted, a branch that falls through to the rest of its block
and a `match` split; and the same condition, `Expr.equal` to it, computed in chunks of one
statement, cut in the branches and the arms. Cut at every statement, a let-bound argument, tail of
the body or type, and a rule whose proof needs a let-variable's value, give the expected condition;
and cuts that would tell apart two terms of one word (so `vc` computes without generalizing) give
the same condition as no cuts. Under `keccak_cells_all_fn`, chained thirteen-cell `KECCAK`s keep
their written cells as words, each `KECCAK` one equation.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

namespace LeanVMTests.Guest.Vc

/-- Calls the functions `1`, `2` (a `callIf`) and `3`, `4` (a `dispatch`'s arms). -/
noncomputable def body : List Stmt := [
  .atom (.load (.n 2) (.n 0) 0),
  .atom (.const (.n 3) (word 1 0)),
  .atom (.copy (.n 4) (.n 2)),
  .atom (.assertEq (.n 4) (.n 1)),
  .call 1 [.n 2, .n 1] [.n 5],
  .atom (.hint (.inverse (.n 5) (.n 6))),
  .atom (.assertNe (.n 5) (.n 6) (.n 7)),
  .atom (.rangeCheck (.n 2) (.n 6) (.n 8) (.n 9) (.n 10)),
  .atom (.assertInK (.n 2) (.n 3)),
  .atom (.frameAddr (.n 11) [.n 2, .n 5]),
  .atom (.touch (.n 12) (.n 11)),
  .atom (.keccak [.n 2, .n 3, .n 2, .n 3, .n 2, .n 3, .n 2, .n 3, .n 2, .n 3, .n 2, .n 3, .n 1]
    [.n 13, .n 14] false false),
  .callIf (.n 13) 2 [.n 2],
  .dispatch (.n 14) [3, 4] [.n 2] [.n 15],
  .ite (.n 5) [.atom (.const (.n 16) 0)] [.atom (.mul (.n 16) (.n 5) (.n 6))],
  .match_ (.n 2) [[.ret [.n 16]], [.atom (.add (.n 17) (.n 16) (.n 1)), .ret [.n 17, .n 15]]]]

example (C : CallRel) (rd : Reader) (p a : E) (rets : List E) :
    Fn.Sem C rd ⟨0, [.n 0, .n 1], body⟩ [p, a] rets ↔
      ∃ x2, LoadHolds rd p 0 x2 ∧ x2 + a = 0 ∧ ∃ x5, C 1 [x2, a] [x5] ∧ ∃ x6, x5 * x6 = 1 ∧
        ∃ x8, LoadHolds rd x2 0 x8 ∧ ∃ x9, LoadHolds rd x6 0 x9 ∧ IsInK x2 ∧ IsInK (word 1 0) ∧
          ∃ x11, IsInK x11 ∧
            (∀ k < 2, ∀ w, rd (x11.limb 0 * addressOfIndex k) = some w → w = [x2, x5].getD k 0) ∧
            ∃ x12, LoadHolds rd x11 0 x12 ∧
              let S := keccakF (stateOfCells (cells13 [x2, word 1 0, x2, word 1 0, x2,
                word 1 0, x2, word 1 0, x2, word 1 0, x2, word 1 0, a]) false)
              IsInK (cellsOfState S false 0) ∧ (cellsOfState S false 0 ≠ 0 → C 2 [x2] []) ∧
              ∃ x15, (∃ j, cellsOfState S false 1 = ofK (addressOfIndex j) ∧
                  ∃ (_ : j < 2), C [3, 4][j] [x2] [x15]) ∧ IsInK x5 ∧
                (x5 = 0 → x2 = ofK (addressOfIndex 0) ∧ [0] = rets ∨
                  x2 = ofK (addressOfIndex 1) ∧ [0 + a, x15] = rets) ∧
                (x5 ≠ 0 → x2 = ofK (addressOfIndex 0) ∧ [x5 * x6] = rets ∨
                  x2 = ofK (addressOfIndex 1) ∧ [x5 * x6 + a, x15] = rets) := by
  vc
  with_reducible exact Iff.rfl

open Lean Meta Elab Tactic in
/-- Closes `P ↔ P'`, `P'` `Expr.equal` to `P` but for `rets'` in place of `rets`. -/
elab "same_cond" : tactic => withMainContext do
  let some (l, r) := (← getMainTarget).iff? | throwError "not an iff"
  unless l.equal (r.replaceFVar (← getFVarFromUserName `rets') (← getFVarFromUserName `rets)) do
    throwError "the chunked condition differs"
  evalTactic (← `(tactic| (subst_vars; exact Iff.rfl)))

example (C : CallRel) (rd : Reader) (p a : E) (rets rets' : List E) (h : rets = rets') :
    Fn.Sem C rd ⟨0, [.n 0, .n 1], body⟩ [p, a] rets ↔
      Fn.Sem C rd ⟨0, [.n 0, .n 1], body⟩ [p, a] rets' := by
  set_option vc.chunkSize 1 in vc
  vc
  same_cond

noncomputable def chain : List Stmt := [.atom (.mul (.n 2) (.n 0) (.n 1)),
  .atom (.add (.n 3) (.n 2) (.n 1)), .atom (.add (.n 4) (.n 3) (.n 1)), .ret [.n 4]]

example (C : CallRel) (rd : Reader) (p a : E) (rets : List E) :
    let q := p * a
    Fn.Sem C rd ⟨0, [.n 0, .n 1], chain⟩ [q, a] rets ↔ [q * a + a + a] = rets := by
  intro q
  set_option vc.chunkSize 1 in vc
  with_reducible exact Iff.rfl

example (C : CallRel) (rd : Reader) (p a : E) (rets : List E) :
    let tl : List Stmt := [.atom (.add (.n 4) (.n 3) (.n 1)), .ret [.n 4]]
    Fn.Sem C rd ⟨0, [.n 0, .n 1], .atom (.mul (.n 2) (.n 0) (.n 1)) ::
      .atom (.add (.n 3) (.n 2) (.n 1)) :: tl⟩ [p, a] rets ↔ [p * a + a + a] = rets := by
  intro tl
  set_option vc.chunkSize 1 in vc
  with_reducible exact Iff.rfl

example (C : CallRel) (rd : Reader) (a : E) (rets : List E) :
    let T := E
    ∀ x : T, Fn.Sem C rd ⟨0, [.n 0, .n 1], chain⟩ [x, a] rets ↔ [x * a + a + a] = rets := by
  intro T x
  set_option vc.chunkSize 1 in vc
  with_reducible exact Iff.rfl

example (C : CallRel) (rd : Reader) (p : E) (rets : List E) :
    let z : E := 0
    Fn.Sem C rd ⟨0, [.n 0, .n 1], [.atom (.mul (.n 2) (.n 0) (.n 1)),
      .atom (.mul (.n 3) (.n 0) (.n 1)), .ret [.n 3]]⟩ [p, z] rets ↔ [0] = rets := by
  intro z
  set_option vc.chunkSize 1 in vc [show p * z = 0 from mul_zero p]
  with_reducible exact Iff.rfl

noncomputable def twice : List Stmt := [.atom (.mul (.n 2) (.n 0) (.n 1)),
  .atom (.mul (.n 3) (.n 0) (.n 1)), .atom (.add (.n 4) (.n 2) (.n 3)), .ret [.n 4]]

/-- trace: [vc] cuts tell apart two terms of one word: computing without generalizing -/
#guard_msgs in
example (C : CallRel) (rd : Reader) (p a : E) (rets rets' : List E) (h : rets = rets') :
    Fn.Sem C rd ⟨0, [.n 0, .n 1], twice⟩ [p, a] rets ↔
      Fn.Sem C rd ⟨0, [.n 0, .n 1], twice⟩ [p, a] rets' := by
  set_option trace.vc true in set_option vc.chunkSize 1 in vc
  vc
  same_cond

noncomputable def sponge : List Stmt := [
  .atom (.keccak [.n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0, .n 0]
    [.n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10, .n 11, .n 12, .n 13] false true),
  .atom (.add (.n 14) (.n 1) (.n 0)),
  .atom (.keccak [.n 14, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10, .n 11, .n 12, .n 13]
    [.n 15, .n 16, .n 17, .n 18, .n 19, .n 20, .n 21, .n 22, .n 23, .n 24, .n 25, .n 26, .n 27]
    true false),
  .ret [.n 15]]

example (C : CallRel) (rd : Reader) (p : E) (rets : List E) :
    Fn.Sem C rd ⟨0, [.n 0], sponge⟩ [p] rets ↔
      ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13,
        cells13 [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] =
          cellsOfState (keccakF (stateOfCells (cells13 [p, p, p, p, p, p, p, p, p, p, p, p, p])
            false)) true ∧
        ∃ x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27,
          cells13 [x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27] =
            cellsOfState (keccakF (stateOfCells
              (cells13 [x1 + p, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13]) true)) false ∧
          [x15] = rets := by
  vc [-keccak_cells_all, keccak_cells_all_fn]
  with_reducible exact Iff.rfl

end LeanVMTests.Guest.Vc

end
