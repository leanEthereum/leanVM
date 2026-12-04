import Zkvm.Prover.Advice
import Guest.Data.Advice
import Guest.Statement.Data.AdviceHints
import Guest.Mode.Hints
import Guest.Batch.Children
import Guest.Batch.Rpm
import Guest.Bytecode
import Guest.Data.Names
import Guest.Mode.JumpTables
import Guest.EndFinal
import Guest.EndRpm
import Guest.Facts.BytecodeShape
import Guest.Exec
import Guest.Check
import Guest.Hints
import Guest.AcceptableChild
import Guest.Logic
import Guest.Packed.NatLit
import Guest.Packed.Lanes
import Guest.Functions.Merkle.CapLinks
import Guest.Functions.Sig.SpWotsRef
import Guest.Functions.Sig.SpWotsCompleteStmt
import Guest.VcTactic
import Guest.Renumber
import Guest.Emit.Check
import Guest.Value.Pigeonhole
import Guest.Value.Keccak
import Guest.Core
import Guest.Batch.Def
import Guest.Value.Tower
import Guest.Data.Functions
import Guest.Code
import Guest.Data.Source
import GuestTests.Manifest
import GuestTests.Programs
import Guest.Expand
import Guest.Interp

-- tests/GuestTests/AdviceData.lean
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

-- tests/GuestTests/Batch.lean
section

/-!
# Tests: the batching's soundness

* `rounds_sound`, `batch_sound`, `children_sound`, `runProof_batchAny`, `batch_rom`,
  `batch_rom_bits`, and in the random-permutation model `batch_rpm`, `batch_rpm_bits` and the
  transfer they use, `Snark.Rpm.detRun_le_rom`, rest on Lean's three standard axioms.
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Common
  Common.Parameters Common.Transcript
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Common.KeccakHash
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

/-- info: 'Snark.Rpm.detRun_le_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Rpm.detRun_le_rom

/-- The seeding, deployed, is `batchSeed`; no hash answer is carried by a later step. -/
example : Id.run (batchSeedOf.run keccak256 keccakF1600) = LeanVM.Guest.Batch.batchSeed ∧
    batchSeeds.offs = [] :=
  ⟨batchSeedOf_run, rfl⟩

/-- The count is a whole rate: `g^n`, then three zeros. -/
example (n : ℕ) : childCountCells n = [Iop.gpow n, 0, 0, 0] ∧ (childCountCells n).length = rateScalars :=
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

-- tests/GuestTests/Bytecode.lean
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest Common.Parameters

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
schemes it imports (`LeanVM`, `LeanXmss`, `Sphincs`, `LeanDa`).

* **Classical constructs.** No definition `decode` unfolds to mentions `Classical.choose`,
  `Classical.epsilon`, `Exists.choose`, `Classical.indefiniteDescription`,
  `Classical.propDecidable`, `Classical.choice` or `Nat.find`. In particular it reaches neither
  `Semantics.addressIndex?` (the address index by `Classical.choose`, the specification's), nor
  `MemoryImage.read` or `LeanIsaProgram.fetch`, which use it: the memory and the bytecode are read
  through the sorted tables of their addresses (`Located.readTable`, `Extraction.Fast.gLogTable`),
  and the function level's exponent of a power of `g` by a search (`Functions.Main.indexSearch`).
* **Positive controls.** The traversal reaches the replay through the extractor's address tables
  (`Located.statesTable`, `Extraction.Fast.stepTable`, the machine's step `Semantics.executeWith`),
  the entries' table (`Located.entryTable`), the decided precondition `Located.preTest`, and
  the function level's child proof `VerifySub.piOfW`, not the replay through the hash-map index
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
  let t := n.toString
  suffixes.any fun s ↦ t.endsWith s

/-- The definitions reachable from `root` through values, following `followed`, and the pairs
(definition, constant) for every constant a visited definition's value mentions that `bad`
flags. `bad` is asked once per constant (`clean` holds those it passed). -/
def traverse (root : Name) (bad : Name → Bool) : MetaM (NameSet × Array (Name × Name)) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut clean : NameSet := {}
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
      if !clean.contains c then
        if bad c then
          hits := hits.push (n, c)
          continue
        clean := clean.insert c
      if followed.any (·.isPrefixOf c) && !seen.contains c then todo := todo.push c
  return (seen, hits)

/-- The classical constructs that could pick a witness. -/
def classical : NameSet :=
  [``Classical.choose, ``Classical.epsilon, ``Exists.choose, ``Classical.indefiniteDescription,
    ``Classical.propDecidable, ``Classical.choice, ``Nat.find].foldl NameSet.insert {}

/-- The hits, sorted, as a string. -/
def showHits (hits : Array (Name × Name)) : String :=
  toString ((hits.map fun p ↦ s!"{p.1} uses {p.2}").qsort (· < ·)).toList

/-- The suffixes of the verifiers `decode` must not reach: the schemes', the deferring verifier,
the DA opening and the batching. -/
def forbidden : List String := ["xmssVerify", "sphincsVerify", "LeanXmss.verify", "Sphincs.verify",
  "verifyDeferred", "verifyDeferredWith", "Verifier.verify", "verifyWith",
  "MatrixWitness.Opens", "Batch.batch", "Batch.batchWith"]

/-- The classical readers `decode` must not reach: the address index by `Classical.choose`, the
memory's and the bytecode's readers through it, and the frames decided classically. -/
def reads : List Name := [``LeanVM.Semantics.addressIndex?, ``LeanVM.Semantics.MemoryImage.read,
  ``LeanVM.Semantics.LeanIsaProgram.fetch, ``LeanVM.Guest.Located.frameOf]

/-! ## Classical constructs, positive controls, no verifier

One traversal from `decode`, stopping at what any of the three checks flags: where none flags a
constant, it is the traversal each check would make alone. Its hits, split by check: the classical
constructs, the readers by `Classical.choose`, the positive controls on what it reaches, and the
verifiers. -/

/--
info: []
---
info: []
---
info: statesTable: true, stepTable: true, executeWith: true, entryTable: true, preTest: true, piOfW: true, powIndex: false, statesIn: false
---
info: []
-/
#guard_msgs in
run_meta do
  let (seen, hits) ← traverse ``LeanVM.Guest.End.decode fun c ↦
    classical.contains c || reads.contains c || endsWithAny c forbidden
  logInfo (showHits (hits.filter fun p ↦ classical.contains p.2))
  logInfo (showHits (hits.filter fun p ↦ reads.contains p.2))
  logInfo s!"statesTable: {seen.contains ``LeanVM.Guest.Located.statesTable}, stepTable: {seen.contains ``LeanVM.Extraction.Fast.stepTable}, executeWith: {seen.contains ``LeanVM.Semantics.executeWith}, entryTable: {seen.contains ``LeanVM.Guest.Located.entryTable}, preTest: {seen.contains ``LeanVM.Guest.Located.preTest}, piOfW: {seen.contains ``LeanVM.Guest.Functions.VerifySub.piOfW}, powIndex: {seen.contains ``LeanVM.Extraction.powIndex}, statesIn: {seen.contains ``LeanVM.Guest.Located.statesIn}"
  logInfo (showHits (hits.filter fun p ↦ endsWithAny p.2 forbidden))

/-! ## A traversal that flags a choice -/

/-- info: [LeanVM.Semantics.addressIndex? uses Classical.choose] -/
#guard_msgs in
run_meta do
  let (_, hits) ← traverse ``LeanVM.Semantics.addressIndex? classical.contains
  logInfo (showHits hits)

end

-- tests/GuestTests/End.lean
section

/-!
# Tests: the end theorems' axioms

The guest's soundness theorems for the deployed bytecode (`Guest.EndFinal`, and in the
random-permutation model `Guest.EndRpm`) and the pieces
they rest on, the bytecode level from the kernel-checked certificates (`Guest.EndSound`) and the function level's
statements, rest on Lean's three standard axioms only.
-/

open LeanVM LeanVM.Guest LeanVM.Guest.End LeanVM.Node LeanVM.Semantics

/-- info: 'LeanVM.Guest.End.expTablesSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.expTablesSound

/-- info: 'LeanVM.Guest.End.vsKnown_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.vsKnown_proved

/-- info: 'LeanVM.Guest.End.bytecodeSoundL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.bytecodeSoundL

/-- info: 'LeanVM.Guest.Functions.VerifySub.verify_sub_sound_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Functions.VerifySub.verify_sub_sound_w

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
    (decode L).iv = Functions.Main.decIv (Check.valG L 1 (certOf 1)) := by rw [decode_eq hκ]

example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).statement = Functions.Main.decStmt (Check.valG L 1 (certOf 1)) L.read := by
  rw [decode_eq hκ]

/-- The decoder's witness: `main`'s, each callee's read off the frame the replayed run entered it
at, each child's proof by `VerifySub.vsPiOf`. -/
example {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    (decode L).witness = Functions.Main.decWitV (Check.valG L 1 (certOf 1)) L.read (Located.replayFrameV L)
      Functions.VerifySub.vsPiOf := by
  rw [decode_eq hκ]

end

-- tests/GuestTests/Exec.lean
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec Common.Parameters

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

open LeanVM.Guest.Check in
/-- `foldl addFact` for the kernel: each book forced (`Trie.seq`) before the next atom is filed,
so that no chain of unevaluated books builds up. -/
noncomputable def fileAll (as : List Exec.Atom) : Book → Book :=
  List.rec (motive := fun _ ↦ Book → Book) id (fun a _ r B ↦ (addFact B a).seq r) as

open LeanVM.Guest.Check in
theorem fileAll_eq (as : List Exec.Atom) (B : Book) : fileAll as B = as.foldl addFact B := by
  induction as generalizing B with
  | nil => rfl
  | cons a as ih => exact (Trie.seq_eq _ _).trans (ih _)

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
/-- `verify_keccak`'s three selector bounds in one kernel evaluation, which files its book once,
by `fileAll`. -/
private theorem rem_g_bounds :
    selBound (bookOf verifyKeccak) selFuel 52 = some 8 ∧
      selBound (bookOf verifyKeccak) selFuel 45 = some 2 ∧
      selBound (bookOf verifyKeccak) selFuel 44 = none := by
  rw [bookOf, ← fileAll_eq]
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

-- tests/GuestTests/Hints.lean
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

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest Common
  Common.KeccakHash
open LeanVM.Guest.Hints LeanVM.Guest.Coverage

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

-- tests/GuestTests/Knowledge.lean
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

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
  Common.Parameters
open LeanVM.Guest.End LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Functions
  Common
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
    (decodeWith W L).iv = Functions.Main.decIv (valG L 1 (certOf 1)) := rfl

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).statement = Functions.Main.decStmt (valG L 1 (certOf 1)) L.read := rfl

example (W : Val → Reader → FrameMap → NodeWitness) {κ : ℕ} (L : MemoryImage κ) :
    (decodeWith W L).witness = W (valG L 1 (certOf 1)) L.read (Located.frameV L) := rfl

/-- A call's valuation in the frame map is the valuation of the call's frame. -/
example {κ : ℕ} (L : MemoryImage κ) (f : FnId) (args rets : List E) :
    Located.frameV L f args rets = frameVal L certOf f (addressOfIndex (Located.frameOf L f args
        rets)) :=
  rfl

/-! ## The named form implies the existential one -/

example (W : Val → Reader → FrameMap → NodeWitness) (h : SoundHyps W) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t)
    (hl : LeanVM.WithinLimits t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge_of h input t hv hl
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

-- tests/GuestTests/Logic.lean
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest Common.Parameters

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

-- tests/GuestTests/Packed.lean
section

/-!
# Packed vectors

`nat_hex%` against Lean's numerals, and lane vectors evaluated by the kernel.
-/

namespace LeanVMTests.Guest.Packed

open LeanVM.Guest.Packed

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
example : lanesEq 4 [0xc, 0x3, 0xa, 0x9] 0x9a3c = true := by decide +kernel
example : lanesEq 4 [0xc, 0x3] 0x9a3c = false := by decide +kernel

end LeanVMTests.Guest.Packed

end

-- tests/GuestTests/RefLink.lean
section

/-!
# The link check rejects

`Linked` (`Guest.Ref.Link`) is `false` on a core function and a reference function that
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

open LeanVM.Guest LeanVM.Guest.Functions LeanVM.Guest.Ref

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Functions.Sig Common.Parameters
open LeanVM.Protocol.Verifier Iop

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

-- tests/GuestTests/Vc.lean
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core Common Common.Parameters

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
              let S := keccakF1600 (stateOfCells (cells13 [x2, word 1 0, x2, word 1 0, x2,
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
          cellsOfState (keccakF1600 (stateOfCells (cells13 [p, p, p, p, p, p, p, p, p, p, p, p, p])
            false)) true ∧
        ∃ x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27,
          cells13 [x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27] =
            cellsOfState (keccakF1600 (stateOfCells
              (cells13 [x1 + p, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13]) true)) false ∧
          [x15] = rets := by
  vc [-keccak_cells_all, keccak_cells_all_fn]
  with_reducible exact Iff.rfl

end LeanVMTests.Guest.Vc

end

-- tests/GuestTests/Emit/Toy.lean
section

/-!
# Tests: the emitter on small functions

`emitOk` and `freshOk` decided by the kernel on a straight-line function returning a copy (the
`MUL` matched up to its operands' order, a wrong cell rejected) and on an `ite` whose target is
resolved through the powers of `g` (`PowTree`) and checked at the join.
-/
open LeanVM.Guest LeanVM.Guest.Emit LeanVM.Guest.Core LeanVM.Semantics

noncomputable def toyFn : Fn := ⟨0, [], [.atom (.const ⟨[], 0, 1⟩ 0), .ret [⟨[], 0, 1⟩]]⟩
noncomputable def toyA : Choices := ⟨[2, 3], [{}, { pre := [.const 4 1 0], cells := [4] }], 5, 0⟩
noncomputable def toyX : Ctx := { entry := 100, main := false, pows := .leaf, entries := [], halt := 0, tblBase := 0 }
def toyCode : List OffsetInstruction := [.set 3 0 0, .set 4 1 0, .mul 4 3 2, .jump 4 0 1]

example : emitOk toyX toyFn toyA toyCode = true := by decide +kernel
example : freshOk toyX toyFn toyA = true := by decide +kernel
example : emitOk toyX toyFn toyA [.set 3 0 0, .set 4 1 0, .mul 3 4 5, .jump 4 0 1] = false := by decide +kernel

noncomputable def iteFn : Fn := ⟨0, [⟨[], 0, 0⟩], [.ite ⟨[], 0, 0⟩ [.atom (.const ⟨[], 0, 1⟩ 0)] [], .ret []]⟩
noncomputable def iteA : Choices :=
  ⟨[2, 3], [{ pre := [.const 4 1 0, .selfFp 5 6], cells := [7, 6], tgts := [6] }, {}, { cells := [4] }], 8, 0⟩
noncomputable def iteX : Ctx :=
  { entry := 100, main := false, pows := .node 7 106 .leaf .leaf, entries := [], halt := 0, tblBase := 0 }
def iteCode : List OffsetInstruction :=
  [.set 4 1 0, .deref 5 0 0 .fp, .deref 5 0 6 .cell, .set 7 7 0, .jump 2 7 6, .set 3 0 0, .jump 4 0 1]
example : emitOk iteX iteFn iteA iteCode = true := by decide +kernel
example : freshOk iteX iteFn iteA = true := by decide +kernel

end

-- tests/GuestTests/Value/Bits.lean
section

/-!
# Tests: bits, logs and orders

Compiled checks (`#guard`) of `Guest.Value.Bits` and `Pigeonhole`: bit reconstructions
over the coordinate basis and in the exponent, `verify_log2_ceil`'s bounds on the honest log and
on its neighbours, a certified sorted order; then the axioms of the main lemmas.
-/

namespace LeanVMTests.Guest.Value

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop LeanVM.Guest.Value Common.Parameters

/-! ## Bits -/

#guard bitsVal (Nat.testBit 0b1011) 4 = 11
#guard (∑ i ∈ Finset.range 4, bitE (Nat.testBit 11 i) * coordBasis i) = eOfNat 11
#guard (∑ i ∈ Finset.range 4, bitE (Nat.testBit 11 i) * coordBasis (62 + i)) =
  eOfNat128 (2 ^ 62 * 11)
#guard (∏ j ∈ Finset.range 4, (1 + bitE (Nat.testBit 11 j) * (gen ^ 2 ^ j + 1))) = gen ^ 11
-- Without booleanity the bits are not unique: `x·e_0 = e_1`, and `x` fails `b·b = b`.
#guard eOfNat 2 * coordBasis 0 + 0 * coordBasis 1 = 0 * coordBasis 0 + 1 * coordBasis 1
#guard eOfNat 2 * eOfNat 2 ≠ eOfNat 2

/-! ## `verify_log2_ceil` -/

example : max 0 (log2Ceil 5) = 3 ∧ max 4 (log2Ceil 5) = 4 ∧ log2Ceil 8 = 3 ∧ log2Ceil 0 = 0 := by
  decide
-- For `W = 5` the guest's product `(E(W mod 2^L) + E(W))·(E(W) + E(2^L))` vanishes at `L = 3`
-- and not at `L = 2`: so `L = 3` passes the upper bound and the minimality (at
-- `L - 1 = 2`), `L = 2` fails the upper bound, and `L = 4` fails the minimality (at `L - 1 = 3`).
#guard (eOfNat (5 % 2 ^ 3) + eOfNat 5) * (eOfNat 5 + eOfNat (2 ^ 3)) = 0
#guard (eOfNat (5 % 2 ^ 2) + eOfNat 5) * (eOfNat 5 + eOfNat (2 ^ 2)) ≠ 0

/-! ## Sorted orders -/

/-- Four blocks' sizes. -/
def sizes : ℕ → ℕ := fun i ↦ [3, 5, 5, 2].getD i 0

#guard (List.range 4).mergeSort (stackLe sizes) = [1, 2, 0, 3]

example : [1, 2, 0, 3] = (List.range 4).mergeSort (stackLe sizes) :=
  eq_mergeSort_of_adjacent sizes (by decide) fun i h ↦ by
    have hi : i < 3 := by simp at h; omega
    interval_cases i <;> simp [sizes]

/-! ## Axioms -/

/-- info: 'LeanVM.Guest.Value.bits_of_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bits_of_reconstruct

/-- info: 'LeanVM.Guest.Value.g_power_of_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_power_of_word_spec

/-- info: 'LeanVM.Guest.Value.verify_log2_ceil_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_log2_ceil_sound

/-- info: 'LeanVM.Guest.Value.cover_of_writeOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cover_of_writeOnce

end LeanVMTests.Guest.Value

end

-- tests/GuestTests/Value/Keccak.lean
section

/-!
# Tests: the Keccak library

* The natural-number evaluator (`KeccakEval`) against the Spec's compiled `keccakF1600` and
  `keccak256`, and Keccak-256 of the empty string against its published value.
* **The theorems' hypotheses are the compiler's chain.** `chain` runs the `KECCAK`s exactly as
  `keccak_chain` and `keccak_final` describe them (block `k` reading the previous output plus the
  padded cells from `17k / 2`, in the layouts `inLayout k` and `outLayout B k`) on messages of
  every shape the guest hashes: lengths `0`, `48`, `64`, `80`, `128` (one block), `136`, `272`,
  `292` (`SP_ENCODING_BYTES`, ending four bytes into a cell), `1088` (a claim group, whole
  blocks) and `2000`; its digest cells are `digestHalves (keccak256 message)`. A nonzero byte
  past `len` in the last cell breaks it (the hypothesis `hz` is needed).
* `padCells_bytes` on the same shapes; the `state=` continuation after a whole-block prefix.
* The duplex step against the Spec's `duplex`, and a scalar's cells.
* **Templates for the function level**: `keccak_one` on a lowered `keccak(a, b, out)` and `keccak_duplex` on a
  lowered `fs_pack` + `fs_perm`, the atoms' cells given as `cells13` lists, discharged by `simp`.
* The axioms of the main theorems.
-/

namespace LeanVMTests.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Guest.Value.KeccakEval LeanVM.Guest.Value.Keccak LeanVM.Guest.Value

/-! ## The evaluator -/

/-- A state with every lane different. -/
def s1 : KeccakState := Vector.ofFn fun i ↦ (i.val * 0x9E3779B97F4A7C15 + 7).toUInt64

#guard keccakFN (toNats s1) = toNats (keccakF1600 s1)
#guard keccakFN (toNats zeroState) = toNats keccakFZero

/-- `n` message bytes. -/
def bytes (n : ℕ) : List UInt8 := (List.range n).map fun i ↦ (i * 37 + 11).toUInt8

#guard [0, 1, 135, 136, 137, 271, 272, 500].all fun n ↦
  keccak256N ((bytes n).map UInt8.toNat) = (keccak256 (bytes n)).toList.map UInt64.toNat
-- Keccak-256 of the empty string,
-- `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`.
#guard (keccak256 []).toList =
  [4333579421379646149, 13836122230913597074, 4262519377828905189, 8116759062988257915]

/-! ## The compiler's chain -/

/-- One `KECCAK`: the cells `KeccakCellsRelation` makes it write (cells as lists, computed once). -/
def perm (I : List E) (inOdd outOdd : Bool) : List E :=
  List.ofFn (cellsOfState (keccakF1600 (stateOfCells (fun c ↦ I.getD c 0) inOdd)) outOdd)

/-- `emit_keccak_message` over the cells `P`, `B` blocks from the cells `st0`: block `k` reads the
previous output plus the cells from `17k / 2`, the capacity unchanged. -/
def chain (P : List E) (st0 : List E) (B : ℕ) : List E :=
  (List.range B).foldl (fun O k ↦
    perm (List.ofFn fun c : Fin 13 ↦
      if c.val < 9 then O.getD c 0 + P.getD (17 * k / 2 + c) 0 else O.getD c 0) (inLayout k)
      (outLayout B k)) st0

/-- The zero cells. -/
def zeroCells : List E := List.replicate 13 0

/-- Canonical message cells whose bytes reach `len` and are zero past it. -/
def msgCells (len : ℕ) : List E :=
  (List.range ((len + 15) / 16)).map fun i ↦
    let full := E.ofLimbs (K.ofBits (i * 0x0123456789abcdef + 1)) (K.ofBits (i * 77 + 5))
    if 16 * (i + 1) ≤ len then full
    else
      -- the last cell: its first `len % 16` bytes only
      let r := len % 16
      if r ≤ 8 then E.ofLimbs (K.ofBits ((i + 0xdeadbeef) % 2 ^ (8 * r))) 0
      else E.ofLimbs (K.ofBits (i + 0xdeadbeef)) (K.ofBits ((i + 3) % 2 ^ (8 * (r - 8))))

/-- The message's bytes. -/
def msg (len : ℕ) : List UInt8 := (cellsBytes (msgCells len)).take len

/-- The lengths the guest hashes. -/
def lens : List ℕ := [0, 48, 64, 80, 128, 136, 272, 292, 1088, 2000]

-- The bytes past `len` are zero, and `len` fits.
#guard lens.all fun len ↦ (cellsBytes (msgCells len)).drop len |>.all (· = 0)
-- `padCells_bytes`.
#guard lens.all fun len ↦
  (cellsBytes (padCells (msgCells len) len)).take (rate * (len / rate + 1)) = padBytes (msg len)
-- `keccak_final_digest` with no prefix: the chain's digest cells are the hash.
#guard lens.all fun len ↦
  let O := chain (padCells (msgCells len) len) zeroCells (len / rate + 1)
  (O.getD 0 0, O.getD 1 0) = digestHalves (keccak256 (msg len))
-- And the chain's whole output is `keccak_final`'s state.
#guard lens.all fun len ↦
  chain (padCells (msgCells len) len) zeroCells (len / rate + 1) =
    List.ofFn (cellsOfState (absorbChunks (len / rate + 1) zeroState (padBytes (msg len))) false)
-- A nonzero byte past `len` in the last cell changes the digest.
#guard
  let cells := msgCells 292 ++ []
  let bad := cells.set 18 (cells.getD 18 0 + E.ofLimbs (K.ofBits (2 ^ 40)) 0)
  let O := chain (padCells bad 292) zeroCells 3
  (O.getD 0 0, O.getD 1 0) ≠ digestHalves (keccak256 (msg 292))

/-! ## `state=` after a whole-block prefix (`claim_list_digest`) -/

-- A claim group of `68` cells (`1088` bytes, eight blocks) absorbed with `final=0`, then the
-- rest with the default `final`: the digest of the concatenation.
#guard
  let pre := msgCells 1088
  let st := chain pre zeroCells 8
  let O := chain (padCells (msgCells 80) 80) st 1
  (O.getD 0 0, O.getD 1 0) = digestHalves (keccak256 (cellsBytes pre ++ msg 80))
-- `keccak_cells([0], digest, state=, len=0)`: the padding alone.
#guard
  let pre := msgCells 1088
  let st := chain pre zeroCells 8
  let O := chain (padCells [0] 0) st 1
  (O.getD 0 0, O.getD 1 0) = digestHalves (keccak256 (cellsBytes pre))

/-! ## The seed and the duplex -/

/-- Two digests. -/
def d1 : Digest256 := keccak256 (bytes 5)
def d2 : Digest256 := keccak256 (bytes 9)

#guard toNats (absorbChunks 1 zeroState (cellsBytes [(digestHalves d1).1, (digestHalves d1).2,
  (digestHalves d2).1, (digestHalves d2).2])) = toNats (keccakF1600 (Common.Transcript.seedInput d1 d2))

/-- Two waiting scalars, an observed one and a nonce. -/
def pending : List (E × ℕ) :=
  [(E.ofLimbs (K.ofBits 5) (K.ofBits 6), 1),
    (E.ofLimbs (K.ofBits 8) 0, 4)]

-- `keccak_duplex`: the rate cells, then the capacity of `s1`'s cells.
#guard perm (List.ofFn fun c : Fin 13 ↦
    if c.val < 8 then rateCell pending c else cellsOfState s1 false c) false false =
  List.ofFn (cellsOfState (keccakF1600 (Common.Transcript.duplexInput ⟨s1, pending, none⟩)) false)
-- `rateCell_scalar`: a scalar's cells are the scalar and its tag in the `y` limb.
#guard (rateCell pending 2, rateCell pending 3) = scalarCells (pending.getD 1 (0, 0)).1 4
#guard scalarCells (pending.getD 0 (0, 0)).1 1 = (E.ofLimbs (K.ofBits 5) (K.ofBits 6), y)
-- `challengeOf`: the state's first cell.
#guard Common.Transcript.challengeOf s1 = cellsOfState s1 false 0

/-! ## The baked constants -/

#guard toNats LeanVM.Guest.Batch.batchSeed = toNats batchSeedValue
#guard (List.range 5).all fun c ↦
  LeanVM.Guest.litField (aggSeed.getD c 0) =
    cellsOfState LeanVM.Guest.Batch.batchSeed false (Fin.ofNat 13 (8 + c))

/-! ## Templates -/

-- `keccak([a0, a1], [b0, b1], out)`: 64 bytes, the tail the padding run (`0x01`, then zeros),
-- `b8` the constant `0x80 << 56`, the capacity the zero run.
example (a0 a1 b0 b1 : E) (I O : Fin 13 → E)
    (hI : I = LeanVM.Guest.Core.cells13 [a0, a1, b0, b1, LeanVM.Guest.word 1 0, 0, 0, 0,
      LeanVM.Guest.word 9223372036854775808 0, 0, 0, 0, 0])
    (hK : KeccakCellsRelation I false O false .all) :
    (O 0, O 1) = digestHalves (keccak256 (cellsBytes [a0, a1, b0, b1])) := by
  have := (keccak_one (cells := [a0, a1, b0, b1]) (len := 64) (by simp) (by decide)
    (getD_cellsBytes_of_le (by simp))
    (fun c hc ↦ by
      subst hI
      fin_cases c <;> simp_all [padCells, xorByte, padRead, rate, byteCell,
        LeanVM.Guest.Core.cells13])
    (fun c hc ↦ by subst hI; fin_cases c <;> simp_all [LeanVM.Guest.Core.cells13]) hK).2
  rwa [List.take_of_length_le (by simp)] at this

-- `fs_pack(rate, 0, x, DS_OBSERVE)` then `keccak(rate[0:2], [0, 0], nxt, cap=sp)`.
example (S : KeccakState) (x : E) (I O : Fin 13 → E)
    (hI : I = LeanVM.Guest.Core.cells13 [x, E.ofLimbs 0 (K.ofBits 1), 0, 0, 0, 0,
      0, 0, cellsOfState S false 8, cellsOfState S false 9, cellsOfState S false 10,
      cellsOfState S false 11, cellsOfState S false 12])
    (hK : KeccakCellsRelation I false O false .all) :
    O = cellsOfState (keccakF1600 (Common.Transcript.duplexInput ⟨S, [(x, 1)], none⟩)) false := by
  have h01 := rateCell_scalar [(x, 1)] 0 (by simp)
  simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, scalarCells, Prod.mk.injEq] at h01
  refine keccak_duplex (fun c hc ↦ ?_) (fun c hc ↦ ?_) hK
  · subst hI
    fin_cases c <;> simp at hc
    · exact h01.1.symm
    · exact h01.2.symm
    all_goals exact (rateCell_past _ (by simp)).symm
  · subst hI
    fin_cases c <;> simp at hc <;> rfl

/-! ## Axioms -/

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_chain

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_final_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_final_digest

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_one

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_whole

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_duplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_duplex

/-- info: 'LeanVM.Guest.Value.Keccak.paddingBlobRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paddingBlobRoot_eq

/-- info: 'LeanVM.Guest.Value.Keccak.aggSeed_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aggSeed_cells

/-- info: 'LeanVM.Guest.Value.Keccak.keccakF_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccakF_zero

end LeanVMTests.Guest.Value.Keccak

end

-- tests/GuestTests/Value/Tower.lean
section

/-!
# Tests: the tower and integers

Compiled checks (`#guard`) of `Guest.Value.Tower` on concrete words, each split or pin
with a mutation the guest's constraint rejects: a wrong hinted limb, an overlapping split.
-/

namespace LeanVMTests.Guest.Value

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop LeanVM.Guest.Value

/-! ## The tower -/

#guard y * y⁻¹ = 1
#guard y⁻¹ = E.ofLimbs g 1

/-- A word with both limbs. -/
def w : E := E.ofLimbs (K.ofBits 0x1111) (K.ofBits 0x2222)

-- `pack64x2`.
#guard eOfNat 5 + y * eOfNat 7 = E.ofLimbs (K.ofBits 5) (K.ofBits 7)
-- The split: the honest low limb passes, and the derived high limb is the `y` limb.
#guard IsInK ((w + ofK (w.limb 0)) * y⁻¹)
#guard (w + ofK (w.limb 0)) * y⁻¹ = ofK (w.limb 1)
-- Mutation: a wrong low limb.
#guard ¬ IsInK ((w + ofK (K.ofBits 0x1112)) * y⁻¹)

/-! ## Integers -/

#guard eOfNat 0b1010 + eOfNat 0b0110 = eOfNat 0b1100
#guard eOfNat (2 ^ 11) * eOfNat 5 = eOfNat (2 ^ 11 * 5)
#guard gen ^ 63 = eOfNat (2 ^ 63)
#guard coordBasis 70 = E.ofLimbs 0 (K.ofBits 64)
#guard coordBasis 127 = E.ofLimbs 0 (K.ofBits (2 ^ 63))
#guard eToNat (eOfNat128 (2 ^ 100 + 7)) = 2 ^ 100 + 7
-- Products by the coordinate basis in each limb.
#guard coordBasis 70 * eOfNat 5 = eOfNat128 (2 ^ 70 * 5)
#guard coordBasis 63 * eOfNat 2 ≠ eOfNat128 (2 ^ 64)
-- A reduction: `x^63 · x` is not the word `2^64`.
#guard gen ^ 64 ≠ eOfNat128 (2 ^ 64)

-- The disjoint-bit split: a multiple of `2^s` plus a value below `2^s` is their sum, an
-- overlapping split an XOR.
#guard eOfNat (2 ^ 11 * 3) + eOfNat 192 = eOfNat (2 ^ 11 * 3 + 192)
#guard eOfNat 64 + eOfNat 64 ≠ eOfNat 128

end LeanVMTests.Guest.Value

end

-- tests/GuestTests/Data.lean
section

/-!
# The guest's generated data against the Rust's manifest

`scripts/guest-export` writes the compiled guest (its code `Guest/Statement/Data/Bytecode*.lean`, its
function table `Guest/Data/Functions.lean`), its source
AST (`Data/Source.lean`) and constants (`Data/Consts.lean`), the compiler's test programs (`Programs.lean`) and what the Rust reports
of the deployed guest (`Manifest.lean`). Recomputed here from the Lean data: the log size, the code
length, the function count, the instructions of each opcode, the source's functions and constant
arrays, the source's placeholders' log size.
That `guestProgram` is the bytecode the Rust proves, every instruction, is
`lake exe node-vectors` (its Fiat-Shamir IV against `Manifest.fiatShamirIv`).
-/

namespace LeanVMTests.Guest.Data

open LeanVM.Guest LeanVM.Guest.Data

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
  let code := functions.flatMap (·.chunks.flatten)
  let pad := 2 ^ logSize - codeLen
  (List.range 6).map fun i ↦ (code.filter (opIdx · == i)).length + if i == 2 then pad else 0

#guard logSize = Manifest.logSize
#guard codeLen = Manifest.codeLen
#guard functions.length = Manifest.functionCount
#guard (functions.map (·.instructionCount)).sum = codeLen
#guard opcodeCounts = Manifest.opcodeCounts

/- The source's placeholders are those of the bytecode's size. -/
#guard bytecodeLog = logSize

/- The guest's source: its functions, constant arrays, and `main` among them. -/
#guard guest.funcs.length = Manifest.sourceFunctionCount
#guard guest.constArrays.length = Manifest.constArrayCount
#guard guest.funcs.any (·.name == "main")

/- The compiler's seventeen test programs. -/
#guard Programs.all.length = 17

end LeanVMTests.Guest.Data

end

-- tests/GuestTests/Expand.lean
section

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Source LeanVM.Guest.Interp Common.Parameters
open LeanVMTests.Guest.Programs

namespace LeanVMTests.Guest.Expand

/-- `g^i ↦ i` below `2^14`, the interpreter's discrete logarithm. -/
def logs : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut x : K := 1
  for i in List.range (2 ^ 14) do
    m := m.insert (keyOf x) i
    x := x * g
  return m

def wordOf (c : Nat × Nat) : E := word c.1 c.2

/-- Expand `p` and run its `main` (`FnId` `1`, the expansion's first) on the public input `pi` and the witness streams. -/
def runMain (p : Source.Program) (pi : List E) (streams : List (String × List (List E)) := []) :
    Except String Unit := do
  let fns ← Expand.expandProgram p
  let cfg : Cfg := {
    program := fns,
    initMem := fun a => if a == gpowK 0 then pi[0]? else if a == gpowK 1 then pi[1]? else none,
    dlog := fun a => logs[keyOf a]?,
    streams }
  discard <| run cfg 1 []

def runTest (t : TestProgram) (pi : List E) : Except String Unit :=
  runMain t.program pi (t.streams.map fun (s, es) => (s, es.map (·.map wordOf)))

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-! ## The compiler's test programs

Every `crates/zkdsl_compiler/tests/programs/*.py`, which the Rust prover proves and verifies on its
annotated public input, expands and runs on it; changing the first public word makes every
program that publishes one fail. -/

#guard LeanVMTests.Guest.Programs.all.all fun t => isOk (runTest t (t.publicInput.map wordOf))

#guard (LeanVMTests.Guest.Programs.all.filter (·.name != "identities")).all fun t =>
  let pi := t.publicInput.map wordOf
  !isOk (runTest t [pi[0]! + 1, pi[1]!])

def showProgram (p : Source.Program) : String :=
  match Expand.expandProgram p with
  | .ok fns => String.intercalate "\n" (fns.map showFn)
  | .error e => e

/-- info: def #1():
  hint %s0#0 = HeapBuf(12)
  %s1#0 = 1
  %s1#0 = mem[%s0#0 g^0]
  %s2#0 = 2
  %s2#0 = mem[%s0#0 g^1]
  %s3#0 = 1
  [] = #2(%s3#0, %s0#0)
  %s4#0 = mem[%s0#0 g^11]
  %s5#0 = 905969664
  assert %s4#0 == %s5#0
  %s6#0 = 9223372036854775983
  assert log %s4#0 < log g*%s6#0 by %s6#1, %s6#2, %s6#3
  %s8#0 = 1
  %s4#0 = mem[%s8#0 g^0]
  %s9#0 = 1
  %s9#1 = 2
  %s9#2 = %s9#0 * %s9#1
  %s4#0 = mem[%s9#2 g^0]
  return
def #2(%#0, %#0[1]):
  %s0#0 = %#0[1] * %#0
  %s0#1 = mem[%s0#0 g^0]
  %s0#2 = %#0[1] * %#0
  %s0#3 = mem[%s0#2 g^1]
  %s0#4 = %s0#1 * %s0#3
  %s0#5 = %#0[1] * %#0
  %s0#4 = mem[%s0#5 g^2]
  %s2#0 = 2
  %s2#1 = %#0 * %s2#0
  %s2#2 = 1024
  %s2#3 = %s2#1 + %s2#2
  %s2#4 = 2
  %s2#5 = %#0 * %s2#4
  if %s2#3 != 0: #2(%s2#5, %#0[1])
  return -/
#guard_msgs in
#eval IO.println (showProgram prog_fibonacci.program)
/-- info: def #1():
  hint %s0#0 = HeapBuf(4)
  %s1#0 = 5
  %s1#0 = mem[%s0#0 g^0]
  %s2#0 = 7
  %s2#0 = mem[%s0#0 g^1]
  %s3#0 = 11
  %s3#0 = mem[%s0#0 g^2]
  %s4#0 = 13
  %s4#0 = mem[%s0#0 g^3]
  [%s5#0, %s5#1] = #2(%s0#0)
  %s7#1 = 2
  [%s7#0, %s7#0[1]] = match log %s7#1: #2 | #3(%s0#0)
  %s9#0 = %s5#0 + %s7#0
  %s9#1 = 1
  %s9#0 = mem[%s9#1 g^0]
  %s10#0 = %s5#1 + %s7#0[1]
  %s10#1 = 1
  %s10#2 = 2
  %s10#3 = %s10#1 * %s10#2
  %s10#0 = mem[%s10#3 g^0]
  return
def #2(%#0):
  %s1#0 = mem[%#0 g^0]
  %s1#0[1] = mem[%#0 g^1]
  %s1#1 = mem[%#0 g^0]
  %s1#1[1] = mem[%#0 g^1]
  %s1#2 = 1
  %s1#2[1] = 0
  %s1#2[2] = 0
  %s1#2[3] = 0
  %s1#2[4] = 0
  %s1#3 = 9223372036854775808
  [%s0#0, %s0#0[1]] even = keccak_f([%s1#0, %s1#0[1], %s1#1, %s1#1[1], %s1#2, %s1#2[1], %s1#2[2], %s1#2[3], %s1#3, %s1#2[1], %s1#2[2], %s1#2[3], %s1#2[4]] even)
  %s2#0 = %s0#0
  %s2#0[1] = %s0#0[1]
  return %s2#0, %s2#0[1]
def #3(%#0):
  %s1#0 = mem[%#0 g^2]
  %s1#0[1] = mem[%#0 g^3]
  %s1#1 = mem[%#0 g^2]
  %s1#1[1] = mem[%#0 g^3]
  %s1#2 = 1
  %s1#2[1] = 0
  %s1#2[2] = 0
  %s1#2[3] = 0
  %s1#2[4] = 0
  %s1#3 = 9223372036854775808
  [%s0#0, %s0#0[1]] even = keccak_f([%s1#0, %s1#0[1], %s1#1, %s1#1[1], %s1#2, %s1#2[1], %s1#2[2], %s1#2[3], %s1#3, %s1#2[1], %s1#2[2], %s1#2[3], %s1#2[4]] even)
  %s2#0 = %s0#0
  %s2#0[1] = %s0#0[1]
  return %s2#0, %s2#0[1] -/
#guard_msgs in
#eval IO.println (showProgram prog_const_params.program)

/-! ## Guest functions

`@inline` helpers run through a `main` of their own, on the guest's definitions. -/

/-- A guest function. -/
def guestFn (n : String) : Func := (Data.guest.funcs.find? (·.name == n)).getD default

/-- A statement. -/
def st (k : StmtKind) : Source.Stmt := .mk 0 k

/-- `p = GEN ** 0; p[1] = a; p[GEN] = b`. -/
def publish (a b : Expr) : List Source.Stmt :=
  [st (.let_ "p" (.gpow 0)), st (.store (.var "p") (.lit 1) a), st (.store (.var "p") .gen b)]

/-- A `main` beside these guest functions. -/
def withGuest (fs : List String) (body : List Source.Stmt) : Source.Program :=
  ⟨{ name := "main", params := [], returnShapes := [], body, inline := false } :: fs.map guestFn,
    Data.guest.constArrays⟩

/-- `r = pack64x2(a, b)`, published. -/
def packMain (a b : Expr) : Source.Program :=
  withGuest ["pack64x2"] ([st (.let_ "r" (.call "pack64x2" [a, b]))] ++ publish (.var "r") (.lit 0))

/-- info: def #1():
  %s0.i0:pack64x2.s0#0 = 3
  %s0.i0:pack64x2.s0#1 = 5
  assert_in_k %s0.i0:pack64x2.s0#0, %s0.i0:pack64x2.s0#1
  %s2#0 = (3, 5)
  %s2#1 = 1
  %s2#0 = mem[%s2#1 g^0]
  %s3#0 = 0
  %s3#1 = 1
  %s3#2 = 2
  %s3#3 = %s3#1 * %s3#2
  %s3#0 = mem[%s3#3 g^0]
  return -/
#guard_msgs in
#eval IO.println (showProgram (packMain (.lit 3) (.lit 5)))

-- `pack64x2(3, 5)` is `3 + 5·y`; a word outside `K` fails `assert_in_k`.
#guard isOk (runMain (packMain (.lit 3) (.lit 5)) [word 3 5, 0])
#guard !isOk (runMain (packMain (.lit 3) (.lit 5)) [word 3 6, 0])

/-! ## The Keccak builtins

Each against the Spec: `keccak` and `keccak_cells` compute Keccak-256 of the message's bytes, each
cell its two low limbs as sixteen little-endian bytes (`Protocol.KeccakHash.keccak256`), the
digest in its two cells (`digestHalves`); `state=` continues the sponge where `final=0` left it;
`cap=` is one Keccak-f[1600] on the eight message cells, zero, and the previous output's last five
cells. A wrong digest fails. -/

open Common.KeccakHash in
/-- The digest of the first `len` bytes of the cells, as two cells. -/
def cellsDigest (cells : List E) (len : Nat) : List E :=
  let d := keccak256 ((cells.flatMap fun c
      => K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).take len)
  [(digestHalves d).1, (digestHalves d).2]

/-- Source literals as words. -/
def lits (ns : List Nat) : List E := ns.map litField

/-- `h = StackBuf(2)`, `stmts`, then `h` published. -/
def hashMain (stmts : List Source.Stmt) : Source.Program :=
  ⟨[{ name := "main", params := [], returnShapes := [], inline := false,
      body := [st (.let_ "h" (.stackBuf 2))] ++ stmts ++
        publish (.index (.var "h") (.lit 0)) (.index (.var "h") (.lit 1)) }], []⟩

/-- A keyword argument. -/
def kw (k : String) (v : Expr) : Expr := .call s!"__kw_{k}" [v]

/-- `keccak([7, 9], [11, 13], h)`. -/
def keccak64 : Source.Program :=
  hashMain [st (.call "keccak" [.list [.lit 7, .lit 9], .list [.lit 11, .lit 13], .var "h"])]

/-- info: def #1():
  %s1#0 = 7
  %s1#1 = 9
  %s1#2 = 11
  %s1#3 = 13
  %s1#4 = 1
  %s1#4[1] = 0
  %s1#4[2] = 0
  %s1#4[3] = 0
  %s1#4[4] = 0
  %s1#5 = 9223372036854775808
  [%s0#0, %s0#0[1]] even = keccak_f([%s1#0, %s1#1, %s1#2, %s1#3, %s1#4, %s1#4[1], %s1#4[2], %s1#4[3], %s1#5, %s1#4[1], %s1#4[2], %s1#4[3], %s1#4[4]] even)
  %s3#0 = 1
  %s0#0 = mem[%s3#0 g^0]
  %s4#0 = 1
  %s4#1 = 2
  %s4#2 = %s4#0 * %s4#1
  %s0#0[1] = mem[%s4#2 g^0]
  return -/
#guard_msgs in
#eval IO.println (showProgram keccak64)

#guard isOk (runMain keccak64 (cellsDigest (lits [7, 9, 11, 13]) 64))
#guard !isOk (runMain keccak64 (cellsDigest (lits [7, 9, 11, 14]) 64))

/-- `keccak([7, 9], [11, 0], h, len=48)`, the padding XORed into the message's fourth cell. -/
def keccak48 : Source.Program :=
  hashMain [st (.call "keccak" [.list [.lit 7, .lit 9], .list [.lit 11, .lit 0], .var "h",
    kw "len" (.lit 48)])]

#guard isOk (runMain keccak48 (cellsDigest (lits [7, 9, 11]) 48))
#guard !isOk (runMain keccak48 (cellsDigest (lits [7, 9, 11, 0]) 64))

/-- `a = [3, 4, ..., 9, 0]`, `keccak(a[0:2], a[2:4], h, tail=a[4:8], len=120)`: a `StackBuf`
message ending mid-cell, its `tail` read in place. -/
def keccakTail : Source.Program :=
  hashMain [st (.let_ "a" (.list (((List.range 7).map fun i => .lit (i + 3)) ++ [.lit 0]))),
    st (.call "keccak" [.slice (.var "a") (.lit 0) (.lit 2), .slice (.var "a") (.lit 2) (.lit 4),
      .var "h", kw "tail" (.slice (.var "a") (.lit 4) (.lit 8)), kw "len" (.lit 120)])]

#guard isOk (runMain keccakTail (cellsDigest (lits ((List.range 7).map (· + 3) ++ [0])) 120))
#guard !isOk (runMain keccakTail (cellsDigest (lits ((List.range 7).map (· + 3) ++ [0])) 128))

/-- `[const(j + 1) for j in unroll(lo, hi)]`. -/
def plusOne (lo hi : Nat) : Expr :=
  .listComp (.call "const" [.add (.var "j") (.lit 1)]) "j" (.lit lo) (.lit hi)

/-- `keccak_cells([const(j + 1) for j in unroll(0, n)], h)`: `n` cells, `⌊16n/136⌋ + 1`
blocks. -/
def keccakCells (n : Nat) : Source.Program :=
  hashMain [st (.call "keccak_cells" [plusOne 0 n, .var "h"])]

/-- The cells `j + 1` for `j` from `lo` below `hi`. -/
def counting (lo hi : Nat) : List E := (List.range' lo (hi - lo)).map fun j => litField (j + 1)

#guard [1, 8, 9, 17, 20, 34, 35].all fun n =>
  isOk (runMain (keccakCells n) (cellsDigest (counting 0 n) (16 * n)))
#guard !isOk (runMain (keccakCells 20) (cellsDigest (counting 0 19) (16 * 19)))

/-- `keccak_cells([const(j + 1) for j in unroll(0, 17)], s, final=0)`, then
`keccak_cells([const(j + 1) for j in unroll(17, 20)], h, state=s)`: the hash of the twenty
cells. -/
def keccakState : Source.Program :=
  hashMain [st (.let_ "s" (.stackBuf 13)),
    st (.call "keccak_cells" [plusOne 0 17,
      .var "s", kw "final" (.lit 0)]),
    st (.call "keccak_cells" [plusOne 17 20,
      .var "h", kw "state" (.var "s")])]

#guard isOk (runMain keccakState (cellsDigest (counting 0 20) 320))

/-- `keccak([1, 2], [3, 4], s)`, then the duplex step `keccak([5, 6], [7, 8], t, cap=s)`, its
first two cells published. -/
def keccakCap : Source.Program :=
  hashMain [st (.let_ "s" (.stackBuf 13)), st (.let_ "t" (.stackBuf 13)),
    st (.call "keccak" [.list [.lit 1, .lit 2], .list [.lit 3, .lit 4], .var "s"]),
    st (.call "keccak" [.list [.lit 5, .lit 6], .list [.lit 7, .lit 8], .var "t",
      kw "cap" (.var "s")]),
    st (.store (.var "h") (.lit 0) (.index (.var "t") (.lit 0))),
    st (.store (.var "h") (.lit 1) (.index (.var "t") (.lit 1)))]

open LeanVM.Semantics Common in
/-- Keccak-f[1600] of the thirteen cells, both layouts even. -/
def permCells (cells : List E) : List E :=
  (List.finRange 13).map (cellsOfState (keccakF1600 (stateOfCells (fun c => cells.getD c.val 0) false))
    false)

/-- The duplex step's output: the message `5, 6, 7, 8`, zero, then the first permutation's
cells `8` to `12`. -/
def capOut : List E :=
  let s := permCells (lits [1, 2, 3, 4] ++
    [keccakPadValue, 0, 0, 0, byteWord 135 0x80, 0, 0, 0, 0])
  permCells (lits [5, 6, 7, 8] ++ [0, 0, 0, 0] ++ s.drop 8)

#guard isOk (runMain keccakCap (capOut.take 2))
#guard !isOk (runMain keccakCap ((permCells (lits [5, 6, 7, 8] ++ List.replicate 9 0)).take 2))

/-- `g_power_of_word(v)`: `unroll`, bit hints, booleanity by a second write, and the product of
`1 + b·(1 + g^(2^j))`. -/
def gpowMain (v : Nat) : Source.Program :=
  withGuest ["g_power_of_word"]
    ([st (.let_ "r" (.call "g_power_of_word" [.lit v]))] ++ publish (.var "r") (.lit 0))

#guard (Expand.expandProgramN (gpowMain 5)).toOption.map (·.map (·.name)) ==
  some ["main", "g_power_of_word"]
#guard isOk (runMain (gpowMain 5) [gpowE 5, 0])
#guard isOk (runMain (gpowMain 63) [gpowE 63, 0])
#guard !isOk (runMain (gpowMain 5) [gpowE 6, 0])

/-! ## Loop captures

A `mul_range` helper takes its captured values in and never out. A name its body binds in its own
scope is the body's own, also when an `if` that folds only once `unroll` has substituted its
counter does the binding: bound first it is a local (`loop_scopes` among the test programs), and
read first, from outside, it is unbound. -/

/-- `t = 7`, then a loop that reads `t` and binds it afterwards, under an `unroll`ed `if` when
`folded`. -/
def carryMain (folded : Bool) : Source.Program :=
  let bind := st (.let_ "t" (.lit 9))
  let binds :=
    if folded then
      [st (.unroll "k" (.lit 0) (.lit 1) [st (.ite true (.var "k") (.lit 0) [bind] [] false)])]
    else [bind]
  ⟨[{ name := "main", params := [], returnShapes := [], inline := false,
      body := [st (.let_ "p" (.gpow 0)), st (.let_ "t" (.lit 7)),
        st (.for_ "i" 0 (.const 2) ([st (.store (.var "p") (.var "i") (.var "t"))] ++ binds))] }],
    []⟩

#guard [false, true].all fun folded =>
  match Expand.expandProgram (carryMain folded) with
  | .error e => e == "in __loop0_main: unbound variable `t`"
  | .ok _ => false

/-! ## A fused `match` runs its scrutinee first

As an unfused one does (`miscompiles::fused_match_evaluates_its_selector_first`): the scrutinee
allocates `first` and the arms' argument `second`, and arm `i` returns `second·g^(10 i)`, so
`r = first·g^11` holds only in that order and only for arm 1. -/

/-- `r = match(log(sel(saved)), …)`, arm 1 calling `f(arg1, 1)`: the arms fuse at `arg1 = arg()`. -/
def scrutineeFirst (arg1 : Expr) : Source.Program :=
  let fn (name : String) (params : List Param) (inline : Bool) (body : List StmtKind) : Func :=
    { name, params, returnShapes := [.scalar], inline, body := body.map st }
  ⟨[fn "sel" [⟨"saved", .runtime .scalar⟩] true
      [.let_ "first" (.heapBuf 1), .store (.var "saved") (.lit 1) (.var "first"), .ret [.gen]],
    fn "arg" [] true [.let_ "second" (.heapBuf 1), .ret [.var "second"]],
    fn "f" [⟨"p", .runtime .scalar⟩, ⟨"i", .const⟩] false
      [.ret [.mul (.var "p") (.genPow (.mul (.lit 10) (.var "i")))]],
    { fn "main" [] false
        [.let_ "saved" (.heapBuf 1),
          .match_ [.var "r"] (.call "sel" [.var "saved"])
            [.call "f" [.call "arg" [], .lit 0], .call "f" [arg1, .lit 1]],
          .assertEq (.var "r") (.mul (.index (.var "saved") (.lit 1)) (.gpow 11)),
          .ret []] with returnShapes := [] }], []⟩

#guard ([.call "arg" [], .mul (.call "arg" []) (.lit 1)] : List Expr).all fun arg1 =>
  isOk (runMain (scrutineeFirst arg1) [0, 0])

end LeanVMTests.Guest.Expand

end
