module

public import SphincsAsm.Witness.FileArm
public import SphincsAsm.EncArm

/-!
# The A64 encoding on the linked file: a kernel-checked witness

`Encodes` (`Elf.Arm.Encoding`) is not empty on real code, and the hypotheses of
`fileVerifyConfinedEnc` hold on a real file. For the static AArch64 executable of
`SphincsAsm.Witness.FileArm`:

- `verify_encodes`, …, `tree_encodes`: every instruction word of each of the nine functions encodes,
  under `Encodes`, an instruction that `armInstrMatches` accepts for the instruction the proved
  program has at that place. The Lean kernel ran the decoder on every word, in the chunks of
  `SphincsAsm.Witness.BytesArm` (`matchArmStrict_of_chunks`), and `decodeArmWord_sound` turns each
  decoded instruction into the one the word encodes. `SphincsAsm.Witness.EncArmWords` checks every
  one of these words against a constructor of `Encodes` without the decoder.
- `verifyConfinedFileEncOn`: the contract of `sphincs_verify` on the machine that decodes by
  `Encodes`, over the memory of the loaded file, with the three tables taken from the file.
-/

public section

namespace SphincsAsm.Witness.EncArm

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader NativeRustcArm.Encoding
open SphincsAsm.Statement.BytesArm SphincsAsm.Statement.EncArm
open SphincsAsm.Witness.BytesArm SphincsAsm.Witness.FileArm

/-- Each instruction word of `bytes`, the code of `prog` at `addr`, encodes an instruction that
`armInstrMatches` accepts for the instruction of `prog` at that place, under the label table of the
layout, with no label left unresolved. -/
@[expose] def EncodesProgram (bytes : ByteArray) (addr : Nat) (prog : Program) : Prop :=
  ∀ j e, prog[j]? = some (.instr e) →
    ∃ w dec, readU32LE bytes (codeOffset prog j) = some w ∧
      Encodes (addr + codeOffset prog j) w dec ∧
      armInstrMatches e dec (addr + codeOffset prog j) lk (fun _ => false) = true

/-- Every instruction word of `Sphincs.SphincsVerify.code` in the file encodes the instruction the program
expects. -/
theorem verify_encodes : EncodesProgram verifyBytes verifyAddr Sphincs.SphincsVerify.code :=
  EncMachine.encodes_of_match verify_ok

/-- Every instruction word of `Common.Memcpy.code` in the file encodes the instruction the program
expects. -/
theorem memcpy_encodes : EncodesProgram BytesArm.memcpyBytes memcpyAddr Common.Memcpy.code :=
  EncMachine.encodes_of_match memcpy_ok

/-- Every instruction word of `Common.Memset.code` in the file encodes the instruction the program
expects. -/
theorem memset_encodes : EncodesProgram BytesArm.memsetBytes memsetAddr Common.Memset.code :=
  EncMachine.encodes_of_match memset_ok

/-- Every instruction word of `Common.KeccakF.code` in the file encodes the instruction the program
expects. -/
theorem keccakF_encodes : EncodesProgram keccakFBytes keccakFAddr Common.KeccakF.code :=
  EncMachine.encodes_of_match keccakF_ok

/-- Every instruction word of `Common.Update.code` in the file encodes the instruction the program
expects. -/
theorem update_encodes : EncodesProgram updateBytes updateAddr Common.Update.code :=
  EncMachine.encodes_of_match update_ok

/-- Every instruction word of `Common.Finalize.code` in the file encodes the instruction the program
expects. -/
theorem finalize_encodes : EncodesProgram finalizeBytes finalizeAddr Common.Finalize.code :=
  EncMachine.encodes_of_match finalize_ok

/-- Every instruction word of `Common.Hash.code` in the file encodes the instruction the program
expects. -/
theorem hash_encodes : EncodesProgram hashBytes hashAddr Common.Hash.code :=
  EncMachine.encodes_of_match hash_ok

/-- Every instruction word of `Sphincs.WotsLeaf.code` in the file encodes the instruction the program
expects. -/
theorem wots_encodes : EncodesProgram wotsBytes wotsAddr Sphincs.WotsLeaf.code :=
  EncMachine.encodes_of_match wots_ok

/-- Every instruction word of `Sphincs.TreeFold.code` in the file encodes the instruction the program
expects. -/
theorem tree_encodes : EncodesProgram treeBytes treeAddr Sphincs.TreeFold.code :=
  EncMachine.encodes_of_match tree_ok

/-- **The contract of `sphincs_verify` on the loaded file, on the machine that decodes by the A64
encoding**: from an entry state whose data memory holds the file's bytes on the three tables, every
run over the memory of the loaded file, from the entry of `sphincs_verify`, returns the verdict of
`Sphincs.verifyWithKeccak`. -/
theorem verifyConfinedFileEncOn : VerifyConfinedFileEncOn file lay := by
  obtain ⟨hstatic, hfile, -⟩ := SphincsAsm.Witness.FileArm.hypotheses_hold_together
  exact (SphincsAsm.EncArm.fileVerifyConfinedEnc file lay lay_structuralOk hstatic hfile).2.2.2.2

end SphincsAsm.Witness.EncArm

end

/-- info: 'SphincsAsm.Witness.EncArm.verify_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.verify_encodes

/-- info: 'SphincsAsm.Witness.EncArm.memcpy_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.memcpy_encodes

/-- info: 'SphincsAsm.Witness.EncArm.memset_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.memset_encodes

/-- info: 'SphincsAsm.Witness.EncArm.keccakF_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.keccakF_encodes

/-- info: 'SphincsAsm.Witness.EncArm.update_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.update_encodes

/-- info: 'SphincsAsm.Witness.EncArm.finalize_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.finalize_encodes

/-- info: 'SphincsAsm.Witness.EncArm.hash_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.hash_encodes

/-- info: 'SphincsAsm.Witness.EncArm.wots_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.wots_encodes

/-- info: 'SphincsAsm.Witness.EncArm.tree_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.tree_encodes

/-- info: 'SphincsAsm.Witness.EncArm.verifyConfinedFileEncOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.EncArm.verifyConfinedFileEncOn
