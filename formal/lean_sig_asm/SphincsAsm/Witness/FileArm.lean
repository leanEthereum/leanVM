module

public import SphincsAsm.Witness.BytesArm
public import SphincsAsm.Witness.BytesArm.Elf
public import SphincsAsm.FileArm

/-!
# Non-vacuity witness for the file statement of AArch64 `sphincs_verify`

`elfBytes` (`SphincsAsm.Witness.BytesArm.Elf`) is the whole of the static AArch64 link of
`sphincs_verify` whose functions `SphincsAsm.Witness.BytesArm` checks. `headers` has the Lean kernel
read the type, the machine and the program headers from the start of those bytes, and the kernel
checks that `file`, those bytes with those headers, is a static executable with disjoint segments
that holds, at each function's address in an executable segment that is not writable, the bytes
that the witness of `SphincsAsm.Witness.BytesArm` matched in the kernel, and, at each table's
address in a readable segment that is not writable, the bytes of the table. So the hypotheses of
`FileVerifyConfined` hold together on this file (`hypotheses_hold_together`), and
`verifyConfinedFileOn` is the contract on its loaded memory.

The kernel does not run `checkLinkedElfArm` or `strictFileOk` on the file as one computation: that
is too slow. It checks that the file holds the witness's bytes and the tables, and `strictFileOk`
follows from the witness's chunked matches (`Loader.strictCodeOk_of_slices`) and the tables' slices
(`Loader.strictRodataOk_of_slices`).

This file is written by hand, and it holds values of this one link: the headers `ehdr` and `phdrs`,
the read-only segment `roSeg`, and the size of `elfGap0`. `run/bytes_arm_witness.py` writes
`BytesArm/Layout.lean`, `BytesArm/Elf.lean` and the files `BytesArm/F*`; after it runs on a new
link, the values here are the ones to bring in step (`formal-sig-asm-repair`).
-/

public section

namespace SphincsAsm.Witness.FileArm

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm SphincsAsm.Statement.FileArm SphincsAsm.Witness.BytesArm

/-- The ELF header of the file. -/
def ehdr : Ehdr := ⟨2, 183, 2164312, 64, 21848, 56, 6, 64, 17, 15⟩

/-- The executable segment of the file. -/
def textSeg : Phdr := ⟨1, 5, 1624, 0x210658, 16288, 16288⟩

/-- The program headers of the file. -/
def phdrs : List Phdr :=
  [⟨6, 4, 64, 0x200040, 336, 336⟩, ⟨1, 4, 0, 0x200000, 1624, 1624⟩, textSeg,
   ⟨1, 6, 17912, 0x2245f8, 72, 2568⟩, ⟨1685382482, 4, 17912, 0x2245f8, 72, 2568⟩,
   ⟨1685382481, 6, 0, 0, 0, 0⟩]

/-- The program header at index `i` of a file whose program header table is at offset 64 with
entries of 56 bytes, read from the bytes by the ELF64 layout (`Elf64_Phdr`). -/
def phdrAt (bs : ByteArray) (i : Nat) : Option Phdr := do
  let t ← readU32LE bs (64 + 56 * i)
  let fl ← readU32LE bs (64 + 56 * i + 4)
  let off ← readU64LE bs (64 + 56 * i + 8)
  let va ← readU64LE bs (64 + 56 * i + 16)
  let fsz ← readU64LE bs (64 + 56 * i + 32)
  let msz ← readU64LE bs (64 + 56 * i + 40)
  pure ⟨t, fl, off.toNat, va.toNat, fsz.toNat, msz.toNat⟩

set_option maxRecDepth 1000000 in
/-- The kernel reads the headers from `elfGap0`, the first 1708 bytes of the file: the type
(`e_type` at 16) is `ET_EXEC`, the machine (`e_machine` at 18) is `EM_AARCH64`, the program header
table (`e_phoff` at 32) is at 64 with 6 entries
(`e_phnum` at 56) of 56 bytes (`e_phentsize` at 54), and the entries are `phdrs`. The kernel cannot
run the parser (`parseEhdr` does not reduce in it), so this reads the fields at their offsets in the
ELF64 layout. -/
theorem headers :
    elfGap0.size = 1708 ∧ readU16LE elfGap0 16 = some ET_EXEC ∧
      readU16LE elfGap0 18 = some EM_AARCH64 ∧ readU64LE elfGap0 32 = some 64 ∧
      readU16LE elfGap0 54 = some 56 ∧ readU16LE elfGap0 56 = some 6 ∧
      (List.range 6).map (phdrAt elfGap0) = phdrs.map some := by
  decide +kernel

/-- The file: the bytes of the ELF, with the type, the machine and the program headers that the
kernel reads from their first 1708 bytes (`headers`), and no section header, symbol or relocation.
It is not `parse elfBytes`, which the kernel cannot run, and no ELF parses to it: the linked file
has section headers and a symbol table, which no check of `FileVerifyConfined` reads. That it has
no relocation (`relas := []`) is stated here, not read from the bytes: the parser takes relocations
from `PT_DYNAMIC`, and `phdrs` has none. The other fields of `ehdr` are those of the file and no
check reads them. `run-bytes-arm` runs the parser and the checks of `FileVerifyConfined` on the
file itself. -/
def file : File :=
  { bytes := elfBytes, ehdr := ehdr, phdrs := phdrs,
    shdrs := [], symtab := [], dynsym := [], relas := [] }

set_option maxRecDepth 1000000 in
/-- The file is a static executable with disjoint segments. -/
private theorem file_static :
    isStaticExec file = true ∧ file.loadSegmentsDisjoint AARCH64_PAGE_SIZE = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
private theorem verify_seg :
    file.findLoadSegment verifyAddr verifyBytes.size = some textSeg ∧
      file.isExecNonWritable verifyAddr verifyBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem verify_file : file.vaddrToSlice verifyAddr verifyBytes.size = some verifyBytes := by
  simp only [File.vaddrToSlice, verify_seg.1]
  exact verify_slice

set_option maxRecDepth 1000000 in
private theorem memcpy_seg :
    file.findLoadSegment memcpyAddr BytesArm.memcpyBytes.size = some textSeg ∧
      file.isExecNonWritable memcpyAddr BytesArm.memcpyBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem memcpy_file : file.vaddrToSlice memcpyAddr BytesArm.memcpyBytes.size = some BytesArm.memcpyBytes := by
  simp only [File.vaddrToSlice, memcpy_seg.1]
  exact memcpy_slice

set_option maxRecDepth 1000000 in
private theorem memset_seg :
    file.findLoadSegment memsetAddr BytesArm.memsetBytes.size = some textSeg ∧
      file.isExecNonWritable memsetAddr BytesArm.memsetBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem memset_file : file.vaddrToSlice memsetAddr BytesArm.memsetBytes.size = some BytesArm.memsetBytes := by
  simp only [File.vaddrToSlice, memset_seg.1]
  exact memset_slice

set_option maxRecDepth 1000000 in
private theorem keccakF_seg :
    file.findLoadSegment keccakFAddr keccakFBytes.size = some textSeg ∧
      file.isExecNonWritable keccakFAddr keccakFBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem keccakF_file : file.vaddrToSlice keccakFAddr keccakFBytes.size = some keccakFBytes := by
  simp only [File.vaddrToSlice, keccakF_seg.1]
  exact keccakF_slice

set_option maxRecDepth 1000000 in
private theorem update_seg :
    file.findLoadSegment updateAddr updateBytes.size = some textSeg ∧
      file.isExecNonWritable updateAddr updateBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem update_file : file.vaddrToSlice updateAddr updateBytes.size = some updateBytes := by
  simp only [File.vaddrToSlice, update_seg.1]
  exact update_slice

set_option maxRecDepth 1000000 in
private theorem finalize_seg :
    file.findLoadSegment finalizeAddr finalizeBytes.size = some textSeg ∧
      file.isExecNonWritable finalizeAddr finalizeBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem finalize_file : file.vaddrToSlice finalizeAddr finalizeBytes.size = some finalizeBytes := by
  simp only [File.vaddrToSlice, finalize_seg.1]
  exact finalize_slice

set_option maxRecDepth 1000000 in
private theorem hash_seg :
    file.findLoadSegment hashAddr hashBytes.size = some textSeg ∧
      file.isExecNonWritable hashAddr hashBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem hash_file : file.vaddrToSlice hashAddr hashBytes.size = some hashBytes := by
  simp only [File.vaddrToSlice, hash_seg.1]
  exact hash_slice

set_option maxRecDepth 1000000 in
private theorem wots_seg :
    file.findLoadSegment wotsAddr wotsBytes.size = some textSeg ∧
      file.isExecNonWritable wotsAddr wotsBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem wots_file : file.vaddrToSlice wotsAddr wotsBytes.size = some wotsBytes := by
  simp only [File.vaddrToSlice, wots_seg.1]
  exact wots_slice

set_option maxRecDepth 1000000 in
private theorem tree_seg :
    file.findLoadSegment treeAddr treeBytes.size = some textSeg ∧
      file.isExecNonWritable treeAddr treeBytes.size = true := by
  decide +kernel

/-- The file holds the bytes of the witness at the address of the function. -/
private theorem tree_file : file.vaddrToSlice treeAddr treeBytes.size = some treeBytes := by
  simp only [File.vaddrToSlice, tree_seg.1]
  exact tree_slice

private theorem zip_eq : closedSpec.codeFns.zip lay.codeAddrs =
    [((closedSpec.codeFns[0]!.1, Sphincs.SphincsVerify.code), verifyAddr),
     ((closedSpec.codeFns[1]!.1, Common.Memcpy.code), memcpyAddr),
     ((closedSpec.codeFns[2]!.1, Common.Memset.code), memsetAddr),
     ((closedSpec.codeFns[3]!.1, Common.KeccakF.code), keccakFAddr),
     ((closedSpec.codeFns[4]!.1, Common.Update.code), updateAddr),
     ((closedSpec.codeFns[5]!.1, Common.Finalize.code), finalizeAddr),
     ((closedSpec.codeFns[6]!.1, Common.Hash.code), hashAddr),
     ((closedSpec.codeFns[7]!.1, Sphincs.WotsLeaf.code), wotsAddr),
     ((closedSpec.codeFns[8]!.1, Sphincs.TreeFold.code), treeAddr)] := by
  rfl

/-- The read-only segment of the file, which holds the three tables. -/
def roSeg : Phdr := ⟨1, 4, 0, 0x200000, 1624, 1624⟩

/-- A slice of a byte array is the slice of what the array is extended to. -/
private theorem sliceBytes_prefix (pre post : ByteArray) (off len : Nat)
    (h : off + len ≤ pre.size) : sliceBytes (pre ++ post) off len = sliceBytes pre off len := by
  have h' : off + len ≤ (pre ++ post).size := by
    simp only [ByteArray.size_append]
    omega
  simp only [sliceBytes, h, h', ↓reduceIte, Option.some.injEq]
  rw [ByteArray.extract_append]
  simp [show off - pre.size = 0 by omega, show off + len - pre.size = 0 by omega]

/-- The file starts with `elfGap0`. -/
private theorem elf_prefix : elfBytes = elfGap0 ++ (BytesArm.memcpyBytes ++ memcpyPost) := by
  simp only [elfBytes, memcpyPost, ByteArray.append_assoc]

/-- The file holds a table at `va`, in its read-only segment: the segment of the table's bytes is
`roSeg`, and the kernel reads the table from `elfGap0` at the table's offset in the file. -/
private theorem table_file {va len : Nat} {bs : List UInt8} (hlen : bs.length = len)
    (hseg : file.findLoadSegment va len = some roSeg ∧ file.isReadOnly va len = true)
    (hoff : (va - 0x200000) + len ≤ 1708)
    (hsl : (sliceBytes elfGap0 (va - 0x200000) len).map (·.data.toList) = some bs) :
    file.isReadOnly va bs.length = true ∧
      ∃ slice, file.vaddrToSlice va bs.length = some slice ∧ slice.data.toList = bs := by
  rw [hlen]
  obtain ⟨slice, hs, hl⟩ := Option.map_eq_some_iff.mp hsl
  refine ⟨hseg.2, slice, ?_, hl⟩
  simp only [File.vaddrToSlice, hseg.1]
  change sliceBytes elfBytes (0 + (va - 0x200000)) len = some slice
  rw [Nat.zero_add, elf_prefix, sliceBytes_prefix _ _ _ _ (by rw [headers.1]; exact hoff)]
  exact hs

private theorem tables_len :
    roundConstsBytes.length = 192 ∧ oneByteBytes.length = 1 ∧ frameBytes.length = 42 := by
  decide +kernel

set_option maxRecDepth 1000000 in
private theorem tables_seg :
    (file.findLoadSegment 2097736 192 = some roSeg ∧ file.isReadOnly 2097736 192 = true) ∧
    (file.findLoadSegment 2098019 1 = some roSeg ∧ file.isReadOnly 2098019 1 = true) ∧
    (file.findLoadSegment 2097977 42 = some roSeg ∧ file.isReadOnly 2097977 42 = true) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The kernel reads the three tables from `elfGap0` at their offsets in the file. -/
private theorem tables_slice :
    (sliceBytes elfGap0 (2097736 - 0x200000) 192).map (·.data.toList) = some roundConstsBytes ∧
    (sliceBytes elfGap0 (2098019 - 0x200000) 1).map (·.data.toList) = some oneByteBytes ∧
    (sliceBytes elfGap0 (2097977 - 0x200000) 42).map (·.data.toList) = some frameBytes := by
  decide +kernel

/-- **The file holds the tables**: it passes `strictRodataOk` for `closedSpec` at `lay`. -/
theorem file_rodataOk : strictRodataOk closedSpec file lay = true := by
  refine strictRodataOk_of_slices fun p hp => ?_
  have hz : closedSpec.rodataSecs.zip lay.rodataAddrs =
      ((NativeRustcArm.roundConstantsLabel, roundConstsBytes), 2097736) ::
        ((NativeRustcArm.oneByteLabel, oneByteBytes), 2098019) ::
        ((NativeRustcArm.frameLabel, frameBytes), 2097977) ::
        (NativeRustcArm.deadLabels.map fun l => (l, ([] : List UInt8))).zip
          [2174720, 2174732, 2097928, 2246136, 2246160, 2246184] := by
    rfl
  rw [hz] at hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | hp
  · exact .inr (table_file tables_len.1 tables_seg.1 (by decide) tables_slice.1)
  · exact .inr (table_file tables_len.2.1 tables_seg.2.1 (by decide) tables_slice.2.1)
  · exact .inr (table_file tables_len.2.2 tables_seg.2.2 (by decide) tables_slice.2.2)
  · obtain ⟨l, -, hl⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    exact .inl (by rw [← hl])

set_option maxRecDepth 100000 in
/-- **The file holds the functions**: it passes `strictCodeOk` for `closedSpec` at `lay`. -/
theorem file_codeOk : strictCodeOk closedSpec file lay = true := by
  refine strictCodeOk_of_slices file_static.2 lay_structuralOk ?_
  rw [zip_eq]
  intro p hpm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := verify_seg.2
    have h2 := verify_file
    rw [verify_count] at h1 h2
    exact ⟨h1, verifyBytes, h2, verify_ok⟩
  · have h1 := memcpy_seg.2
    have h2 := memcpy_file
    rw [memcpy_count] at h1 h2
    exact ⟨h1, BytesArm.memcpyBytes, h2, memcpy_ok⟩
  · have h1 := memset_seg.2
    have h2 := memset_file
    rw [memset_count] at h1 h2
    exact ⟨h1, BytesArm.memsetBytes, h2, memset_ok⟩
  · have h1 := keccakF_seg.2
    have h2 := keccakF_file
    rw [keccakF_count] at h1 h2
    exact ⟨h1, keccakFBytes, h2, keccakF_ok⟩
  · have h1 := update_seg.2
    have h2 := update_file
    rw [update_count] at h1 h2
    exact ⟨h1, updateBytes, h2, update_ok⟩
  · have h1 := finalize_seg.2
    have h2 := finalize_file
    rw [finalize_count] at h1 h2
    exact ⟨h1, finalizeBytes, h2, finalize_ok⟩
  · have h1 := hash_seg.2
    have h2 := hash_file
    rw [hash_count] at h1 h2
    exact ⟨h1, hashBytes, h2, hash_ok⟩
  · have h1 := wots_seg.2
    have h2 := wots_file
    rw [wots_count] at h1 h2
    exact ⟨h1, wotsBytes, h2, wots_ok⟩
  · have h1 := tree_seg.2
    have h2 := tree_file
    rw [tree_count] at h1 h2
    exact ⟨h1, treeBytes, h2, tree_ok⟩

/-- **The hypotheses of `FileVerifyConfined` hold together on a linked file.** `file`, the bytes
and the headers of a static AArch64 link of `sphincs_verify`, is a static executable that passes
`strictFileOk` for `closedSpec` at `lay`, and a concrete entry state meets every hypothesis of
`VerifyConfinedFileOn` on the host of `lay`: its data memory holds the bytes of the loaded file on
the three tables. -/
theorem hypotheses_hold_together :
    isStaticExec file = true ∧ strictFileOk closedSpec file lay = true ∧
      ∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s verifyCodes ∧ StackOk s sphincsStackSize ∧
        TablesFromFile file lay s ∧
        ReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s sphincsStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s sphincsStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s sphincsStackSize := by
  have hfile : strictFileOk closedSpec file lay = true :=
    strictFileOk_iff.mpr ⟨file_codeOk, file_rodataOk⟩
  obtain ⟨pk, msg, sig, s, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    SphincsAsm.Witness.BytesArm.hypotheses_hold_together.2.2.2
  exact ⟨file_static.1, hfile, pk, msg, sig, s, h1, h2,
    (SphincsAsm.FileArm.tablesFromFile_iff lay_structuralOk hfile).mpr ⟨h3, h4, h5⟩, h6, h7, h8⟩

/-- **The loader's memory is the witness's code on the nine functions.** At every address of each
function, the memory of the loaded file (`loadMem file`) holds the byte that the code memory `code`
of `SphincsAsm.Witness.BytesArm` holds, which is the byte the kernel matched. -/
theorem loadMem_eq_code :
    ∀ p ∈ [(verifyAddr, verifyBytes), (memcpyAddr, BytesArm.memcpyBytes), (memsetAddr, BytesArm.memsetBytes), (keccakFAddr, keccakFBytes), (updateAddr, updateBytes), (finalizeAddr, finalizeBytes), (hashAddr, hashBytes), (wotsAddr, wotsBytes), (treeAddr, treeBytes)],
      ∀ i, i < p.2.size → loadMem file (p.1 + i) = code (p.1 + i) := by
  intro p hp i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (holds_of_slice file_static.2 verify_file i hi).trans (verify_holds i hi).symm
  · exact (holds_of_slice file_static.2 memcpy_file i hi).trans (memcpy_holds i hi).symm
  · exact (holds_of_slice file_static.2 memset_file i hi).trans (memset_holds i hi).symm
  · exact (holds_of_slice file_static.2 keccakF_file i hi).trans (keccakF_holds i hi).symm
  · exact (holds_of_slice file_static.2 update_file i hi).trans (update_holds i hi).symm
  · exact (holds_of_slice file_static.2 finalize_file i hi).trans (finalize_holds i hi).symm
  · exact (holds_of_slice file_static.2 hash_file i hi).trans (hash_holds i hi).symm
  · exact (holds_of_slice file_static.2 wots_file i hi).trans (wots_holds i hi).symm
  · exact (holds_of_slice file_static.2 tree_file i hi).trans (tree_holds i hi).symm

/-- **The contract of `sphincs_verify` on the loaded file**: from an entry state whose data memory
holds the file's bytes on the three tables, every run of the byte machine over the memory of the
loaded file, from the entry of `sphincs_verify`, returns the verdict of
`Sphincs.verifyWithKeccak`. -/
theorem verifyConfinedFileOn : VerifyConfinedFileOn file lay := by
  obtain ⟨hstatic, hfile, -⟩ := hypotheses_hold_together
  exact (SphincsAsm.FileArm.fileVerifyConfined file lay lay_structuralOk hstatic hfile).2.2.2.2

end SphincsAsm.Witness.FileArm

end

/-- info: 'SphincsAsm.Witness.FileArm.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.FileArm.hypotheses_hold_together

/-- info: 'SphincsAsm.Witness.FileArm.verifyConfinedFileOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.FileArm.verifyConfinedFileOn

/-- info: 'SphincsAsm.Witness.FileArm.loadMem_eq_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.FileArm.loadMem_eq_code
