module

public import SphincsAsm.BytesArm
public import SphincsAsm.Statement.FileArm
public import Elf.Arm.Loader.File

/-!
# The contract of AArch64 `sphincs_verify` on a loaded file

Proves `SphincsAsm.Statement.FileArm.FileVerifyConfined` from `loadedVerifyConfined` and the file
theorems: a file that passes `strictCodeOk` is loaded (`NativeRustcArm.Loader.loaded_of_strictCodeOk`),
and a file that passes `strictRodataOk` holds its tables
(`NativeRustcArm.Loader.table_of_strictRodataOk`), so an entry state whose data memory holds the
file's bytes on the tables has the tables in memory (`tablesFromFile_iff`). Pins the axioms.
-/

public section

namespace SphincsAsm.FileArm

open NativeRustc.Binary.Elf64
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm SphincsAsm.Statement.FileArm

/-- A table that the loaded file holds at `va`, in an entry state whose data memory holds the file's
bytes there, is a read-only buffer of that state at `va`. -/
private theorem readOnlyBuf_of_table {f : File} {s : MachineData} {va : Nat} {bs : List UInt8}
    (hmem : ∀ i (hi : i < bs.length), loadMem f (va + i) = some bs[i])
    (hnw : va + bs.length ≤ 2 ^ 64) (ht : TableFromFile f s va bs) :
    ReadOnlyBuf s.dmem (Int64.ofNat va).toBitVec bs s sphincsStackSize := by
  have haddr : (Int64.ofNat va).toBitVec = BitVec.ofNat 64 va := by simp
  rw [haddr]
  refine ⟨fun i hi => ?_, ?_, ht.2⟩
  · rw [← BitVec.ofNat_add, ht.1 i hi, hmem i hi]
  · simp only [NoWrap, BitVec.toNat_ofNat]
    have := Nat.mod_le va (2 ^ 64)
    omega

/-- A read-only buffer at `va` whose bytes the loaded file holds there is in the entry state as the
loader left it. -/
private theorem table_of_readOnlyBuf {f : File} {s : MachineData} {va : Nat} {bs : List UInt8}
    (hmem : ∀ i (hi : i < bs.length), loadMem f (va + i) = some bs[i])
    (hb : ReadOnlyBuf s.dmem (Int64.ofNat va).toBitVec bs s sphincsStackSize) :
    TableFromFile f s va bs := by
  have haddr : (Int64.ofNat va).toBitVec = BitVec.ofNat 64 va := by simp
  rw [haddr] at hb
  refine ⟨fun i hi => ?_, hb.2.2⟩
  rw [BitVec.ofNat_add, hb.1 i hi, hmem i hi]

/-- The three tables of `closedSpec` have a byte. -/
private theorem tables_ne :
    roundConstsBytes ≠ [] ∧ oneByteBytes ≠ [] ∧ frameBytes ≠ [] := by
  decide +kernel

/-- What a file that passes `strictFileOk` for `closedSpec` at `lay` gives for one table: the
address of its label on the host of `lay`, its bytes in the memory of the loaded file, and that it
does not wrap around the address space. -/
private def TableInFile (f : File) (addr : BitVec 64) (va : Nat) (bs : List UInt8) : Prop :=
  addr = (Int64.ofNat va).toBitVec ∧
    (∀ i (hi : i < bs.length), loadMem f (va + i) = some bs[i]) ∧ va + bs.length ≤ 2 ^ 64

/-- A file that passes `strictFileOk` for `closedSpec` at `lay` holds the three tables at the
addresses their labels have on the host of `lay`. -/
private theorem tablesInFile {f : File} {lay : ArmElfLayout}
    (hst : lay.structuralOk closedSpec = true) (hfile : strictFileOk closedSpec f lay = true) :
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    TableInFile f roundConstsAddr (lay.rodataAddrs.getD 0 0) roundConstsBytes ∧
    TableInFile f oneByteAddr (lay.rodataAddrs.getD 1 0) oneByteBytes ∧
    TableInFile f frameAddr (lay.rodataAddrs.getD 2 0) frameBytes := by
  obtain ⟨hcode, hro⟩ := strictFileOk_iff.mp hfile
  have hd := disjoint_of_strictCodeOk hcode
  have ⟨_, hRodata⟩ := ArmElfLayout.structuralOk_layout closedSpec lay hst
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 9 by decide))
  have hOb := congrArg Int64.toBitVec (hRodata 1 (show 1 < 9 by decide))
  have hFr := congrArg Int64.toBitVec (hRodata 2 (show 2 < 9 by decide))
  have hst' := hst
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  have hlenR : lay.rodataAddrs.length = 9 := hst'.1.1.2.trans (by decide)
  obtain ⟨a0, a1, a2, rest, hra⟩ : ∃ a0 a1 a2 rest, lay.rodataAddrs = a0 :: a1 :: a2 :: rest := by
    rcases hr : lay.rodataAddrs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
    · simp [hr] at hlenR
    · simp [hr] at hlenR
    · simp [hr] at hlenR
    · exact ⟨a0, a1, a2, rest, rfl⟩
  have hz : closedSpec.rodataSecs.zip lay.rodataAddrs =
      ((NativeRustcArm.roundConstantsLabel, roundConstsBytes), a0) ::
        ((NativeRustcArm.oneByteLabel, oneByteBytes), a1) ::
        ((NativeRustcArm.frameLabel, frameBytes), a2) ::
        (NativeRustcArm.deadLabels.map fun l => (l, ([] : List UInt8))).zip rest := by
    rw [hra]
    rfl
  obtain ⟨hne0, hne1, hne2⟩ := tables_ne
  simp only [hra, List.getD_cons_zero, List.getD_cons_succ] at hRc hOb hFr ⊢
  exact ⟨⟨hRc, table_of_strictRodataOk hd hro (hz ▸ List.mem_cons_self) hne0⟩,
    ⟨hOb, table_of_strictRodataOk hd hro (hz ▸ List.mem_cons_of_mem _ List.mem_cons_self) hne1⟩,
    ⟨hFr, table_of_strictRodataOk hd hro
      (hz ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hne2⟩⟩

/-- **The tables come from the file.** For a file that passes `strictFileOk` for `closedSpec` at
`lay`, an entry state has the three tables as the loader left them (`TablesFromFile`) exactly when
it has them in memory (`TablesInMemory`), on the host of `lay`. So `TablesFromFile` assumes of the
tables no more than that the data memory holds the file's bytes: what the bytes are follows from
the check. -/
theorem tablesFromFile_iff {f : File} {lay : ArmElfLayout}
    (hst : lay.structuralOk closedSpec = true) (hfile : strictFileOk closedSpec f lay = true)
    {s : MachineData} :
    TablesFromFile f lay s ↔ @TablesInMemory (mkArmHost closedSpec lay hst) s := by
  obtain ⟨⟨e0, m0, w0⟩, ⟨e1, m1, w1⟩, ⟨e2, m2, w2⟩⟩ := tablesInFile hst hfile
  let _ : NativeRustcArm.Host := mkArmHost closedSpec lay hst
  constructor
  · rintro ⟨t0, t1, t2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [show roundConstsAddr = _ from e0]
      exact readOnlyBuf_of_table m0 w0 t0
    · rw [show oneByteAddr = _ from e1]
      exact readOnlyBuf_of_table m1 w1 t1
    · rw [show frameAddr = _ from e2]
      exact readOnlyBuf_of_table m2 w2 t2
  · rintro ⟨b0, b1, b2⟩
    rw [show roundConstsAddr = _ from e0] at b0
    rw [show oneByteAddr = _ from e1] at b1
    rw [show frameAddr = _ from e2] at b2
    exact ⟨table_of_readOnlyBuf m0 b0, table_of_readOnlyBuf m1 b1, table_of_readOnlyBuf m2 b2⟩

/-- **The contract of `sphincs_verify` on a loaded file**: `FileVerifyConfined`. -/
theorem fileVerifyConfined : FileVerifyConfined := by
  intro f lay hst _ hfile
  obtain ⟨h1, h2, h3, h4, h5⟩ := SphincsAsm.BytesArm.loadedVerifyConfined lay hst (loadMem f)
    (loaded_of_strictCodeOk (strictFileOk_iff.mp hfile).1)
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro pk msg sig init r1 r2 ht r6 r7 r8
  exact h5 pk msg sig init r1 r2 ((tablesFromFile_iff hst hfile).mp ht) r6 r7 r8

/-- **The contract of `sphincs_verify` on the bytes of a file**: `FileBytesVerifyConfined`, from
`fileVerifyConfined`. The witness of `SphincsAsm.Witness.FileArm` is of `FileVerifyConfined`: the
Lean kernel cannot run `parse`, so no kernel-checked file meets the parse hypothesis here, and
`run-bytes-arm` checks it on a file when it runs. -/
theorem fileBytesVerifyConfined : FileBytesVerifyConfined :=
  fun _ f lay hst _ hstatic hfile => fileVerifyConfined f lay hst hstatic hfile

/-- **The checker gives the hypothesis.** If `checkLinkedElfArm` accepts the bytes of a file for
`closedSpec`, then the bytes parse to a file that passes `strictFileOk` for `closedSpec` at the
layout the checker returns, which passes the structural checks. With `isStaticExec`, these are the
hypotheses of `FileBytesVerifyConfined`. -/
theorem strictFileOk_of_checkLinkedElfArm {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {lay : ArmElfLayout}
    (hok : checkLinkedElfArm closedSpec elfBytes entryHints = .ok lay) :
    lay.structuralOk closedSpec = true ∧
      ∃ f, parse elfBytes = .ok f ∧ strictFileOk closedSpec f lay = true :=
  ⟨verifyArmElf_structuralOk (checkLinkedElfArm_verify hok),
    strictFileOk_of_verifyArmElf rfl (checkLinkedElfArm_verify hok)⟩

end SphincsAsm.FileArm

/-- info: 'SphincsAsm.FileArm.fileVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.fileVerifyConfined

/-- info: 'SphincsAsm.FileArm.fileBytesVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.fileBytesVerifyConfined

/-- info: 'SphincsAsm.FileArm.tablesFromFile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.tablesFromFile_iff

/-- info: 'SphincsAsm.FileArm.strictFileOk_of_checkLinkedElfArm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.strictFileOk_of_checkLinkedElfArm
