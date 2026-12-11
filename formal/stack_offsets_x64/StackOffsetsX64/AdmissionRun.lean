module

public import StackOffsetsX64.TableStateBridge
public import StackOffsetsX64.StackWindow
import all Kraken.Mem

/-!
# The admission run of the stock stub

This file composes the stack window, the case selector, the admission guards and the call setup into one
run from `0x400393`. `StockHostAt file s index` collects the premises on the machine state `s` and the file
bytes for a case index below 11: RBX holds the index, the file holds the selected case record and the stack
table, memory returns those file bytes at their addresses, and the `selected_case` slot `0x405028` and the
return slot `0x10010ff8` are present. No premise constrains RCX, RDX, RSP, R12, R13 or the status flags at
`0x400393`: the window and the selector set them before the guards read them.

`stockAdmissionRunEventually` holds for any executable with the placements of `StockStackWindowAt`,
`StockCaseSelectionAt` and `StockAdmissionPlacement`. It takes two continuations. For a selected length up
to 96 the run continues from `stockFixtureEntry s index` at the entry `0x400120` of `stack_offsets`. For a
larger length it continues from `stockRejection s index`. `stockAdmissionRunOutcome` closes both
continuations: a length up to 96 reaches `stockFixtureEntry`, length 97 reaches `reject_input` at
`0x4004fa`, and a length of 98 or more reaches `reject_range` at `0x400501`. `stockFixtureEntryAbi` gives
the entry state: RDI `0x405008` (the result buffer in the pinned build), RSI the case's pointer, RDX its length, RSP
`0x10010ff8` and the return address `0x400449` in the slot at RSP. `stockCaseAdmitted` classifies the
eleven stock cases: the stub rejects cases 5, 6 and 7, and only case 5 fails the budget guard.

`Eventually` does not record the states that a run passes through. `stockStubTextAdmissionAvoidsFixture`
therefore states the outcome for `stockStubText` with a step relation that also requires the current
address to differ from `0x400120`: a rejected run reaches its rejection label without executing
`0x400120`, and an admitted run reaches `0x400120` only as its final state. The proof runs the general
theorem on a copy of `stockStubText` with a data block at `0x400120`, from which Kraken has no step, and
transfers the run back with `eventuallyAvoiding`.

`stockHostAtSatisfiable` shows that the premises can hold together, on the synthetic file `stockHostFile`
and the state `stockHostState index`. The witness is not the loader's image: `stockHostFile` is zero
outside the admission bytes, the case records and the table, it backs the `selected_case` slot with file
bytes instead of zero-filled `.bss`, and the state stores the return slot without modeling the stack
mapping.

These obligations stay open:

- The loader and the stub's instructions before `0x400393` must produce a state satisfying `StockHostAt`.
  `EntrySetup.lean` covers those instructions under the host-call premise.
- The loader must give read access to the case records and the table, write access to the
  `selected_case` slot and the return slot, and execute access to the stub. Kraken checks no page
  permissions.
- The linked image must be an `Executable` with the three placement structures. `StubFileBinding.lean`
  binds them to the stub's file bytes.
- The behavior of `stack_offsets` at `0x400120`, the checks after it returns and the exit paths are not
  covered.
- The table holds the test values of `StackTable.lean`, not stack bounds.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- The premises of the admission run on the machine state `s` at `0x400393` and the file bytes `file`, for
the case `index`. -/
structure StockHostAt (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length) : Prop where
  /-- RBX holds the case index, which the selector turns into the record address. -/
  selector : s.regs.rbx.toBitVec = BitVec.ofNat 64 index.val
  /-- The file holds the selected record's pointer and length words. -/
  caseFile : stockCaseFileArguments file index = stockCaseArgumentBytes index
  /-- Memory returns the record's file bytes at the record's address. -/
  caseMapped : StockCaseArgumentsMapped file s.dmem index
  /-- The file holds the stack table's 784 bytes at offset `0x49f8`. -/
  tableFile : (file.drop 0x49f8).take 784 = stockTableBytes
  /-- Memory returns the table's file bytes at `0x4049f8`. Only lengths below 98 use it. -/
  tableMapped : ∀ i : Nat, i < 784 →
    s.dmem.get? (BitVec.ofNat 64 (0x4049f8 + i)) = file[0x49f8 + i]?
  /-- The eight bytes of the `selected_case` slot at `0x405028` are present. Only admitted lengths use it. -/
  selectedSlot : ∃ old, s.dmem.loadInt 0x405028#64 8 = some old
  /-- The eight bytes of the return slot at `0x10010ff8` are present. Only admitted lengths use it. -/
  returnSlot : ∃ old, s.dmem.loadInt 0x10010ff8#64 8 = some old

/-- The machine data at the range guard `0x4003d1`, after the stack window and the selector for `index`. -/
def stockSelectedData (s : MachineData) (index : Fin stockCaseArguments.length) : MachineData :=
  (stockCaseSelectionSuccessor (stockStackWindowSuccessor s).data index).data

/-- The state at the entry `0x400120` of `stack_offsets` after an admitted run for `index`: the call setup's
successor after the guards, with the case's pointer as input. -/
def stockFixtureEntry (s : MachineData) (index : Fin stockCaseArguments.length) : MachineState :=
  callSetupSuccessor (admissionSuccessor (stockSelectedData s index)).data
    (stockCasePointer index).toBitVec

/-- The state after the guards for `index`. For a rejected length it is at `reject_input` or
`reject_range`. -/
def stockRejection (s : MachineData) (index : Fin stockCaseArguments.length) : MachineState :=
  admissionSuccessor (stockSelectedData s index)

/-- If RBX holds the case index at `0x400393`, then after the selector R12 holds the address of the case's
record. -/
theorem stockSelectedRecord (s : MachineData) (index : Fin stockCaseArguments.length)
    (selector : s.regs.rbx.toBitVec = BitVec.ofNat 64 index.val) :
    (stockSelectedData s index).regs.r12.toBitVec = stockCaseRecordAddress index := by
  have r12 : (stockSelectedData s index).regs.r12.toBitVec =
      (s.regs.rbx.toBitVec <<< (5 : Nat)) + 0x403000#64 := rfl
  rw [r12, selector]
  have address : ∀ i : Fin stockCaseArguments.length,
      (BitVec.ofNat 64 i.val <<< (5 : Nat)) + 0x403000#64 = stockCaseRecordAddress i := by
    decide
  exact address index

/-- Under `StockHostAt`, the eight-byte load of the selected length's table entry returns `stackRequired` of
the length, when the length is below 98. -/
theorem stockHostTableEntry {file : List UInt8} {s : MachineData}
    {index : Fin stockCaseArguments.length} (host : StockHostAt file s index)
    (inRange : (stockCaseLength index).toNat < stackTableLength) :
    s.dmem.loadInt (tableEntryAddress (stockCaseLength index).toNat) 8 =
      some (stackRequired (stockCaseLength index).toNat : Int) :=
  stockTableLoadOfMappedFile file s.dmem host.tableFile host.tableMapped _ inRange

/-- The guards' outcome for the selected case: `0x4003f3` for a length up to 96, `0x4004fa` for 97 and
`0x400501` for 98 or more. -/
theorem stockRejectionPc (s : MachineData) (index : Fin stockCaseArguments.length) :
    (stockRejection s index).pc = if (stockCaseLength index).toNat ≤ 96 then 0x4003f3
      else if (stockCaseLength index).toNat < 98 then 0x4004fa else 0x400501 :=
  admissionSuccessorPc _

/-- The entry state of `stack_offsets` after an admitted run: at `0x400120`, RDI `0x405008` (the result
buffer in the pinned build), RSI the case's pointer, RDX the case's length, RSP `0x10010ff8`, and the
eight-byte load at RSP returns the return address `0x400449`. -/
theorem stockFixtureEntryAbi (s : MachineData) (index : Fin stockCaseArguments.length) :
    (stockFixtureEntry s index).pc = 0x400120 ∧
    (stockFixtureEntry s index).data.regs.rdi = 0x405008 ∧
    (stockFixtureEntry s index).data.regs.rsi = stockCasePointer index ∧
    (stockFixtureEntry s index).data.regs.rdx = stockCaseLength index ∧
    (stockFixtureEntry s index).data.regs.rsp = 0x10010ff8 ∧
    (stockFixtureEntry s index).data.dmem.loadInt 0x10010ff8#64 8 = some 0x400449 := by
  refine ⟨rfl, rfl, UInt64.ofBitVec_toBitVec _, ?_, rfl, callSetupReturnSlot _ _⟩
  exact admissionSuccessorRdx (stockSelectedData s index)

/-- The admission run with continuations. For an executable with the placements of the stack window, the
selector and the admission rows, and a state `s` and file satisfying `StockHostAt` for `index`: if `post`
eventually holds from `stockFixtureEntry s index` when the case's length is at most 96, and from
`stockRejection s index` when it is above 96, then `post` eventually holds from `0x400393`. -/
theorem stockAdmissionRunEventually (e : Executable) (window : StockStackWindowAt e)
    (selection : StockCaseSelectionAt e) {readCode : Int64 → Nat → Option (List UInt8)}
    (admission : StockAdmissionPlacement e readCode) (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length) (host : StockHostAt file s index)
    (post : MachineState → Prop)
    (admitted : (stockCaseLength index).toNat ≤ 96 →
      Eventually (step1 e) post (stockFixtureEntry s index))
    (rejected : 96 < (stockCaseLength index).toNat →
      Eventually (step1 e) post (stockRejection s index)) :
    Eventually (step1 e) post ⟨s, 0x400393⟩ := by
  obtain ⟨rangeCmpAt, jaeAt, rangeRejectAt, leaAt, tableCmpAt, jaAt, budgetRejectAt⟩ :=
    stockAdmissionGuardPlacements admission
  apply stockStackWindowThenSelection e window selection file s index host.selector host.caseFile
    host.caseMapped post
  change Eventually (step1 e) post ⟨stockSelectedData s index, 0x4003d1⟩
  have tableLoad := fun inRange => stockHostTableEntry host inRange
  by_cases inBudget : (stockCaseLength index).toNat ≤ 96
  · obtain ⟨savedCase, selectedMapped⟩ := host.selectedSlot
    obtain ⟨ra, retMapped⟩ := host.returnSlot
    exact admissionThenCall e rangeCmpAt jaeAt rangeRejectAt leaAt tableCmpAt jaAt budgetRejectAt
      (stockAdmissionCallSetupAt admission) (stockSelectedData s index) inBudget tableLoad
      (stockCasePointer index).toBitVec (stockStackWindowSelectionStackTop s index)
      (stockCaseInputOfMappedFile file (stockSelectedData s index) index host.caseFile
        host.caseMapped (stockSelectedRecord s index host.selector))
      savedCase ra selectedMapped retMapped post (admitted inBudget)
  · exact admissionEventually e rangeCmpAt jaeAt rangeRejectAt leaAt tableCmpAt jaAt
      budgetRejectAt (stockSelectedData s index) tableLoad post (rejected (by omega))

/-- The admission run's outcome. Under the premises of `stockAdmissionRunEventually`, every run from
`0x400393` reaches one of three states: `stockFixtureEntry s index` when the case's length is at most 96,
`stockRejection s index` at `0x4004fa` when it is 97, and `stockRejection s index` at `0x400501` when it is
98 or more. -/
theorem stockAdmissionRunOutcome (e : Executable) (window : StockStackWindowAt e)
    (selection : StockCaseSelectionAt e) {readCode : Int64 → Nat → Option (List UInt8)}
    (admission : StockAdmissionPlacement e readCode) (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length) (host : StockHostAt file s index) :
    Eventually (step1 e) (fun t =>
      ((stockCaseLength index).toNat ≤ 96 ∧ t = stockFixtureEntry s index) ∨
      ((stockCaseLength index).toNat = 97 ∧ t = stockRejection s index ∧ t.pc = 0x4004fa) ∨
      (98 ≤ (stockCaseLength index).toNat ∧ t = stockRejection s index ∧ t.pc = 0x400501))
      ⟨s, 0x400393⟩ := by
  apply stockAdmissionRunEventually e window selection admission file s index host
  · intro inBudget
    exact .done _ (.inl ⟨inBudget, rfl⟩)
  · intro reject
    apply Eventually.done
    have pc := stockRejectionPc s index
    have notAdmitted : ¬ (stockCaseLength index).toNat ≤ 96 := by omega
    by_cases budget : (stockCaseLength index).toNat < 98
    · simp only [notAdmitted, budget, ↓reduceIte] at pc
      exact .inr (.inl ⟨by omega, rfl, pc⟩)
    · simp only [notAdmitted, budget, ↓reduceIte] at pc
      exact .inr (.inr ⟨by omega, rfl, pc⟩)

/-- Of the eleven stock cases, the guards admit all but cases 5, 6 and 7, and only case 5 has length 97. -/
theorem stockCaseAdmitted (index : Fin stockCaseArguments.length) :
    ((stockCaseLength index).toNat ≤ 96 ↔ index.val ∉ [5, 6, 7]) ∧
    ((stockCaseLength index).toNat = 97 ↔ index.val = 5) := by
  revert index
  decide

/-- A synthetic `0x5030`-byte file: the admission bytes at offset `0x3d1`, the eleven case records at
`0x3000` with a 32-byte stride, the stack table at `0x49f8`, and zeros elsewhere. It is not the linked
image. -/
def stockHostFile : List UInt8 :=
  List.replicate 0x3d1 0 ++ stockAdmissionBytes ++ List.replicate (0x3000 - 0x449) 0 ++
    (List.finRange stockCaseArguments.length).flatMap
      (fun index => stockCaseArgumentBytes index ++ List.replicate 16 0) ++
    List.replicate (0x49f8 - 0x3160) 0 ++ stockTableBytes ++ List.replicate (0x5030 - 0x4d08) 0

/-- `stockHostFile` has `0x5030` bytes. -/
theorem stockHostFileLength : stockHostFile.length = 0x5030 := by
  decide +kernel

/-- `stockHostFile` holds the admission bytes at offset `0x3d1`. -/
theorem stockHostFileAdmission : (stockHostFile.drop 0x3d1).take 120 = stockAdmissionBytes := by
  decide +kernel

/-- `stockHostFile` holds every case's pointer and length words. -/
theorem stockHostFileCases (index : Fin stockCaseArguments.length) :
    stockCaseFileArguments stockHostFile index = stockCaseArgumentBytes index := by
  revert index
  decide +kernel

/-- `stockHostFile` holds the stack table at offset `0x49f8`. -/
theorem stockHostFileTable : (stockHostFile.drop 0x49f8).take 784 = stockTableBytes := by
  decide +kernel

/-- `stockHostFile` mapped at virtual address `0x400000`, with eight zero bytes stored at the return slot
`0x10010ff8`. -/
def stockHostMem : Mem 64 :=
  Mem.storeInt (stockHostFile.At 0x400000#64) 0x10010ff8#64 8 0

/-- The witness state for `index`: RBX holds the index and memory is `stockHostMem`. -/
def stockHostState (index : Fin stockCaseArguments.length) : MachineData :=
  { regs := { rbx := UInt64.ofNat index.val }, dmem := stockHostMem }

private theorem storedFileGet (file : List UInt8) (fileSize : file.length = 0x5030) (k : Nat)
    (inFile : k < 0x5030) :
    (Mem.storeInt (file.At 0x400000#64) 0x10010ff8#64 8 0).get?
      (BitVec.ofNat 64 (0x400000 + k)) = file[k]? := by
  have far : 8 ≤ (BitVec.ofNat 64 (0x400000 + k) - 0x10010ff8#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have offset : (BitVec.ofNat 64 (0x400000 + k) - 0x400000#64).toNat = k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  change (file.At 0x400000#64 ∪ (Int.toBytes 8 0).At 0x10010ff8#64)[
    BitVec.ofNat 64 (0x400000 + k)]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length]),
    List.getElem?_eq_none (by simpa [Int.toBytes_length] using far)]
  change (file.At 0x400000#64)[BitVec.ofNat 64 (0x400000 + k)]? = _
  rw [get?_At _ _ _ (by rw [fileSize]; decide), offset]

private theorem storedFileSlot (file : List UInt8) (i : Nat) (inWord : i < 8) :
    (Mem.storeInt (file.At 0x400000#64) 0x10010ff8#64 8 0).get?
      (0x10010ff8#64 + BitVec.ofNat 64 i) = (Int.toBytes 8 0)[i]? := by
  change (file.At 0x400000#64 ∪ (Int.toBytes 8 0).At 0x10010ff8#64)[
    0x10010ff8#64 + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.getElem?_union]
  have written := get?_At_idx (Int.toBytes 8 0) 0x10010ff8#64 i (by omega)
    (by simp [Int.toBytes_length])
  simp only [Std.ExtHashMap.get?_eq_getElem?] at written
  rw [written, List.getElem?_eq_getElem (by simpa [Int.toBytes_length] using inWord)]
  rfl

private theorem hostMemFile (k : Nat) (inFile : k < 0x5030) :
    stockHostMem.get? (BitVec.ofNat 64 (0x400000 + k)) = stockHostFile[k]? :=
  storedFileGet stockHostFile stockHostFileLength k inFile

private theorem loadBytesOfLookups (m : Mem 64) (addr : BitVec 64) (bs : List UInt8)
    (read : ∀ i : Nat, i < bs.length → m.get? (addr + BitVec.ofNat 64 i) = bs[i]?) :
    m.loadBytes addr bs.length = some bs := by
  have lookups : ((List.range bs.length).map fun i => m.get? (addr + BitVec.ofNat 64 i)) =
      bs.map some := by
    apply List.ext_getElem?
    intro i
    by_cases inRange : i < bs.length
    · rw [List.getElem?_map, List.getElem?_range inRange, Option.map_some, read i inRange]
      simp [List.getElem?_eq_getElem inRange]
    · have outLeft : bs.length ≤ i := Nat.le_of_not_gt inRange
      have outRange : (List.range bs.length)[i]? = none :=
        List.getElem?_eq_none (by simp [outLeft])
      rw [List.getElem?_map, outRange, List.getElem?_map, List.getElem?_eq_none outLeft]
      rfl
  rw [Mem.loadBytes, lookups]
  simpa using (List.mapM_pure (m := Option) (f := id) (l := bs))

private theorem hostFileWord (start : Nat) (fits : start + 8 ≤ 0x5030) :
    stockHostMem.loadBytes (BitVec.ofNat 64 (0x400000 + start)) 8 =
      some ((stockHostFile.drop start).take 8) := by
  have size : ((stockHostFile.drop start).take 8).length = 8 := by
    simp [stockHostFileLength]
    omega
  have load := loadBytesOfLookups stockHostMem (BitVec.ofNat 64 (0x400000 + start))
    ((stockHostFile.drop start).take 8) (by
      intro i inWord
      rw [size] at inWord
      rw [← BitVec.ofNat_add, Nat.add_assoc, hostMemFile _ (by omega),
        List.getElem?_take_of_lt inWord, List.getElem?_drop])
  rwa [size] at load

/-- The admission run's premises are consistent: `stockHostFile` and `stockHostState index` satisfy
`StockHostAt` for every case index. -/
theorem stockHostAtSatisfiable (index : Fin stockCaseArguments.length) :
    StockHostAt stockHostFile (stockHostState index) index := by
  have bound : index.val < 11 := index.isLt
  have record : stockCaseRecordAddress index =
      BitVec.ofNat 64 (0x400000 + (0x3000 + 32 * index.val)) := by
    unfold stockCaseRecordAddress
    congr 1
    omega
  refine ⟨?_, stockHostFileCases index, ⟨?_, ?_⟩, stockHostFileTable, ?_, ?_, ?_⟩
  · change (UInt64.ofNat index.val).toBitVec = _
    simp [UInt64.toBitVec_ofNat']
  · change stockHostMem.loadBytes _ 8 = _
    rw [record, hostFileWord _ (by omega)]
    simp [stockCaseFileArguments, stockCaseRecordOffset, List.take_take]
  · change stockHostMem.loadBytes _ 8 = _
    rw [record, ← BitVec.ofNat_add, show 0x400000 + (0x3000 + 32 * index.val) + 8 =
      0x400000 + (0x3000 + 32 * index.val + 8) by omega, hostFileWord _ (by omega)]
    simp [stockCaseFileArguments, stockCaseRecordOffset, List.drop_take, List.drop_drop]
  · intro i inTable
    change stockHostMem.get? _ = _
    rw [show 0x4049f8 + i = 0x400000 + (0x49f8 + i) by omega, hostMemFile _ (by omega)]
  · refine ⟨Int.ofBytes ((stockHostFile.drop 0x5028).take 8), ?_⟩
    change Option.map Int.ofBytes
      (stockHostMem.loadBytes (BitVec.ofNat 64 (0x400000 + 0x5028)) 8) = _
    rw [hostFileWord _ (by omega)]
    rfl
  · refine ⟨Int.ofBytes (Int.toBytes 8 0), ?_⟩
    change Option.map Int.ofBytes
      (stockHostMem.loadBytes 0x10010ff8#64 (Int.toBytes 8 0).length) = _
    rw [loadBytesOfLookups]
    · rfl
    intro i inWord
    exact storedFileSlot stockHostFile i (by simpa [Int.toBytes_length] using inWord)

/-- `stockAdmissionRunOutcome` for `stockStubText`, under `StockHostAt file s index`. -/
theorem stockStubTextAdmissionOutcome (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length) (host : StockHostAt file s index) :
    Eventually (step1 stockStubText) (fun t =>
      ((stockCaseLength index).toNat ≤ 96 ∧ t = stockFixtureEntry s index) ∨
      ((stockCaseLength index).toNat = 97 ∧ t = stockRejection s index ∧ t.pc = 0x4004fa) ∨
      (98 ≤ (stockCaseLength index).toNat ∧ t = stockRejection s index ∧ t.pc = 0x400501))
      ⟨s, 0x400393⟩ :=
  stockAdmissionRunOutcome stockStubText stockStubTextStackWindowAt stockStubTextCaseSelectionAt
    (stockStubTextAdmissionPlacement stockHostFile stockHostFileAdmission) file s index host

private def fixtureGap : Kraken.Sized Directive :=
  ⟨.byteArray ⟨Array.replicate 0x1d0 0⟩, 0x1d0⟩

private def trappedStubText : Executable :=
  ⟨0x400120, fixtureGap :: stockStubText.program⟩

private theorem trappedWithAddresses :
    trappedStubText.withAddresses =
      { fixtureGap with addr := 0x400120 } :: stockStubText.withAddresses := by
  have start : (0x400120 : Int64) + Int64.ofNat fixtureGap.size = stockStubText.startAddr := by
    decide
  have eta : stockStubText = ⟨stockStubText.startAddr, stockStubText.program⟩ := rfl
  rw [trappedStubText, Kraken.Executable.withAddresses, start, ← eta]

private theorem trappedAt (pc : Int64) (away : pc ≠ 0x400120) :
    trappedStubText.directivesAtAddress pc = stockStubText.directivesAtAddress pc := by
  have skip : decide ((0x400120 : Int64) ≠ pc) = true := decide_eq_true (Ne.symm away)
  simp only [Kraken.Executable.directivesAtAddress, trappedWithAddresses, List.dropWhile_cons,
    skip, ↓reduceIte]

private theorem trappedLabels : trappedStubText.labels = stockStubText.labels := by
  unfold Kraken.Executable.labels
  rw [trappedWithAddresses]
  simp [fixtureGap]

private theorem trappedStep (t : MachineState) (q : MachineState → Prop) (away : t.pc ≠ 0x400120)
    (run : step1 trappedStubText t q) : step1 stockStubText t q := by
  unfold step1 Executable.step at *
  rwa [trappedAt t.pc away, trappedLabels] at run

private theorem trappedStuck (t : MachineState) (q : MachineState → Prop)
    (atFixture : t.pc = 0x400120) :
    ¬ step1 trappedStubText t q := by
  have gapFirst : ∃ rest, trappedStubText.directivesAtAddress t.pc = fixtureGap :: rest := by
    rw [atFixture]
    simp [Kraken.Executable.directivesAtAddress, trappedWithAddresses]
  obtain ⟨rest, first⟩ := gapFirst
  unfold step1 Executable.step
  rw [first]
  have filled : (⟨Array.replicate 0x1d0 0⟩ : ByteArray).isEmpty = false := by
    simp [ByteArray.isEmpty, ByteArray.size]
  simp [Directives.interp, Directive.interp, fixtureGap, filled, Kraken.Effects.All]

private theorem trappedPlacements :
    StockStackWindowAt trappedStubText ∧ StockCaseSelectionAt trappedStubText ∧
    StockAdmissionPlacement trappedStubText (readStockAdmissionFile stockHostFile) := by
  have window := stockStubTextStackWindowAt
  have selection := stockStubTextCaseSelectionAt
  have admission := stockStubTextAdmissionPlacement stockHostFile stockHostFileAdmission
  have away : (stockAdmissionPlan.map (·.pc)).all (· != 0x400120) = true := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨admission.bytesAt, ?_, ?_, ?_⟩⟩
  all_goals first
    | (intro row member
       rw [trappedAt row.pc (by
         simpa using List.all_eq_true.mp away row.pc (List.mem_map_of_mem member))]
       exact admission.directiveAt row member)
    | (rw [trappedLabels]
       first | exact admission.rangeLabel | exact admission.budgetLabel)
    | (rw [trappedAt _ (by decide)]
       first
        | exact window.top | exact window.lea | exact window.baseCmp | exact window.baseJb
        | exact window.sub | exact window.budgetCmp | exact window.budgetJb
        | exact selection.lea | exact selection.shift | exact selection.add
        | exact selection.length)

/-- A run that avoids an address. If `trap` steps as `e` at every address other than `a` and has no step at
`a`, then a run of `trap` to `post` is a run of `e` to `post` in which no step starts at `a`. -/
theorem eventuallyAvoiding {e trap : Executable} {a : Int64} {post : MachineState → Prop}
    (agree : ∀ t q, t.pc ≠ a → step1 trap t q → step1 e t q)
    (stuck : ∀ t q, t.pc = a → ¬ step1 trap t q) {t : MachineState}
    (run : Eventually (step1 trap) post t) :
    Eventually (fun u q => u.pc ≠ a ∧ step1 e u q) post t := by
  induction run with
  | done t holds => exact .done t holds
  | step t mid first _ next =>
    by_cases atTrap : t.pc = a
    · exact absurd first (stuck t mid atTrap)
    · exact .step t mid ⟨atTrap, agree t mid atTrap first⟩ next

/-- The admission outcome of `stockStubText` for a step relation that also requires the current address to
differ from `0x400120`. Under `StockHostAt file s index`, every run from `0x400393` reaches the three-way
outcome of `stockAdmissionRunOutcome` without executing `0x400120`: an admitted run reaches it only as its
final state. -/
theorem stockStubTextAdmissionAvoidsFixture (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length) (host : StockHostAt file s index) :
    Eventually (fun t q => t.pc ≠ 0x400120 ∧ step1 stockStubText t q) (fun t =>
      ((stockCaseLength index).toNat ≤ 96 ∧ t = stockFixtureEntry s index) ∨
      ((stockCaseLength index).toNat = 97 ∧ t = stockRejection s index ∧ t.pc = 0x4004fa) ∨
      (98 ≤ (stockCaseLength index).toNat ∧ t = stockRejection s index ∧ t.pc = 0x400501))
      ⟨s, 0x400393⟩ := by
  obtain ⟨window, selection, admission⟩ := trappedPlacements
  exact eventuallyAvoiding trappedStep trappedStuck
    (stockAdmissionRunOutcome trappedStubText window selection admission file s index host)

example (index : Fin stockCaseArguments.length) :
    Eventually (step1 stockStubText) (fun t =>
      ((stockCaseLength index).toNat ≤ 96 ∧ t = stockFixtureEntry (stockHostState index) index) ∨
      ((stockCaseLength index).toNat = 97 ∧ t = stockRejection (stockHostState index) index ∧
        t.pc = 0x4004fa) ∨
      (98 ≤ (stockCaseLength index).toNat ∧ t = stockRejection (stockHostState index) index ∧
        t.pc = 0x400501))
      ⟨stockHostState index, 0x400393⟩ :=
  stockStubTextAdmissionOutcome stockHostFile _ index (stockHostAtSatisfiable index)

end StackOffsetsX64.Admission
