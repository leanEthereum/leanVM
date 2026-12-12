module

public import StackOffsetsX64.CallSetup
public import Kraken.ToBytes

/-!
# The stock admission instructions and their bytes

The 16 instructions of the stock `_start` stub at `[0x4003d1, 0x400449)`: the range guard, the budget guard
and the call setup. `stockAdmissionRows` lists each instruction's address and its bytes, which
`replay/check-image.py` compares with both linked images. `stockAdmissionCode` lists the sized Kraken
directive that models each one (from `AdmissionGuards.lean` and `CallSetup.lean`), and `stockAdmissionPlan`
pairs them. The two conditional branches compute their targets by sign-extending the encoded 32-bit
displacement and adding it to the instruction's end (`decodeStockRel32`): `0x400501` (`reject_range`,
`stockRangeRel32`) and `0x4004fa` (`reject_input`, `stockBudgetRel32`).

`StockAdmissionPlacement e readCode` collects each row's bytes read through `readCode`, each row's directive at
its address, and the two rejection labels. The guard and call-setup proofs use the directives and the labels,
and no proof reads the bytes.
`stockAdmissionFileBytesAt` derives every row's bytes from one equality: the 120 bytes at file offset
`0x3d1` are `stockAdmissionBytes`. Its reader (`readStockAdmissionFile`) translates virtual address
`0x4003d1` to file offset `0x3d1` and checks that each read fits in the slice.
`stockAdmissionPlacementOfFile` builds the placement from that file premise, the directive placements and
the two label bindings.

The pairing of bytes with directives is not proved in Lean: Kraken has no x86 decoder. It rests on
`replay-admission.sh --encoding`, which prints the directives with Kraken's AT&T printer, assembles them
with GNU as and compares the bytes. ELF load permissions and the correspondence between the typed
executable and the loaded code are not covered.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- The address and the linked bytes of each of the 16 stock admission instructions, from
`0x4003d1` to the call at `0x400444`. -/
def stockAdmissionRows : List (Int64 × List UInt8) :=
  [ (0x4003d1, [0x48, 0x81, 0xfa, 0x62, 0x00, 0x00, 0x00])
  , (0x4003d8, [0x0f, 0x83, 0x23, 0x01, 0x00, 0x00])
  , (0x4003de, [0x48, 0x8d, 0x05, 0x13, 0x46, 0x00, 0x00])
  , (0x4003e5, [0x48, 0x81, 0x3c, 0xd0, 0x00, 0x40, 0x00, 0x00])
  , (0x4003ed, [0x0f, 0x87, 0x07, 0x01, 0x00, 0x00])
  , (0x4003f3, [0x48, 0x8d, 0x3d, 0x0e, 0x4c, 0x00, 0x00])
  , (0x4003fa, [0x49, 0x8b, 0x34, 0x24])
  , (0x4003fe, [0x4c, 0x89, 0x25, 0x23, 0x4c, 0x00, 0x00])
  , (0x400405, [0x4c, 0x89, 0xec])
  , (0x400408, [0x48, 0xbb, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11])
  , (0x400412, [0x48, 0xbd, 0x99, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22])
  , (0x40041c, [0x49, 0xbc, 0xaa, 0x99, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33])
  , (0x400426, [0x49, 0xbd, 0xbb, 0xaa, 0x99, 0x88, 0x77, 0x66, 0x55, 0x44])
  , (0x400430, [0x49, 0xbe, 0xcc, 0xbb, 0xaa, 0x99, 0x88, 0x77, 0x66, 0x55])
  , (0x40043a, [0x49, 0xbf, 0xdd, 0xcc, 0xbb, 0xaa, 0x99, 0x88, 0x77, 0x66])
  , (0x400444, [0xe8, 0xd7, 0xfc, 0xff, 0xff]) ]

/-- The 120 bytes of the stock admission instructions, concatenated in address order. -/
def stockAdmissionBytes : List UInt8 := stockAdmissionRows.flatMap Prod.snd

/-- Reads `size` bytes at virtual address `pc` from `bytes`, taken as the code that starts at
`0x4003d1`. Returns `none` when `pc` lies below `0x4003d1` or the read runs past the end of `bytes`. -/
def readStockAdmissionSlice (bytes : List UInt8) (pc : Int64) (size : Nat) :
    Option (List UInt8) :=
  let address := pc.toBitVec.toNat
  let offset := address - 0x4003d1
  if 0x4003d1 ≤ address ∧ offset + size ≤ bytes.length then
    some ((bytes.drop offset).take size)
  else none

/-- Reads `size` bytes at virtual address `pc` from the 120-byte slice of `file` at offset `0x3d1`,
which the linked images map at `0x4003d1`. -/
def readStockAdmissionFile (file : List UInt8) (pc : Int64) (size : Nat) : Option (List UInt8) :=
  readStockAdmissionSlice ((file.drop 0x3d1).take 120) pc size

/-- The sized Kraken directives that model the 16 stock admission instructions, each at its address:
the range and budget guards, then `callSetupCode`. -/
def stockAdmissionCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x4003d1, rangeCmp)
  , (0x4003d8, rangeJae)
  , (0x4003de, tableLea)
  , (0x4003e5, tableCmp)
  , (0x4003ed, budgetJa) ] ++ callSetupCode

/-- One stock admission instruction: its address, its linked bytes and the directive that models it. -/
structure StockAdmissionRow where
  pc : Int64
  bytes : List UInt8
  instruction : Kraken.Sized Directive

/-- The 16 stock admission rows: `stockAdmissionRows` paired with `stockAdmissionCode`, in order. -/
def stockAdmissionPlan : List StockAdmissionRow :=
  stockAdmissionRows.zipWith (fun encoded modeled => ⟨encoded.1, encoded.2, modeled.2⟩)
    stockAdmissionCode

/-- The addresses and bytes of `stockAdmissionPlan` are `stockAdmissionRows`. -/
theorem stockAdmissionPlanRows :
    stockAdmissionPlan.map (fun row => (row.pc, row.bytes)) = stockAdmissionRows := by rfl

/-- The addresses and directives of `stockAdmissionPlan` are `stockAdmissionCode`. -/
theorem stockAdmissionPlanCode :
    stockAdmissionPlan.map (fun row => (row.pc, row.instruction)) = stockAdmissionCode := by rfl

/-- The 32-bit little-endian displacement `a b c d`, sign-extended to 64 bits. -/
def signedRel32 (a b c d : UInt8) : Int64 :=
  Int64.ofInt (BitVec.ofInt 32 (Int.ofBytes [a, b, c, d])).toInt

/-- Decodes the three stock instruction forms with a 32-bit displacement: `jae rel32` (`0f 83`) as
`rangeJae`, `ja rel32` (`0f 87`) as `budgetJa`, and `call rel32` (`e8`) as a call with that displacement.
Returns the directive and the target, the displacement added to the instruction's end, or `none` for any
other bytes. -/
def decodeStockRel32 (pc : Int64) (bytes : List UInt8) :
    Option (Kraken.Sized Directive × Int64) :=
  match bytes with
  | [0x0f, 0x83, a, b, c, d] => some (rangeJae, pc + 6 + signedRel32 a b c d)
  | [0x0f, 0x87, a, b, c, d] => some (budgetJa, pc + 6 + signedRel32 a b c d)
  | [0xe8, a, b, c, d] =>
    let displacement := signedRel32 a b c d
    some (⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 displacement)))), 5⟩,
      pc + 5 + displacement)
  | _ => none

/-- The range guard's `jae` at `0x4003d8` decodes to `rangeJae` with target `0x400501`. -/
theorem stockRangeRel32 :
    decodeStockRel32 stockAdmissionRows[1].1 stockAdmissionRows[1].2 =
      some (rangeJae, 0x400501) := by rfl

/-- The budget guard's `ja` at `0x4003ed` decodes to `budgetJa` with target `0x4004fa`. -/
theorem stockBudgetRel32 :
    decodeStockRel32 stockAdmissionRows[4].1 stockAdmissionRows[4].2 =
      some (budgetJa, 0x4004fa) := by rfl

/-- The stock admission instructions placed in `e`: `readCode` returns each row's bytes at its address,
`e` holds each row's directive alone at its address, and the labels `reject_range` and `reject_input` resolve
to the decoded branch targets. No proof reads `bytesAt`: the runs use the directives and the labels. It ties
the placement to a file only through `readCode`: with `readStockAdmissionFile file`, as in
`stockStubFilePlacements`, it states that `file` holds each row's bytes at its file offset, while a reader
bound to no file, such as a lookup in `stockAdmissionRows`, satisfies it as well. -/
structure StockAdmissionPlacement (e : Executable)
    (readCode : Int64 → Nat → Option (List UInt8)) : Prop where
  bytesAt : ∀ row ∈ stockAdmissionPlan, readCode row.pc row.bytes.length = some row.bytes
  directiveAt : ∀ row ∈ stockAdmissionPlan, e.directivesAtAddress row.pc = [row.instruction]
  rangeLabel : e.labels.label? "reject_range" =
    (decodeStockRel32 stockAdmissionRows[1].1 stockAdmissionRows[1].2).map Prod.snd
  budgetLabel : e.labels.label? "reject_input" =
    (decodeStockRel32 stockAdmissionRows[4].1 stockAdmissionRows[4].2).map Prod.snd

private theorem stockAdmissionSliceRows :
    stockAdmissionRows.all (fun (pc, bytes) =>
      readStockAdmissionSlice stockAdmissionBytes pc bytes.length == some bytes) = true := by
  decide +kernel

/-- If the 120 bytes of `file` at offset `0x3d1` are `stockAdmissionBytes`, then
`readStockAdmissionFile file` returns each stock admission row's bytes at its address. -/
theorem stockAdmissionFileBytesAt (file : List UInt8)
    (fileSlice : (file.drop 0x3d1).take 120 = stockAdmissionBytes)
    (row : StockAdmissionRow) (inPlan : row ∈ stockAdmissionPlan) :
    readStockAdmissionFile file row.pc row.bytes.length = some row.bytes := by
  have inRows : (row.pc, row.bytes) ∈ stockAdmissionRows := by
    rw [← stockAdmissionPlanRows]
    exact List.mem_map_of_mem inPlan
  unfold readStockAdmissionFile
  rw [fileSlice]
  exact beq_iff_eq.mp (List.all_eq_true.mp stockAdmissionSliceRows _ inRows)

/-- If the 120 bytes of `file` at offset `0x3d1` are `stockAdmissionBytes`, `e` holds each row's
directive at its address, and `e` binds `reject_range` to `0x400501` and `reject_input` to `0x4004fa`, then
`StockAdmissionPlacement e (readStockAdmissionFile file)` holds. -/
theorem stockAdmissionPlacementOfFile (e : Executable) (file : List UInt8)
    (fileSlice : (file.drop 0x3d1).take 120 = stockAdmissionBytes)
    (directiveAt : ∀ row ∈ stockAdmissionPlan, e.directivesAtAddress row.pc = [row.instruction])
    (rangeLabel : e.labels.label? "reject_range" = some 0x400501)
    (budgetLabel : e.labels.label? "reject_input" = some 0x4004fa) :
    StockAdmissionPlacement e (readStockAdmissionFile file) := by
  refine ⟨stockAdmissionFileBytesAt file fileSlice, directiveAt, ?_, ?_⟩
  · simpa only [stockRangeRel32, Option.map_some] using rangeLabel
  · simpa only [stockBudgetRel32, Option.map_some] using budgetLabel

/-- Under `StockAdmissionPlacement`, `e` holds each directive of `stockAdmissionCode` alone at its address. -/
theorem stockAdmissionCodeAt {e : Executable}
    {readCode : Int64 → Nat → Option (List UInt8)} (placement : StockAdmissionPlacement e readCode)
    (pc : Int64) (instr : Kraken.Sized Directive) (inCode : (pc, instr) ∈ stockAdmissionCode) :
    e.directivesAtAddress pc = [instr] := by
  rw [← stockAdmissionPlanCode] at inCode
  obtain ⟨row, inPlan, encoded⟩ := List.mem_map.mp inCode
  have model := placement.directiveAt row inPlan
  simp only [Prod.mk.injEq] at encoded
  simpa only [encoded.1, encoded.2] using model

/-- Under `StockAdmissionPlacement`, `e` holds the five guard directives at their addresses and binds
`reject_range` to `0x400501` and `reject_input` to `0x4004fa`. -/
theorem stockAdmissionGuardPlacements {e : Executable}
    {readCode : Int64 → Nat → Option (List UInt8)} (placement : StockAdmissionPlacement e readCode) :
    e.directivesAtAddress 0x4003d1 = [rangeCmp] ∧
    e.directivesAtAddress 0x4003d8 = [rangeJae] ∧
    e.labels.label? "reject_range" = some 0x400501 ∧
    e.directivesAtAddress 0x4003de = [tableLea] ∧
    e.directivesAtAddress 0x4003e5 = [tableCmp] ∧
    e.directivesAtAddress 0x4003ed = [budgetJa] ∧
    e.labels.label? "reject_input" = some 0x4004fa := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stockAdmissionCodeAt placement _ _ (List.getElem_mem (l := stockAdmissionCode) (n := 0) (by decide))
  · exact stockAdmissionCodeAt placement _ _ (List.getElem_mem (l := stockAdmissionCode) (n := 1) (by decide))
  · simpa only [stockRangeRel32, Option.map_some] using placement.rangeLabel
  · exact stockAdmissionCodeAt placement _ _ (List.getElem_mem (l := stockAdmissionCode) (n := 2) (by decide))
  · exact stockAdmissionCodeAt placement _ _ (List.getElem_mem (l := stockAdmissionCode) (n := 3) (by decide))
  · exact stockAdmissionCodeAt placement _ _ (List.getElem_mem (l := stockAdmissionCode) (n := 4) (by decide))
  · simpa only [stockBudgetRel32, Option.map_some] using placement.budgetLabel

/-- Under `StockAdmissionPlacement`, `e` holds the call-setup directives (`callSetupAt e`). -/
theorem stockAdmissionCallSetupAt {e : Executable}
    {readCode : Int64 → Nat → Option (List UInt8)} (placement : StockAdmissionPlacement e readCode) :
    callSetupAt e := by
  intro pc instr inCode
  exact stockAdmissionCodeAt placement pc instr (List.mem_append_right _ inCode)

example : decodeStockRel32 0x4003d8 [0x0f, 0x83, 0x22, 0x01, 0x00, 0x00] =
    some (rangeJae, 0x400500) := by rfl

example : decodeStockRel32 0x4003ed [0x0f, 0x86, 0x07, 0x01, 0x00, 0x00] = none := by rfl

example : decodeStockRel32 0x400444 [0xe8, 0xd7, 0xfc, 0xff] = none := by rfl

example : decodeStockRel32 0x400444 [0xe8, 0xd8, 0xfc, 0xff, 0xff] =
    some (⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 (-0x328))))), 5⟩, 0x400121) := by rfl

example : readStockAdmissionFile [] 0x4003d1 7 = none := by rfl

example (file : List UInt8) : readStockAdmissionFile file 0x4003d0 1 = none := by rfl

example (file : List UInt8) (fileSlice : (file.drop 0x3d1).take 120 = stockAdmissionBytes) :
    readStockAdmissionFile file 0x400448 2 = none := by
  unfold readStockAdmissionFile
  rw [fileSlice]
  rfl

end StackOffsetsX64.Admission
