module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser
public import StackOffsetsX64.StackTable

/-!
# The admission guards of the stock stub

The stock `_start` stub admits a case before it calls `stack_offsets`. Two guards read the case length in
RDX. The range guard at `0x4003d1` (`cmpq $98, %rdx`, `jae reject_range`) sends a length of 98 or more to
`reject_range` at `0x400501`. The budget guard at `0x4003de` (`leaq 0x4613(%rip), %rax`,
`cmpq $0x4000, (%rax,%rdx,8)`, `ja reject_input`) reads the length's entry of the stack table at `0x4049f8`
and sends an entry above the `0x4000`-byte budget to `reject_input` at `0x4004fa`.

`admissionEventually` runs both guards from `0x4003d1` for any executable that places the five instructions
and binds the two labels. For a length below 98 it assumes that the eight-byte load of the table entry returns
`stackRequired n`, the table's test values (`StackTable.lean`). Those values are assumed, not stack bounds
derived from the code. `stackRequiredWord`, `admissionSuccessor` and the theorems about them read the table as
those test values. The run continues at `admissionSuccessor s`: `admissionSuccessorPc` gives its three
addresses. A length up to 96 reaches the call setup at `0x4003f3`, length 97 reaches `reject_input`, and a
length of 98 or more reaches `reject_range`. `admissionSuccessorFrame` gives the general-purpose registers and
keeps the vector registers, the direction flag and data memory.

For an in-range length `n`, `tableCmpReadStep` exposes the read access to
`[0x4049f8 + 8 * n, 0x4049f8 + 8 * n + 8)`. Kraken's `Effects.All` runs the continuation of an access
effect without checking page permissions, so these proofs say nothing about permissions. A proof about the
linked image must show that the loader maps the table readable and the guards executable, and must supply
the instruction placements and the table bytes that the theorems assume.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- `cmpq $98, %rdx` at `0x4003d1`: compares the case length with the table length. -/
def rangeCmp : Kraken.Sized Directive :=
  ⟨.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.imm (.int64 98)))), 7⟩

/-- `jae reject_range` at `0x4003d8`: rejects a length of 98 or more. -/
def rangeJae : Kraken.Sized Directive :=
  ⟨.instr (.regular .W64 .W64 (.jcc .ae "reject_range")), 6⟩

example : rangeCmp.directive = ⸨dir| cmpq $98, %rdx⸩ := rfl
example : rangeJae.directive = ⸨dir| jae reject_range⸩ := rfl

/-- The machine data after `cmp` of `a` with `b`: the status flags of `a - b`, nothing else changed. -/
def comparisonState (s : MachineData) (a b : BitVec 64) : MachineData :=
  let v := a - b
  let status := StatusFlags.from_result v {
    cf := v.unsigned != a.unsigned - b.unsigned
    af := (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
    of := v.signed != a.signed - b.signed }
  { s with status }

/-- The machine data after the range guard's `cmpq $98, %rdx`. -/
def afterRangeCompare (s : MachineData) : MachineData :=
  comparisonState s s.regs.rdx.toBitVec 98#64

private theorem stepRangeCmp (e : Executable)
    (h : e.directivesAtAddress 0x4003d1 = [rangeCmp])
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003d1⟩ post ↔ post ⟨afterRangeCompare s, 0x4003d8⟩ := by
  unfold step1 Executable.step
  rw [h]
  simp only [rangeCmp, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, Operand.interp, ConstExpr.interp!, Kraken.Effects.All]
  have dst : s.regs.get (.low .rdx .W64) = s.regs.rdx.toBitVec := by
    simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  have imm : (Int64.toBitVec 98).truncate 64 = 98#64 := by decide
  have pc : (0x4003d1 : Int64) + Int64.ofNat 7 = 0x4003d8 := by decide
  rw [dst, imm, pc]
  rfl

private theorem stepRangeJae (e : Executable)
    (h : e.directivesAtAddress 0x4003d8 = [rangeJae])
    (target : e.labels.label? "reject_range" = some 0x400501)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003d8⟩ post ↔ post ⟨s, if s.status.cf then 0x4003de else 0x400501⟩ := by
  unfold step1 Executable.step
  rw [h]
  letI := e.labels
  change (if !s.status.cf then Kraken.Effects.done ⟨s, Kraken.label! "reject_range"⟩
    else Kraken.Effects.done ⟨s, 0x4003de⟩).All post ↔
      post ⟨s, if s.status.cf then 0x4003de else 0x400501⟩
  rw [Kraken.Labels.label!_of_label? target]
  cases s.status.cf <;> simp [Kraken.Effects.All]

private theorem comparisonBorrows (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have aBound := a.isLt
  have bBound := b.isLt
  by_cases h : a.toNat < b.toNat <;> simp [h, BitVec.unsigned] <;> omega

/-- The state after the range guard: at `reject_range` (`0x400501`) when RDX is at least 98, else at the
budget guard (`0x4003de`). -/
def rangeGuardSuccessor (s : MachineData) : MachineState :=
  ⟨afterRangeCompare s, if 98 ≤ s.regs.rdx.toNat then 0x400501 else 0x4003de⟩

private theorem stepRangeBranch (e : Executable)
    (jaeAt : e.directivesAtAddress 0x4003d8 = [rangeJae])
    (rejectAt : e.labels.label? "reject_range" = some 0x400501)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨afterRangeCompare s, 0x4003d8⟩ post ↔ post (rangeGuardSuccessor s) := by
  rw [stepRangeJae e jaeAt rejectAt]
  unfold rangeGuardSuccessor
  change post ⟨afterRangeCompare s, if ((s.regs.rdx.toBitVec - 98#64).unsigned !=
    s.regs.rdx.toBitVec.unsigned - (98#64).unsigned) then 0x4003de else 0x400501⟩ ↔ _
  rw [comparisonBorrows, UInt64.toNat_toBitVec]
  by_cases h : s.regs.rdx.toNat < 98
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h]

/-- Two steps from `0x4003d1` reach `rangeGuardSuccessor s`, for an executable that places `rangeCmp` and
`rangeJae` and binds `reject_range` to `0x400501`. -/
theorem admissionRangeGuardState (e : Executable)
    (cmpAt : e.directivesAtAddress 0x4003d1 = [rangeCmp])
    (jaeAt : e.directivesAtAddress 0x4003d8 = [rangeJae])
    (rejectAt : e.labels.label? "reject_range" = some 0x400501)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003d1⟩ (fun mid => step1 e mid post) ↔
      post (rangeGuardSuccessor s) := by
  rw [stepRangeCmp e cmpAt, stepRangeBranch e jaeAt rejectAt]

/-- `leaq 0x4613(%rip), %rax` at `0x4003de`: loads the stack table's address `0x4049f8`. -/
def tableLea : Kraken.Sized Directive :=
  ⟨.instr (.regular .W64 .W64
    (.lea (.low .rax .W64) ⟨some .rip, none, .int64 0x4613⟩)), 7⟩

/-- `cmpq $0x4000, (%rax,%rdx,8)` at `0x4003e5`: compares the length's table entry with the `0x4000`-byte
budget. -/
def tableCmp : Kraken.Sized Directive :=
  ⟨.instr (.regular .W64 .W64
    (.cmp (.mem ⟨some (.reg .rax), some ⟨.rdx, .W64⟩, .int64 0⟩)
      (.imm (.int64 0x4000)))), 8⟩

/-- `ja reject_input` at `0x4003ed`: rejects an entry above the budget. -/
def budgetJa : Kraken.Sized Directive :=
  ⟨.instr (.regular .W64 .W64 (.jcc .a "reject_input")), 6⟩

example : tableLea.directive = ⸨dir| leaq 0x4613(%rip), %rax⸩ := rfl
example : tableCmp.directive = ⸨dir| cmpq $0x4000, (%rax,%rdx,8)⸩ := rfl
example : budgetJa.directive = ⸨dir| ja reject_input⸩ := rfl

/-- The address of the stack table's entry for length `n`: `0x4049f8 + 8 * n`. -/
def tableEntryAddress (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (0x4049f8 + 8 * n)

/-- For `n < 98`, the table entry's address does not wrap: its value is `0x4049f8 + 8 * n`. -/
theorem tableEntryAddressToNat (n : Nat) (inRange : n < 98) :
    (tableEntryAddress n).toNat = 0x4049f8 + 8 * n := by
  unfold tableEntryAddress
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

/-- The eight bytes that the budget guard reads for length `n`, as Kraken's access range. -/
def tableEntryReadSpan (n : Nat) (inRange : n < 98) : Std.Rco Kraken.AddressBound :=
  ⟨(tableEntryAddress n).toFin.castSucc, ⟨(tableEntryAddress n).toNat + 8, by
    rw [tableEntryAddressToNat n inRange]
    change 0x4049f8 + 8 * n + 8 < 2 ^ 64 + 1
    omega⟩⟩

/-- The machine data after `tableLea`: RAX holds `0x4049f8`. -/
def afterLea (s : MachineData) : MachineData :=
  { s with regs := { s.regs with rax := 0x4049f8 } }

/-- The machine data after `tableLea` and the budget compare of the table entry `entry` with `0x4000`. -/
def afterBudgetCompare (s : MachineData) (entry : BitVec 64) : MachineData :=
  comparisonState (afterLea s) entry 0x4000#64

/-- The state after the budget guard: at `reject_input` (`0x4004fa`) when the entry is above `0x4000`, else
at the call setup (`0x4003f3`). -/
def budgetGuardSuccessor (s : MachineData) (entry : BitVec 64) : MachineState :=
  ⟨afterBudgetCompare s entry, if 0x4000 < entry.toNat then 0x4004fa else 0x4003f3⟩

private theorem stepTableLea (e : Executable)
    (h : e.directivesAtAddress 0x4003de = [tableLea])
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003de⟩ post ↔ post ⟨afterLea s, 0x4003e5⟩ := by
  unfold step1 Executable.step
  rw [h]
  rfl

private theorem addressCalculation (s : MachineData) (inRange : s.regs.rdx.toNat < 98) :
    BitVec.ofInt 64 (0x4049f8 + s.regs.rdx.toBitVec.toInt * 8) =
      tableEntryAddress s.regs.rdx.toNat := by
  have lengthInt : s.regs.rdx.toBitVec.toInt = s.regs.rdx.toNat := by
    apply BitVec.toInt_eq_toNat_of_lt
    rw [UInt64.toNat_toBitVec]
    omega
  rw [lengthInt]
  calc
    _ = BitVec.ofInt 64 ((0x4049f8 + 8 * s.regs.rdx.toNat : Nat) : Int) := by
      congr 1
      omega
    _ = _ := rfl

/-- The budget compare's step effects. If RDX is below 98 and the eight-byte load of its table entry returns
`entry`, the step at `0x4003e5` requires execute access to the instruction and read access to the entry
(`tableEntryReadSpan`), then continues at `0x4003ed` with the flags of `entry - 0x4000`. -/
theorem tableCmpReadStep (e : Executable)
    (h : e.directivesAtAddress 0x4003e5 = [tableCmp])
    (s : MachineData) (inRange : s.regs.rdx.toNat < 98) (entry : BitVec 64)
    (load : Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 = some entry.unsigned) :
    e.step ⟨afterLea s, 0x4003e5⟩ .done =
      .require_exec_access ⟨0x4003e5, 0x4003ed⟩
        (fun () => .require_read_access (tableEntryReadSpan s.regs.rdx.toNat inRange)
          (fun () => .done ⟨afterBudgetCompare s entry, 0x4003ed⟩)) := by
  unfold Executable.step
  rw [h]
  simp only [tableCmp, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, Operand.interp, ConstExpr.interp!, AddrExpr.interp, MachineData.load]
  simp only [Width.bits, Width.bytes, Reg64s.get64, BitVec.toAddressSize, AddressSize.address_size,
    BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_eq]
  have base : (afterLea s).regs.rax.toBitVec.toInt = 0x4049f8 := by
    change (0x4049f8#64).toInt = 0x4049f8
    decide
  have zero : (0 : Int64).toInt = 0 := by decide
  have index : (afterLea s).regs.rdx.toBitVec.toInt = s.regs.rdx.toBitVec.toInt := rfl
  have eight : ((8 : Nat) : Int) = 8 := rfl
  have memory : (afterLea s).dmem = s.dmem := rfl
  rw [base, index, zero, Int.add_zero, eight, addressCalculation s inRange, memory, load]
  dsimp only
  have decoded : BitVec.ofInt 64 entry.unsigned = entry := by
    rw [BitVec.unsigned, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have immediate : Int64.toBitVec 16384 = 0x4000#64 := by decide
  have pc : (0x4003e5 : Int64) + Int64.ofNat 8 = 0x4003ed := by decide
  rw [decoded, immediate, pc]
  have noWrap : ((tableEntryAddress s.regs.rdx.toNat).toFin.castSucc : Kraken.AddressBound).val +
      (UInt64.ofNat 8).toNat ≤ UInt64.size := by
    change (tableEntryAddress s.regs.rdx.toNat).toNat + 8 ≤ UInt64.size
    rw [tableEntryAddressToNat _ inRange]
    change 0x4049f8 + 8 * s.regs.rdx.toNat + 8 ≤ 2 ^ 64
    omega
  simp only [Kraken.require_access, dite_eq_left noWrap]
  rfl

private theorem stepTableCmp (e : Executable)
    (h : e.directivesAtAddress 0x4003e5 = [tableCmp])
    (s : MachineData) (inRange : s.regs.rdx.toNat < 98) (entry : BitVec 64)
    (load : Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 = some entry.unsigned)
    (post : MachineState → Prop) :
    step1 e ⟨afterLea s, 0x4003e5⟩ post ↔ post ⟨afterBudgetCompare s entry, 0x4003ed⟩ := by
  unfold step1
  rw [tableCmpReadStep e h s inRange entry load]
  rfl

private theorem stepBudgetJa (e : Executable)
    (h : e.directivesAtAddress 0x4003ed = [budgetJa])
    (target : e.labels.label? "reject_input" = some 0x4004fa)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003ed⟩ post ↔
      post ⟨s, if !s.status.cf && !s.status.zf then 0x4004fa else 0x4003f3⟩ := by
  unfold step1 Executable.step
  rw [h]
  letI := e.labels
  change (if !s.status.cf && !s.status.zf then Kraken.Effects.done ⟨s, Kraken.label! "reject_input"⟩
    else Kraken.Effects.done ⟨s, 0x4003f3⟩).All post ↔ _
  rw [Kraken.Labels.label!_of_label? target]
  cases s.status.cf <;> cases s.status.zf <;> simp [Kraken.Effects.All]

private theorem budgetZero (entry : BitVec 64) :
    (entry - 0x4000#64 == BitVec.zero 64) = decide (entry.toNat = 0x4000) := by
  have bound := entry.isLt
  by_cases h : entry.toNat = 0x4000
  · have value : entry = 0x4000#64 := by apply BitVec.eq_of_toNat_eq; exact h
    simp [value]
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro diffZero
    have diffNat := congrArg BitVec.toNat diffZero
    simp at diffNat
    omega

private theorem stepBudgetBranch (e : Executable)
    (jaAt : e.directivesAtAddress 0x4003ed = [budgetJa])
    (rejectAt : e.labels.label? "reject_input" = some 0x4004fa)
    (s : MachineData) (entry : BitVec 64) (post : MachineState → Prop) :
    step1 e ⟨afterBudgetCompare s entry, 0x4003ed⟩ post ↔
      post (budgetGuardSuccessor s entry) := by
  rw [stepBudgetJa e jaAt rejectAt]
  unfold budgetGuardSuccessor
  change post ⟨afterBudgetCompare s entry,
    if !((entry - 0x4000#64).unsigned != entry.unsigned - (0x4000#64).unsigned) &&
      !(entry - 0x4000#64 == BitVec.zero 64) then 0x4004fa else 0x4003f3⟩ ↔ _
  rw [comparisonBorrows, budgetZero]
  by_cases h : entry.toNat < 0x4000
  · simp [h, show ¬ 0x4000 < entry.toNat by omega]
  · by_cases heq : entry.toNat = 0x4000
    · simp [heq]
    · simp [h, heq, show 0x4000 < entry.toNat by omega]

/-- Three steps from `0x4003de` reach `budgetGuardSuccessor s entry`, for an executable that places
`tableLea`, `tableCmp` and `budgetJa` and binds `reject_input` to `0x4004fa`, when RDX is below 98 and the
eight-byte load of its table entry returns `entry`. -/
theorem admissionBudgetGuardState (e : Executable)
    (leaAt : e.directivesAtAddress 0x4003de = [tableLea])
    (cmpAt : e.directivesAtAddress 0x4003e5 = [tableCmp])
    (jaAt : e.directivesAtAddress 0x4003ed = [budgetJa])
    (rejectAt : e.labels.label? "reject_input" = some 0x4004fa)
    (s : MachineData) (inRange : s.regs.rdx.toNat < 98) (entry : BitVec 64)
    (load : Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 = some entry.unsigned)
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003de⟩ (fun lea => step1 e lea (fun cmp => step1 e cmp post)) ↔
      post (budgetGuardSuccessor s entry) := by
  rw [stepTableLea e leaAt, stepTableCmp e cmpAt s inRange entry load,
    stepBudgetBranch e jaAt rejectAt]

/-- `stackRequired n`, the table's test value for length `n`, as a 64-bit word. -/
def stackRequiredWord (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (stackRequired n)

/-- For `n < 98`, `stackRequired n` fits in 64 bits, so the word's value is `stackRequired n`. -/
theorem stackRequiredWordToNat (n : Nat) (inRange : n < 98) :
    (stackRequiredWord n).toNat = stackRequired n := by
  unfold stackRequiredWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold stackRequired
  omega

/-- The state after both guards when the table holds `stackRequired`: the budget guard's successor for a
length below 98, else the range guard's. -/
def admissionSuccessor (s : MachineData) : MachineState :=
  if s.regs.rdx.toNat < 98 then
    budgetGuardSuccessor (afterRangeCompare s) (stackRequiredWord s.regs.rdx.toNat)
  else
    rangeGuardSuccessor s

/-- The guards' three outcomes: the successor is at `0x4003f3` for a length up to 96, at `reject_input`
(`0x4004fa`) for 97, and at `reject_range` (`0x400501`) for 98 or more. -/
theorem admissionSuccessorPc (s : MachineData) :
    (admissionSuccessor s).pc = if s.regs.rdx.toNat ≤ 96 then 0x4003f3
      else if s.regs.rdx.toNat < 98 then 0x4004fa else 0x400501 := by
  by_cases inRange : s.regs.rdx.toNat < 98
  · have budgetIff : 0x4000 < stackRequired s.regs.rdx.toNat ↔ 96 < s.regs.rdx.toNat := by
      unfold stackRequired
      omega
    simp only [admissionSuccessor, ite_eq_left inRange, budgetGuardSuccessor,
      stackRequiredWordToNat _ inRange, budgetIff]
    by_cases inBudget : s.regs.rdx.toNat ≤ 96
    · simp [inBudget, Nat.not_lt.mpr inBudget]
    · simp [Nat.lt_of_not_ge inBudget, inBudget]
  · have reject := Nat.le_of_not_gt inRange
    have notSmall : ¬ s.regs.rdx.toNat ≤ 96 := by omega
    simp [admissionSuccessor, inRange, rangeGuardSuccessor, reject, notSmall]

/-- The guards' frame: the general-purpose registers are those at `0x4003d1`, with RAX set to `0x4049f8`
for a length below 98. The vector registers, the direction flag and data memory are unchanged. -/
theorem admissionSuccessorFrame (s : MachineData) :
    (admissionSuccessor s).data.regs =
      (if s.regs.rdx.toNat < 98 then { s.regs with rax := 0x4049f8 } else s.regs) ∧
    (admissionSuccessor s).data.zmms = s.zmms ∧
    (admissionSuccessor s).data.df = s.df ∧
    (admissionSuccessor s).data.dmem = s.dmem := by
  by_cases inRange : s.regs.rdx.toNat < 98 <;>
    simp [inRange, admissionSuccessor, rangeGuardSuccessor, budgetGuardSuccessor,
      afterBudgetCompare, afterRangeCompare, afterLea, comparisonState]

/-- The guards keep the length in RDX. -/
theorem admissionSuccessorRdx (s : MachineData) :
    (admissionSuccessor s).data.regs.rdx = s.regs.rdx := by
  rw [(admissionSuccessorFrame s).1]
  split <;> rfl

private theorem loadAfterRangeCompare (s : MachineData) (inRange : s.regs.rdx.toNat < 98)
    (load : s.regs.rdx.toNat < stackTableLength →
      Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 =
        some (stackRequired s.regs.rdx.toNat : Int)) :
    Mem.loadInt (afterRangeCompare s).dmem (tableEntryAddress (afterRangeCompare s).regs.rdx.toNat) 8 =
      some (stackRequiredWord s.regs.rdx.toNat).unsigned := by
  change Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 =
    some ((stackRequiredWord s.regs.rdx.toNat).toNat : Int)
  rw [stackRequiredWordToNat _ inRange]
  exact load inRange

private theorem admissionGuardsState (e : Executable)
    (rangeCmpAt : e.directivesAtAddress 0x4003d1 = [rangeCmp])
    (jaeAt : e.directivesAtAddress 0x4003d8 = [rangeJae])
    (rangeRejectAt : e.labels.label? "reject_range" = some 0x400501)
    (leaAt : e.directivesAtAddress 0x4003de = [tableLea])
    (tableCmpAt : e.directivesAtAddress 0x4003e5 = [tableCmp])
    (jaAt : e.directivesAtAddress 0x4003ed = [budgetJa])
    (budgetRejectAt : e.labels.label? "reject_input" = some 0x4004fa)
    (s : MachineData)
    (load : s.regs.rdx.toNat < stackTableLength →
      Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 =
        some (stackRequired s.regs.rdx.toNat : Int))
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x4003d1⟩ (fun mid => step1 e mid (fun range =>
      if range.pc = 0x4003de then
        step1 e range (fun lea => step1 e lea (fun cmp => step1 e cmp post))
      else post range)) ↔ post (admissionSuccessor s) := by
  rw [admissionRangeGuardState e rangeCmpAt jaeAt rangeRejectAt]
  by_cases inRange : s.regs.rdx.toNat < 98
  · simp only [rangeGuardSuccessor, admissionSuccessor,
      ite_eq_right (Nat.not_le_of_lt inRange), ite_eq_left inRange, ↓reduceIte]
    exact admissionBudgetGuardState e leaAt tableCmpAt jaAt budgetRejectAt (afterRangeCompare s)
      inRange (stackRequiredWord s.regs.rdx.toNat) (loadAfterRangeCompare s inRange load) post
  · simp [admissionSuccessor, inRange, rangeGuardSuccessor, Nat.le_of_not_gt inRange]

private theorem eventuallyFromStep (e : Executable) (before after : MachineState)
    (step : ∀ midPost, step1 e before midPost ↔ midPost after)
    (post : MachineState → Prop)
    (continueFrom : Eventually (step1 e) post after) :
    Eventually (step1 e) post before :=
  .step before (· = after) ((step _).mpr rfl) (fun _ h => h ▸ continueFrom)

/-- The guards as a run. For an executable that places the five guard instructions and binds `reject_range`
to `0x400501` and `reject_input` to `0x4004fa`, and when the eight-byte load of the table entry returns
`stackRequired n` for a length `n` below 98: if `post` eventually holds from
`admissionSuccessor s`, it eventually holds from `0x4003d1`. -/
theorem admissionEventually (e : Executable)
    (rangeCmpAt : e.directivesAtAddress 0x4003d1 = [rangeCmp])
    (jaeAt : e.directivesAtAddress 0x4003d8 = [rangeJae])
    (rangeRejectAt : e.labels.label? "reject_range" = some 0x400501)
    (leaAt : e.directivesAtAddress 0x4003de = [tableLea])
    (tableCmpAt : e.directivesAtAddress 0x4003e5 = [tableCmp])
    (jaAt : e.directivesAtAddress 0x4003ed = [budgetJa])
    (budgetRejectAt : e.labels.label? "reject_input" = some 0x4004fa)
    (s : MachineData)
    (load : s.regs.rdx.toNat < stackTableLength →
      Mem.loadInt s.dmem (tableEntryAddress s.regs.rdx.toNat) 8 =
        some (stackRequired s.regs.rdx.toNat : Int))
    (post : MachineState → Prop)
    (continueFrom : Eventually (step1 e) post (admissionSuccessor s)) :
    Eventually (step1 e) post ⟨s, 0x4003d1⟩ := by
  apply eventuallyFromStep e _ _ (stepRangeCmp e rangeCmpAt s) post
  apply eventuallyFromStep e _ _ (stepRangeBranch e jaeAt rangeRejectAt s) post
  by_cases inRange : s.regs.rdx.toNat < 98
  · have fallthrough : rangeGuardSuccessor s = ⟨afterRangeCompare s, 0x4003de⟩ := by
      simp [rangeGuardSuccessor, Nat.not_le_of_lt inRange]
    rw [fallthrough]
    apply eventuallyFromStep e _ _ (stepTableLea e leaAt (afterRangeCompare s)) post
    let entry := stackRequiredWord s.regs.rdx.toNat
    apply eventuallyFromStep e _ _
      (stepTableCmp e tableCmpAt (afterRangeCompare s) inRange entry
        (loadAfterRangeCompare s inRange load)) post
    apply eventuallyFromStep e _ _ (stepBudgetBranch e jaAt budgetRejectAt (afterRangeCompare s) entry) post
    simpa only [admissionSuccessor, ite_eq_left inRange] using continueFrom
  · simpa only [admissionSuccessor, ite_eq_right inRange] using continueFrom

end StackOffsetsX64.Admission
