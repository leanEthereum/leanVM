module

public import StackOffsetsX64.StockStubText

/-!
# The stack window check of the stock stub

The seven instructions from `0x400393` to the case selector at `0x4003be` check that the stack below the
return-address slot holds the `0x4000`-byte budget. They set R13 to the stack top `0x10011000`, compute in
RCX the bytes between the stack base `0x10001000` and the slot at `0x10010ff8`, and jump to `reject_stack`
when the slot lies below the base or those bytes are fewer than the budget.

`stockStackWindowEventually` runs them for any executable that places them (`StockStackWindowAt`), from any
machine state at `0x400393`. With the stock immediates both `jb` instructions fall through in every
state, so the run does not need the `reject_stack` label. It continues at `stockStackWindowSuccessor s`:
R13 is `0x10011000` (a zero-extending 32-bit write), RCX is `0xfff8` and all six status flags are clear.
RCX is `stack_top - 8 - stack_base`, at least `0x4000`, so the budget and the eight-byte return address fit
in `[stack_base, stack_top)`. `stockStackWindowSelectionStackTop` gives the value of R13 that the `stackTop`
premise of `admissionThenCall` needs.

`stockStubTextStackWindowAt` derives the placements from `stockStubText`, and
`stockStackWindowThenSelection` composes the window with `stockCaseSelectionEventually`. A control
replaces the stack top with `0x10002000`, the value of the small-stack image built with
`stack_size=0x1000`, in one row of `stockStubText`: RCX is then `0xff8` and the second `jb` reaches
`reject_stack` at `0x4004f3`. The small image's other immediates are not modeled.

The block itself does not access memory. That the range `[stack_base, stack_top)` is writable is not
proved: Kraken does not distinguish read-only from writable bytes. `EntrySetup.lean` covers the code before
`0x400393` under the host-call premise. Reaching `0x400393` from the loader is not proved.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

/-- `mov $0x10011000, %r13d` at `0x400393`: sets R13 to the stack top. -/
def stackWindowTop : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x10011000,%r13d⸩, 6⟩

/-- `lea -0x8(%r13), %rcx` at `0x400399`: the address of the return-address slot. -/
def stackWindowLea : Kraken.Sized Directive :=
  ⟨⸨dir| lea    -0x8(%r13),%rcx⸩, 4⟩

/-- `cmp $0x10001000, %rcx` at `0x40039d`: compares the slot with the stack base. -/
def stackWindowBaseCmp : Kraken.Sized Directive :=
  ⟨⸨dir| cmp    $0x10001000,%rcx⸩, 7⟩

/-- `jb reject_stack` at `0x4003a4`: rejects a slot below the stack base. -/
def stackWindowBaseJb : Kraken.Sized Directive :=
  ⟨⸨dir| jb reject_stack⸩, 6⟩

/-- `sub $0x10001000, %rcx` at `0x4003aa`: the bytes from the stack base to the slot. -/
def stackWindowSub : Kraken.Sized Directive :=
  ⟨⸨dir| sub    $0x10001000,%rcx⸩, 7⟩

/-- `cmp $0x4000, %rcx` at `0x4003b1`: compares those bytes with the budget. -/
def stackWindowBudgetCmp : Kraken.Sized Directive :=
  ⟨⸨dir| cmp    $0x4000,%rcx⸩, 7⟩

/-- `jb reject_stack` at `0x4003b8`: rejects a stack smaller than the budget. -/
def stackWindowBudgetJb : Kraken.Sized Directive :=
  ⟨⸨dir| jb reject_stack⸩, 6⟩

example : stackWindowTop.directive = .instr (.regular .W64 .W32
    (.mov (.reg (.low .r13 .W32)) (.imm (.int64 0x10011000)))) := rfl
example : stackWindowLea.directive = .instr (.regular .W64 .W64
    (.lea (.low .rcx .W64) ⟨some (.reg .r13), none, .int64 (-8)⟩)) := rfl
example : stackWindowBaseJb.directive = .instr (.regular .W64 .W64 (.jcc .b "reject_stack")) := rfl

/-- `e` places each of the stack window's seven instructions alone at its address. -/
structure StockStackWindowAt (e : Executable) : Prop where
  top : e.directivesAtAddress 0x400393 = [stackWindowTop]
  lea : e.directivesAtAddress 0x400399 = [stackWindowLea]
  baseCmp : e.directivesAtAddress 0x40039d = [stackWindowBaseCmp]
  baseJb : e.directivesAtAddress 0x4003a4 = [stackWindowBaseJb]
  sub : e.directivesAtAddress 0x4003aa = [stackWindowSub]
  budgetCmp : e.directivesAtAddress 0x4003b1 = [stackWindowBudgetCmp]
  budgetJb : e.directivesAtAddress 0x4003b8 = [stackWindowBudgetJb]

/-- The status flags after the stock stack window's compares: all six clear. -/
def stackWindowFlags : StatusFlags :=
  { cf := false, pf := false, af := false, zf := false, sf := false, of := false }

private def stackWindowData (s : MachineData) (rcx : UInt64) (status : StatusFlags) : MachineData :=
  { s with regs := { s.regs with r13 := 0x10011000, rcx }, status }

/-- The state after the stack window: at the selector `0x4003be`, R13 `0x10011000`, RCX `0xfff8`, the flags
clear, and the rest of `s` unchanged. -/
def stockStackWindowSuccessor (s : MachineData) : MachineState :=
  ⟨{ s with
      regs := { s.regs with r13 := 0x10011000, rcx := 0xfff8 }
      status := stackWindowFlags }, 0x4003be⟩

private def stackWindowCompareFlags (a b : BitVec 64) : StatusFlags :=
  let v := a - b
  StatusFlags.from_result v {
    cf := v.unsigned != a.unsigned - b.unsigned
    af := (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
    of := v.signed != a.signed - b.signed }

private theorem baseComparisonFlags :
    stackWindowCompareFlags 0x10010ff8#64 0x10001000#64 = stackWindowFlags := by
  decide

private theorem budgetComparisonFlags :
    stackWindowCompareFlags 0xfff8#64 0x4000#64 = stackWindowFlags := by
  decide

private theorem stackWindowTopStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, 0x400393⟩ post ↔ post ⟨stackWindowData s s.regs.rcx s.status, 0x400399⟩ := by
  unfold step1 Executable.step
  rw [code.top]
  rfl

private theorem stackWindowLeaStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (rcx : UInt64) (status : StatusFlags) (post : MachineState → Prop) :
    step1 e ⟨stackWindowData s rcx status, 0x400399⟩ post ↔
      post ⟨stackWindowData s 0x10010ff8 status, 0x40039d⟩ := by
  unfold step1 Executable.step
  rw [code.lea]
  rfl

private theorem stackWindowBaseCmpStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (status : StatusFlags) (post : MachineState → Prop) :
    step1 e ⟨stackWindowData s 0x10010ff8 status, 0x40039d⟩ post ↔
      post ⟨stackWindowData s 0x10010ff8 stackWindowFlags, 0x4003a4⟩ := by
  unfold step1 Executable.step
  rw [code.baseCmp]
  change post ⟨{ stackWindowData s 0x10010ff8 status with
    status := stackWindowCompareFlags 0x10010ff8#64 0x10001000#64 }, 0x4003a4⟩ ↔ _
  rw [baseComparisonFlags]
  rfl

private theorem stackWindowBaseJbStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨stackWindowData s 0x10010ff8 stackWindowFlags, 0x4003a4⟩ post ↔
      post ⟨stackWindowData s 0x10010ff8 stackWindowFlags, 0x4003aa⟩ := by
  unfold step1 Executable.step
  rw [code.baseJb]
  rfl

private theorem stackWindowSubStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨stackWindowData s 0x10010ff8 stackWindowFlags, 0x4003aa⟩ post ↔
      post ⟨stackWindowData s 0xfff8 stackWindowFlags, 0x4003b1⟩ := by
  unfold step1 Executable.step
  rw [code.sub]
  change post ⟨stackWindowData s (UInt64.ofBitVec (0x10010ff8#64 - 0x10001000#64))
    (stackWindowCompareFlags 0x10010ff8#64 0x10001000#64), 0x4003b1⟩ ↔ _
  rw [baseComparisonFlags]
  rfl

private theorem stackWindowBudgetCmpStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨stackWindowData s 0xfff8 stackWindowFlags, 0x4003b1⟩ post ↔
      post ⟨stackWindowData s 0xfff8 stackWindowFlags, 0x4003b8⟩ := by
  unfold step1 Executable.step
  rw [code.budgetCmp]
  change post ⟨{ stackWindowData s 0xfff8 stackWindowFlags with
    status := stackWindowCompareFlags 0xfff8#64 0x4000#64 }, 0x4003b8⟩ ↔ _
  rw [budgetComparisonFlags]
  rfl

private theorem stackWindowBudgetJbStep (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨stackWindowData s 0xfff8 stackWindowFlags, 0x4003b8⟩ post ↔
      post (stockStackWindowSuccessor s) := by
  unfold step1 Executable.step
  rw [code.budgetJb]
  rfl

private theorem windowAdvance {e : Executable} {post : MachineState → Prop} {s t : MachineState}
    (step : ∀ midPost, step1 e s midPost ↔ midPost t) (next : Eventually (step1 e) post t) :
    Eventually (step1 e) post s :=
  .step s (· = t) ((step _).mpr rfl) (fun _ eq => eq ▸ next)

/-- The stack window as a run. For an executable that places the window's seven instructions: if `post`
eventually holds from `stockStackWindowSuccessor s`, it eventually holds from `0x400393`, for every machine
state `s`. -/
theorem stockStackWindowEventually (e : Executable) (code : StockStackWindowAt e)
    (s : MachineData) (post : MachineState → Prop)
    (continueFrom : Eventually (step1 e) post (stockStackWindowSuccessor s)) :
    Eventually (step1 e) post ⟨s, 0x400393⟩ := by
  apply windowAdvance (stackWindowTopStep e code s)
  apply windowAdvance (stackWindowLeaStep e code s s.regs.rcx s.status)
  apply windowAdvance (stackWindowBaseCmpStep e code s s.status)
  apply windowAdvance (stackWindowBaseJbStep e code s)
  apply windowAdvance (stackWindowSubStep e code s)
  apply windowAdvance (stackWindowBudgetCmpStep e code s)
  apply windowAdvance (stackWindowBudgetJbStep e code s)
  exact continueFrom

/-- The window then the case selector as one run. For an executable that places both, when RBX holds the case
index, the file holds the case's record and memory returns the record's file bytes: if `post` eventually
holds from the selector's successor after the window, it eventually holds from `0x400393`. -/
theorem stockStackWindowThenSelection (e : Executable) (window : StockStackWindowAt e)
    (selection : StockCaseSelectionAt e) (file : List UInt8) (s : MachineData)
    (index : Fin stockCaseArguments.length)
    (selector : s.regs.rbx.toBitVec = BitVec.ofNat 64 index.val)
    (fileSlice : stockCaseFileArguments file index = stockCaseArgumentBytes index)
    (mapped : StockCaseArgumentsMapped file s.dmem index) (post : MachineState → Prop)
    (continueFrom : Eventually (step1 e) post
      (stockCaseSelectionSuccessor (stockStackWindowSuccessor s).data index)) :
    Eventually (step1 e) post ⟨s, 0x400393⟩ :=
  stockStackWindowEventually e window s post
    (stockCaseSelectionEventually e selection file (stockStackWindowSuccessor s).data index
      selector fileSlice mapped post continueFrom)

/-- The selector keeps R13: it holds `0x10011000` at `0x4003d1`. -/
theorem stockStackWindowSelectionStackTop (s : MachineData)
    (index : Fin stockCaseArguments.length) :
    (stockCaseSelectionSuccessor (stockStackWindowSuccessor s).data index).data.regs.r13 =
      0x10011000 :=
  rfl

attribute [local simp] selectCaseLea selectCaseShift selectCaseAdd selectCaseLength
  rangeCmp rangeJae tableLea tableCmp budgetJa stackWindowTop stackWindowLea stackWindowBaseCmp
  stackWindowBaseJb stackWindowSub stackWindowBudgetCmp stackWindowBudgetJb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `stockStubText` places the stack window's seven instructions. -/
theorem stockStubTextStackWindowAt : StockStackWindowAt stockStubText := by
  constructor
  all_goals simp [Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses,
    stockStubText, stockAdmissionCode, callSetupCode]

private def smallStackWindowTop : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x10002000,%r13d⸩, 6⟩

private def smallStackWindowText : Executable :=
  { stockStubText with program := stockStubText.program.set 36 smallStackWindowTop }

private def smallStackWindowFlags : StatusFlags :=
  { cf := true, pf := false, af := false, zf := false, sf := true, of := false }

example : stockStubText.directivesAtAddress 0x400393 ≠ [smallStackWindowTop] := by
  rw [stockStubTextStackWindowAt.top]
  simp [smallStackWindowTop]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem smallStackWindowTextAt :
    smallStackWindowText.directivesAtAddress 0x400393 = [smallStackWindowTop] ∧
    smallStackWindowText.directivesAtAddress 0x400399 = [stackWindowLea] ∧
    smallStackWindowText.directivesAtAddress 0x40039d = [stackWindowBaseCmp] ∧
    smallStackWindowText.directivesAtAddress 0x4003a4 = [stackWindowBaseJb] ∧
    smallStackWindowText.directivesAtAddress 0x4003aa = [stackWindowSub] ∧
    smallStackWindowText.directivesAtAddress 0x4003b1 = [stackWindowBudgetCmp] ∧
    smallStackWindowText.directivesAtAddress 0x4003b8 = [stackWindowBudgetJb] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [smallStackWindowText, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses, stockStubText, stockAdmissionCode, callSetupCode,
    smallStackWindowTop]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem smallStackWindowRejectStack :
    smallStackWindowText.labels.label? "reject_stack" = some 0x4004f3 := by
  change smallStackWindowText.withAddresses.findSome? (fun d =>
    if d.directive.isLabel "reject_stack" then some d.addr else none) = some 0x4004f3
  simp [smallStackWindowText, Kraken.Executable.withAddresses, stockStubText, stockAdmissionCode,
    callSetupCode, smallStackWindowTop]

example (s : MachineData) (post : MachineState → Prop)
    (rejected : post ⟨{ s with
      regs := { s.regs with r13 := 0x10002000, rcx := 0xff8 }
      status := smallStackWindowFlags }, 0x4004f3⟩) :
    Eventually (step1 smallStackWindowText) post ⟨s, 0x400393⟩ := by
  obtain ⟨top, lea, baseCmp, baseJb, sub, budgetCmp, budgetJb⟩ := smallStackWindowTextAt
  have base : stackWindowCompareFlags 0x10001ff8#64 0x10001000#64 = stackWindowFlags := by decide
  have small : stackWindowCompareFlags 0xff8#64 0x4000#64 = smallStackWindowFlags := by decide
  let window (rcx : UInt64) (status : StatusFlags) : MachineData :=
    { s with regs := { s.regs with r13 := 0x10002000, rcx }, status }
  apply windowAdvance (t := ⟨window s.regs.rcx s.status, 0x400399⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [top]
    rfl
  apply windowAdvance (t := ⟨window 0x10001ff8 s.status, 0x40039d⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [lea]
    rfl
  apply windowAdvance (t := ⟨window 0x10001ff8 stackWindowFlags, 0x4003a4⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [baseCmp]
    change midPost ⟨{ window 0x10001ff8 s.status with
      status := stackWindowCompareFlags 0x10001ff8#64 0x10001000#64 }, 0x4003a4⟩ ↔ _
    rw [base]
  apply windowAdvance (t := ⟨window 0x10001ff8 stackWindowFlags, 0x4003aa⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [baseJb]
    rfl
  apply windowAdvance (t := ⟨window 0xff8 stackWindowFlags, 0x4003b1⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [sub]
    change midPost ⟨window (UInt64.ofBitVec (0x10001ff8#64 - 0x10001000#64))
      (stackWindowCompareFlags 0x10001ff8#64 0x10001000#64), 0x4003b1⟩ ↔ _
    rw [base]
    rfl
  apply windowAdvance (t := ⟨window 0xff8 smallStackWindowFlags, 0x4003b8⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [budgetCmp]
    change midPost ⟨{ window 0xff8 stackWindowFlags with
      status := stackWindowCompareFlags 0xff8#64 0x4000#64 }, 0x4003b8⟩ ↔ _
    rw [small]
  apply windowAdvance (t := ⟨window 0xff8 smallStackWindowFlags, 0x4004f3⟩)
  · intro midPost
    unfold step1 Executable.step
    rw [budgetJb]
    letI := smallStackWindowText.labels
    change (Effects.done ⟨window 0xff8 smallStackWindowFlags,
      Kraken.label! "reject_stack"⟩).All midPost ↔ _
    rw [Kraken.Labels.label!_of_label? smallStackWindowRejectStack]
    simp [Effects.All]
  exact .done _ rejected

end StackOffsetsX64.Admission
