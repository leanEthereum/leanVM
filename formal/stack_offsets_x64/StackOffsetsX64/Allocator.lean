module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser
public import StackOffsetsX64.Body
public import StackOffsetsX64.DivSteps
import StackOffsetsX64.TextLookup
import all Kraken.Mem

/-!
# The allocator path of the stack_offsets image

The linked `__rust_alloc` (`0x400520` to `0x400575`), `__rust_alloc_zeroed` (`0x400590` to `0x4005d8`) and
`memset` (`0x400640` to `0x40069e`) are laid out as Kraken directive rows (`rustAllocCode`, `rustAllocZeroedCode`,
`memsetCode`). `decide +kernel` over `TextLookup` places each in an executable (`rustAllocTextAt`,
`rustAllocZeroedTextAt`, `memsetTextAt`), and computes from the rows the jump targets (`allocatorBranchTargets`) and
the RIP-relative ones: the bump cursor `NEXT` at `0x405000` and the GOT slot of `memset` at `0x404d10`
(`allocatorRipTargets`). The bytes of each row rest on the encoding replay `replay/replay-allocator-encoding.sh`.
Kraken prints the GOT jump as `jmp 0x473b(%rip)`, without the `*` that GNU as requires, and the NOP rows as
`nop n`; the replay renders those rows itself.

Under explicit premises on the state, each run below goes straight to the address it names. The cursor bounds
come from the fixture's runtime (`replay/src/runtime.rs`): `NEXT` starts at `HEAP_START`, `0x20000000`, and an
allocation advances it only up to `HEAP_END`, `0x78000000`.

* `rustAllocReturns`: `__rust_alloc` with alignment 8 and the cursor at most `0x78000000` returns the cursor rounded up
  to 8 and sets `NEXT` to that plus the size, past any padding that the rounding skips, when the block ends at or below
  `0x78000000`, and returns zero with memory unchanged otherwise. A cursor below `2 ^ 32` selects the `div %esi` path,
  so the `div %rsi` path is unreachable under the runtime's bounds.
* `rustAllocZeroedReachesMemsetOrReturnsNull`: `__rust_alloc_zeroed` with a nonzero cursor at most `0x78000000` sets
  `NEXT` to the rounded cursor plus the size and jumps through the GOT to `memset` with the arguments (block, 0, size),
  or returns zero. The function has no overflow check, so the theorem takes the premise `noWrap`, that the rounded
  cursor plus the size is below `2 ^ 64`: Rust's `Layout` keeps a size at most `isize::MAX`, which gives it for a cursor
  at most `0x78000000`.
* `memsetQwordIteration` and `memsetFills`: one iteration of `memset`'s qword loop, and its whole qword path, which
  for an aligned destination and a length `8 * count` stores the low byte of RSI, repeated eight times, at each
  qword (`fillWords`) and returns the destination. `memsetFills` applies only to a length that is a multiple of 8.
* `allocatorTextAt` and `allocatorPremisesSatisfiable`: one executable places the body and the three functions
  together, and one machine state with it meets every premise of the three run theorems at once.

Not proved here: the composition of `__rust_alloc_zeroed` with `memset` through the GOT jump, although the body's
only call of `__rust_alloc_zeroed`, at `0x40021e`, passes `8 * n` (`lea r12,[rbx*8]` at `0x40013b`) and gets an
aligned block, which meets `memsetFills`'s length and alignment premises. Also not proved: `__rust_alloc` with a cursor of `2 ^ 32` or more (its `div %rsi` path) or another alignment; `memset`'s
byte path for an unaligned destination or length; any statement over every prefix of a run; and the page
permissions of the image.
-/

@[expose] public section

namespace StackOffsetsX64.Allocator

/-! ## Rows, labels and placements -/

/-- The label directives that `labels` binds at `pc`, of size zero. -/
def labelsAt (labels : List (Label × Int64)) (pc : Int64) : List (Kraken.Sized Directive) :=
  (labels.filter (·.2 == pc)).map fun (name, _) => ⟨.label name, 0⟩

/-- The executable at `start` that places each row of `code` after the labels bound at its address. -/
def rowsText (start : Int64) (code : List (Int64 × Kraken.Sized Directive)) (labels : List (Label × Int64)) :
    Executable :=
  ⟨start, code.flatMap fun (pc, instr) => labelsAt labels pc ++ [instr]⟩

/-- The rows `code` placed in `e`: at each row's address, `e` holds the labels of `labels` bound there followed
by the row's directive, and `e` resolves every label of `labels` to its address. -/
structure RowsAt (code : List (Int64 × Kraken.Sized Directive)) (labels : List (Label × Int64))
    (e : Executable) : Prop where
  directiveAt : ∀ pc instr, (pc, instr) ∈ code → e.directivesAtAddress pc = labelsAt labels pc ++ [instr]
  labelAt : ∀ name addr, (name, addr) ∈ labels → e.labels.label? name = some addr

/-- Under `RowsAt code labels e`, a step of `e` at the address of a row of `code` interprets that row's
directive alone, with the labels of `e`. -/
theorem rowsStep {code : List (Int64 × Kraken.Sized Directive)} {labels : List (Label × Int64)}
    {e : Executable} (placed : RowsAt code labels e) {pc : Int64} {instr : Kraken.Sized Directive}
    (row : (pc, instr) ∈ code) (s : MachineData) (next : MachineState → Effects) :
    e.step ⟨s, pc⟩ next = @Directives.interp e.labels [instr] s pc (fun pc s => next ⟨s, pc⟩) := by
  simp only [Executable.step, placed.directiveAt pc instr row, labelsAt]
  letI := e.labels
  have labels := TextLookup.interp_labels_append ((labels.filter (·.2 == pc)).map Prod.fst) [instr] s pc
    (fun pc s => next ⟨s, pc⟩)
  simpa only [List.map_map, Function.comp_def] using labels

/-- `RowsAt code labels e` from the two kernel-checkable tables: each row's keys at its address, and each label's
address. -/
private theorem RowsAt.of_all {code : List (Int64 × Kraken.Sized Directive)} {labels : List (Label × Int64)}
    {e : Executable}
    (rows : code.all (fun (pc, instr) =>
      decide (TextLookup.keysAt e pc = TextLookup.keys (labelsAt labels pc ++ [instr]))) = true)
    (labelRows : labels.all (fun (name, addr) => decide (TextLookup.labelAt e name = some addr)) = true) :
    RowsAt code labels e where
  directiveAt _ _ row := TextLookup.directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp rows _ row))
  labelAt _ _ label := TextLookup.label?_of_labelAt (of_decide_eq_true (List.all_eq_true.mp labelRows _ label))

/-- The 28 rows of `__rust_alloc`, from `0x400520` to `0x400575`. -/
def rustAllocCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x400520, ⟨⸨dir| mov 0x4ad9(%rip),%rcx⸩, 7⟩)
  , (0x400527, ⟨⸨dir| mov %rcx,%rax⸩, 3⟩)
  , (0x40052a, ⟨⸨dir| shr $0x20,%rax⸩, 4⟩)
  , (0x40052e, ⟨⸨dir| je alloc_40053a⸩, 2⟩)
  , (0x400530, ⟨⸨dir| mov %rcx,%rax⸩, 3⟩)
  , (0x400533, ⟨⸨dir| xor %edx,%edx⸩, 2⟩)
  , (0x400535, DivSteps.divqRsi)
  , (0x400538, ⟨⸨dir| jmp alloc_400540⸩, 2⟩)
  , (0x40053a, ⟨⸨dir| mov %ecx,%eax⸩, 2⟩)
  , (0x40053c, ⟨⸨dir| xor %edx,%edx⸩, 2⟩)
  , (0x40053e, DivSteps.divlEsi)
  , (0x400540, ⟨⸨dir| sub %rdx,%rsi⸩, 3⟩)
  , (0x400543, ⟨⸨dir| test %rdx,%rdx⸩, 3⟩)
  , (0x400546, ⟨⸨dir| cmove %rdx,%rsi⸩, 4⟩)
  , (0x40054a, ⟨⸨dir| add %rcx,%rsi⸩, 3⟩)
  , (0x40054d, ⟨⸨dir| add %rsi,%rdi⸩, 3⟩)
  , (0x400550, ⟨⸨dir| cmp %rsi,%rdi⸩, 3⟩)
  , (0x400553, ⟨⸨dir| setb %al⸩, 3⟩)
  , (0x400556, ⟨⸨dir| cmp $0x78000001,%rdi⸩, 7⟩)
  , (0x40055d, ⟨⸨dir| setae %cl⸩, 3⟩)
  , (0x400560, ⟨⸨dir| or %al,%cl⸩, 2⟩)
  , (0x400562, ⟨⸨dir| je alloc_40056a⸩, 2⟩)
  , (0x400564, ⟨⸨dir| xor %esi,%esi⸩, 2⟩)
  , (0x400566, ⟨⸨dir| mov %rsi,%rax⸩, 3⟩)
  , (0x400569, ⟨⸨dir| ret⸩, 1⟩)
  , (0x40056a, ⟨⸨dir| mov %rdi,0x4a8f(%rip)⸩, 7⟩)
  , (0x400571, ⟨⸨dir| mov %rsi,%rax⸩, 3⟩)
  , (0x400574, ⟨⸨dir| ret⸩, 1⟩) ]

/-- The three jump targets of `__rust_alloc`, each bound to a label named after its address. -/
def rustAllocLabels : List (Label × Int64) :=
  [("alloc_40053a", 0x40053a), ("alloc_400540", 0x400540), ("alloc_40056a", 0x40056a)]

/-- `__rust_alloc` as an executable at `0x400520`. -/
def rustAllocText : Executable := rowsText 0x400520 rustAllocCode rustAllocLabels

/-- `__rust_alloc` placed in `e`. -/
abbrev RustAllocAt (e : Executable) : Prop := RowsAt rustAllocCode rustAllocLabels e

private theorem rustAllocRows :
    rustAllocCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt rustAllocText pc =
        TextLookup.keys (labelsAt rustAllocLabels pc ++ [instr]))) = true := by
  decide +kernel

private theorem rustAllocLabelRows :
    rustAllocLabels.all (fun (name, addr) =>
      decide (TextLookup.labelAt rustAllocText name = some addr)) = true := by
  decide +kernel

/-- `rustAllocText` satisfies `RustAllocAt`. -/
theorem rustAllocTextAt : RustAllocAt rustAllocText :=
  RowsAt.of_all rustAllocRows rustAllocLabelRows

/-- The 20 rows of `__rust_alloc_zeroed`, from `0x400590` to `0x4005d8`. -/
def rustAllocZeroedCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x400590, ⟨⸨dir| mov 0x4a69(%rip),%rcx⸩, 7⟩)
  , (0x400597, ⟨⸨dir| mov %ecx,%edx⸩, 2⟩)
  , (0x400599, ⟨⸨dir| and $0x7,%edx⸩, 3⟩)
  , (0x40059c, ⟨⸨dir| mov $0x8,%eax⸩, 5⟩)
  , (0x4005a1, ⟨⸨dir| sub %rdx,%rax⸩, 3⟩)
  , (0x4005a4, ⟨⸨dir| test %rdx,%rdx⸩, 3⟩)
  , (0x4005a7, ⟨⸨dir| cmove %rdx,%rax⸩, 4⟩)
  , (0x4005ab, ⟨⸨dir| add %rcx,%rax⸩, 3⟩)
  , (0x4005ae, ⟨⸨dir| lea (%rax,%rdi,1),%rcx⸩, 4⟩)
  , (0x4005b2, ⟨⸨dir| cmp $0x78000000,%rcx⸩, 7⟩)
  , (0x4005b9, ⟨⸨dir| ja zeroed_4005d5⸩, 2⟩)
  , (0x4005bb, ⟨⸨dir| mov %rcx,0x4a3e(%rip)⸩, 7⟩)
  , (0x4005c2, ⟨⸨dir| test %rax,%rax⸩, 3⟩)
  , (0x4005c5, ⟨⸨dir| je zeroed_4005d5⸩, 2⟩)
  , (0x4005c7, ⟨⸨dir| mov %rdi,%rdx⸩, 3⟩)
  , (0x4005ca, ⟨⸨dir| mov %rax,%rdi⸩, 3⟩)
  , (0x4005cd, ⟨⸨dir| xor %esi,%esi⸩, 2⟩)
  , (0x4005cf, ⟨⸨dir| jmp 0x473b(%rip)⸩, 6⟩)
  , (0x4005d5, ⟨⸨dir| xor %eax,%eax⸩, 2⟩)
  , (0x4005d7, ⟨⸨dir| ret⸩, 1⟩) ]

/-- The jump target of `__rust_alloc_zeroed`, bound to a label named after its address. -/
def rustAllocZeroedLabels : List (Label × Int64) :=
  [("zeroed_4005d5", 0x4005d5)]

/-- `__rust_alloc_zeroed` as an executable at `0x400590`. -/
def rustAllocZeroedText : Executable := rowsText 0x400590 rustAllocZeroedCode rustAllocZeroedLabels

/-- `__rust_alloc_zeroed` placed in `e`. -/
abbrev RustAllocZeroedAt (e : Executable) : Prop := RowsAt rustAllocZeroedCode rustAllocZeroedLabels e

private theorem rustAllocZeroedRows :
    rustAllocZeroedCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt rustAllocZeroedText pc =
        TextLookup.keys (labelsAt rustAllocZeroedLabels pc ++ [instr]))) = true := by
  decide +kernel

private theorem rustAllocZeroedLabelRows :
    rustAllocZeroedLabels.all (fun (name, addr) =>
      decide (TextLookup.labelAt rustAllocZeroedText name = some addr)) = true := by
  decide +kernel

/-- `rustAllocZeroedText` satisfies `RustAllocZeroedAt`. -/
theorem rustAllocZeroedTextAt : RustAllocZeroedAt rustAllocZeroedText :=
  RowsAt.of_all rustAllocZeroedRows rustAllocZeroedLabelRows

/-- The 26 rows of `memset`, from `0x400640` to `0x40069e`. The NOP rows at `0x400653` and `0x400687` are
Kraken's `nop n`. -/
def memsetCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x400640, ⟨⸨dir| mov %rdi,%rax⸩, 3⟩)
  , (0x400643, ⟨⸨dir| mov %edx,%ecx⸩, 2⟩)
  , (0x400645, ⟨⸨dir| or %eax,%ecx⸩, 2⟩)
  , (0x400647, ⟨⸨dir| test $0x7,%cl⸩, 3⟩)
  , (0x40064a, ⟨⸨dir| je memset_40066e⸩, 2⟩)
  , (0x40064c, ⟨⸨dir| test %rdx,%rdx⸩, 3⟩)
  , (0x40064f, ⟨⸨dir| je memset_40069d⸩, 2⟩)
  , (0x400651, ⟨⸨dir| xor %ecx,%ecx⸩, 2⟩)
  , (0x400653, ⟨⸨dir| nop 13⸩, 13⟩)
  , (0x400660, ⟨⸨dir| mov %sil,(%rax,%rcx,1)⸩, 4⟩)
  , (0x400664, ⟨⸨dir| inc %rcx⸩, 3⟩)
  , (0x400667, ⟨⸨dir| cmp %rcx,%rdx⸩, 3⟩)
  , (0x40066a, ⟨⸨dir| jne memset_400660⸩, 2⟩)
  , (0x40066c, ⟨⸨dir| jmp memset_40069d⸩, 2⟩)
  , (0x40066e, ⟨⸨dir| test %rdx,%rdx⸩, 3⟩)
  , (0x400671, ⟨⸨dir| je memset_40069d⸩, 2⟩)
  , (0x400673, ⟨⸨dir| movzbl %sil,%esi⸩, 4⟩)
  , (0x400677, ⟨⸨dir| movabs $0x101010101010101,%rcx⸩, 10⟩)
  , (0x400681, ⟨⸨dir| imul %rsi,%rcx⸩, 4⟩)
  , (0x400685, ⟨⸨dir| xor %esi,%esi⸩, 2⟩)
  , (0x400687, ⟨⸨dir| nop 9⸩, 9⟩)
  , (0x400690, ⟨⸨dir| mov %rcx,(%rax,%rsi,1)⸩, 4⟩)
  , (0x400694, ⟨⸨dir| add $0x8,%rsi⸩, 4⟩)
  , (0x400698, ⟨⸨dir| cmp %rdx,%rsi⸩, 3⟩)
  , (0x40069b, ⟨⸨dir| jb memset_400690⸩, 2⟩)
  , (0x40069d, ⟨⸨dir| ret⸩, 1⟩) ]

/-- The four jump targets of `memset`, each bound to a label named after its address. -/
def memsetLabels : List (Label × Int64) :=
  [ ("memset_400660", 0x400660), ("memset_40066e", 0x40066e), ("memset_400690", 0x400690)
  , ("memset_40069d", 0x40069d) ]

/-- `memset` as an executable at `0x400640`. -/
def memsetText : Executable := rowsText 0x400640 memsetCode memsetLabels

/-- `memset` placed in `e`. -/
abbrev MemsetAt (e : Executable) : Prop := RowsAt memsetCode memsetLabels e

private theorem memsetRows :
    memsetCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt memsetText pc =
        TextLookup.keys (labelsAt memsetLabels pc ++ [instr]))) = true := by
  decide +kernel

private theorem memsetLabelRows :
    memsetLabels.all (fun (name, addr) =>
      decide (TextLookup.labelAt memsetText name = some addr)) = true := by
  decide +kernel

/-- `memsetText` satisfies `MemsetAt`. -/
theorem memsetTextAt : MemsetAt memsetText :=
  RowsAt.of_all memsetRows memsetLabelRows

/-- The address and the target of a row with a RIP-relative memory operand and a numeric displacement:
`pc + size + displacement`. -/
def ripTarget? : Int64 × Kraken.Sized Directive → Option (Int64 × Int64)
  | (pc, ⟨.instr (.regular _ _ (.mov _ (.regOrMem (.mem ⟨some .rip, none, .int64 disp⟩)))), size⟩) =>
    some (pc, pc + .ofNat size + disp)
  | (pc, ⟨.instr (.regular _ _ (.mov (.mem ⟨some .rip, none, .int64 disp⟩) _)), size⟩) =>
    some (pc, pc + .ofNat size + disp)
  | (pc, ⟨.instr (.regular _ _ (.jmp (.mem ⟨some .rip, none, .int64 disp⟩))), size⟩) =>
    some (pc, pc + .ofNat size + disp)
  | _ => none

/-- The jump rows of the three functions and the addresses their labels resolve to. -/
theorem allocatorBranchTargets :
    rustAllocCode.filterMap (fun row => (Body.branchLabel? row).bind fun (pc, name) =>
      (rustAllocLabels.lookup name).map (pc, ·)) =
      [(0x40052e, 0x40053a), (0x400538, 0x400540), (0x400562, 0x40056a)] ∧
    rustAllocZeroedCode.filterMap (fun row => (Body.branchLabel? row).bind fun (pc, name) =>
      (rustAllocZeroedLabels.lookup name).map (pc, ·)) = [(0x4005b9, 0x4005d5), (0x4005c5, 0x4005d5)] ∧
    memsetCode.filterMap (fun row => (Body.branchLabel? row).bind fun (pc, name) =>
      (memsetLabels.lookup name).map (pc, ·)) =
      [ (0x40064a, 0x40066e), (0x40064f, 0x40069d), (0x40066a, 0x400660), (0x40066c, 0x40069d)
      , (0x400671, 0x40069d), (0x40069b, 0x400690) ] := by
  decide +kernel

/-- The RIP-relative rows and their targets: the four accesses to `NEXT` at `0x405000`, a load and a store in each
of `__rust_alloc` and `__rust_alloc_zeroed`, and the tail jump through the GOT slot at `0x404d10`. -/
theorem allocatorRipTargets :
    rustAllocCode.filterMap ripTarget? = [(0x400520, 0x405000), (0x40056a, 0x405000)] ∧
    rustAllocZeroedCode.filterMap ripTarget? = [(0x400590, 0x405000), (0x4005bb, 0x405000), (0x4005cf, 0x404d10)] ∧
    memsetCode.filterMap ripTarget? = [] := by
  decide +kernel

/-! ## Steps of the instruction forms -/

/-- `e` executes `instr` alone at `pc`: a step from `pc` interprets `instr`, with the labels of `e`. -/
def Executes (e : Executable) (pc : Int64) (instr : Kraken.Sized Directive) : Prop :=
  ∀ s post, step1 e ⟨s, pc⟩ post ↔
    (@Directives.interp e.labels [instr] s pc (fun pc s => .done ⟨s, pc⟩)).All post

/-- Under `RowsAt code labels e`, `e` executes each row of `code` at its address. -/
theorem RowsAt.executes {code : List (Int64 × Kraken.Sized Directive)} {labels : List (Label × Int64)}
    {e : Executable} (placed : RowsAt code labels e) {i : Nat} {pc : Int64} {instr : Kraken.Sized Directive}
    (row : code[i]? = some (pc, instr)) : Executes e pc instr := by
  intro s post
  unfold step1
  rw [rowsStep placed (List.mem_of_getElem? row)]

private theorem get_low64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]

private theorem get_low32 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W32) = (regs.get64 r).setWidth 32 := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
  ext i hi
  simp

private theorem get_low8 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W8) = (regs.get64 r).setWidth 8 := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
  ext i hi
  simp

private theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    regs.set (.low r .W64) v = regs.set64 r v := rfl

private theorem set_low32 (regs : Reg64s) (r : Reg64) (v : BitVec 32) :
    regs.set (.low r .W32) v = regs.set64 r (v.setWidth 64) := rfl

private theorem set_low8 (regs : Reg64s) (r : Reg64) (v : BitVec 8) :
    regs.set (.low r .W8) v = regs.set64 r ((regs.get64 r).replaceLow v) := rfl

/-- Unfolds one instruction's interpretation down to its effects. -/
local macro "interpret" : tactic => `(tactic| simp only [Directives.interp, Directive.interp, Instr.interp,
  Operation.interp, Operand.interp, RegOrMem.interp, RelRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
  MachineData.load, MachineData.store, MachineData.set, MachineData.setReg, get_low64, get_low32, get_low8,
  set_low64, set_low32, set_low8, Kraken.Effects.All, Kraken.Effects.All_require_read_access,
  Kraken.Effects.All_require_write_access, Width.bits, Width.bytes])

/-- Reduces a base-plus-index address with scale one and displacement zero to the sum of the registers. -/
local macro "addressing" : tactic => `(tactic| simp only [BitVec.toAddressSize, BitVec.signed, BitVec.take,
  AddressSize.address_size, Width.bits, BitVec.extractLsb'_eq_self, Int.cast_ofNat_Int, Int.mul_one,
  BitVec.ofInt_add, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 by decide, show BitVec.ofInt 64 0 = 0#64 by decide,
  BitVec.add_zero, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq])

section Forms

variable {e : Executable} {pc : Int64} {n : Nat}

private theorem movRR64Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 r) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

private theorem movRR32Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.mov (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (((s.regs.get64 r).setWidth 32).setWidth 64) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

private theorem xorSelf32Step {r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.xor (.reg (.low r .W32)) (.regOrMem (.reg (.low r .W32))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, P ⟨{ s with regs := s.regs.set64 r 0, status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; simpa using post _

private theorem loadRipStep {d : Reg64} {disp : Int64} {a : BitVec 64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some .rip, none, .int64 disp⟩)))), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (slot : s.dmem.loadInt a 8 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (BitVec.ofInt 64 v) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address, slot]; exact post

private theorem storeRipStep {r : Reg64} {disp : Int64} {a : BitVec 64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some .rip, none, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (slot : s.dmem.loadInt a 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt a 8 (s.regs.get64 r).toInt }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address, slot]; exact post

private theorem jccStep {aw w : Width} {cc : CondCode} {name : Label} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular aw w (.jcc cc name)), n⟩) (label : e.labels.label? name = some target)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨s, bif cc.interp s.status then target else pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  rw [@Kraken.Labels.label!_of_label? e.labels _ _ label]
  revert post; cases cc.interp s.status <;> exact id

private theorem jmpLabelStep {name : Label} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label name) .after_current_instruction)))), n⟩)
    (label : e.labels.label? name = some target) (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨s, target⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  rw [@Kraken.Labels.label!_of_label? e.labels _ _ label]
  simpa [_root_.Int64.add_sub_cancel_left] using post

private theorem borrows (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have aBound := a.isLt
  have bBound := b.isLt
  by_cases lt : a.toNat < b.toNat <;> simp [lt, BitVec.unsigned] <;> omega

private theorem differenceZero (a b : BitVec 64) : (a - b == BitVec.zero 64) = decide (a = b) := by
  by_cases eq : a = b
  · simp [eq]
  · have : a - b ≠ 0#64 := by bv_omega
    simp [eq, this, BitVec.zero_eq]

private theorem isZero (x : BitVec 64) : (x == 0#64) = decide (x = 0#64) := by
  by_cases zero : x = 0#64 <;> simp [zero]

private theorem flagIff {b : Bool} {P : Prop} [Decidable P] (h : b = decide P) : b = true ↔ P := by
  rw [h]
  exact decide_eq_true_iff

private theorem sub64RRStep {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.sub (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d - s.regs.get64 r), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post _

private theorem add64RRStep {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.add (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 r + s.regs.get64 d), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post _

private theorem addImm64Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.add (.reg (.low d .W64)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (k.toBitVec + s.regs.get64 d), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simpa using post _

private theorem testSelf64Step {r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.test (.reg (.low r .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ s.regs.get64 r = 0) →
      P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af
  exact post _ (flagIff (by simp only [StatusFlags.from_result, BitVec.and_self, BitVec.zero_eq, isZero]; rfl))

private theorem cmovStep {cc : CondCode} {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with
      regs := s.regs.set64 d (bif cc.interp s.status then s.regs.get64 r else s.regs.get64 d) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; revert post; cases cc.interp s.status <;> exact id

private theorem cmp64RRStep {a b : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.cmp (.reg (.low a .W64)) (.regOrMem (.reg (.low b .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.cf = true ↔ (s.regs.get64 a).toNat < (s.regs.get64 b).toNat) →
      (status.zf = true ↔ s.regs.get64 a = s.regs.get64 b) → P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  exact post _ (flagIff (borrows _ _)) (flagIff (by simp only [StatusFlags.from_result, differenceZero]))

private theorem cmp64RIStep {a : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.cmp (.reg (.low a .W64)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.cf = true ↔ (s.regs.get64 a).toNat < k.toBitVec.toNat) →
      (status.zf = true ↔ s.regs.get64 a = k.toBitVec) → P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  refine post _ (flagIff ?_) (flagIff ?_)
  · simp only [StatusFlags.from_result, Int64.toBitVec, BitVec.truncate, BitVec.setWidth_eq]
    exact borrows _ _
  · simp only [StatusFlags.from_result, differenceZero, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]

private theorem setccStep {cc : CondCode} {r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W8 (.setcc cc (.reg (.low r .W8)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with
      regs := s.regs.set64 r ((s.regs.get64 r).replaceLow (BitVec.ofNat 8 (cc.interp s.status).toNat)) },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

private theorem or8RRStep {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W8 (.or (.reg (.low d .W8)) (.regOrMem (.reg (.low r .W8))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.zf = true ↔ (s.regs.get64 d).setWidth 8 ||| (s.regs.get64 r).setWidth 8 = 0) →
      P ⟨{ s with regs := s.regs.set64 d ((s.regs.get64 d).replaceLow
        ((s.regs.get64 d).setWidth 8 ||| (s.regs.get64 r).setWidth 8)), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af
  exact post _ (flagIff (by simp only [StatusFlags.from_result, Bool.beq_eq_decide_eq]; rfl))

private theorem retStep {ra : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 .ret), n⟩)
    (s : MachineData) (slot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (P : MachineState → Prop)
    (post : P ⟨{ s with regs := { s.regs with rsp := s.regs.rsp + 8 } }, ra⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [Reg64s.get64, slot]
  simpa [Kraken.Effects.All, Reg64s.set64] using post

private theorem shrImm64Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.shr (.reg (.low d .W64)) (.imm8 (.int64 k)))), n⟩)
    (count : (k.toBitVec.take 8).toNat &&& 63 = 32) (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ (s.regs.get64 d).toNat / 2 ^ 32 = 0) →
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d >>> 32), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, count]
  intro af of
  refine post _ (flagIff ?_)
  simp only [StatusFlags.from_result, Bool.beq_eq_decide_eq, BitVec.zero_eq]
  rw [decide_eq_decide, show BitVec.ushiftRight (s.regs.get64 d) 32 = s.regs.get64 d >>> 32 from rfl,
    ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp

private theorem andImm32Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.and (.reg (.low d .W32)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with
        regs := s.regs.set64 d (((s.regs.get64 d).setWidth 32 &&& k.toBitVec.truncate 32).setWidth 64)
        status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; exact post _

private theorem movImm32Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.mov (.reg (.low d .W32)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d ((k.toBitVec.truncate 32).setWidth 64) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

private theorem movImm64Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d k.toBitVec }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simpa using post

private theorem leaIndexStep {d b i : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.lea (.low d .W64) ⟨some (.reg b), some ⟨i, .W8⟩, .int64 0⟩)), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 b + s.regs.get64 i) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  addressing
  exact post

private theorem jmpRipStep {disp : Int64} {a : BitVec 64} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.jmp (.mem ⟨some .rip, none, .int64 disp⟩))), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (slot : s.dmem.loadInt a 8 = some (target.toBitVec.toNat : Int)) (P : MachineState → Prop)
    (post : P ⟨s, target⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address, slot]
  simpa [Kraken.Effects.All] using post

private theorem orRR32Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.or (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with
        regs := s.regs.set64 d (((s.regs.get64 d).setWidth 32 ||| (s.regs.get64 r).setWidth 32).setWidth 64)
        status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; exact post _

private theorem testImm8Step {r : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W8 (.test (.reg (.low r .W8)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.zf = true ↔ (s.regs.get64 r).setWidth 8 &&& k.toBitVec.truncate 8 = 0) →
      P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af
  exact post _ (flagIff (by simp only [StatusFlags.from_result, Bool.beq_eq_decide_eq]; rfl))

private theorem movzx8Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W8)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d ((((s.regs.get64 r).setWidth 8).setWidth 32).setWidth 64) },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

private theorem imul64RRStep {d r : Reg64}
    (h : Executes e pc
      ⟨.instr (.regular .W64 .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d * s.regs.get64 r), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro sf zf af pf; exact post _

private theorem nopStep {k : Nat}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.nop k)), n⟩)
    (s : MachineData) (P : MachineState → Prop) (post : P ⟨s, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

private theorem storeIndex64Step {r b i : Reg64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), some ⟨i, .W8⟩, .int64 0⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (slot : s.dmem.loadInt (s.regs.get64 b + s.regs.get64 i) 8 = some old)
    (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt (s.regs.get64 b + s.regs.get64 i) 8 (s.regs.get64 r).toInt },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; addressing
  simp only [slot]
  exact post

end Forms

/-! ## `__rust_alloc` -/

private theorem stepThen {e : Executable} {post : MachineState → Prop} {s : MachineState}
    (h : step1 e s (Eventually (step1 e) post)) : Eventually (step1 e) post s :=
  .step s _ h fun _ h => h

/-- Normalizes the machine state and the hypotheses after a step. -/
local macro "normalize" : tactic => `(tactic| try simp only [Reg64s.set64, Reg64s.get64, Int64.reduceAdd,
  Int64.reduceOfNat, UInt64.ofBitVec_toBitVec, BitVec.ofInt_natCast, Width.bits, CondCode.interp] at *)

private theorem replaceLowLow (old : BitVec 64) (v : BitVec 8) : (old.replaceLow v).setWidth 8 = v := by
  simp only [BitVec.replaceLow, BitVec.drop]
  ext i hi
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
  simp [show i < 64 by omega, BitVec.getLsbD_eq_getElem hi]
  omega

private theorem lowBytes (a b : Bool) :
    BitVec.ofNat 8 a.toNat ||| BitVec.ofNat 8 b.toNat = 0 ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

/-- `cursor` rounded up to a multiple of 8. -/
def alignUp8 (cursor : Nat) : Nat := (cursor + 7) / 8 * 8

private theorem alignedCursor (cursor : Nat) (small : cursor < 2 ^ 32) (b : Bool)
    (hb : b = true ↔ (UInt64.ofNat (cursor % 8)).toBitVec = 0) :
    (BitVec.ofNat 64 cursor + bif b then (UInt64.ofNat (cursor % 8)).toBitVec
      else 8#64 - (UInt64.ofNat (cursor % 8)).toBitVec) = BitVec.ofNat 64 (alignUp8 cursor) := by
  have r : (UInt64.ofNat (cursor % 8)).toBitVec = BitVec.ofNat 64 (cursor % 8) := rfl
  rw [r] at hb ⊢
  have hb' : b = true ↔ cursor % 8 = 0 := by
    rw [hb, ← BitVec.toNat_inj]; simp; omega
  apply BitVec.eq_of_toNat_eq
  cases b <;> simp at hb' <;> simp [alignUp8, hb'] <;> omega

/-- `t` differs from `s` at most in RAX, RCX, RDX, RSI, RDI, RSP, the status flags and data memory. -/
def ScratchFrame (s t : MachineData) : Prop :=
  t = { s with
    regs := { s.regs with rax := t.regs.rax, rcx := t.regs.rcx, rdx := t.regs.rdx, rsi := t.regs.rsi,
                          rdi := t.regs.rdi, rsp := t.regs.rsp }
    status := t.status
    dmem := t.dmem }

/-- The state at which `__rust_alloc` returns, from `s` with the cursor `cursor` and the return address
`returnAddress`: at `returnAddress` with RSP eight bytes up, the other registers but the scratch ones
unchanged, and either RAX the aligned cursor and `NEXT` that plus the size in RDI, when the allocation ends at
or below `0x78000000`, or RAX zero and memory unchanged. -/
def RustAllocReturned (s : MachineData) (cursor : Nat) (returnAddress : Int64) (t : MachineState) : Prop :=
  t.pc = returnAddress ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ ScratchFrame s t.data ∧
    if alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 then
      t.data.regs.rax = .ofNat (alignUp8 cursor) ∧
        t.data.dmem = s.dmem.storeInt 0x405000#64 8 (alignUp8 cursor + s.regs.rdi.toNat : Nat)
    else t.data.regs.rax = 0 ∧ t.data.dmem = s.dmem

private theorem storeKeepsByte (m : DataMem) (start address : BitVec 64) (value : Int)
    (outside : 8 ≤ (address - start).toNat) : (m.storeInt start 8 value).get? address = m.get? address := by
  change (m ∪ (Int.toBytes 8 value).At start)[address]? = m[address]?
  rw [Std.ExtHashMap.getElem?_union, get?_At]
  · rw [List.getElem?_eq_none (by simpa [Int.toBytes_length] using outside)]
    rfl
  · simp [Int.toBytes_length]

/-- An eight-byte store at `start` leaves the eight-byte load at `address` unchanged when the two ranges are
apart and the higher one ends below `2 ^ 64`. -/
private theorem storeKeepsLoad (m : DataMem) (start address : BitVec 64) (value : Int)
    (apart : address.toNat + 8 ≤ start.toNat ∧ start.toNat + 8 ≤ 2 ^ 64 ∨
      start.toNat + 8 ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    (m.storeInt start 8 value).loadInt address 8 = m.loadInt address 8 := by
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  apply List.map_congr_left
  intro i hi
  apply storeKeepsByte
  have below : i < 8 := List.mem_range.mp hi
  have := address.isLt
  have := start.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem toIntSmall (x : BitVec 64) (small : x.toNat < 2 ^ 63) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; omega

/-- `__rust_alloc` returns on its eight-byte-alignment path. For an executable that places `__rust_alloc`, when
the eight bytes of `NEXT` at `0x405000` hold `cursor`, at most `0x78000000`, the alignment in RSI is 8, the eight
bytes at RSP hold `returnAddress`, and, when the allocation fits, that slot is apart from `NEXT`: running from
`0x400520` eventually reaches
`returnAddress` with RSP eight bytes up, only scratch registers, the flags and memory changed, and either, when
`cursor` rounded up to 8 plus the size in RDI is at most `0x78000000`, RAX the rounded cursor and `NEXT` that sum,
or RAX zero and memory unchanged. -/
theorem rustAllocReturns {e : Executable} (placed : RustAllocAt e) (s : MachineData) (cursor : Nat)
    (nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int)) (arena : cursor ≤ 0x78000000)
    (align : s.regs.rsi = 8) (returnAddress : Int64)
    (returnSlot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int))
    (apart : alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 →
      s.regs.rsp.toNat + 8 ≤ 0x405000 ∨ 0x405008 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2 ^ 64) :
    Eventually (step1 e) (RustAllocReturned s cursor returnAddress) ⟨s, 0x400520⟩ := by
  have small : cursor < 2 ^ 32 := by omega
  refine stepThen (loadRipStep (placed.executes (i := 0) rfl) (by decide) s nextSlot _ ?_)
  normalize
  refine stepThen (movRR64Step (placed.executes (i := 1) rfl) _ _ ?_)
  normalize
  refine stepThen (shrImm64Step (placed.executes (i := 2) rfl) (by decide) _ _ ?_)
  intro status1 zf1
  normalize
  refine stepThen (jccStep (placed.executes (i := 3) rfl) (placed.labelAt "alloc_40053a" 0x40053a (by decide)) _ _ ?_)
  have taken : status1.zf = true := by
    simp only [zf1, BitVec.toNat_ofNat]; omega
  simp only [CondCode.interp, taken, Bool.cond_true]
  refine stepThen (movRR32Step (placed.executes (i := 8) rfl) _ _ ?_)
  normalize
  refine stepThen (xorSelf32Step (placed.executes (i := 9) rfl) _ _ ?_)
  intro status2
  normalize
  have divAt : e.directivesAtAddress 0x40053e = [DivSteps.divlEsi] := by
    rw [placed.directiveAt _ _ (List.mem_of_getElem? (i := 10) rfl)]; rfl
  refine stepThen ((DivSteps.allocatorDivlCursor [] divAt _ cursor ?_ ?_ ?_ _).mpr ?_)
  · simp; omega
  · rfl
  · simp [DivSteps.esi, align]
  intro status3
  simp only [DivSteps.esi, align, UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod]
  normalize
  refine stepThen (sub64RRStep (placed.executes (i := 11) rfl) _ _ ?_)
  intro status4
  normalize
  refine stepThen (testSelf64Step (placed.executes (i := 12) rfl) _ _ ?_)
  intro status5 zf5
  normalize
  refine stepThen (cmovStep (placed.executes (i := 13) rfl) _ _ ?_)
  normalize
  refine stepThen (add64RRStep (placed.executes (i := 14) rfl) _ _ ?_)
  intro status6
  normalize
  simp only [show UInt64.toBitVec 8 = 8#64 from rfl, alignedCursor cursor small _ zf5]
  refine stepThen (add64RRStep (placed.executes (i := 15) rfl) _ _ ?_)
  intro status7
  normalize
  refine stepThen (cmp64RRStep (placed.executes (i := 16) rfl) _ _ ?_)
  intro status8 cf8 zf8
  normalize
  refine stepThen (setccStep (placed.executes (i := 17) rfl) _ _ ?_)
  normalize
  refine stepThen (cmp64RIStep (placed.executes (i := 18) rfl) _ _ ?_)
  intro status9 cf9 zf9
  normalize
  refine stepThen (setccStep (placed.executes (i := 19) rfl) _ _ ?_)
  normalize
  refine stepThen (or8RRStep (placed.executes (i := 20) rfl) _ _ ?_)
  intro status10 zf10
  normalize
  refine stepThen (jccStep (placed.executes (i := 21) rfl) (placed.labelAt "alloc_40056a" 0x40056a (by decide)) _ _ ?_)
  normalize
  have alignedBound : alignUp8 cursor ≤ 0x78000000 := by unfold alignUp8; omega
  have sizeBound := s.regs.rdi.toNat_lt_size
  have decision : status10.zf = true ↔ alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 := by
    rw [zf10, replaceLowLow, replaceLowLow, lowBytes, Bool.not_eq_false', ← Bool.not_eq_true, cf9, cf8]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
    have : (0x78000001 : Int64).toBitVec.toNat = 0x78000001 := by decide
    rw [this]
    simp only [UInt64.size] at sizeBound
    omega
  by_cases fits : alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000
  · simp only [decision.mpr fits, Bool.cond_true]
    refine stepThen (storeRipStep (a := 0x405000#64) (placed.executes (i := 25) rfl) (by decide) _
      (by exact nextSlot) _ ?_)
    normalize
    refine stepThen (movRR64Step (placed.executes (i := 26) rfl) _ _ ?_)
    normalize
    have kept := storeKeepsLoad s.dmem 0x405000#64 s.regs.rsp.toBitVec
      (BitVec.ofNat 64 (alignUp8 cursor) + s.regs.rdi.toBitVec).toInt (by simpa using apart fits)
    rw [returnSlot] at kept
    refine stepThen (retStep (placed.executes (i := 27) rfl) _ (by exact kept) _ ?_)
    normalize
    refine .done _ ⟨rfl, rfl, rfl, ?_⟩
    rw [ite_eq_left fits]
    refine ⟨rfl, ?_⟩
    have sum : (BitVec.ofNat 64 (alignUp8 cursor) + s.regs.rdi.toBitVec).toNat =
        alignUp8 cursor + s.regs.rdi.toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
      omega
    show s.dmem.storeInt _ 8 (BitVec.ofNat 64 (alignUp8 cursor) + s.regs.rdi.toBitVec).toInt = _
    rw [toIntSmall _ (by omega), sum]
  · have refused : status10.zf = false := Bool.eq_false_iff.mpr fun h => fits (decision.mp h)
    simp only [refused, Bool.cond_false]
    refine stepThen (xorSelf32Step (placed.executes (i := 22) rfl) _ _ ?_)
    intro status11
    normalize
    refine stepThen (movRR64Step (placed.executes (i := 23) rfl) _ _ ?_)
    normalize
    refine stepThen (retStep (placed.executes (i := 24) rfl) _ (by exact returnSlot) _ ?_)
    normalize
    refine .done _ ⟨rfl, rfl, rfl, ?_⟩
    rw [ite_eq_right fits]
    exact ⟨rfl, rfl⟩

/-! ## `__rust_alloc_zeroed` -/

private theorem lowThreeBits (cursor : Nat) (small : cursor < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cursor))) &&&
      BitVec.truncate 32 (Int64.toBitVec 7)) = (UInt64.ofNat (cursor % 8)).toBitVec := by
  have seven : BitVec.truncate 32 (Int64.toBitVec 7) = BitVec.ofNat 32 (2 ^ 3 - 1) := by decide
  rw [seven]
  apply BitVec.eq_of_toNat_eq
  have mask : (2 ^ 3 - 1) % 2 ^ 32 = 2 ^ 3 - 1 := by decide
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, mask]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  show _ = (cursor % 8) % 2 ^ 64
  omega

/-- The state at which `__rust_alloc_zeroed` leaves, from `s` with the cursor `cursor`: when the allocation of the
size in RDI ends at or below `0x78000000`, at `memset` (`0x400640`) with RDI the aligned cursor, RSI zero, RDX the
size, RSP unchanged and `NEXT` the aligned cursor plus the size; otherwise at `returnAddress` with RAX zero, RSP
eight bytes up and memory unchanged. Either way the registers but the scratch ones are unchanged. -/
def RustAllocZeroedLeft (s : MachineData) (cursor : Nat) (returnAddress : Int64) (t : MachineState) : Prop :=
  ScratchFrame s t.data ∧
    if alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 then
      t.pc = 0x400640 ∧ t.data.regs.rdi = .ofNat (alignUp8 cursor) ∧ t.data.regs.rsi = 0 ∧
        t.data.regs.rdx = s.regs.rdi ∧ t.data.regs.rsp = s.regs.rsp ∧
        t.data.dmem = s.dmem.storeInt 0x405000#64 8 (alignUp8 cursor + s.regs.rdi.toNat : Nat)
    else t.pc = returnAddress ∧ t.data.regs.rax = 0 ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ t.data.dmem = s.dmem

/-- `__rust_alloc_zeroed` tail-calls `memset` or returns null. For an executable that places
`__rust_alloc_zeroed`, when the eight bytes of `NEXT` at `0x405000` hold a nonzero `cursor` at most `0x78000000`
(the runtime's cursor starts at `0x20000000`), `cursor` rounded up to 8 plus the size in RDI is below `2 ^ 64` (the
function does not check it; Rust's `Layout` keeps the size at most `isize::MAX`), the GOT slot at
`0x404d10` holds `memset`'s address `0x400640` when the allocation fits, and the eight bytes at RSP hold
`returnAddress` when it does not: running from `0x400590` eventually reaches `RustAllocZeroedLeft`, that is `memset`
with the arguments (rounded cursor, 0, size) and `NEXT` the rounded cursor plus the size when the allocation ends
at or below `0x78000000`, and `returnAddress` with RAX zero and memory unchanged otherwise. -/
theorem rustAllocZeroedReachesMemsetOrReturnsNull {e : Executable} (placed : RustAllocZeroedAt e) (s : MachineData)
    (cursor : Nat)
    (nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int))
    (arena : 0 < cursor ∧ cursor ≤ 0x78000000)
    (noWrap : alignUp8 cursor + s.regs.rdi.toNat < 2 ^ 64)
    (gotSlot : alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 →
      s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int))
    (returnAddress : Int64)
    (returnSlot : ¬alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 →
      s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int)) :
    Eventually (step1 e) (RustAllocZeroedLeft s cursor returnAddress) ⟨s, 0x400590⟩ := by
  have small : cursor < 2 ^ 32 := by omega
  refine stepThen (loadRipStep (placed.executes (i := 0) rfl) (by decide) s nextSlot _ ?_)
  normalize
  refine stepThen (movRR32Step (placed.executes (i := 1) rfl) _ _ ?_)
  normalize
  refine stepThen (andImm32Step (placed.executes (i := 2) rfl) _ _ ?_)
  intro status1
  normalize
  simp only [lowThreeBits cursor small]
  refine stepThen (movImm32Step (placed.executes (i := 3) rfl) _ _ ?_)
  normalize
  simp only [show BitVec.setWidth 64 (BitVec.truncate 32 (Int64.toBitVec 8)) = 8#64 by decide]
  refine stepThen (sub64RRStep (placed.executes (i := 4) rfl) _ _ ?_)
  intro status2
  normalize
  refine stepThen (testSelf64Step (placed.executes (i := 5) rfl) _ _ ?_)
  intro status3 zf3
  normalize
  refine stepThen (cmovStep (placed.executes (i := 6) rfl) _ _ ?_)
  normalize
  refine stepThen (add64RRStep (placed.executes (i := 7) rfl) _ _ ?_)
  intro status4
  normalize
  simp only [alignedCursor cursor small _ zf3]
  refine stepThen (leaIndexStep (placed.executes (i := 8) rfl) _ _ ?_)
  normalize
  refine stepThen (cmp64RIStep (placed.executes (i := 9) rfl) _ _ ?_)
  intro status5 cf5 zf5
  normalize
  refine stepThen (jccStep (placed.executes (i := 10) rfl)
    (placed.labelAt "zeroed_4005d5" 0x4005d5 (by decide)) _ _ ?_)
  normalize
  have alignedBound : alignUp8 cursor ≤ 0x78000000 := by unfold alignUp8; omega
  have sum : (BitVec.ofNat 64 (alignUp8 cursor) + s.regs.rdi.toBitVec).toNat =
      alignUp8 cursor + s.regs.rdi.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
    omega
  have limit : (0x78000000 : Int64).toBitVec.toNat = 0x78000000 := by decide
  have below : (!status5.cf && !status5.zf) = false ↔ alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 := by
    rw [limit, sum] at cf5
    rw [← BitVec.toNat_inj, sum, limit] at zf5
    cases h5 : status5.cf <;> cases h6 : status5.zf <;> simp only [h5, h6] at cf5 zf5 ⊢ <;> simp at cf5 zf5 ⊢ <;>
      omega
  by_cases fits : alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000
  · simp only [below.mpr fits, Bool.cond_false]
    refine stepThen (storeRipStep (a := 0x405000#64) (placed.executes (i := 11) rfl) (by decide) _
      (by exact nextSlot) _ ?_)
    normalize
    refine stepThen (testSelf64Step (placed.executes (i := 12) rfl) _ _ ?_)
    intro status6 zf6
    normalize
    have nonzero : status6.zf = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := congrArg BitVec.toNat (zf6.mp h)
      unfold alignUp8 at this
      simp at this
      omega
    refine stepThen (jccStep (placed.executes (i := 13) rfl)
      (placed.labelAt "zeroed_4005d5" 0x4005d5 (by decide)) _ _ ?_)
    normalize
    simp only [nonzero, Bool.cond_false]
    refine stepThen (movRR64Step (placed.executes (i := 14) rfl) _ _ ?_)
    normalize
    refine stepThen (movRR64Step (placed.executes (i := 15) rfl) _ _ ?_)
    normalize
    refine stepThen (xorSelf32Step (placed.executes (i := 16) rfl) _ _ ?_)
    intro status7
    normalize
    have kept := storeKeepsLoad s.dmem 0x405000#64 0x404d10#64
      (BitVec.ofNat 64 (alignUp8 cursor) + s.regs.rdi.toBitVec).toInt (by decide)
    rw [gotSlot fits] at kept
    refine stepThen (jmpRipStep (a := 0x404d10#64) (placed.executes (i := 17) rfl) (by decide) _
      (by exact kept) _ ?_)
    refine .done _ ⟨rfl, ?_⟩
    rw [ite_eq_left fits]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    show s.dmem.storeInt _ 8 (BitVec.ofNat 64 (alignUp8 cursor) + s.regs.rdi.toBitVec).toInt = _
    rw [toIntSmall _ (by omega), sum]
  · have taken : (!status5.cf && !status5.zf) = true := by
      simpa [Bool.not_eq_false] using mt below.mp fits
    simp only [taken, Bool.cond_true]
    refine stepThen (xorSelf32Step (placed.executes (i := 18) rfl) _ _ ?_)
    intro status6
    normalize
    refine stepThen (retStep (placed.executes (i := 19) rfl) _ (by exact returnSlot fits) _ ?_)
    normalize
    refine .done _ ⟨rfl, ?_⟩
    rw [ite_eq_right fits]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## `memset` -/

/-- One iteration of `memset`'s qword loop, from its head `0x400690`. For an executable that places `memset`,
when the eight bytes at RAX + RSI are present: if `post` eventually holds, for every value of the status flags,
from the state with RCX stored at RAX + RSI, RSI eight up, and the address `0x400690` when RSI + 8 is below RDX
(unsigned) or `0x40069d` (the `ret`) otherwise, then it eventually holds from `0x400690`. -/
theorem memsetQwordIteration {e : Executable} (placed : MemsetAt e) (s : MachineData) {old : Int}
    (slot : s.dmem.loadInt (s.regs.rax.toBitVec + s.regs.rsi.toBitVec) 8 = some old)
    (post : MachineState → Prop)
    (next : ∀ status : StatusFlags, Eventually (step1 e) post ⟨{ s with
      regs := { s.regs with rsi := s.regs.rsi + 8 }
      status
      dmem := s.dmem.storeInt (s.regs.rax.toBitVec + s.regs.rsi.toBitVec) 8 s.regs.rcx.toBitVec.toInt },
      if (s.regs.rsi + 8).toNat < s.regs.rdx.toNat then 0x400690 else 0x40069d⟩) :
    Eventually (step1 e) post ⟨s, 0x400690⟩ := by
  refine stepThen (storeIndex64Step (placed.executes (i := 21) rfl) _ (by exact slot) _ ?_)
  normalize
  refine stepThen (addImm64Step (placed.executes (i := 22) rfl) _ _ ?_)
  intro status1
  normalize
  refine stepThen (cmp64RRStep (placed.executes (i := 23) rfl) _ _ ?_)
  intro status2 cf2 zf2
  normalize
  refine stepThen (jccStep (placed.executes (i := 24) rfl)
    (placed.labelAt "memset_400690" 0x400690 (by decide)) _ _ ?_)
  normalize
  have sum : Int64.toBitVec 8 + s.regs.rsi.toBitVec = (s.regs.rsi + 8).toBitVec := by
    rw [UInt64.toBitVec_add, BitVec.add_comm]; rfl
  rw [sum] at cf2
  rw [sum]
  have flag : status2.cf = decide ((s.regs.rsi + 8).toNat < s.regs.rdx.toNat) := by
    rw [Bool.eq_iff_iff, cf2]; simp
  simp only [flag, UInt64.ofBitVec_toBitVec, Bool.cond_decide]
  exact next status2

/-- `count` eight-byte stores of `word` into `m`, at `dst`, `dst + 8`, and so on, in that order. -/
def fillWords (m : DataMem) (dst word : BitVec 64) : Nat → DataMem
  | 0 => m
  | k + 1 => (fillWords m dst word k).storeInt (dst + BitVec.ofNat 64 (8 * k)) 8 word.toInt

/-- The word that `memset` stores with the fill value in RSI, as `imul` of `0x0101010101010101` by the
zero-extended low byte computes it. -/
private def memsetWord (c : UInt64) : BitVec 64 :=
  (0x101010101010101 : Int64).toBitVec * ((c.toBitVec.setWidth 8).setWidth 32).setWidth 64

private theorem byteTimesOnes : ∀ b : BitVec 8,
    (0x101010101010101 : Int64).toBitVec * (b.setWidth 32).setWidth 64 = BitVec.replicate 8 b := by
  decide +kernel

/-- `memsetWord c` is the low byte of `c` repeated eight times. -/
private theorem memsetWordReplicate (c : UInt64) : memsetWord c = BitVec.replicate 8 (c.toBitVec.setWidth 8) :=
  byteTimesOnes _

private theorem fillKeepsLoad (m : DataMem) (dst word address : BitVec 64) (j : Nat)
    (apart : ∀ k < j, address.toNat + 8 ≤ dst.toNat + 8 * k ∧ dst.toNat + 8 * k + 8 ≤ 2 ^ 64 ∨
      dst.toNat + 8 * k + 8 ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    (fillWords m dst word j).loadInt address 8 = m.loadInt address 8 := by
  induction j with
  | zero => rfl
  | succ k ih =>
    simp only [fillWords]
    rw [storeKeepsLoad, ih fun i hi => apart i (by omega)]
    have := apart k (by omega)
    have := dst.isLt
    have start : (dst + BitVec.ofNat 64 (8 * k)).toNat = dst.toNat + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [start]
    omega

private theorem alignedTest (a b : BitVec 64) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 a)) |||
      BitVec.setWidth 32 b)) &&& BitVec.truncate 8 (Int64.toBitVec 7) = 0 := by
  have seven : BitVec.truncate 8 (Int64.toBitVec 7) = BitVec.ofNat 8 (2 ^ 3 - 1) := by decide
  rw [seven]
  apply BitVec.eq_of_toNat_eq
  have mask : (2 ^ 3 - 1) % 2 ^ 8 = 2 ^ 3 - 1 := by decide
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat, mask]
  rw [Nat.and_two_pow_sub_one_eq_mod, show ∀ x : Nat, x % 2 ^ 8 % 2 ^ 3 = x % 2 ^ 3 from fun x => by omega,
    show ∀ x : Nat, x % 2 ^ 64 % 2 ^ 3 = x % 2 ^ 3 from fun x => by omega, Nat.or_mod_two_pow,
    show ∀ x : Nat, x % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 3 = x % 2 ^ 3 from fun x => by omega,
    show ∀ x : Nat, x % 2 ^ 32 % 2 ^ 3 = x % 2 ^ 3 from fun x => by omega, show (2 : Nat) ^ 3 = 8 from rfl, ha, hb]
  rfl

/-- The state at the loop head `0x400690` after `j` iterations, from `s` with the fill memory `m`. -/
private def loopState (s : MachineData) (m : DataMem) (j : Nat) (status : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with rsi := .ofNat (8 * j) }
    status
    dmem := fillWords m s.regs.rax.toBitVec s.regs.rcx.toBitVec j }

/-- From the loop head after `j` of `count` iterations, `post` eventually holds when it does from the `ret` after
all `count`. -/
private theorem memsetLoop {e : Executable} (placed : MemsetAt e) (s : MachineData) (m : DataMem) (count : Nat)
    (length : s.regs.rdx.toNat = 8 * count)
    (inRange : s.regs.rax.toNat + 8 * count ≤ 2 ^ 64)
    (slots : ∀ j < count, ∃ v, m.loadInt (s.regs.rax.toBitVec + BitVec.ofNat 64 (8 * j)) 8 = some v)
    (post : MachineState → Prop)
    (exit : ∀ status, Eventually (step1 e) post ⟨loopState s m count status, 0x40069d⟩) :
    ∀ r j, j + r + 1 = count → ∀ status, Eventually (step1 e) post ⟨loopState s m j status, 0x400690⟩ := by
  have total := s.regs.rdx.toNat_lt
  have offset : ∀ j, 8 * j < 2 ^ 64 → (UInt64.ofNat (8 * j)).toNat = 8 * j := fun j h => by
    simp only [UInt64.toNat_ofNat']; omega
  have advance : ∀ j, 8 * j + 8 < 2 ^ 64 →
      UInt64.ofNat (8 * j) + 8 = UInt64.ofNat (8 * (j + 1)) := fun j h => by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
  have iterate : ∀ j, j < count → ∀ status, (∀ status', Eventually (step1 e) post ⟨loopState s m (j + 1) status',
        if 8 * (j + 1) < 8 * count then 0x400690 else 0x40069d⟩) →
      Eventually (step1 e) post ⟨loopState s m j status, 0x400690⟩ := by
    intro j hj status next
    obtain ⟨old, slot⟩ := slots j hj
    have address : (s.regs.rax.toBitVec + BitVec.ofNat 64 (8 * j)).toNat = s.regs.rax.toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]; omega
    have kept : (fillWords m s.regs.rax.toBitVec s.regs.rcx.toBitVec j).loadInt
        (s.regs.rax.toBitVec + BitVec.ofNat 64 (8 * j)) 8 = some old := by
      rw [fillKeepsLoad, slot]
      intro k hk
      simp only [address, UInt64.toNat_toBitVec]
      omega
    refine memsetQwordIteration placed (loopState s m j status) (old := old) ?_ post fun status' => ?_
    · simpa only [loopState, UInt64.toBitVec_ofNat'] using kept
    · have := next status'
      simp only [loopState, fillWords, UInt64.toBitVec_ofNat', advance j (by omega),
        offset (j + 1) (by omega), length] at this ⊢
      exact this
  intro r
  induction r with
  | zero =>
    intro j hj status
    refine iterate j (by omega) status fun status' => ?_
    split
    · omega
    · rw [show j + 1 = count by omega]
      exact exit status'
  | succ r ih =>
    intro j hj status
    refine iterate j (by omega) status fun status' => ?_
    split
    · exact ih (j + 1) (by omega) status'
    · omega

/-- The state at `memset`'s loop head before the first iteration: RAX is the destination, RCX the fill word
and RSI zero. -/
private def memsetLoopEntry (s : MachineData) : MachineData :=
  { s with regs := { s.regs with rax := s.regs.rdi, rcx := ⟨memsetWord s.regs.rsi⟩, rsi := 0 } }

/-- `memset` has returned to `returnAddress` from `s`, with `count` qwords filled: the stack pointer is eight up,
RAX is the destination RDI, memory is `s`'s with the low byte of RSI, repeated eight times, stored at RDI, RDI + 8, and so on, and only
scratch registers, the flags and memory differ from `s`. -/
def MemsetReturned (s : MachineData) (count : Nat) (returnAddress : Int64) (t : MachineState) : Prop :=
  t.pc = returnAddress ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ t.data.regs.rax = s.regs.rdi ∧
    t.data.dmem =
      fillWords s.dmem s.regs.rdi.toBitVec (BitVec.replicate 8 (s.regs.rsi.toBitVec.setWidth 8)) count ∧
    ScratchFrame s t.data

/-- `memset` fills memory on its qword path. For an executable that places `memset`, when the destination RDI is
eight-byte aligned, the length RDX is `8 * count` and the range fits below `2 ^ 64`, every qword of the range is
present, the eight bytes at RSP hold `returnAddress`, and that slot is apart from the range: running from
`0x400640` eventually reaches `returnAddress`, with RAX the destination and memory filled by `fillWords` with
the low byte of RSI repeated eight times. Lengths that are not a multiple of 8 take the byte path, which this
theorem does not cover. -/
theorem memsetFills {e : Executable} (placed : MemsetAt e) (s : MachineData) (count : Nat)
    (aligned : s.regs.rdi.toNat % 8 = 0) (length : s.regs.rdx.toNat = 8 * count)
    (inRange : s.regs.rdi.toNat + 8 * count ≤ 2 ^ 64)
    (slots : ∀ j < count, ∃ v, s.dmem.loadInt (s.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * j)) 8 = some v)
    (returnAddress : Int64)
    (returnSlot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int))
    (apart : ∀ k < count, s.regs.rsp.toNat + 8 ≤ s.regs.rdi.toNat + 8 * k ∧ s.regs.rdi.toNat + 8 * k + 8 ≤ 2 ^ 64 ∨
      s.regs.rdi.toNat + 8 * k + 8 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2 ^ 64) :
    Eventually (step1 e) (MemsetReturned s count returnAddress) ⟨s, 0x400640⟩ := by
  have whole : s.regs.rdx.toNat % 8 = 0 := by omega
  refine stepThen (movRR64Step (placed.executes (i := 0) rfl) _ _ ?_)
  normalize
  refine stepThen (movRR32Step (placed.executes (i := 1) rfl) _ _ ?_)
  normalize
  refine stepThen (orRR32Step (placed.executes (i := 2) rfl) _ _ ?_)
  intro status1
  normalize
  refine stepThen (testImm8Step (placed.executes (i := 3) rfl) _ _ ?_)
  intro status2 zf2
  normalize
  refine stepThen (jccStep (placed.executes (i := 4) rfl)
    (placed.labelAt "memset_40066e" 0x40066e (by decide)) _ _ ?_)
  normalize
  rw [zf2.mpr (alignedTest _ _ whole aligned), Bool.cond_true]
  refine stepThen (testSelf64Step (placed.executes (i := 14) rfl) _ _ ?_)
  intro status3 zf3
  normalize
  refine stepThen (jccStep (placed.executes (i := 15) rfl)
    (placed.labelAt "memset_40069d" 0x40069d (by decide)) _ _ ?_)
  normalize
  by_cases empty : s.regs.rdx.toBitVec = 0
  · rw [zf3.mpr empty, Bool.cond_true]
    have none : count = 0 := by
      have := congrArg BitVec.toNat empty
      rw [UInt64.toNat_toBitVec, show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    subst none
    refine stepThen (retStep (placed.executes (i := 25) rfl) _ (by exact returnSlot) _ ?_)
    normalize
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [Bool.eq_false_iff.mpr fun h => empty (zf3.mp h), Bool.cond_false]
  refine stepThen (movzx8Step (placed.executes (i := 16) rfl) _ _ ?_)
  normalize
  refine stepThen (movImm64Step (placed.executes (i := 17) rfl) _ _ ?_)
  normalize
  refine stepThen (imul64RRStep (placed.executes (i := 18) rfl) _ _ ?_)
  intro status4
  normalize
  refine stepThen (xorSelf32Step (placed.executes (i := 19) rfl) _ _ ?_)
  intro status5
  normalize
  refine stepThen (nopStep (placed.executes (i := 20) rfl) _ _ ?_)
  normalize
  have nonempty : 0 < count := by
    refine Nat.pos_of_ne_zero fun none => empty ?_
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  refine memsetLoop placed (memsetLoopEntry s) s.dmem count length inRange slots _ (fun status => ?_)
    (count - 1) 0 (by omega) status5
  have kept : (fillWords s.dmem s.regs.rdi.toBitVec (memsetWord s.regs.rsi) count).loadInt
      s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int) := by
    rw [fillKeepsLoad _ _ _ _ _ fun k hk => by simpa only [UInt64.toNat_toBitVec] using apart k hk, returnSlot]
  refine stepThen (retStep (placed.executes (i := 25) rfl) _ (by exact kept) _ ?_)
  exact .done _ ⟨rfl, rfl, rfl, (by rw [← memsetWordReplicate]; rfl), rfl⟩

/-! ## Placing the functions together, and a state that meets every premise -/

/-- The zero bytes from `pc` to `next` as one byte array. -/
def allocatorGap (pc next : Int64) : List (Kraken.Sized Directive) :=
  let n := (next - pc).toBitVec.toNat
  [⟨.byteArray ⟨Array.replicate n 0⟩, n⟩]

/-- The body and the three functions in one executable at `0x400120`, with zero bytes in place of the code and
padding between them, which the rows do not model. -/
def allocatorText : Executable :=
  ⟨0x400120, Body.bodyText.program ++ allocatorGap 0x4002e4 0x400520 ++ rustAllocText.program ++
    allocatorGap 0x400575 0x400590 ++ rustAllocZeroedText.program ++ allocatorGap 0x4005d8 0x400640 ++
    memsetText.program⟩

private theorem allocatorBodyRows :
    Body.bodyCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt allocatorText pc = TextLookup.keys (Body.bodyLabelsAt pc ++ [instr]))) = true := by
  decide +kernel

private theorem allocatorBodyLabels :
    Body.bodyLabels.all (fun (name, addr) =>
      decide (TextLookup.labelAt allocatorText name = some addr)) = true := by
  decide +kernel

private theorem allocatorRustAllocRows :
    rustAllocCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt allocatorText pc = TextLookup.keys (labelsAt rustAllocLabels pc ++ [instr]))) =
      true := by
  decide +kernel

private theorem allocatorRustAllocLabels :
    rustAllocLabels.all (fun (name, addr) => decide (TextLookup.labelAt allocatorText name = some addr)) = true := by
  decide +kernel

private theorem allocatorZeroedRows :
    rustAllocZeroedCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt allocatorText pc = TextLookup.keys (labelsAt rustAllocZeroedLabels pc ++ [instr]))) =
      true := by
  decide +kernel

private theorem allocatorZeroedLabels :
    rustAllocZeroedLabels.all (fun (name, addr) => decide (TextLookup.labelAt allocatorText name = some addr)) =
      true := by
  decide +kernel

private theorem allocatorMemsetRows :
    memsetCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt allocatorText pc = TextLookup.keys (labelsAt memsetLabels pc ++ [instr]))) =
      true := by
  decide +kernel

private theorem allocatorMemsetLabels :
    memsetLabels.all (fun (name, addr) => decide (TextLookup.labelAt allocatorText name = some addr)) = true := by
  decide +kernel

/-- The placement premises of the body's lemmas and of the three run theorems hold together: `allocatorText`
places the body and `__rust_alloc`, `__rust_alloc_zeroed` and `memset`. -/
theorem allocatorTextAt :
    Body.BodyAt allocatorText ∧ RustAllocAt allocatorText ∧ RustAllocZeroedAt allocatorText ∧
      MemsetAt allocatorText :=
  ⟨⟨fun _ _ row =>
      TextLookup.directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp allocatorBodyRows _ row)),
    fun _ _ label =>
      TextLookup.label?_of_labelAt (of_decide_eq_true (List.all_eq_true.mp allocatorBodyLabels _ label))⟩,
   RowsAt.of_all allocatorRustAllocRows allocatorRustAllocLabels,
   RowsAt.of_all allocatorZeroedRows allocatorZeroedLabels,
   RowsAt.of_all allocatorMemsetRows allocatorMemsetLabels⟩

private theorem loadStoreSame (m : DataMem) (a : BitVec 64) (v : Int) :
    (m.storeInt a 8 v).loadInt a 8 =
      (((List.range 8).map fun i => (Int.toBytes 8 v)[i]?).mapM id).map Int.ofBytes := by
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  apply List.map_congr_left
  intro i hi
  have below : i < 8 := List.mem_range.mp hi
  change (m ∪ (Int.toBytes 8 v).At a)[a + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length])]
  have offset : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [offset, List.getElem?_eq_getElem (by simp [Int.toBytes_length]; omega)]
  rfl

/-- The witness memory: `NEXT` holds `0x20000000`, the stack slot `0x10010ff8` the return address `0x400449`, the
GOT slot `0x404d10` `memset`'s address, and the qword at `0x20000000` zero. -/
private def witnessMemory : DataMem :=
  ((((∅ : DataMem).storeInt 0x405000#64 8 0x20000000).storeInt 0x10010ff8#64 8 0x400449).storeInt
    0x404d10#64 8 0x400640).storeInt 0x20000000#64 8 0

/-- The witness state: RDI `0x20000000`, the size for the allocators and the destination for `memset`; RSI 8,
the alignment; RDX 8, the length; RSP `0x10010ff8`. -/
private def witnessState : MachineData :=
  { regs := { rdi := 0x20000000, rsi := 8, rdx := 8, rsp := 0x10010ff8 }, dmem := witnessMemory }

/-- The premises of `rustAllocReturns`, `rustAllocZeroedReachesMemsetOrReturnsNull` and `memsetFills` hold together:
for `allocatorText`, one machine state, the cursor `0x20000000` (the runtime's `HEAP_START`), one qword and the
return address `0x400449` meet every premise of the three theorems, with an allocation that fits. -/
theorem allocatorPremisesSatisfiable :
    ∃ (e : Executable) (s : MachineData) (cursor count : Nat) (returnAddress : Int64),
      (Body.BodyAt e ∧ RustAllocAt e ∧ RustAllocZeroedAt e ∧ MemsetAt e) ∧
      (s.dmem.loadInt 0x405000#64 8 = some (cursor : Int) ∧ cursor ≤ 0x78000000 ∧ s.regs.rsi = 8 ∧
        s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int) ∧
        (alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 →
          s.regs.rsp.toNat + 8 ≤ 0x405000 ∨ 0x405008 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2 ^ 64)) ∧
      ((0 < cursor ∧ cursor ≤ 0x78000000) ∧ alignUp8 cursor + s.regs.rdi.toNat < 2 ^ 64 ∧
        (alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 →
          s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int)) ∧
        (¬alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 →
          s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int))) ∧
      (s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rdx.toNat = 8 * count ∧ s.regs.rdi.toNat + 8 * count ≤ 2 ^ 64 ∧
        (∀ j < count, ∃ v, s.dmem.loadInt (s.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * j)) 8 = some v) ∧
        (∀ k < count, s.regs.rsp.toNat + 8 ≤ s.regs.rdi.toNat + 8 * k ∧ s.regs.rdi.toNat + 8 * k + 8 ≤ 2 ^ 64 ∨
          s.regs.rdi.toNat + 8 * k + 8 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2 ^ 64)) ∧
      alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 ∧ 0 < count := by
  have next : witnessMemory.loadInt 0x405000#64 8 = some (0x20000000 : Int) := by
    rw [witnessMemory, storeKeepsLoad _ _ _ _ (by decide), storeKeepsLoad _ _ _ _ (by decide),
      storeKeepsLoad _ _ _ _ (by decide), loadStoreSame]
    rfl
  have stack : witnessMemory.loadInt 0x10010ff8#64 8 = some ((0x400449 : Int64).toBitVec.toNat : Int) := by
    rw [witnessMemory, storeKeepsLoad _ _ _ _ (by decide), storeKeepsLoad _ _ _ _ (by decide), loadStoreSame]
    rfl
  have got : witnessMemory.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int) := by
    rw [witnessMemory, storeKeepsLoad _ _ _ _ (by decide), loadStoreSame]
    rfl
  have qword : witnessMemory.loadInt 0x20000000#64 8 = some 0 := by
    rw [witnessMemory, loadStoreSame]
    rfl
  refine ⟨allocatorText, witnessState, 0x20000000, 1, 0x400449, allocatorTextAt,
    ⟨next, by decide, rfl, stack, fun _ => by decide⟩,
    ⟨by decide, by decide, fun _ => got, fun _ => stack⟩,
    ⟨by decide, by decide, by decide, fun j hj => ?_, fun k hk => ?_⟩, by decide, by decide⟩
  · obtain rfl : j = 0 := by omega
    exact ⟨0, qword⟩
  · obtain rfl : k = 0 := by omega
    decide

end StackOffsetsX64.Allocator
