module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser

/-!
# The linked `stack_offsets` body as Kraken directive rows

`bodyCode` lays out the linked body of `verifier::multilinear::stack_offsets` as 116 rows `(pc, Sized
Directive)`: 114 instructions and two multi-byte NOPs that LLVM inserted to align loop heads.
`replay/strict.ld` places the function's input section in the `.fixture` output section, which GNU ld and LLD
both put at address `0x400120` and file offset `0x120`, 452 bytes long. Each row's start and size come from
the linked disassembly; the encoding replay (`replay/replay-body.sh`) checks each row's start and size against
the reassembled rows.

The 15 jumps name their targets by labels named after the target address, such as `so_40016e`. `bodyLabels`
binds the 12 distinct targets, each the start of a row of the body. `bodyBranchTargets` resolves each jump row
through that list and states the 15 source and target pairs. The six calls carry numeric displacements, and
`bodyCallTargets` computes each target, `pc + size + displacement`:

| Call row | Target | Symbol |
| --- | --- | --- |
| `0x40014b` | `0x400520` | `__rust_alloc` |
| `0x40021e` | `0x400590` | `__rust_alloc_zeroed` |
| `0x4002b8` | `0x401fc0` | `core::slice::sort::shared::smallsort::insertion_sort_shift_left` |
| `0x4002cd` | `0x4006e0` | `core::slice::sort::stable::driftsort_main` |
| `0x4002da` | `0x4006b9` | `core::panicking::panic_bounds_check` |
| `0x4002df` | `0x4006d0` | `core::panicking::panic_nounwind_fmt` |

`bodyText` is the executable at `0x400120` that places each row after the labels bound at its address. `BodyAt
e` requires each row's directives at its address and every label binding, and `bodyTextAt` proves it for
`bodyText`. For any executable that satisfies it, `bodyStep` reduces a step at a row's address to that row's
directive.

The row at `0x400269` is `bsr %rdx,%rcx`. Under `BodyAt`, `bodyBsrNonzero` and `bodyBsrZero` step it to
`0x40026d` for every value of the five status flags other than ZF, which Kraken leaves unconstrained. With RDX
nonzero, RCX becomes `63 - clz RDX` and ZF is cleared. With RDX zero, RCX keeps its value and ZF is set. Both
leave the other registers and memory unchanged. This is Kraken's model of BSR. For a zero source it keeps the
destination as both manuals state it: the AMD64 Architecture Programmer's Manual, Volume 3, publication 24594
revision 3.37, BSR (https://docs.amd.com/api/khub/documents/j44LvPXzuuXgM0WyHKQfeQ/content), and the Intel 64
and IA-32 Architectures Software Developer's Manual, Volume 2A, order number 253666-093, BSR
(https://cdrdv2-public.intel.com/929353/253666-093-sdm-vol-2a.pdf). Intel's note that some older processors
clear the upper 32 bits of the destination concerns a 32-bit operand size; this `bsr` has 64-bit operands.

Two rows differ from the printed disassembly:

| Instruction | Address | Row | Reason |
| --- | --- | --- | --- |
| `nopl 0x0(%rax)` | `0x400189` | `nop 7` | The printer emits `nop 7`, which GNU as encodes as `nopl 0x7`. |
| `cs nopw 0x0(%rax,%rax,1)` | `0x4001e6` | `nop 10` | The same printer issue. |

`nopl 0x7` has a memory operand at address 7 and is 8 bytes long. Both NOPs lie on executed fall-through
paths into the loops at `0x400190` and `0x4001f0`. Kraken's `nop` steps to the next row, as a multi-byte NOP
does. The encoding replay renders these rows as GNU as `.nops n`.

These rows and lemmas do not cover the six callees, the panic paths behind `panic_bounds_check` and
`panic_nounwind_fmt`, the GOT slots or other data of the image. They do not prove the function's behavior or
its stack use. No Lean theorem derives these rows from file bytes, as `StockAdmissionPlacement` does for the
admission rows: the correspondence rests on the encoding replay (`replay/replay-body.sh`, which runs
`cli/BodyEncodingReplay.lean`) and on the digest of the linked slice (`replay/README.md`).
-/

@[expose] public section

namespace StackOffsetsX64.Body

/-- The 116 rows of the linked `stack_offsets` body, from `0x400120` to `0x4002e4`: each row's address
and its sized directive. The NOP rows at `0x400189` and `0x4001e6` are Kraken's `nop n`. -/
def bodyCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x400120, ⟨⸨dir| push %r15⸩, 2⟩)
  , (0x400122, ⟨⸨dir| push %r14⸩, 2⟩)
  , (0x400124, ⟨⸨dir| push %r13⸩, 2⟩)
  , (0x400126, ⟨⸨dir| push %r12⸩, 2⟩)
  , (0x400128, ⟨⸨dir| push %rbx⸩, 1⟩)
  , (0x400129, ⟨⸨dir| sub $0x20,%rsp⸩, 4⟩)
  , (0x40012d, ⟨⸨dir| mov %rdx,%rbx⸩, 3⟩)
  , (0x400130, ⟨⸨dir| mov %rdi,%r14⸩, 3⟩)
  , (0x400133, ⟨⸨dir| test %rdx,%rdx⸩, 3⟩)
  , (0x400136, ⟨⸨dir| je so_40016e⸩, 2⟩)
  , (0x400138, ⟨⸨dir| mov %rsi,%r15⸩, 3⟩)
  , (0x40013b, ⟨⸨dir| lea 0x0(,%rbx,8),%r12⸩, 8⟩)
  , (0x400143, ⟨⸨dir| mov $0x8,%esi⸩, 5⟩)
  , (0x400148, ⟨⸨dir| mov %r12,%rdi⸩, 3⟩)
  , (0x40014b, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x3d0)))), 5⟩)
  , (0x400150, ⟨⸨dir| test %rax,%rax⸩, 3⟩)
  , (0x400153, ⟨⸨dir| je so_4002df⸩, 6⟩)
  , (0x400159, ⟨⸨dir| mov %rax,%r13⸩, 3⟩)
  , (0x40015c, ⟨⸨dir| mov %ebx,%eax⸩, 2⟩)
  , (0x40015e, ⟨⸨dir| and $0x7,%eax⸩, 3⟩)
  , (0x400161, ⟨⸨dir| cmp $0x8,%rbx⸩, 4⟩)
  , (0x400165, ⟨⸨dir| jae so_40017a⸩, 2⟩)
  , (0x400167, ⟨⸨dir| xor %ecx,%ecx⸩, 2⟩)
  , (0x400169, ⟨⸨dir| jmp so_4001f0⸩, 5⟩)
  , (0x40016e, ⟨⸨dir| mov $0x8,%eax⸩, 5⟩)
  , (0x400173, ⟨⸨dir| xor %ecx,%ecx⸩, 2⟩)
  , (0x400175, ⟨⸨dir| jmp so_400275⸩, 5⟩)
  , (0x40017a, ⟨⸨dir| movabs $0xffffffffffffff8,%rdx⸩, 10⟩)
  , (0x400184, ⟨⸨dir| and %rbx,%rdx⸩, 3⟩)
  , (0x400187, ⟨⸨dir| xor %ecx,%ecx⸩, 2⟩)
  , (0x400189, ⟨⸨dir| nop 7⸩, 7⟩)
  , (0x400190, ⟨⸨dir| mov %rcx,0x0(%r13,%rcx,8)⸩, 5⟩)
  , (0x400195, ⟨⸨dir| lea 0x1(%rcx),%rsi⸩, 4⟩)
  , (0x400199, ⟨⸨dir| mov %rsi,0x8(%r13,%rcx,8)⸩, 5⟩)
  , (0x40019e, ⟨⸨dir| lea 0x2(%rcx),%rsi⸩, 4⟩)
  , (0x4001a2, ⟨⸨dir| mov %rsi,0x10(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001a7, ⟨⸨dir| lea 0x3(%rcx),%rsi⸩, 4⟩)
  , (0x4001ab, ⟨⸨dir| mov %rsi,0x18(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001b0, ⟨⸨dir| lea 0x4(%rcx),%rsi⸩, 4⟩)
  , (0x4001b4, ⟨⸨dir| mov %rsi,0x20(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001b9, ⟨⸨dir| lea 0x5(%rcx),%rsi⸩, 4⟩)
  , (0x4001bd, ⟨⸨dir| mov %rsi,0x28(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001c2, ⟨⸨dir| lea 0x6(%rcx),%rsi⸩, 4⟩)
  , (0x4001c6, ⟨⸨dir| mov %rsi,0x30(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001cb, ⟨⸨dir| lea 0x7(%rcx),%rsi⸩, 4⟩)
  , (0x4001cf, ⟨⸨dir| mov %rsi,0x38(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001d4, ⟨⸨dir| add $0x8,%rcx⸩, 4⟩)
  , (0x4001d8, ⟨⸨dir| cmp %rdx,%rcx⸩, 3⟩)
  , (0x4001db, ⟨⸨dir| jne so_400190⸩, 2⟩)
  , (0x4001dd, ⟨⸨dir| test %rax,%rax⸩, 3⟩)
  , (0x4001e0, ⟨⸨dir| je so_400292⸩, 6⟩)
  , (0x4001e6, ⟨⸨dir| nop 10⸩, 10⟩)
  , (0x4001f0, ⟨⸨dir| mov %rcx,0x0(%r13,%rcx,8)⸩, 5⟩)
  , (0x4001f5, ⟨⸨dir| inc %rcx⸩, 3⟩)
  , (0x4001f8, ⟨⸨dir| dec %rax⸩, 3⟩)
  , (0x4001fb, ⟨⸨dir| jne so_4001f0⸩, 2⟩)
  , (0x4001fd, ⟨⸨dir| mov %r15,0x8(%rsp)⸩, 5⟩)
  , (0x400202, ⟨⸨dir| mov %rbx,0x10(%rsp)⸩, 5⟩)
  , (0x400207, ⟨⸨dir| lea 0x8(%rsp),%rax⸩, 5⟩)
  , (0x40020c, ⟨⸨dir| mov %rax,0x18(%rsp)⸩, 5⟩)
  , (0x400211, ⟨⸨dir| cmp $0x1,%rbx⸩, 4⟩)
  , (0x400215, ⟨⸨dir| jne so_4002a6⸩, 6⟩)
  , (0x40021b, ⟨⸨dir| mov %r12,%rdi⸩, 3⟩)
  , (0x40021e, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x36d)))), 5⟩)
  , (0x400223, ⟨⸨dir| test %rax,%rax⸩, 3⟩)
  , (0x400226, ⟨⸨dir| je so_4002df⸩, 6⟩)
  , (0x40022c, ⟨⸨dir| xor %edx,%edx⸩, 2⟩)
  , (0x40022e, ⟨⸨dir| xor %esi,%esi⸩, 2⟩)
  , (0x400230, ⟨⸨dir| mov 0x0(%r13,%rsi,1),%rdi⸩, 5⟩)
  , (0x400235, ⟨⸨dir| cmp %rbx,%rdi⸩, 3⟩)
  , (0x400238, ⟨⸨dir| jae so_4002d7⸩, 6⟩)
  , (0x40023e, ⟨⸨dir| movzbl (%r15,%rdi,8),%ecx⸩, 5⟩)
  , (0x400243, ⟨⸨dir| mov $0x1,%r8d⸩, 6⟩)
  , (0x400249, ⟨⸨dir| shl %cl,%r8⸩, 3⟩)
  , (0x40024c, ⟨⸨dir| mov %rdx,(%rax,%rdi,8)⸩, 4⟩)
  , (0x400250, ⟨⸨dir| add %r8,%rdx⸩, 3⟩)
  , (0x400253, ⟨⸨dir| add $0x8,%rsi⸩, 4⟩)
  , (0x400257, ⟨⸨dir| cmp %rsi,%r12⸩, 3⟩)
  , (0x40025a, ⟨⸨dir| jne so_400230⸩, 2⟩)
  , (0x40025c, ⟨⸨dir| cmp $0x1,%rdx⸩, 4⟩)
  , (0x400260, ⟨⸨dir| adc $0xffffffffffffffff,%rdx⸩, 4⟩)
  , (0x400264, ⟨⸨dir| mov $0x7f,%ecx⸩, 5⟩)
  , (0x400269, ⟨⸨dir| bsr %rdx,%rcx⸩, 4⟩)
  , (0x40026d, ⟨⸨dir| xor $0xffffffffffffffc0,%rcx⸩, 4⟩)
  , (0x400271, ⟨⸨dir| add $0x41,%rcx⸩, 4⟩)
  , (0x400275, ⟨⸨dir| mov %rbx,(%r14)⸩, 3⟩)
  , (0x400278, ⟨⸨dir| mov %rax,0x8(%r14)⸩, 4⟩)
  , (0x40027c, ⟨⸨dir| mov %rbx,0x10(%r14)⸩, 4⟩)
  , (0x400280, ⟨⸨dir| mov %rcx,0x18(%r14)⸩, 4⟩)
  , (0x400284, ⟨⸨dir| add $0x20,%rsp⸩, 4⟩)
  , (0x400288, ⟨⸨dir| pop %rbx⸩, 1⟩)
  , (0x400289, ⟨⸨dir| pop %r12⸩, 2⟩)
  , (0x40028b, ⟨⸨dir| pop %r13⸩, 2⟩)
  , (0x40028d, ⟨⸨dir| pop %r14⸩, 2⟩)
  , (0x40028f, ⟨⸨dir| pop %r15⸩, 2⟩)
  , (0x400291, ⟨⸨dir| ret⸩, 1⟩)
  , (0x400292, ⟨⸨dir| mov %r15,0x8(%rsp)⸩, 5⟩)
  , (0x400297, ⟨⸨dir| mov %rbx,0x10(%rsp)⸩, 5⟩)
  , (0x40029c, ⟨⸨dir| lea 0x8(%rsp),%rax⸩, 5⟩)
  , (0x4002a1, ⟨⸨dir| mov %rax,0x18(%rsp)⸩, 5⟩)
  , (0x4002a6, ⟨⸨dir| cmp $0x15,%rbx⸩, 4⟩)
  , (0x4002aa, ⟨⸨dir| jae so_4002c2⸩, 2⟩)
  , (0x4002ac, ⟨⸨dir| mov %r13,%rdi⸩, 3⟩)
  , (0x4002af, ⟨⸨dir| mov %rbx,%rsi⸩, 3⟩)
  , (0x4002b2, ⟨⸨dir| mov %r15,%rdx⸩, 3⟩)
  , (0x4002b5, ⟨⸨dir| mov %rbx,%rcx⸩, 3⟩)
  , (0x4002b8, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x1d03)))), 5⟩)
  , (0x4002bd, ⟨⸨dir| jmp so_40021b⸩, 5⟩)
  , (0x4002c2, ⟨⸨dir| lea 0x18(%rsp),%rdx⸩, 5⟩)
  , (0x4002c7, ⟨⸨dir| mov %r13,%rdi⸩, 3⟩)
  , (0x4002ca, ⟨⸨dir| mov %rbx,%rsi⸩, 3⟩)
  , (0x4002cd, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x40e)))), 5⟩)
  , (0x4002d2, ⟨⸨dir| jmp so_40021b⸩, 5⟩)
  , (0x4002d7, ⟨⸨dir| mov %rbx,%rsi⸩, 3⟩)
  , (0x4002da, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x3da)))), 5⟩)
  , (0x4002df, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x3ec)))), 5⟩) ]

/-- The 12 jump targets of the body, each bound to a label named after its address. -/
def bodyLabels : List (Label × Int64) :=
  [ ("so_40016e", 0x40016e)
  , ("so_40017a", 0x40017a)
  , ("so_400190", 0x400190)
  , ("so_4001f0", 0x4001f0)
  , ("so_40021b", 0x40021b)
  , ("so_400230", 0x400230)
  , ("so_400275", 0x400275)
  , ("so_400292", 0x400292)
  , ("so_4002a6", 0x4002a6)
  , ("so_4002c2", 0x4002c2)
  , ("so_4002d7", 0x4002d7)
  , ("so_4002df", 0x4002df) ]

/-- The label directives that `bodyLabels` binds at `pc`, of size zero. -/
def bodyLabelsAt (pc : Int64) : List (Kraken.Sized Directive) :=
  (bodyLabels.filter (·.2 == pc)).map fun (name, _) => ⟨.label name, 0⟩

/-- The body as an executable at `0x400120`: each row of `bodyCode` after the labels bound at its
address. -/
def bodyText : Executable :=
  ⟨0x400120, bodyCode.flatMap fun (pc, instr) => bodyLabelsAt pc ++ [instr]⟩

/-- The body placed in `e`: at each row's address, `e` holds the labels bound there followed by the row's
directive, and `e` resolves every label of `bodyLabels` to its address. -/
structure BodyAt (e : Executable) : Prop where
  directiveAt : ∀ pc instr, (pc, instr) ∈ bodyCode →
    e.directivesAtAddress pc = bodyLabelsAt pc ++ [instr]
  labelAt : ∀ name addr, (name, addr) ∈ bodyLabels → e.labels.label? name = some addr

private def addressed : Int64 → List (Kraken.Sized Directive) → List (Kraken.Addressable Directive)
  | _, [] => []
  | start, d :: ds => { d with addr := start } :: addressed (start + .ofNat d.size) ds

private theorem withAddressesAddressed (start : Int64) (program : List (Kraken.Sized Directive)) :
    Kraken.Executable.withAddresses ⟨start, program⟩ = addressed start program := by
  induction program generalizing start with
  | nil => rw [Kraken.Executable.withAddresses]; rfl
  | cons d ds ih => rw [Kraken.Executable.withAddresses, ih]; rfl

private def sizedKey (d : Kraken.Sized Directive) : Directive × Nat := (d.directive, d.size)

private def textAt (pc : Int64) : List (Kraken.Sized Directive) :=
  let rows := addressed 0x400120 bodyText.program
  ((rows.dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc)).map (·.toSized)

private def textLabel (name : Label) : Option Int64 :=
  (addressed 0x400120 bodyText.program).findSome? fun d =>
    if d.directive = .label name then some d.addr else none

set_option maxRecDepth 8192 in
private theorem textRows :
    bodyCode.all (fun (pc, instr) =>
      decide ((textAt pc).map sizedKey = (bodyLabelsAt pc ++ [instr]).map sizedKey)) =
        true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem textLabels :
    bodyLabels.all (fun (name, addr) => decide (textLabel name = some addr)) = true := by
  decide +kernel

private theorem sizedKeysEq {xs ys : List (Kraken.Sized Directive)}
    (h : xs.map sizedKey = ys.map sizedKey) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases x
      cases y
      simp only [List.map_cons, List.cons.injEq, sizedKey, Prod.mk.injEq] at h
      rw [h.1.1, h.1.2, ih h.2]

/-- `bodyText` satisfies `BodyAt`. -/
theorem bodyTextAt : BodyAt bodyText := by
  constructor
  · intro pc instr row
    have check := of_decide_eq_true (List.all_eq_true.mp textRows _ row)
    have text : bodyText.directivesAtAddress pc = textAt pc := by
      simp only [Kraken.Executable.directivesAtAddress, textAt]
      rw [show bodyText = ⟨0x400120, bodyText.program⟩ from rfl,
        withAddressesAddressed]
    rw [text]
    exact sizedKeysEq check
  · intro name addr label
    have check := of_decide_eq_true (List.all_eq_true.mp textLabels _ label)
    change bodyText.withAddresses.findSome? (fun d =>
      if d.directive.isLabel name then some d.addr else none) = some addr
    have isLabel : (fun d : Kraken.Addressable Directive =>
        if d.directive.isLabel name then some d.addr else none) =
        fun d => if d.directive = .label name then some d.addr else none := by
      funext d
      by_cases h : d.directive = .label name <;> simp [h]
    rw [isLabel, show bodyText = ⟨0x400120, bodyText.program⟩ from rfl,
      withAddressesAddressed]
    exact check

private theorem interpLabels [Kraken.Labels] (names : List Label) (ds : List (Kraken.Sized Directive))
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    Directives.interp ((names.map fun name => ⟨.label name, 0⟩) ++ ds) s pc ret =
      Directives.interp ds s pc ret := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    simp only [List.map_cons, List.cons_append, Directives.interp, Directive.interp]
    rw [show pc + Int64.ofNat 0 = pc by simp]
    exact ih

/-- Under `BodyAt e`, a step of `e` at the address of a row of the body interprets that row's
directive alone, with the labels of `e`. -/
theorem bodyStep {e : Executable} (placed : BodyAt e)
    {pc : Int64} {instr : Kraken.Sized Directive} (row : (pc, instr) ∈ bodyCode)
    (s : MachineData) (next : MachineState → Effects) :
    e.step ⟨s, pc⟩ next = @Directives.interp e.labels [instr] s pc (fun pc s => next ⟨s, pc⟩) := by
  simp only [Executable.step, placed.directiveAt pc instr row, bodyLabelsAt]
  letI := e.labels
  have labels := interpLabels ((bodyLabels.filter (·.2 == pc)).map Prod.fst) [instr] s pc
    (fun pc s => next ⟨s, pc⟩)
  simpa only [List.map_map, Function.comp_def] using labels

private theorem bsrStep {e : Executable} (placed : BodyAt e) (s : MachineData)
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x400269⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ (if s.regs.rdx = 0 then s else
          { s with regs := { s.regs with rcx := UInt64.ofBitVec (63#64 - s.regs.rdx.toBitVec.clz) } })
        with status := { status with zf := s.regs.rdx = 0 } }, 0x40026d⟩ := by
  unfold step1
  rw [bodyStep (pc := 0x400269) (instr := ⟨⸨dir| bsr %rdx,%rcx⸩, 4⟩) placed
    (List.mem_of_getElem? (i := 82) rfl)]
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, Effects.All]
  have rdx : s.regs.get (.low .rdx .W64) = s.regs.rdx.toBitVec := by
    simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  have pc : (0x400269 : Int64) + Int64.ofNat 4 = 0x40026d := by decide
  rw [rdx, pc]
  by_cases zero : s.regs.rdx = 0
  · simp [zero]
  · have nonzero : (s.regs.rdx.toBitVec == 0) = false := by
      simpa [← UInt64.toBitVec_inj] using zero
    simp only [nonzero, zero, Bool.false_eq_true, ↓reduceIte, decide_false]
    rfl

/-- The step of `bsr %rdx,%rcx` at `0x400269` with RDX nonzero. Under `BodyAt e`, the step
satisfies `post` exactly when `post` holds at `0x40026d` with RCX set to `63 - clz RDX`, ZF cleared, and
each value of the other status flags, the other registers and memory unchanged. -/
theorem bodyBsrNonzero {e : Executable} (placed : BodyAt e) (s : MachineData)
    (nonzero : s.regs.rdx ≠ 0) (post : MachineState → Prop) :
    step1 e ⟨s, 0x400269⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with
        regs := { s.regs with rcx := UInt64.ofBitVec (63#64 - s.regs.rdx.toBitVec.clz) }
        status := { status with zf := false } }, 0x40026d⟩ := by
  rw [bsrStep placed]
  simp only [nonzero, ↓reduceIte, decide_false]

/-- The step of `bsr %rdx,%rcx` at `0x400269` with RDX zero. Under `BodyAt e`, the step
satisfies `post` exactly when `post` holds at `0x40026d` with ZF set, each value of the other status flags,
and the registers, RCX included, and memory unchanged. -/
theorem bodyBsrZero {e : Executable} (placed : BodyAt e) (s : MachineData)
    (zero : s.regs.rdx = 0) (post : MachineState → Prop) :
    step1 e ⟨s, 0x400269⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with status := { status with zf := true } }, 0x40026d⟩ := by
  rw [bsrStep placed]
  simp only [zero, ↓reduceIte, decide_true]

/-- The address and the target label of a jump row (`jcc` or a relative `jmp` to a label), or `none`. -/
def branchLabel? : Int64 × Kraken.Sized Directive → Option (Int64 × Label)
  | (pc, ⟨.instr (.regular _ _ (.jcc _ name)), _⟩) => some (pc, name)
  | (pc, ⟨.instr (.regular _ _ (.jmp (.rel (.sub (.label name) .after_current_instruction)))), _⟩) =>
    some (pc, name)
  | _ => none

/-- The 15 jump rows of the body and the addresses their labels resolve to through `bodyLabels`. -/
theorem bodyBranchTargets :
    bodyCode.filterMap (fun row => (branchLabel? row).bind fun (pc, name) =>
      (bodyLabels.lookup name).map (pc, ·)) =
      [ (0x400136, 0x40016e), (0x400153, 0x4002df), (0x400165, 0x40017a), (0x400169, 0x4001f0)
      , (0x400175, 0x400275), (0x4001db, 0x400190), (0x4001e0, 0x400292), (0x4001fb, 0x4001f0)
      , (0x400215, 0x4002a6), (0x400226, 0x4002df), (0x400238, 0x4002d7), (0x40025a, 0x400230)
      , (0x4002aa, 0x4002c2), (0x4002bd, 0x40021b), (0x4002d2, 0x40021b) ] := by
  decide +kernel

/-- The address and the target of a call row with a numeric displacement: `pc + size + displacement`. -/
def callTarget? : Int64 × Kraken.Sized Directive → Option (Int64 × Int64)
  | (pc, ⟨.instr (.regular _ _ (.call (.rel (.int64 rel)))), size⟩) =>
    some (pc, pc + .ofNat size + rel)
  | _ => none

/-- The six call rows of the body and their targets. -/
theorem bodyCallTargets :
    bodyCode.filterMap callTarget? =
      [ (0x40014b, 0x400520), (0x40021e, 0x400590), (0x4002b8, 0x401fc0)
      , (0x4002cd, 0x4006e0), (0x4002da, 0x4006b9), (0x4002df, 0x4006d0) ] := by
  decide +kernel

end StackOffsetsX64.Body
