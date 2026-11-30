module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_alloc_be46df7b
public meta import X86.Code.F.Execute_alloc_be46df7b
public meta import X86.Sym

/-!
# `cpu::execute::alloc`: the walks

`alloc(m, g, next_free, fp, ptr, size)` (RDI, RSI, RDX, ECX, R8D, R9D). Region 0 is the frame, 120 bytes up to the
return address's end (five pushes and 64 bytes). `w0`: `fault`'s call when `fp + ptr` passes `MAX_CELLS`, or when
`*next_free + size` does; else 28. `w28` writes the new `next_free` (region 1) and calls `GPow::extend(g, nf)` unless
`nf` is below the powers' length (region 2, the `GPow` at RSI), both to 37. `w37`: `GPow::note(g, base)`. `w41`:
`Mem::grow(m, nf - 1)` when `base < nf` and `nf - 1` is not below `used` (region 2, the `Mem` at RBX), else 53 with
the powers' pointer in RAX, or `ud2` when the powers stop at `base`. `w49`: back from `grow`, the same check. `w53`
reads `g^base` at `RAX + 8 R12` (region 1, an alias) and jumps to `put(m, fp + ptr, (g^base, 0))`. `w21`: the exit
after `fault`.
-/

namespace X86.Pilot.AHxAlWalks

open X86.Sym X86.Code.F.Execute_alloc_be46df7b

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdx`. -/
def S0 : SState := (init [120, 4] [(.rsp, .ptr 0 112)]).withAlias (.reg .rdx) 1 0
/-- Walk `w21` from directive 21, `addq $64, %rsp`. -/
def S21 : SState := init [120] [(.rsp, .ptr 0 8)]
/-- Walk `w28` from directive 28, `.LExecute_alloc_be46df7b_2:`; regions 1 at `.reg .rdx`, 2 at `.reg .rsi`. -/
def S28 : SState := ((init [120, 4, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdx) 1 0).withAlias (.reg .rsi) 2 0
/-- Walk `w37` from directive 37, `.LExecute_alloc_be46df7b_4:`. -/
def S37 : SState := init [120] [(.rsp, .ptr 0 8)]
/-- Walk `w41` from directive 41, `cmpl %r13d, %r12d`; regions 1 at `.reg .r15`, 2 at `.reg .rbx`. -/
def S41 : SState := ((init [120, 24, 136] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.reg .rbx) 2 0
/-- Walk `w49` from directive 49, `.LExecute_alloc_be46df7b_7:`; regions 1 at `.reg .r15`. -/
def S49 : SState := (init [120, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
/-- Walk `w53` from directive 53, `movq (%rax,%r12,8), %rdx`; regions 1 at `.bin .add .W64 (.reg .rax) (.bin .mul
.W64 (.reg .r12) (.lit 8))`. -/
def S53 : SState := (init [120, 8] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg
    .r12) (.lit 8))) 1 0

sym_walk w0 := run code jumps [28, 37, 53] 0 S0
sym_walk w21 := run code jumps [28, 37, 53] 21 S21
sym_walk w28 := run code jumps [28, 37, 53] 28 S28
sym_walk w37 := run code jumps [28, 37, 53] 37 S37
sym_walk w41 := run code jumps [28, 37, 53] 41 S41
sym_walk w49 := run code jumps [28, 37, 53] 49 S49
sym_walk w53 := run code jumps [28, 37, 53] 53 S53

theorem w0_ok : (keeps w0.S0 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S0.reg .rax == some (.un .trunc .W32 (.reg .rcx)) && w0.S0.reg .rdi == some (.ptr 0 16) &&
    w0.S0.reg .rsp == some (.ptr 0 0) &&
    w0.S0.reg .r14 == some (.bin .add .W64 (.un .trunc .W32 (.reg .rcx)) (.un .trunc .W32 (.reg .r8))) &&
    loadSym w0.S0.mem 0 0 8 == .retAddr && loadSym w0.S0.mem 0 16 4 == .lit 6 &&
    loadSym w0.S0.mem 0 72 8 == .reg .rbx && loadSym w0.S0.mem 0 80 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 88 8 == .reg .r13 && loadSym w0.S0.mem 0 96 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 104 8 == .reg .r15 && writesWithin w0.S0 [(0, 0, 8), (0, 16, 20), (0, 72, 112)] &&
    w0.S0.regions == [120, 4] && keeps w0.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w0.S1.reg .rax == some (.un .trunc .W32 (.reg .rcx)) && w0.S1.reg .rsp == some (.ptr 0 8) &&
    w0.S1.reg .r12 == some (.load 1 0 4) &&
    w0.S1.reg .r13 == some (.bin .add .W64 (.load 1 0 4) (.un .trunc .W32 (.reg .r9))) &&
    w0.S1.reg .r14 == some (.bin .add .W64 (.un .trunc .W32 (.reg .rcx)) (.un .trunc .W32 (.reg .r8))) &&
    loadSym w0.S1.mem 0 72 8 == .reg .rbx && loadSym w0.S1.mem 0 80 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 88 8 == .reg .r13 && loadSym w0.S1.mem 0 96 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 104 8 == .reg .r15 && writesWithin w0.S1 [(0, 72, 112)] && w0.S1.regions == [120, 4] &&
    keeps w0.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w0.S2.reg .rax == some (.un .trunc .W32 (.reg .rcx)) && w0.S2.reg .rdi == some (.ptr 0 16) &&
    w0.S2.reg .rsp == some (.ptr 0 0) && w0.S2.reg .r12 == some (.load 1 0 4) &&
    w0.S2.reg .r13 == some (.bin .add .W64 (.load 1 0 4) (.un .trunc .W32 (.reg .r9))) &&
    w0.S2.reg .r14 == some (.bin .add .W64 (.un .trunc .W32 (.reg .rcx)) (.un .trunc .W32 (.reg .r8))) &&
    loadSym w0.S2.mem 0 0 8 == .retAddr && loadSym w0.S2.mem 0 16 4 == .lit 6 &&
    loadSym w0.S2.mem 0 72 8 == .reg .rbx && loadSym w0.S2.mem 0 80 8 == .reg .r12 &&
    loadSym w0.S2.mem 0 88 8 == .reg .r13 && loadSym w0.S2.mem 0 96 8 == .reg .r14 &&
    loadSym w0.S2.mem 0 104 8 == .reg .r15 && writesWithin w0.S2 [(0, 0, 8), (0, 16, 20), (0, 72, 112)] &&
    w0.S2.regions == [120, 4]) = true := by
  decide +kernel

theorem w21_ok : (keeps w21.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w21.S0.reg .rbx == some (.load 0 72 8) && w21.S0.reg .rsp == some (.ptr 0 120) &&
    w21.S0.reg .r12 == some (.load 0 80 8) && w21.S0.reg .r13 == some (.load 0 88 8) &&
    w21.S0.reg .r14 == some (.load 0 96 8) && w21.S0.reg .r15 == some (.load 0 104 8) && w21.S0.mem == [] &&
    w21.S0.regions == [120]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w28.S0.reg .rbx == some (.reg .rdi) && w28.S0.reg .rsp == some (.ptr 0 8) &&
    w28.S0.reg .r15 == some (.reg .rsi) && loadSym w28.S0.mem 1 0 4 == .un .trunc .W32 (.reg .r13) &&
    writesWithin w28.S0 [(1, 0, 4)] && w28.S0.regions == [120, 4, 24] &&
    keeps w28.S1 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w28.S1.reg .rbx == some (.reg .rdi) && w28.S1.reg .rsi == some (.reg .r13) &&
    w28.S1.reg .rdi == some (.reg .rsi) && w28.S1.reg .rsp == some (.ptr 0 0) &&
    w28.S1.reg .r15 == some (.reg .rsi) && loadSym w28.S1.mem 0 0 8 == .retAddr &&
    loadSym w28.S1.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w28.S1 [(0, 0, 8), (1, 0, 4)] &&
    w28.S1.regions == [120, 4, 24]) = true := by
  decide +kernel

theorem w37_ok : (csOk w37.S0 && keeps w37.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w37.S0.reg .rsi == some (.reg .r12) && w37.S0.reg .rdi == some (.reg .r15) &&
    w37.S0.reg .rsp == some (.ptr 0 0) && loadSym w37.S0.mem 0 0 8 == .retAddr && writesWithin w37.S0 [(0, 0, 8)] &&
    w37.S0.regions == [120]) = true := by
  decide +kernel

theorem w41_ok : (csOk w41.S0 && keeps w41.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w41.S0.reg .rsp == some (.ptr 0 8) && w41.S0.mem == [] && w41.S0.regions == [120, 24, 136] && csOk w41.S1 &&
    keeps w41.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w41.S1.reg .rax == some (.load 1 8 8) &&
    w41.S1.reg .rsp == some (.ptr 0 8) && w41.S1.mem == [] && w41.S1.regions == [120, 24, 136] &&
    keeps w41.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w41.S2.reg .rsp == some (.ptr 0 8) && w41.S2.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w41.S2.mem == [] && w41.S2.regions == [120, 24, 136] &&
    keeps w41.S3 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w41.S3.reg .rax == some (.load 1 8 8) && w41.S3.reg .rsp == some (.ptr 0 8) &&
    w41.S3.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) && w41.S3.mem == [] &&
    w41.S3.regions == [120, 24, 136] &&
    keeps w41.S4 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w41.S4.reg .rsi == some (.bin .sub .W64 (.reg .r13) (.lit 1)) && w41.S4.reg .rdi == some (.reg .rbx) &&
    w41.S4.reg .rsp == some (.ptr 0 0) && w41.S4.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    loadSym w41.S4.mem 0 0 8 == .retAddr && writesWithin w41.S4 [(0, 0, 8)] &&
    w41.S4.regions == [120, 24, 136]) = true := by
  decide +kernel

theorem w49_ok : (csOk w49.S0 && keeps w49.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w49.S0.reg .rsp == some (.ptr 0 8) && w49.S0.mem == [] && w49.S0.regions == [120, 24] && csOk w49.S1 &&
    keeps w49.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w49.S1.reg .rax == some (.load 1 8 8) &&
    w49.S1.reg .rsp == some (.ptr 0 8) && w49.S1.mem == [] && w49.S1.regions == [120, 24]) = true := by
  decide +kernel

theorem w53_ok : (keeps w53.S0 [.rax, .rbp, .r8, .r9, .r10, .r11] && w53.S0.reg .rbx == some (.load 0 72 8) &&
    w53.S0.reg .rcx == some (.lit 0) && w53.S0.reg .rdx == some (.load 1 0 8) &&
    w53.S0.reg .rsi == some (.un .trunc .W32 (.reg .r14)) && w53.S0.reg .rdi == some (.reg .rbx) &&
    w53.S0.reg .rsp == some (.ptr 0 112) && w53.S0.reg .r12 == some (.load 0 80 8) &&
    w53.S0.reg .r13 == some (.load 0 88 8) && w53.S0.reg .r14 == some (.load 0 96 8) &&
    w53.S0.reg .r15 == some (.load 0 104 8) && w53.S0.mem == [] && w53.S0.regions == [120, 8]) = true := by
  decide +kernel


/-- The pops at the exits: the caller's words in region 0. -/
def pops : List (Reg64 × Nat) := [(.rbx, 72), (.r12, 80), (.r13, 88), (.r14, 96), (.r15, 104)]

theorem w21_ex : (w21.S0.reg .rsp == some (.ptr 0 120) && popsOk w21.S0 0 pops &&
    w21.S0.reg .rax == some (.reg .rax) && writesWithin w21.S0 [] && w21.S0.regions == [120]) = true := by
  decide +kernel

theorem w53_ex : (w53.S0.reg .rsp == some (.ptr 0 112) && popsOk w53.S0 0 pops &&
    w53.S0.reg .rdi == some (.reg .rbx) && w53.S0.reg .rsi == some (.un .trunc .W32 (.reg .r14)) &&
    w53.S0.reg .rdx == some (.load 1 0 8) && w53.S0.reg .rcx == some (.lit 0) && writesWithin w53.S0 [] &&
    w53.S0.regions == [120, 8]) = true := by
  decide +kernel


/-! `fault`'s call leaves: the tag 6 at 16, the pushes. -/

theorem w0_f0 : (w0.S0.reg .rdi == some (.ptr 0 16) && w0.S0.reg .rsp == some (.ptr 0 0) &&
    w0.S0.reg .rbp == some (.reg .rbp) && loadSym w0.S0.mem 0 16 4 == .lit 6 && loadSym w0.S0.mem 0 72 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 80 8 == .reg .r12 && loadSym w0.S0.mem 0 88 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 96 8 == .reg .r14 && loadSym w0.S0.mem 0 104 8 == .reg .r15 &&
    writesWithin w0.S0 [(0, 0, 8), (0, 16, 20), (0, 72, 112)] && w0.S0.regions == [120, 4]) = true := by
  decide +kernel

theorem w0_f2 : (w0.S2.reg .rdi == some (.ptr 0 16) && w0.S2.reg .rsp == some (.ptr 0 0) &&
    w0.S2.reg .rbp == some (.reg .rbp) && loadSym w0.S2.mem 0 16 4 == .lit 6 && loadSym w0.S2.mem 0 72 8 == .reg .rbx &&
    loadSym w0.S2.mem 0 80 8 == .reg .r12 && loadSym w0.S2.mem 0 88 8 == .reg .r13 &&
    loadSym w0.S2.mem 0 96 8 == .reg .r14 && loadSym w0.S2.mem 0 104 8 == .reg .r15 &&
    writesWithin w0.S2 [(0, 0, 8), (0, 16, 20), (0, 72, 112)] && w0.S2.regions == [120, 4]) = true := by
  decide +kernel

/-- The cell `fp + ptr` and the new `next_free`. -/
def clS : Sym := .bin .add .W64 (.un .trunc .W32 (.reg .rcx)) (.un .trunc .W32 (.reg .r8))
def nfS : Sym := .bin .add .W64 (.load 1 0 4) (.un .trunc .W32 (.reg .r9))

theorem w0_g : (keeps w0.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r15] && w0.S1.reg .rsp == some (.ptr 0 8) &&
    w0.S1.reg .r12 == some (.load 1 0 4) && w0.S1.reg .r13 == some nfS && w0.S1.reg .r14 == some clS &&
    loadSym w0.S1.mem 0 72 8 == .reg .rbx && loadSym w0.S1.mem 0 80 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 88 8 == .reg .r13 && loadSym w0.S1.mem 0 96 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 104 8 == .reg .r15 && writesWithin w0.S1 [(0, 72, 112)] &&
    w0.S1.regions == [120, 4]) = true := by
  decide +kernel


/-- `nf - 1`. -/
def nf1S : Sym := .bin .sub .W64 (.reg .r13) (.lit 1)

theorem w41_a : (w41.S1.reg .rax == some (.load 1 8 8) && w41.S1.reg .rsp == some (.ptr 0 8) && csOk w41.S1 &&
    writesWithin w41.S1 [] && w41.S1.regions == [120, 24, 136] && w41.S3.reg .rax == some (.load 1 8 8) &&
    w41.S3.reg .rsp == some (.ptr 0 8) && keeps w41.S3 [.rbx, .rbp, .r12, .r14, .r15] && writesWithin w41.S3 [] &&
    w41.S3.regions == [120, 24, 136] && keeps w41.S4 [.rbx, .rbp, .r12, .r14, .r15] && w41.S4.reg .rsi == some nf1S &&
    w41.S4.reg .rdi == some (.reg .rbx) && w41.S4.reg .rsp == some (.ptr 0 0) && writesWithin w41.S4 [(0, 0, 8)] &&
    w41.S4.regions == [120, 24, 136]) = true := by
  decide +kernel

theorem w49_a : (w49.S1.reg .rax == some (.load 1 8 8) && w49.S1.reg .rsp == some (.ptr 0 8) && csOk w49.S1 &&
    writesWithin w49.S1 [] && w49.S1.regions == [120, 24]) = true := by
  decide +kernel

end

end X86.Pilot.AHxAlWalks
