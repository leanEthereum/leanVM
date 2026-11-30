module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layers_5895b2a7
public meta import X86.Code.F.Layers_5895b2a7
public meta import X86.Sym

/-!
# `AdditiveNttF64::layers`: the walks

Cuts at the pair loops' heads (55, 72), the butterfly loops' heads (133, 146) and the exit's join (183). Region 0 is
the stack: 168 bytes from the callees' return slot up to the return address's end, RSP at 8 in the body.
-/

namespace X86.Pilot.Lay

open X86.Sym X86.Code.F.Layers_5895b2a7

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [55, 72, 133, 146, 183]

def S0 : SState := (init [168, 16] [(.rsp, .ptr 0 160)]).withAlias (.reg .rsi) 1 0
def S32 : SState := (init [168, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
def S55 : SState := init [168] [(.rsp, .ptr 0 8)]
def S72 : SState := (init [168, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
/-- The pushed entry at `r12 + 24 len`. -/
def pushS : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64
  (.load 0 8 8) (.lit 2))) (.lit 8))
def S86 : SState := (init [168, 24] [(.rsp, .ptr 0 8)]).withAlias pushS 1 0
def S133 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Runs `j` and `j + half`'s entries. -/
def rjS : Sym := .bin .add .W64 (.reg .r14) (.bin .shl .W64 (.load 1 0 8) (.lit 4))
def rhS : Sym := .bin .add .W64 (.reg .r14) (.bin .shl .W64 (.bin .add .W64 (.load 1 0 8) (.load 1 8 8)) (.lit 4))
def S146 : SState :=
  (((init [168, 24, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0).withAlias rjS 2 0).withAlias rhS 3 0
def S174 : SState := init [168] [(.rsp, .ptr 0 8)]
def S183 : SState := init [168] [(.rsp, .ptr 0 8)]

/-- The caller's words in the frame. -/
def wsSyms : List (Nat × Sym) := [(112, .reg .rbx), (120, .reg .r12), (128, .reg .r13), (136, .reg .r14),
  (144, .reg .r15), (152, .reg .rbp), (160, .load 0 160 8)]

def wsOk (S : SState) : Bool := wsSyms.all fun p => loadSym S.mem 0 p.1 8 == p.2

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w32 := run code jumps cuts 32 S32
sym_walk w55 := run code jumps cuts 55 S55
sym_walk w72 := run code jumps cuts 72 S72
sym_walk w86 := run code jumps cuts 86 S86
sym_walk w133 := run code jumps cuts 133 S133
sym_walk w146 := run code jumps cuts 146 S146
sym_walk w174 := run code jumps cuts 174 S174
sym_walk w183 := run code jumps cuts 183 S183

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `max(x, j)`, as the walks compute it. -/
def maxS (x j : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x j)) (.not (.cmp .eq .W64 x j))) x j
def r8S : Sym := .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rbp)) (.lit 63)
def r13S : Sym := .bin .shl .W64 (.lit 1) (.bin .add .W32 (.reg .r13) (.un .not .W32 (.un .trunc .W32 (.reg .rbp))))

theorem w55_ok : (w55.S0.reg .rsp == some (.ptr 0 8) && keeps w55.S0 [.rbx, .rcx, .rdx, .rbp, .r12, .r14] &&
    w55.S0.reg .rax == some (maxS (.reg .rcx) (.lit 0)) && w55.S0.reg .r8 == some r8S && w55.S0.reg .r13 == some r13S &&
    w55.S0.reg .rsi == some (.bin .add .W64 (.load 0 24 8) (.reg .rbp)) &&
    w55.S0.reg .rdi == some (.bin .shl .W64 (.load 0 16 8) (.reg .rbp)) && w55.S0.reg .r15 == some (.lit 0) &&
    w55.S0.mem == [] && w55.S0.regions == [168]) = true := by decide +kernel

/-- The number of chunks, as the walk computes it from `L`. -/
def ncS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.load 1 8 8) (.lit 7)) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.bin .and .W32 (.load 1 8 8) (.lit 127)) (.lit 1)) (.lit 1) (.lit 0))
/-- The pairs' end. -/
def endS : Sym := .bin .add .W64 (.load 0 72 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64
  (.load 0 8 8) (.lit 2))) (.lit 8))

theorem w72_ok : (w72.S0.reg .rsp == some (.ptr 0 8) && keeps w72.S0 [.rcx, .rdx, .r12, .r14] &&
    w72.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w72.S0.reg .r13 == some (.load 0 96 8) &&
    w72.S0.mem == [] && w72.S0.regions == [168, 16] &&
    w72.S1.reg .rsp == some (.ptr 0 8) && writesWithin w72.S1 [(0, 16, 24)] && w72.S1.regions == [168, 16] &&
    w72.S2.reg .rsp == some (.ptr 0 8) && keeps w72.S2 [.rdx, .r14] && w72.S2.reg .rcx == some ncS &&
    w72.S2.reg .r12 == some (.lit 0) && loadSym w72.S2.mem 0 48 8 == endS &&
    loadSym w72.S2.mem 0 24 8 == .load 0 72 8 && loadSym w72.S2.mem 0 16 8 == .load 1 8 8 &&
    writesWithin w72.S2 [(0, 16, 32), (0, 48, 56)] && w72.S2.regions == [168, 16] &&
    w72.S3.reg .rsp == some (.ptr 0 8) &&
    keeps w72.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r12, .r13, .r14] &&
    w72.S3.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w72.S3.mem == [] &&
    w72.S3.regions == [168, 16] &&
    w72.S4.reg .rsp == some (.ptr 0 0) && keeps w72.S4 [.rcx, .rsi, .rbp, .r12, .r13, .r14] &&
    w72.S4.reg .rdx == some (.bin .or .W64 (.bin .shr .W64 (.reg .r15) (.reg .r8)) (.reg .rdi)) &&
    w72.S4.reg .rdi == some (.load 0 104 8) && w72.S4.reg .rbx == some (.reg .r15) &&
    w72.S4.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w72.S4.mem 0 0 8 == .retAddr &&
    loadSym w72.S4.mem 0 40 8 == .reg .rsi && loadSym w72.S4.mem 0 32 8 == .reg .rdi &&
    loadSym w72.S4.mem 0 48 8 == .reg .r8 && writesWithin w72.S4 [(0, 0, 8), (0, 32, 56)] &&
    w72.S4.regions == [168, 16]) = true := by decide +kernel

theorem w86_ok : (w86.S0.reg .rsp == some (.ptr 0 8) && keeps w86.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w86.S0.reg .rax == some (maxS (.load 0 88 8) (.reg .r15)) && w86.S0.reg .rcx == some (.load 0 88 8) &&
    w86.S0.reg .rdx == some (.load 0 56 8) && w86.S0.reg .rsi == some (.load 0 40 8) &&
    w86.S0.reg .rdi == some (.load 0 32 8) && w86.S0.reg .r8 == some (.load 0 48 8) &&
    loadSym w86.S0.mem 0 80 8 == .bin .add .W64 (.load 0 8 8) (.lit 1) &&
    loadSym w86.S0.mem 0 8 8 == .bin .add .W64 (.load 0 8 8) (.lit 1) &&
    loadSym w86.S0.mem 1 16 8 == .reg .rax && loadSym w86.S0.mem 1 8 8 == .reg .r13 &&
    loadSym w86.S0.mem 1 0 8 == .reg .rbx && writesWithin w86.S0 [(0, 8, 16), (0, 80, 88), (1, 0, 24)] &&
    w86.S0.regions == [168, 24]) = true := by decide +kernel

/-- The twiddle call's leaf alone. -/
theorem w72_s4 : (w72.S4.reg .rsp == some (.ptr 0 0) && keeps w72.S4 [.rcx, .rsi, .rbp, .r12, .r13, .r14] &&
    w72.S4.reg .rdx == some (.bin .or .W64 (.bin .shr .W64 (.reg .r15) (.reg .r8)) (.reg .rdi)) &&
    w72.S4.reg .rdi == some (.load 0 104 8) && w72.S4.reg .rbx == some (.reg .r15) &&
    w72.S4.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w72.S4.mem 0 0 8 == .retAddr &&
    loadSym w72.S4.mem 0 40 8 == .reg .rsi && loadSym w72.S4.mem 0 32 8 == .reg .rdi &&
    loadSym w72.S4.mem 0 48 8 == .reg .r8 && writesWithin w72.S4 [(0, 0, 8), (0, 32, 56)] &&
    w72.S4.regions == [168, 16]) = true := by decide +kernel

/-- `lzcnt(n)`, `g`, `g << g` and `24 (g << g)`, as the entry computes them. -/
def lzS : Sym := .un .lzcnt .W64 (.reg .rdx)
def gS : Sym := .bin .xor .W64 lzS (.lit 63)
def capS : Sym := .bin .shl .W64 gS gS
def c24S : Sym := .bin .add .W64 (.bin .mul .W64 capS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 capS (.lit 8)) (.lit 2))

theorem w0_ok : (w0.S2.reg .rsp == some (.ptr 0 8) && wsOk w0.S2 && w0.S2.regions.head? == some 168 &&
    loadSym w0.S2.mem 0 56 8 == .reg .rdx && loadSym w0.S2.mem 0 64 8 == .lit 0 &&
    loadSym w0.S2.mem 0 72 8 == .lit 8 && loadSym w0.S2.mem 0 104 8 == .reg .rdi &&
    writesWithin w0.S2 [(0, 8, 160)] &&
    w0.S3.reg .rsp == some (.ptr 0 8) && wsOk w0.S3 && w0.S3.regions.head? == some 168 &&
    w0.S3.reg .rcx == some ncS && w0.S3.reg .r12 == some (.lit 0) && w0.S3.reg .r14 == some (.reg .rsi) &&
    keeps w0.S3 [.rdx] && loadSym w0.S3.mem 0 8 8 == .lit 0 && loadSym w0.S3.mem 0 16 8 == .load 1 8 8 &&
    loadSym w0.S3.mem 0 24 8 == .lit 8 && loadSym w0.S3.mem 0 48 8 == .lit 8 &&
    loadSym w0.S3.mem 0 56 8 == .reg .rdx && loadSym w0.S3.mem 0 64 8 == .lit 0 &&
    loadSym w0.S3.mem 0 72 8 == .lit 8 && loadSym w0.S3.mem 0 104 8 == .reg .rdi &&
    writesWithin w0.S3 [(0, 8, 160)] &&
    w0.S4.reg .rsp == some (.ptr 0 0) && wsOk w0.S4 && w0.S4.regions.head? == some 168 &&
    w0.S4.reg .rdi == some c24S && w0.S4.reg .rsi == some (.lit 8) && w0.S4.reg .rbx == some lzS &&
    w0.S4.reg .r13 == some gS && w0.S4.reg .r14 == some (.reg .rsi) && w0.S4.reg .r15 == some capS &&
    loadSym w0.S4.mem 0 16 8 == .reg .r8 && loadSym w0.S4.mem 0 24 8 == .reg .rcx &&
    loadSym w0.S4.mem 0 56 8 == .reg .rdx && loadSym w0.S4.mem 0 104 8 == .reg .rdi &&
    writesWithin w0.S4 [(0, 0, 160)]) = true := by decide +kernel

theorem w32_ok : (w32.S1.reg .rsp == some (.ptr 0 8) && keeps w32.S1 [.r13, .r14, .r15] &&
    w32.S1.reg .rcx == some (.bin .shr .W64 (.lit 9223372036854775808) (.reg .rbx)) &&
    w32.S1.reg .rdx == some (.load 0 56 8) && w32.S1.reg .rbp == some (.lit 0) && w32.S1.reg .r12 == some (.reg .rax) &&
    loadSym w32.S1.mem 0 88 8 == .bin .shr .W64 (.lit 9223372036854775808) (.reg .rbx) &&
    loadSym w32.S1.mem 0 96 8 == .reg .r13 && loadSym w32.S1.mem 0 8 8 == .lit 0 &&
    loadSym w32.S1.mem 0 80 8 == .lit 0 && loadSym w32.S1.mem 0 72 8 == .reg .rax &&
    loadSym w32.S1.mem 0 64 8 == .reg .r15 && writesWithin w32.S1 [(0, 8, 16), (0, 64, 104)] &&
    w32.S1.regions == [168, 16]) = true := by decide +kernel

/-- `min(r12 + 128, L)`, the chunk's end. -/
def eS : Sym := .ite (.cmp .ult .W64 (.bin .add .W64 (.reg .r12) (.lit 128)) (.load 0 16 8))
  (.bin .add .W64 (.reg .r12) (.lit 128)) (.load 0 16 8)

theorem w133_ok : (w133.S0.reg .rsp == some (.ptr 0 8) && keeps w133.S0 [.rdx, .r14] &&
    w133.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) &&
    w133.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 128)) &&
    writesWithin w133.S0 [(0, 32, 48)] && w133.S0.regions == [168] &&
    w133.S1.reg .rsp == some (.ptr 0 8) && keeps w133.S1 [.rdx, .r12, .r14] &&
    w133.S1.reg .r13 == some (.load 0 24 8) && w133.S1.reg .r15 == some eS &&
    w133.S1.reg .rbp == some (.bin .sub .W64 eS (.reg .r12)) &&
    w133.S1.reg .rbx == some (.bin .mul .W64 (.reg .r12) (.lit 8)) &&
    loadSym w133.S1.mem 0 32 8 == .bin .add .W64 (.reg .r12) (.lit 128) && loadSym w133.S1.mem 0 40 8 == .reg .rcx &&
    writesWithin w133.S1 [(0, 32, 48)] && w133.S1.regions == [168]) = true := by decide +kernel

theorem w146_ok : (w146.S6.reg .rsp == some (.ptr 0 0) && keeps w146.S6 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w146.S6.reg .rdi == some (.bin .add .W64 (.reg .rbx) (.load 2 0 8)) &&
    w146.S6.reg .rdx == some (.bin .add .W64 (.reg .rbx) (.load 3 0 8)) && w146.S6.reg .rsi == some (.reg .rbp) &&
    w146.S6.reg .rcx == some (.reg .rbp) && w146.S6.reg .r8 == some (.load 1 16 8) &&
    loadSym w146.S6.mem 0 0 8 == .retAddr && writesWithin w146.S6 [(0, 0, 8)] &&
    w146.S6.regions == [168, 24, 16, 16]) = true := by decide +kernel

theorem w174_ok : (w174.S0.reg .rsp == some (.ptr 0 8) && keeps w174.S0 [.rbx, .rbp, .r12, .r14, .r15] &&
    w174.S0.reg .rdx == some (.load 0 56 8) && w174.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w174.S0.mem == [] && w174.S0.regions == [168] &&
    w174.S1.reg .rsp == some (.ptr 0 8) && keeps w174.S1 [.r14] && w174.S1.reg .rdx == some (.load 0 56 8) &&
    w174.S1.reg .rcx == some (.bin .sub .W64 (.load 0 40 8) (.lit 1)) && w174.S1.reg .r12 == some (.load 0 32 8) &&
    w174.S1.mem == [] && w174.S1.regions == [168]) = true := by decide +kernel

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 112), (.r12, 120), (.r13, 128), (.r14, 136), (.r15, 144), (.rbp, 152)]

theorem w183_ok : (w183.S0.reg .rsp == some (.ptr 0 168) && popsOk w183.S0 0 pops && w183.S0.mem == [] &&
    w183.S0.regions == [168] &&
    w183.S1.reg .rsp == some (.ptr 0 160) && popsOk w183.S1 0 pops && w183.S1.reg .rdi == some (.load 0 72 8) &&
    w183.S1.mem == [] && w183.S1.regions == [168]) = true := by decide +kernel

end

end X86.Pilot.Lay
