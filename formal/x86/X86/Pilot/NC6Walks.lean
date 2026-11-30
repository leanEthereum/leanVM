module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_2f8a699f
public meta import X86.Code.F.New_call_2f8a699f
public meta import X86.Sym

/-!
# `New_call_6`, the pool task of `table::write_pairs`: the walks

Cuts at the slot store (35), the block head (51) and the row head (77). Region 0 is the stack: 312 bytes up to the
return address's end (`B`, 304 below the entry's RSP), RSP at its offset in each walk. Walks: the entry (`w0`), the
slot store (`w35`), the block head to `block` (`w51`), back from it (`w60`), the row head to `pair_values` (`w77`:
the view (2), the captures (3), `eq[i]` (4) through the fold closure (1)), back from it (`w118`).
-/

namespace X86.Pilot.NC6Walks

open X86.Sym X86.Code.F.New_call_2f8a699f

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [312, 40] [(.rsp, .ptr 0 304)]).withAlias (.reg .rdi) 1 0
/-- Walk `w35` from directive 35, `.LNew_call_2f8a699f_10:`; regions 1 at `.bin .add .W64 (.reg .r15) (.bin .shl .W64
(.reg .r14) (.lit 6))`. -/
def S35 : SState := (init [312, 64] [(.r12, .ptr 0 56), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r15) (.bin
    .shl .W64 (.reg .r14) (.lit 6))) 1 0
/-- Walk `w51` from directive 51, `.LNew_call_2f8a699f_2:`; regions 1 at `.reg .r13`, 2 at `.reg .rbp`. -/
def S51 : SState := ((init [312, 8, 8] [(.r12, .ptr 0 56), (.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0).withAlias
    (.reg .rbp) 2 0
/-- Walk `w60` from directive 60, `movq 16(%rsp), %r10`. -/
def S60 : SState := init [312] [(.r12, .ptr 0 56), (.rsp, .ptr 0 8)]
/-- Walk `w77` from directive 77, `.LNew_call_2f8a699f_4:`; regions 1 at `.load 0 136 8`, 2 at `.load 1 0 8`, 3 at `.load
1 8 8`, 4 at `.bin .add .W64 (.load 3 16 8) (.reg .r13)` -8. -/
def S77 : SState := ((((init [312, 16, 32, 32, 16] [(.rsp, .ptr 0 8)]).withAlias (.load 0 136 8) 1 0).withAlias (.load
    1 0 8) 2 0).withAlias (.load 1 8 8) 3 0).withAlias (.bin .add .W64 (.load 3 16 8) (.reg .r13)) 4 8
/-- Walk `w118` from directive 118, `movq %rbp, %r11`. -/
def S118 : SState := init [312] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [35, 51, 77] 0 S0
sym_walk w35 := run code jumps [35, 51, 77] 35 S35
sym_walk w51 := run code jumps [35, 51, 77] 51 S51
sym_walk w60 := run code jumps [35, 51, 77] 60 S60
sym_walk w77 := run code jumps [35, 51, 77] 77 S77
sym_walk w118 := run code jumps [35, 51, 77] 118 S118

/-- The rows' pointer and length `pair_values` takes: `ptr + 16 w i`, `min(w, len - w i)`. -/
def r8S : Sym := .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rcx)) (.lit 4))
def subS : Sym := .bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .rcx))
def r9S : Sym := .ite (.cmp .ult .W64 (.load 2 8 8) subS) (.load 2 8 8) subS

def pops : List (Reg64 × Nat) := [(.rbx, 256), (.r12, 264), (.r13, 272), (.r14, 280), (.r15, 288), (.rbp, 296)]

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 312) && loadSym w0.S0.mem 0 256 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 264 8 == .reg .r12 && loadSym w0.S0.mem 0 272 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 280 8 == .reg .r14 && loadSym w0.S0.mem 0 288 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 296 8 == .reg .rbp && writesWithin w0.S0 [(0, 256, 304)] && w0.S0.regions == [312, 40] &&
    keeps w0.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w0.S1.reg .rax == some (.load 1 24 8) &&
    w0.S1.reg .rbx == some (.reg .rdx) && w0.S1.reg .rbp == some (.load 1 16 8) &&
    w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .r12 == some (.ptr 0 56) &&
    w0.S1.reg .r13 == some (.load 1 8 8) && w0.S1.reg .r14 == some (.reg .rsi) &&
    w0.S1.reg .r15 == some (.load 1 32 8) && loadSym w0.S1.mem 0 96 8 == .load 1 16 8 &&
    loadSym w0.S1.mem 0 104 8 == .load 1 8 8 && loadSym w0.S1.mem 0 112 8 == .load 1 32 8 &&
    loadSym w0.S1.mem 0 120 8 == .reg .rdx && loadSym w0.S1.mem 0 136 8 == .load 1 24 8 &&
    loadSym w0.S1.mem 0 256 8 == .reg .rbx && loadSym w0.S1.mem 0 264 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 272 8 == .reg .r13 && loadSym w0.S1.mem 0 280 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 288 8 == .reg .r15 && loadSym w0.S1.mem 0 296 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 96, 128), (0, 136, 144), (0, 256, 304)] && w0.S1.regions == [312, 40]) = true := by
  decide +kernel

theorem w35_ok : (keeps w35.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w35.S0.reg .rax == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w35.S0.reg .rbx == some (.load 0 256 8) &&
    w35.S0.reg .rbp == some (.load 0 296 8) && w35.S0.reg .rsp == some (.ptr 0 312) &&
    w35.S0.reg .r12 == some (.load 0 264 8) && w35.S0.reg .r13 == some (.load 0 272 8) &&
    w35.S0.reg .r14 == some (.load 0 280 8) && w35.S0.reg .r15 == some (.load 0 288 8) &&
    loadSym w35.S0.mem 1 24 8 == .load 0 48 8 && loadSym w35.S0.mem 1 16 8 == .load 0 40 8 &&
    loadSym w35.S0.mem 1 8 8 == .reg .r11 && loadSym w35.S0.mem 1 0 8 == .reg .r10 &&
    loadSym w35.S0.mem 1 56 8 == .load 0 80 8 && loadSym w35.S0.mem 1 48 8 == .load 0 72 8 &&
    loadSym w35.S0.mem 1 40 8 == .reg .rdi && loadSym w35.S0.mem 1 32 8 == .reg .r8 &&
    loadSym w35.S0.mem 0 240 8 == .load 0 80 8 && loadSym w35.S0.mem 0 232 8 == .load 0 72 8 &&
    loadSym w35.S0.mem 0 224 8 == .reg .rdi && loadSym w35.S0.mem 0 216 8 == .reg .r8 &&
    loadSym w35.S0.mem 0 208 8 == .load 0 48 8 && loadSym w35.S0.mem 0 200 8 == .load 0 40 8 &&
    loadSym w35.S0.mem 0 192 8 == .reg .r11 && loadSym w35.S0.mem 0 184 8 == .reg .r10 &&
    loadSym w35.S0.mem 0 64 8 == .reg .rdi && loadSym w35.S0.mem 0 56 8 == .reg .r8 &&
    loadSym w35.S0.mem 0 32 8 == .reg .r11 && loadSym w35.S0.mem 0 24 8 == .reg .r10 &&
    writesWithin w35.S0 [(0, 24, 40), (0, 56, 72), (0, 184, 248), (1, 0, 64)] && w35.S0.regions == [312, 64] &&
    keeps w35.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w35.S1.reg .rax == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w35.S1.reg .rsp == some (.ptr 0 8) &&
    w35.S1.reg .r12 == some (.ptr 0 56) && w35.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    loadSym w35.S1.mem 1 24 8 == .load 0 48 8 && loadSym w35.S1.mem 1 16 8 == .load 0 40 8 &&
    loadSym w35.S1.mem 1 8 8 == .reg .r11 && loadSym w35.S1.mem 1 0 8 == .reg .r10 &&
    loadSym w35.S1.mem 1 56 8 == .load 0 80 8 && loadSym w35.S1.mem 1 48 8 == .load 0 72 8 &&
    loadSym w35.S1.mem 1 40 8 == .reg .rdi && loadSym w35.S1.mem 1 32 8 == .reg .r8 &&
    loadSym w35.S1.mem 0 240 8 == .load 0 80 8 && loadSym w35.S1.mem 0 232 8 == .load 0 72 8 &&
    loadSym w35.S1.mem 0 224 8 == .reg .rdi && loadSym w35.S1.mem 0 216 8 == .reg .r8 &&
    loadSym w35.S1.mem 0 208 8 == .load 0 48 8 && loadSym w35.S1.mem 0 200 8 == .load 0 40 8 &&
    loadSym w35.S1.mem 0 192 8 == .reg .r11 && loadSym w35.S1.mem 0 184 8 == .reg .r10 &&
    loadSym w35.S1.mem 0 64 8 == .reg .rdi && loadSym w35.S1.mem 0 56 8 == .reg .r8 &&
    loadSym w35.S1.mem 0 32 8 == .reg .r11 && loadSym w35.S1.mem 0 24 8 == .reg .r10 &&
    writesWithin w35.S1 [(0, 24, 40), (0, 56, 72), (0, 184, 248), (1, 0, 64)] &&
    w35.S1.regions == [312, 64]) = true := by
  decide +kernel

theorem w51_ok : (keeps w51.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w51.S0.reg .rdx == some (.load 2 0 8) && w51.S0.reg .rsi == some (.load 1 0 8) &&
    w51.S0.reg .rdi == some (.reg .r14) && w51.S0.reg .rsp == some (.ptr 0 0) &&
    w51.S0.reg .r12 == some (.ptr 0 56) && loadSym w51.S0.mem 0 0 8 == .retAddr &&
    loadSym w51.S0.mem 0 80 8 == .lit 0 && loadSym w51.S0.mem 0 72 8 == .lit 0 &&
    loadSym w51.S0.mem 0 64 8 == .lit 0 && loadSym w51.S0.mem 0 56 8 == .lit 0 &&
    loadSym w51.S0.mem 0 48 8 == .lit 0 && loadSym w51.S0.mem 0 40 8 == .lit 0 &&
    loadSym w51.S0.mem 0 32 8 == .lit 0 && loadSym w51.S0.mem 0 24 8 == .lit 0 &&
    writesWithin w51.S0 [(0, 0, 8), (0, 24, 88)] && w51.S0.regions == [312, 8, 8]) = true := by
  decide +kernel

theorem w60_ok : (keeps w60.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r13, .r14, .r15] &&
    w60.S0.reg .rdi == some (.load 0 64 8) && w60.S0.reg .rsp == some (.ptr 0 8) &&
    w60.S0.reg .r8 == some (.load 0 56 8) && w60.S0.reg .r10 == some (.load 0 24 8) &&
    w60.S0.reg .r11 == some (.load 0 32 8) && w60.S0.reg .r12 == some (.ptr 0 56) &&
    loadSym w60.S0.mem 0 144 8 == .reg .rdx && writesWithin w60.S0 [(0, 144, 152)] && w60.S0.regions == [312] &&
    keeps w60.S1 [.rax, .rdx, .rsi, .rbp, .r9] && w60.S1.reg .rbx == some (.load 0 80 8) &&
    w60.S1.reg .rcx == some (.reg .rax) && w60.S1.reg .rdi == some (.load 0 64 8) &&
    w60.S1.reg .rsp == some (.ptr 0 8) && w60.S1.reg .r8 == some (.load 0 56 8) &&
    w60.S1.reg .r10 == some (.load 0 24 8) && w60.S1.reg .r11 == some (.load 0 32 8) &&
    w60.S1.reg .r12 == some (.load 0 40 8) &&
    w60.S1.reg .r13 == some (.bin .or .W64 (.bin .shl .W64 (.reg .rax) (.lit 4)) (.lit 8)) &&
    w60.S1.reg .r14 == some (.load 0 48 8) && w60.S1.reg .r15 == some (.load 0 72 8) &&
    loadSym w60.S1.mem 0 128 8 == .reg .r14 && loadSym w60.S1.mem 0 144 8 == .reg .rdx &&
    writesWithin w60.S1 [(0, 128, 136), (0, 144, 152)] && w60.S1.regions == [312]) = true := by
  decide +kernel

theorem w77_ok : (csOk w77.S0 && keeps w77.S0 [.rcx, .rdx, .rdi, .r10, .r11] &&
    w77.S0.reg .rax == some (.load 1 8 8) && w77.S0.reg .rsi == some (.load 0 136 8) &&
    w77.S0.reg .rsp == some (.ptr 0 8) && w77.S0.reg .r8 == some (.lit 8) && w77.S0.reg .r9 == some (.lit 0) &&
    loadSym w77.S0.mem 0 176 8 == .reg .r8 && writesWithin w77.S0 [(0, 176, 184)] &&
    w77.S0.regions == [312, 16, 32, 32, 16] && keeps w77.S1 [.rcx, .r10, .r11] &&
    w77.S1.reg .rax == some (.load 3 16 8) && w77.S1.reg .rbx == some (.reg .r10) &&
    w77.S1.reg .rdx == some (.load 3 8 8) && w77.S1.reg .rsi == some (.load 3 0 8) &&
    w77.S1.reg .rdi == some (.ptr 0 184) && w77.S1.reg .rbp == some (.reg .r11) &&
    w77.S1.reg .rsp == some (.ptr 0 0) && w77.S1.reg .r8 == some (.lit 8) && w77.S1.reg .r9 == some (.lit 0) &&
    w77.S1.reg .r12 == some (.reg .r13) && w77.S1.reg .r13 == some (.reg .r14) &&
    w77.S1.reg .r14 == some (.reg .r15) && w77.S1.reg .r15 == some (.reg .rbx) &&
    loadSym w77.S1.mem 0 0 8 == .retAddr && loadSym w77.S1.mem 0 160 8 == .reg .rdi &&
    loadSym w77.S1.mem 0 168 8 == .reg .r12 && loadSym w77.S1.mem 0 16 8 == .load 4 8 8 &&
    loadSym w77.S1.mem 0 8 8 == .load 4 0 8 && loadSym w77.S1.mem 0 152 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w77.S1.mem 0 176 8 == .reg .r8 && writesWithin w77.S1 [(0, 0, 24), (0, 152, 184)] &&
    w77.S1.regions == [312, 16, 32, 32, 16] && csOk w77.S2 && keeps w77.S2 [.rcx, .rdi, .r10, .r11] &&
    w77.S2.reg .rax == some (.load 1 8 8) && w77.S2.reg .rdx == some (.load 2 8 8) &&
    w77.S2.reg .rsi == some (.load 0 136 8) && w77.S2.reg .rsp == some (.ptr 0 8) &&
    w77.S2.reg .r8 == some r8S && loadSym w77.S2.mem 0 176 8 == .reg .r8 && writesWithin w77.S2 [(0, 176, 184)] &&
    w77.S2.regions == [312, 16, 32, 32, 16] && keeps w77.S3 [.rcx, .r10, .r11] &&
    w77.S3.reg .rax == some (.load 3 16 8) && w77.S3.reg .rbx == some (.reg .r10) &&
    w77.S3.reg .rdx == some (.load 3 8 8) && w77.S3.reg .rsi == some (.load 3 0 8) &&
    w77.S3.reg .rdi == some (.ptr 0 184) && w77.S3.reg .rbp == some (.reg .r11) &&
    w77.S3.reg .rsp == some (.ptr 0 0) &&
    w77.S3.reg .r8 == some r8S && w77.S3.reg .r12 == some (.reg .r13) && w77.S3.reg .r13 == some (.reg .r14) &&
    w77.S3.reg .r14 == some (.reg .r15) && w77.S3.reg .r15 == some (.reg .rbx) &&
    loadSym w77.S3.mem 0 0 8 == .retAddr && loadSym w77.S3.mem 0 160 8 == .reg .rdi &&
    loadSym w77.S3.mem 0 168 8 == .reg .r12 && loadSym w77.S3.mem 0 16 8 == .load 4 8 8 &&
    loadSym w77.S3.mem 0 8 8 == .load 4 0 8 && loadSym w77.S3.mem 0 152 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w77.S3.mem 0 176 8 == .reg .r8 && writesWithin w77.S3 [(0, 0, 24), (0, 152, 184)] &&
    w77.S3.regions == [312, 16, 32, 32, 16]) = true := by
  decide +kernel

theorem w118_ok : (keeps w118.S0 [.rdx, .rsi, .rbp, .r9] && w118.S0.reg .rax == some (.load 0 152 8) &&
    w118.S0.reg .rbx == some (.bin .xor .W64 (.reg .r15) (.load 0 240 8)) &&
    w118.S0.reg .rcx == some (.load 0 152 8) &&
    w118.S0.reg .rdi == some (.bin .xor .W64 (.load 0 160 8) (.load 0 224 8)) &&
    w118.S0.reg .rsp == some (.ptr 0 8) &&
    w118.S0.reg .r8 == some (.bin .xor .W64 (.load 0 176 8) (.load 0 216 8)) &&
    w118.S0.reg .r10 == some (.bin .xor .W64 (.reg .rbx) (.load 0 184 8)) &&
    w118.S0.reg .r11 == some (.bin .xor .W64 (.reg .rbp) (.load 0 192 8)) &&
    w118.S0.reg .r12 == some (.bin .xor .W64 (.load 0 168 8) (.load 0 200 8)) &&
    w118.S0.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r12)) &&
    w118.S0.reg .r14 == some (.bin .xor .W64 (.reg .r13) (.load 0 208 8)) &&
    w118.S0.reg .r15 == some (.bin .xor .W64 (.reg .r14) (.load 0 232 8)) && w118.S0.mem == [] &&
    w118.S0.regions == [312] && keeps w118.S1 [.rdx, .rsi, .r9] && w118.S1.reg .rax == some (.load 0 152 8) &&
    w118.S1.reg .rbx == some (.load 0 120 8) && w118.S1.reg .rcx == some (.load 0 152 8) &&
    w118.S1.reg .rdi == some (.bin .xor .W64 (.load 0 160 8) (.load 0 224 8)) &&
    w118.S1.reg .rbp == some (.load 0 96 8) && w118.S1.reg .rsp == some (.ptr 0 8) &&
    w118.S1.reg .r8 == some (.bin .xor .W64 (.load 0 176 8) (.load 0 216 8)) &&
    w118.S1.reg .r10 == some (.bin .xor .W64 (.reg .rbx) (.load 0 184 8)) &&
    w118.S1.reg .r11 == some (.bin .xor .W64 (.reg .rbp) (.load 0 192 8)) && w118.S1.reg .r12 == some (.ptr 0 56) &&
    w118.S1.reg .r13 == some (.load 0 104 8) && w118.S1.reg .r14 == some (.load 0 128 8) &&
    w118.S1.reg .r15 == some (.load 0 112 8) &&
    loadSym w118.S1.mem 0 80 8 == .bin .xor .W64 (.reg .r15) (.load 0 240 8) &&
    loadSym w118.S1.mem 0 72 8 == .bin .xor .W64 (.reg .r14) (.load 0 232 8) &&
    loadSym w118.S1.mem 0 48 8 == .bin .xor .W64 (.reg .r13) (.load 0 208 8) &&
    loadSym w118.S1.mem 0 40 8 == .bin .xor .W64 (.load 0 168 8) (.load 0 200 8) &&
    writesWithin w118.S1 [(0, 40, 56), (0, 72, 88)] && w118.S1.regions == [312]) = true := by
  decide +kernel

theorem w77_r9 : (w77.S3.reg .r9 == some r9S) = true := by decide +kernel

theorem pops_ok : popsOk w35.S0 0 pops = true := by decide +kernel

/-- Words a state leaves as they were. -/
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2

theorem w77_keep : memIs w77.S3 0 [(128, .load 0 128 8), (144, .load 0 144 8)] = true := by decide +kernel

theorem w60_keep : memIs w60.S0 0 [(40, .load 0 40 8), (48, .load 0 48 8), (72, .load 0 72 8),
    (80, .load 0 80 8)] = true := by decide +kernel

end

end X86.Pilot.NC6Walks
