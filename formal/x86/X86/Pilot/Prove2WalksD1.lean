module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 361 to 392

From `scripts/walkgen.py Prove_2` (its walks starting at 361 to 392, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksD1

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w361` from directive 361, `movq 1024(%rsp), %r12`; regions 1 at `.reg .rbp`, 2 at `.load 0 1032 8`. -/
def S361 : SState := (((init [2464, 128, 80] [(.r13, .ptr 0 1552), (.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign
    0 4).withAlias (.reg .rbp) 1 0).withAlias (.load 0 1032 8) 2 0
/-- Walk `w374` from directive 374, `testq %rax, %rax`. -/
def S374 : SState := (init [2464] [(.r13, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w361 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 361 S361

sym_walk w374 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 374 S374

theorem w361_ok0 : (keeps w361.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w361.S0.reg .rbx == some (.ptr 0 1552) && w361.S0.reg .rsp == some (.ptr 0 16) && w361.S0.reg .r12 == some (.load
    0 1040 8) && w361.S0.reg .r13 == some (.ptr 0 1552) && w361.S0.mem == [] && w361.S0.regions == [2464, 128, 80]) =
    true := by
  decide +kernel

theorem w361_ok1_0 : (keeps w361.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] && w361.S1.reg .rax == some
    (.load 2 72 8) && w361.S1.reg .rbx == some (.load 0 1032 8) && w361.S1.reg .rdi == some (.lit 2784) && w361.S1.reg
    .rsp == some (.ptr 0 8) && w361.S1.reg .r12 == some (.load 0 1040 8) && w361.S1.reg .r13 == some (.ptr 0 1552) &&
    w361.S1.reg .r14 == some (.load 0 1104 8) && loadSym w361.S1.mem 0 8 8 == .retAddr && loadSym w361.S1.mem 0 96 8
    == .load 2 72 8 && loadSym w361.S1.mem 0 56 8 == .load 1 120 8 && loadSym w361.S1.mem 0 40 8 == .load 1 112 8) =
    true := by
  decide +kernel

theorem w361_ok1_1 : (writesWithin w361.S1 [(0, 8, 16), (0, 40, 48), (0, 56, 64), (0, 96, 104)] && w361.S1.regions ==
    [2464, 128, 80]) = true := by
  decide +kernel

theorem w374_ok0 : (keeps w374.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w374.S0.reg .rsp == some (.ptr 0 16) && w374.S0.reg .r13 == some (.ptr 0 1552) && w374.S0.mem == [] &&
    w374.S0.regions == [2464]) = true := by
  decide +kernel

theorem w374_ok1_0 : (keeps w374.S1 [.rax, .rbx, .rsi, .rdi, .r8, .r10, .r11, .r15] && w374.S1.reg .rcx == some (.load
    0 944 8) && w374.S1.reg .rdx == some (.load 0 936 8) && w374.S1.reg .rbp == some (.bin .shl .W64 (.lit 1) (.bin
    .and .W32 (.reg .r14) (.lit 63))) && w374.S1.reg .rsp == some (.ptr 0 16) && w374.S1.reg .r9 == some (.lit 0) &&
    w374.S1.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.lit 4)) && w374.S1.reg .r13 == some (.lit 0) && w374.S1.reg
    .r14 == some (.bin .and .W32 (.reg .r14) (.lit 63)) && loadSym w374.S1.mem 0 72 8 == .reg .rbx && loadSym
    w374.S1.mem 0 88 8 == .load 0 944 8 && loadSym w374.S1.mem 0 80 8 == .load 0 936 8) = true := by
  decide +kernel

theorem w374_ok1_1 : (loadSym w374.S1.mem 0 1208 8 == .lit 0 && loadSym w374.S1.mem 0 1200 8 == .reg .rax && loadSym
    w374.S1.mem 0 1192 8 == .lit 174 && loadSym w374.S1.mem 0 64 8 == .bin .and .W32 (.reg .r14) (.lit 63) &&
    writesWithin w374.S1 [(0, 64, 96), (0, 1192, 1216)] && w374.S1.regions == [2464]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksD1
