module

public import X86.Pilot.ConstraintsProveWalksD
public import X86.Pilot.ConstraintsProveWalksE
public meta import X86.Pilot.ConstraintsProveWalksD
public meta import X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a message's accumulation, cut at 413 and 463

`w406` and `w413` reach calls with different return addresses (the buffer's `free`, and `field::mul` back at 444 on
a table's first round, at 477 otherwise). With 413 and 463 (`.L…_84`, the join of both rounds' `u`) also cut:
`w406u` reaches 413 or the `free`; `w413u` the first round's `field::mul` (back at 444) or 463; `w451u` 463;
`w463` the endpoint's `field::mul` (back at 477).
-/

namespace X86.Pilot.ConstraintsProveWalksU

open X86.Sym X86.Code.F.Constraints_prove X86.Pilot.ConstraintsProveWalksD

@[expose] public section

/-- Walk `w463` from directive 463, `.LConstraints_prove_84:`. -/
def S463 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w406u := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 406 S406
sym_walk w413u := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 413 S413
sym_walk w451u := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 451 ConstraintsProveWalksE.S451
sym_walk w463 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 463 S463

theorem w406u_ok : (csOk w406u.S0 &&
    keeps w406u.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w406u.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w406u.S0.mem 0 184 8 == .reg .rdx && loadSym w406u.S0.mem 0 672 8 == .reg .rsi &&
    writesWithin w406u.S0 [(0, 184, 192), (0, 672, 680)] && w406u.S0.regions == [832, 72] &&
    csOk w406u.S1 && keeps w406u.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w406u.S1.reg .rsp == some (.ptr 0 24) && loadSym w406u.S1.mem 0 24 8 == .retAddr &&
    loadSym w406u.S1.mem 0 184 8 == .reg .rdx && loadSym w406u.S1.mem 0 672 8 == .reg .rsi &&
    writesWithin w406u.S1 [(0, 24, 32), (0, 184, 192), (0, 672, 680)] && w406u.S1.regions == [832, 72]) = true := by
  decide +kernel

theorem w413u_ok : (keeps w413u.S0 [.rax, .rbp, .r11, .r13, .r15] &&
    w413u.S0.reg .rbx == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) &&
    w413u.S0.reg .rcx == some (.bin .xor .W64 (.reg .rbx) (.reg .r13)) &&
    w413u.S0.reg .rdx == some (.bin .xor .W64 (.reg .r14) (.reg .r15)) && w413u.S0.reg .rsi == some (.load 0 168 8) &&
    w413u.S0.reg .rdi == some (.load 0 176 8) && w413u.S0.reg .rsp == some (.ptr 0 24) &&
    w413u.S0.reg .r12 == some (.load 1 64 8) && w413u.S0.reg .r14 == some (.load 1 56 8) &&
    loadSym w413u.S0.mem 0 24 8 == .retAddr && loadSym w413u.S0.mem 0 88 8 == .load 1 56 8 &&
    loadSym w413u.S0.mem 0 112 8 == .bin .xor .W64 (.reg .r14) (.load 0 144 8) &&
    writesWithin w413u.S0 [(0, 24, 32), (0, 88, 96), (0, 112, 120)] && w413u.S0.regions == [832, 72] &&
    keeps w413u.S1 [.rbp, .r11, .r13, .r15] && w413u.S1.reg .rax == some (.load 0 64 8) &&
    w413u.S1.reg .rbx == some (.load 0 192 8) && w413u.S1.reg .rcx == some (.load 0 72 8) &&
    w413u.S1.reg .rdx == some (.load 0 144 8) && w413u.S1.reg .rsi == some (.load 1 64 8) &&
    w413u.S1.reg .rdi == some (.bin .xor .W64 (.reg .r14) (.load 0 144 8)) &&
    w413u.S1.reg .rsp == some (.ptr 0 32) &&
    w413u.S1.reg .r8 == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) &&
    w413u.S1.reg .r10 == some (.load 0 136 8) && w413u.S1.reg .r12 == some (.load 1 56 8) &&
    w413u.S1.reg .r14 == some (.load 0 48 8) && w413u.S1.mem == [] && w413u.S1.regions == [832, 72]) = true := by
  decide +kernel

theorem w451u_ok : (keeps w451u.S0 [.rbp, .r11, .r13, .r15] &&
    w451u.S0.reg .rax == some (.bin .xor .W64 (.load 0 64 8) (.reg .rdx)) &&
    w451u.S0.reg .rbx == some (.load 0 192 8) &&
    w451u.S0.reg .rcx == some (.bin .xor .W64 (.load 0 72 8) (.reg .rax)) &&
    w451u.S0.reg .rdx == some (.load 0 144 8) && w451u.S0.reg .rsi == some (.reg .r12) &&
    w451u.S0.reg .rdi == some (.load 0 112 8) && w451u.S0.reg .rsp == some (.ptr 0 32) &&
    w451u.S0.reg .r8 == some (.reg .rbx) && w451u.S0.reg .r10 == some (.load 0 136 8) &&
    w451u.S0.reg .r12 == some (.load 0 88 8) && w451u.S0.reg .r14 == some (.load 0 48 8) &&
    w451u.S0.mem == [] && w451u.S0.regions == [832]) = true := by
  decide +kernel

theorem w463_ok : (keeps w463.S0 [.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w463.S0.reg .r13 == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.reg .r8)
      (.bin .xor .W64 (.reg .r13) (.reg .r10))) &&
    w463.S0.reg .rcx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.reg .r8)
      (.bin .xor .W64 (.reg .r13) (.reg .r10))) &&
    w463.S0.reg .rdx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.reg .rdi)
      (.bin .xor .W64 (.reg .r15) (.reg .rdx))) &&
    w463.S0.reg .rdi == some (.reg .r12) && w463.S0.reg .rsp == some (.ptr 0 24) &&
    w463.S0.reg .r15 == some (.reg .rsi) && loadSym w463.S0.mem 0 24 8 == .retAddr &&
    loadSym w463.S0.mem 0 72 8 == .reg .rcx && loadSym w463.S0.mem 0 64 8 == .reg .rax &&
    writesWithin w463.S0 [(0, 24, 32), (0, 64, 80)] && w463.S0.regions == [832]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksU
