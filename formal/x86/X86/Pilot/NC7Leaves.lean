module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s χ, round-end and output walks, with their leaves decided

`NC7Walks`' walks of these directives, again (a walk state of another module does not unfold, so its facts are
decided where it is declared), each leaf's registers and writes decided: χ's two `along`s (`xQ`, `xQ2`), their
bounds and the lane's rows (`xQ3`: `along` at least 1537 traps, refuted by `NC7Conds.nult_t`), the turn per word
(`xQt`), the lane's end (`xQe`: a round past 24 traps, `NC7Conds.and_t`), the keep path's copy of `u` (`xL`) and
the output's copy of a transposed block (`xU3`).
-/

namespace X86.Pilot.NC7Leaves

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

sym_walk xQ := run code jumps [] 446 SF
sym_walk xQ2 := run code jumps [] 453 SF
sym_walk xQ3 := run code jumps [469] 457 SF
sym_walk xQt := run code jumps [469, 477] 469 SQ
sym_walk xQe := run code jumps [446, 484] 477 SF
sym_walk xL := run code jumps [533] 518 SF
sym_walk xU3 := run code jumps [] 567 SF

/-- `along(64 l, 1)`, the lane `l` in R15. -/
theorem xQ_0 : (xQ.S0.reg .rdi == some (.bin .shl .W64 (.reg .r15) (.lit 6)) && xQ.S0.reg .rsi == some (.lit 1) &&
    xQ.S0.reg .r12 == some (.bin .shl .W64 (.reg .r15) (.lit 6)) && xQ.S0.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r13, .r14, .r15].all (fun q => xQ.S0.reg q == some (.reg q)) &&
    loadSym xQ.S0.mem 0 0 8 == .retAddr && writesWithin xQ.S0 [(0, 0, 8)] && xQ.S0.regions == [41720]) = true := by
  decide +kernel

/-- `along(64 l, 2)`, the first result in R13. -/
theorem xQ2_0 : (xQ2.S0.reg .rdi == some (.reg .r12) && xQ2.S0.reg .rsi == some (.lit 2) &&
    xQ2.S0.reg .r13 == some (.reg .rax) && xQ2.S0.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r12, .r14, .r15].all (fun q => xQ2.S0.reg q == some (.reg q)) &&
    loadSym xQ2.S0.mem 0 0 8 == .retAddr && writesWithin xQ2.S0 [(0, 0, 8)] && xQ2.S0.regions == [41720]) = true := by
  decide +kernel

/-- `u`'s rows at the neighbours (`u` at frame word 40), the word counter at 0, the next lane. -/
theorem xQ3_2 : (xQ3.S2.reg .r13 == some (.bin .add .W64 (.load 0 40 8) (.bin .shl .W64 (.reg .r13) (.lit 6))) &&
    xQ3.S2.reg .rax == some (.bin .add .W64 (.load 0 40 8) (.bin .shl .W64 (.reg .rax) (.lit 6))) &&
    xQ3.S2.reg .rcx == some (.lit 0) && xQ3.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    xQ3.S2.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rbp, .r12, .r14].all (fun q => xQ3.S2.reg q == some (.reg q)) &&
    xQ3.S2.mem == [] && xQ3.S2.regions == [41720]) = true := by decide +kernel

/-- χ's word: `u`'s word XOR (NOT its first neighbour's AND the second's), into the state's word. -/
theorem xQt_0 : (loadSym xQt.S0.mem 3 0 8 ==
      .bin .xor .W64 (.bin .and .W64 (.un .not .W64 (.load 1 0 8)) (.load 2 0 8)) (.load 0 0 8) &&
    xQt.S0.reg .rcx == some (.bin .add .W64 (.lit 8) (.reg .rcx)) &&
    [Reg64.rax, .rbx, .rbp, .rsp, .r12, .r13, .r14, .r15].all (fun q => xQt.S0.reg q == some (.reg q)) &&
    writesWithin xQt.S0 [(3, 0, 8)] && xQt.S0.regions == [8, 8, 8, 8]) = true := by decide +kernel

/-- The next lane's rows. -/
theorem xQe_0 : (xQe.S0.reg .rbx == some (.bin .add .W64 (.lit 4096) (.reg .rbx)) &&
    xQe.S0.reg .rbp == some (.bin .add .W64 (.lit 4096) (.reg .rbp)) && xQe.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun q => xQe.S0.reg q == some (.reg q)) &&
    xQe.S0.mem == [] && xQe.S0.regions == [41720]) = true := by decide +kernel

/-- To ι: the round (frame word 72) in R10. -/
theorem xQe_1 : (xQe.S1.reg .r10 == some (.load 0 80 8) && xQe.S1.reg .rsp == some (.ptr 0 8) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun q => xQe.S1.reg q == some (.reg q)) &&
    xQe.S1.mem == [] && xQe.S1.regions == [41720]) = true := by decide +kernel

/-- The keep path's offset `12800 (r - 1)` in words. -/
def segOffS : Sym := .bin .add .W64 (.lit 18446744073709538816) (.bin .mul .W64 (.reg .r10) (.lit 12800))

theorem xL_0 : (xL.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rbp, .r10, .r12, .r13, .r14, .r15].all (fun q => xL.S0.reg q == some (.reg q)) &&
    xL.S0.mem == [] && xL.S0.regions == [41720]) = true := by decide +kernel

/-- `memcpy(out + 8 off, u, 102400)`, the output at frame word 24, `u` at 40. -/
theorem xL_2 : (xL.S2.reg .rdi == some (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 segOffS (.lit 8))) &&
    xL.S2.reg .rsi == some (.load 0 40 8) && xL.S2.reg .rdx == some (.lit 102400) &&
    xL.S2.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r10, .r12, .r13, .r14, .r15].all (fun q => xL.S2.reg q == some (.reg q)) &&
    loadSym xL.S2.mem 0 0 8 == .retAddr && writesWithin xL.S2 [(0, 0, 8)] && xL.S2.regions == [41720]) = true := by
  decide +kernel

/-- `memcpy(out + 8 at, rows, 512)`, the rows at frame offset 176. -/
theorem xU3_2 : (xU3.S2.reg .rdi == some (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.reg .r14) (.lit 8))) &&
    xU3.S2.reg .rsi == some (.ptr 0 184) && xU3.S2.reg .rdx == some (.lit 512) &&
    xU3.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && xU3.S2.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14].all (fun q => xU3.S2.reg q == some (.reg q)) &&
    loadSym xU3.S2.mem 0 0 8 == .retAddr && writesWithin xU3.S2 [(0, 0, 8)] && xU3.S2.regions == [41720]) = true := by
  decide +kernel

end

end X86.Pilot.NC7Leaves
