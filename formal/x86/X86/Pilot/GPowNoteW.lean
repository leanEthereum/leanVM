module

public import X86.Pilot.GPowNoteWalks

/-!
# `GPow::note` (`Note`): the walks split at the tail block

`wA` from the entry to the tail block (directive 13, `k < len`) or `extend`'s call (`k ≥ len`), over the stack and
the `GPow`'s header alone: the element `pow[k]` may lie past the buffer when `k ≥ len`. `wT` from the tail block to
the jump to `get_or_insert`, reading `pow[k]`. After the call, `GPowNoteWalks.w11`.
-/

namespace X86.Pilot.GPowNoteWalks

open X86.Sym X86.Code.F.Note_4e443e88

@[expose] public section

/-- Walk `wA` from the entry, cut at the tail block; region 1 at `.reg .rdi`. -/
def SA : SState := (init [40, 24] [(.rsp, .ptr 0 32)]).withAlias (.reg .rdi) 1 0
/-- Walk `wT` from the tail block; regions 1 at `.reg .r14`, 2 at `pow[rbx]`. -/
def ST : SState := ((init [40, 24, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 2 0

sym_walk wA := run code jumps [13] 0 SA
sym_walk wT := run code jumps [] 13 ST

theorem wA_ok : (keeps wA.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wA.S0.reg .rbx == some (.reg .rsi) && wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .r14 == some (.reg .rdi) &&
    loadSym wA.S0.mem 0 8 8 == .reg .rax && loadSym wA.S0.mem 0 16 8 == .reg .rbx &&
    loadSym wA.S0.mem 0 24 8 == .reg .r14 && writesWithin wA.S0 [(0, 8, 32)] && wA.S0.regions == [40, 24] &&
    keeps wA.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wA.S1.reg .rbx == some (.reg .rsi) && wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .r14 == some (.reg .rdi) &&
    loadSym wA.S1.mem 0 0 8 == .retAddr && loadSym wA.S1.mem 0 8 8 == .reg .rax &&
    loadSym wA.S1.mem 0 16 8 == .reg .rbx && loadSym wA.S1.mem 0 24 8 == .reg .r14 &&
    writesWithin wA.S1 [(0, 0, 32)] && wA.S1.regions == [40, 24]) = true := by
  decide +kernel

theorem wT_ok : (keeps wT.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wT.S0.reg .rax == some (.load 1 8 8) && wT.S0.reg .rbx == some (.load 0 16 8) &&
    wT.S0.reg .rdx == some (.un .trunc .W32 (.reg .rbx)) && wT.S0.reg .rsi == some (.load 2 0 8) &&
    wT.S0.reg .rdi == some (.bin .add .W64 (.lit 24) (.reg .r14)) && wT.S0.reg .rsp == some (.ptr 0 32) &&
    wT.S0.reg .r14 == some (.load 0 24 8) && wT.S0.mem == [] && wT.S0.regions == [40, 24, 8]) = true := by
  decide +kernel

end

end X86.Pilot.GPowNoteWalks
