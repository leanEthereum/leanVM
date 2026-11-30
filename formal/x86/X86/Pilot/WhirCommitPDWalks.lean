module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Pilot.WhirCommitWalks
public import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walk after `encode`'s division

`v207`: from directive 207 (the quotient in RAX) to the items' `__rust_alloc` (its last leaf), with the codeword's
length (`cwS`) and items (`itS`) as the walk computes them. Its other leaves: the two asserts on the message's rows
and the size test (`ud2`), and the zero-size path (cut at its label, 261; unreachable: the codeword is nonempty).
-/

namespace X86.Pilot.WhirCommitPDWalks

open X86.Sym X86.Code.F.Whir_commit_words_41efdcb8
open X86.Pilot.WhirCommitWalks (keeps)

@[expose] public section

/-- At directive 207: the frame. -/
def T207 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

/-- The codeword's length: `msg.len() << log_inv_rate`. -/
def cwS : Sym := .bin .shl .W64 (.reg .r8) (.load 0 1152 8)

/-- Its items: `len.div_ceil(4096)`. -/
def itS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 cwS (.lit 12)) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 cwS) (.lit 4095)) (.lit 1)) (.lit 1) (.lit 0))

/-- The row stride `encode` stores. -/
def strS : Sym := .ite (.cmp .eq .W8 (.bin .and .W8 (.reg .rdi) (.reg .rdi)) (.lit 0)) (.reg .rsi) (.lit 1)

/-- After the division: RAX the quotient, RDX the remainder. -/
def SD : SState := (divState .W64 .rsi T207).getD T207

theorem sd_eq : divState .W64 .rsi T207 = some SD := rfl

theorem sd_ok : (SD.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .rsi)) && SD.reg .rsp == some (.ptr 0 16) &&
    keeps SD [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && writesWithin SD [] &&
    SD.regions == [1168]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitPDWalks
