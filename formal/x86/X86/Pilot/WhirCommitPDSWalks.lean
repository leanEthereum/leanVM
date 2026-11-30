module

public import X86.Pilot.WhirCommitPDWalks
public import X86.Sym.Div
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks of `transform`'s entry

`x272`: back from `written`'s dispatch, the codeword's length (`min(items << 12, len)`), `n_lanes` stored, its zero
test, to `transform`'s division (281). `x282`: the asserts on the rows (a power of two, `start <= log_d <= dim`,
whole rows), then a codeword below `CHUNK` to the blocks (421, `split = start`), else the search for `split` (308).
`x308`: a turn of the search: back to 308, or `split` found, to the blocks (421, `split = start`) or the top layers
(328).
-/

namespace X86.Pilot.WhirCommitPDSWalks

open X86.Sym X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitWalks (keeps)

@[expose] public section

/-- The frame, the walks' start. -/
def U0 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

/-- The codeword's length: `min(items << 12, len)`. -/
def minS : Sym := .ite (.cmp .ult .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rbp) (.lit 12))) (.reg .rbx)
  (.bin .shl .W64 (.reg .rbp) (.lit 12))

/-- `log_d - start` as a 32-bit difference masked. -/
def ldS : Sym := .bin .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax)) (.load 0 1152 8)) (.lit 63)

sym_walk x272 := run code jumps [281] 272 U0

theorem x272_ok : (keeps x272.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x272.S1.reg .rax == some minS && x272.S1.reg .rcx == some (.load 0 216 8) &&
    x272.S1.reg .rdx == some (.lit 0) && x272.S1.reg .rbp == some minS && x272.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym x272.S1.mem 0 320 8 == .load 0 216 8 && writesWithin x272.S1 [(0, 320, 328)] &&
    x272.S1.regions == [1168]) = true := by
  decide +kernel

/-- Past `transform`'s division `len / n_lanes`. -/
noncomputable def SD281 : SState := (divState .W64 .rcx x272.S1).getD U0

theorem sd281_eq : divState .W64 .rcx x272.S1 = some SD281 := by decide +kernel

theorem sd281_ok : (SD281.reg .rax == some (.bin .udiv .W64 minS (.load 0 216 8)) &&
    SD281.reg .rcx == some (.load 0 216 8) && SD281.reg .rbp == some minS && SD281.reg .rsp == some (.ptr 0 16) &&
    keeps SD281 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    loadSym SD281.mem 0 320 8 == .load 0 216 8 && writesWithin SD281 [(0, 320, 328)] &&
    SD281.regions == [1168]) = true := by
  decide +kernel

sym_walk x282 := run code jumps [308, 421] 282 U0

theorem x282_ok : (keeps x282.S4 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    x282.S4.reg .rax == some (.load 0 1152 8) && x282.S4.reg .rdx == some (.load 0 24 8) &&
    x282.S4.reg .rsi == some (.load 0 1152 8) && x282.S4.reg .rdi == some (.un .tzcnt .W64 (.reg .rax)) &&
    x282.S4.reg .rsp == some (.ptr 0 16) && x282.S4.reg .r13 == some (.load 0 192 8) && writesWithin x282.S4 [] &&
    x282.S4.regions == [1168] &&
    keeps x282.S5 [.rbx, .rcx, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    x282.S5.reg .rdi == some ldS && x282.S5.reg .r8 == some (.bin .shl .W64 (.reg .rcx) ldS) &&
    x282.S5.reg .rsp == some (.ptr 0 16) && x282.S5.reg .r13 == some (.load 0 192 8) &&
    loadSym x282.S5.mem 0 224 8 == .load 0 1152 8 && writesWithin x282.S5 [(0, 224, 232)] &&
    x282.S5.regions == [1168]) = true := by
  decide +kernel

/-- The search's `log_d - split`, `split` in `s`. -/
def spS (s : Sym) : Sym := .bin .and .W32 (.bin .sub .W32 (.reg .rdi) s) (.lit 63)

/-- `split` past the turn that finds it. -/
def nxS : Sym := .bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1)

sym_walk x308 := run code jumps [308, 328, 421] 308 U0

theorem x308_ok : (keeps x308.S0 [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x308.S0.reg .rdx == some (.reg .rdi) && x308.S0.reg .rdi == some (spS (.reg .rdi)) &&
    x308.S0.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (spS (.reg .rdi))) &&
    x308.S0.reg .rsp == some (.ptr 0 16) && loadSym x308.S0.mem 0 328 8 == .reg .rsi &&
    loadSym x308.S0.mem 0 224 8 == .reg .rdi && writesWithin x308.S0 [(0, 224, 232), (0, 328, 336)] &&
    x308.S0.regions == [1168] &&
    keeps x308.S1 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x308.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && x308.S1.reg .rsp == some (.ptr 0 16) &&
    writesWithin x308.S1 [] && x308.S1.regions == [1168] &&
    keeps x308.S2 [.rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x308.S2.reg .rdx == some nxS && x308.S2.reg .rdi == some (spS nxS) &&
    x308.S2.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (spS nxS)) &&
    x308.S2.reg .rsp == some (.ptr 0 16) && loadSym x308.S2.mem 0 328 8 == .reg .rsi &&
    loadSym x308.S2.mem 0 224 8 == nxS && writesWithin x308.S2 [(0, 224, 232), (0, 328, 336)] &&
    x308.S2.regions == [1168]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitPDSWalks
