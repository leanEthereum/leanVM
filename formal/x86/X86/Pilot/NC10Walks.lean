module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.New_call_10
public meta import X86.Code.F.New_call_10
public meta import X86.Sym

/-!
# The outer walks of `New_call_10` (`FillCtx::fill`'s pool task)

From `scripts/walkgen.py New_call_10 --cuts 86,464`, the walks outside the stage loop: the entry (`w0`), the task
head to `vec!` (`w39`), after it to the stage head or the tail (`w56`), the tail to `free`, the next task or the
return (`w464`), after `free` (`w469`). Region 0 is the stack: 392 bytes up to the return address's end.
-/

namespace X86.Pilot.NC10Walks

open X86.Sym X86.Code.F.New_call_10

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [392, 96] [(.rsp, .ptr 0 384)]).withAlias (.reg .rdi) 1 0
/-- Walk `w39` from directive 39, `.LNew_call_10_2:`; regions 1 at `.reg .r13`. -/
def S39 : SState := (init [392, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0
/-- Walk `w56` from directive 56, `movq 16(%rbx), %rbp`; regions 1 at `.reg .rbx`, 2 at `.load 1 8 8`. -/
def S56 : SState := ((init [392, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0).withAlias (.load 1 8 8) 2 0
/-- Walk `w464` from directive 464, `.LNew_call_10_76:`. -/
def S464 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w469` from directive 469, `.LNew_call_10_78:`. -/
def S469 : SState := init [392] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 0 S0
sym_walk w39 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 39 S39
sym_walk w56 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 56 S56
sym_walk w464 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 464 S464
sym_walk w469 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 469 S469

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 392) && loadSym w0.S0.mem 0 144 8 == .reg .rdx &&
    loadSym w0.S0.mem 0 336 8 == .reg .rbx && loadSym w0.S0.mem 0 344 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 352 8 == .reg .r13 && loadSym w0.S0.mem 0 360 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 368 8 == .reg .r15 && loadSym w0.S0.mem 0 376 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 144, 152), (0, 336, 384)] && w0.S0.regions == [392, 96] &&
    keeps w0.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w0.S1.reg .rax == some (.bin .shl .W64 (.reg .rsi) (.lit 14)) && w0.S1.reg .rsp == some (.ptr 0 8) &&
    w0.S1.reg .r12 == some (.reg .rsi) && w0.S1.reg .r13 == some (.load 1 0 8) &&
    loadSym w0.S1.mem 0 160 8 == .load 1 0 8 && loadSym w0.S1.mem 0 72 8 == .bin .shl .W64 (.reg .rsi) (.lit 14) &&
    loadSym w0.S1.mem 0 192 8 == .load 1 40 8 && loadSym w0.S1.mem 0 184 8 == .load 1 32 8 &&
    loadSym w0.S1.mem 0 208 8 == .load 1 24 8 && loadSym w0.S1.mem 0 8 8 == .load 1 16 8 &&
    loadSym w0.S1.mem 0 200 8 == .load 1 56 8 && loadSym w0.S1.mem 0 48 8 == .load 1 64 8 &&
    loadSym w0.S1.mem 0 216 8 == .load 1 48 8 && loadSym w0.S1.mem 0 240 8 == .load 1 8 8 &&
    loadSym w0.S1.mem 0 128 8 == .load 1 88 8 && loadSym w0.S1.mem 0 120 8 == .load 1 72 8 &&
    loadSym w0.S1.mem 0 136 8 == .load 1 80 8 && loadSym w0.S1.mem 0 144 8 == .reg .rdx &&
    loadSym w0.S1.mem 0 336 8 == .reg .rbx && loadSym w0.S1.mem 0 344 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 352 8 == .reg .r13 && loadSym w0.S1.mem 0 360 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 368 8 == .reg .r15 && loadSym w0.S1.mem 0 376 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 8, 16), (0, 48, 56), (0, 72, 80), (0, 120, 152), (0, 160, 168), (0, 184, 224),
      (0, 240, 248), (0, 336, 384)] && w0.S1.regions == [392, 96]) = true := by
  decide +kernel

theorem w39_ok : (csOk w39.S0 && keeps w39.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w39.S0.reg .rax == some (.bin .mul .W64 (.reg .r12) (.load 0 136 8)) &&
    w39.S0.reg .rdx == some (.load 0 136 8) && w39.S0.reg .rsp == some (.ptr 0 8) && w39.S0.mem == [] &&
    w39.S0.regions == [392, 8] && keeps w39.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w39.S1.reg .rax == some (.bin .add .W64 (.bin .mul .W64 (.reg .r12) (.load 0 136 8)) (.bin .mul .W64 (.bin .mul .W64
      (.reg .r12) (.load 0 136 8)) (.lit 2))) && w39.S1.reg .rcx == some (.load 0 120 8) &&
    w39.S1.reg .rdx == some (.load 0 136 8) && w39.S1.reg .rsi == some (.bin .shl .W64 (.load 1 0 8) (.lit 6)) &&
    w39.S1.reg .rdi == some (.ptr 0 312) && w39.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w39.S1.mem 0 0 8 == .retAddr && writesWithin w39.S1 [(0, 0, 8)] &&
    w39.S1.regions == [392, 8]) = true := by
  decide +kernel

theorem w56_ok : (keeps w56.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w56.S0.reg .rbp == some (.load 1 16 8) && w56.S0.reg .rsp == some (.ptr 0 8) && w56.S0.mem == [] &&
    w56.S0.regions == [392, 24, 16] &&
    keeps w56.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w56.S1.reg .rax == some (.load 2 8 8) &&
    w56.S1.reg .rcx == some (.bin .and .W32 (.un .trunc .W32 (.load 2 8 8)) (.lit 63)) &&
    w56.S1.reg .rbp == some (.load 1 16 8) && w56.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w56.S1.mem 0 24 8 == .load 1 8 8 && writesWithin w56.S1 [(0, 24, 32), (0, 176, 184)] &&
    w56.S1.regions == [392, 24, 16] &&
    keeps w56.S2 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w56.S2.reg .rax == some (.lit 0) &&
    w56.S2.reg .rcx == some (.bin .and .W32 (.un .trunc .W32 (.load 2 8 8)) (.lit 63)) &&
    w56.S2.reg .rbp == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) &&
    w56.S2.reg .rsp == some (.ptr 0 8) && loadSym w56.S2.mem 0 168 8 == .reg .r12 &&
    loadSym w56.S2.mem 0 32 8 == .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4)) &&
    loadSym w56.S2.mem 0 80 8 == .load 0 72 8 && loadSym w56.S2.mem 0 112 8 == .lit 0 &&
    loadSym w56.S2.mem 0 16 8 == .load 0 328 8 && loadSym w56.S2.mem 0 88 8 == .load 0 320 8 &&
    loadSym w56.S2.mem 0 152 8 == .bin .shl .W64 (.reg .r12) (.lit 12) && loadSym w56.S2.mem 0 24 8 == .load 1 8 8 &&
    writesWithin w56.S2 [(0, 16, 40), (0, 80, 96), (0, 112, 120), (0, 152, 160), (0, 168, 184)] &&
    w56.S2.regions == [392, 24, 16]) = true := by
  decide +kernel

theorem w464_ok : (
    keeps w464.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w464.S0.reg .rsp == some (.ptr 0 8) && w464.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    loadSym w464.S0.mem 0 72 8 == .bin .add .W64 (.lit 16384) (.load 0 72 8) && writesWithin w464.S0 [(0, 72, 80)] &&
    w464.S0.regions == [392] && keeps w464.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w464.S1.reg .rbx == some (.load 0 336 8) && w464.S1.reg .rbp == some (.load 0 376 8) &&
    w464.S1.reg .rsp == some (.ptr 0 392) && w464.S1.reg .r12 == some (.load 0 344 8) &&
    w464.S1.reg .r13 == some (.load 0 352 8) && w464.S1.reg .r14 == some (.load 0 360 8) &&
    w464.S1.reg .r15 == some (.load 0 368 8) &&
    loadSym w464.S1.mem 0 72 8 == .bin .add .W64 (.lit 16384) (.load 0 72 8) && writesWithin w464.S1 [(0, 72, 80)] &&
    w464.S1.regions == [392] && csOk w464.S2 && keeps w464.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w464.S2.reg .rdi == some (.load 0 320 8) && w464.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym w464.S2.mem 0 0 8 == .retAddr && writesWithin w464.S2 [(0, 0, 8)] &&
    w464.S2.regions == [392]) = true := by
  decide +kernel

theorem w469_ok : (
    keeps w469.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w469.S0.reg .rsp == some (.ptr 0 8) && w469.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    loadSym w469.S0.mem 0 72 8 == .bin .add .W64 (.lit 16384) (.load 0 72 8) && writesWithin w469.S0 [(0, 72, 80)] &&
    w469.S0.regions == [392] && keeps w469.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w469.S1.reg .rbx == some (.load 0 336 8) && w469.S1.reg .rbp == some (.load 0 376 8) &&
    w469.S1.reg .rsp == some (.ptr 0 392) && w469.S1.reg .r12 == some (.load 0 344 8) &&
    w469.S1.reg .r13 == some (.load 0 352 8) && w469.S1.reg .r14 == some (.load 0 360 8) &&
    w469.S1.reg .r15 == some (.load 0 368 8) &&
    loadSym w469.S1.mem 0 72 8 == .bin .add .W64 (.lit 16384) (.load 0 72 8) && writesWithin w469.S1 [(0, 72, 80)] &&
    w469.S1.regions == [392]) = true := by
  decide +kernel

/-- The entry walk's frame words at the task head. -/
theorem w0_syms : X86.Cfg.symsAt w0.S1 0 392 [(336, .reg .rbx), (344, .reg .r12), (352, .reg .r13), (360, .reg .r14),
    (368, .reg .r15), (376, .reg .rbp), (8, .load 1 16 8), (48, .load 1 64 8), (120, .load 1 72 8),
    (128, .load 1 88 8), (136, .load 1 80 8), (144, .reg .rdx), (160, .load 1 0 8), (184, .load 1 32 8),
    (192, .load 1 40 8), (200, .load 1 56 8), (208, .load 1 24 8), (216, .load 1 48 8), (240, .load 1 8 8),
    (72, .bin .shl .W64 (.reg .rsi) (.lit 14))] = true := by
  decide +kernel

end

end X86.Pilot.NC10Walks
