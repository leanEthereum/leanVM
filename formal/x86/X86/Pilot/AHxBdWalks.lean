module

public import X86.Pilot.ApplyHintWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arms 9 and 10: the walks

Arm 9 (`BitDecompose`, `.L_47`): `w268` reads the hint's `nbits`, `bits`' tag and offset, `value` (region 1) and the
`Mem`'s pages (region 2): `ud2` when `nbits >= 129`, else `word_at` into the frame at 72. `w287`: `word_at`'s box
returned (`.L_21`), else the word copied to 104 and 96 (low first) and `bits_base`'s arguments set, at the shared
tail 564 (`.L_50`). `w564` calls `bits_base`; `w569` returns its box or tail-jumps to `put_bits`. Region 0 of
`w268` is the frame `R 208` (RSP 8 into it); the others run on `R 240`, 32 bytes lower, for the pushes of the
arguments (the frame's words 32 further).
-/

namespace X86.Pilot.AHxBd

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

/-- The pops of the exit on region `R 240`. -/
def pushes32 : List (Reg64 × Nat) :=
  [(.rbx, 192), (.r12, 200), (.r13, 208), (.r14, 216), (.r15, 224), (.rbp, 232)]

def S268 : SState := init [216, 20, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S287 : SState := init [248] [(.rsp, .ptr 0 40), (.r15, .ptr 0 104)]
def S564 : SState := init [248] [(.rsp, .ptr 0 24), (.r15, .ptr 0 104)]
def S569 : SState := init [248] [(.rsp, .ptr 0 8), (.r15, .ptr 0 104)]

sym_walk w268 := run code jumps [] 268 S268
sym_walk w287 := run code jumps [564] 287 S287
sym_walk w564 := run code jumps [] 564 S564
sym_walk w569 := run code jumps [] 569 S569

theorem w268_ok : (w268.S1.reg .rbx == some (.reg .rcx) && w268.S1.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w268.S1.reg .rdx == some (.load 2 16 8) && w268.S1.reg .rsi == some (.load 2 8 8) &&
    w268.S1.reg .rdi == some (.ptr 0 72) && w268.S1.reg .rsp == some (.ptr 0 0) &&
    w268.S1.reg .r8 == some (.load 1 4 4) && w268.S1.reg .r14 == some (.reg .r14) &&
    w268.S1.reg .r15 == some (.ptr 0 72) && w268.S1.reg .r12 == some (.load 2 16 8) &&
    w268.S1.reg .rbp == some (.ptr 2 0) && w268.S1.reg .r13 == some (.load 2 8 8) &&
    loadSym w268.S1.mem 0 0 8 == .retAddr && loadSym w268.S1.mem 0 16 4 == .load 1 12 4 &&
    loadSym w268.S1.mem 0 24 8 == .load 1 16 4 && loadSym w268.S1.mem 0 56 8 == .load 1 8 4 &&
    writesWithin w268.S1 [(0, 0, 8), (0, 16, 32), (0, 56, 64)] && w268.S1.regions == [216, 20, 24]) = true := by
  decide +kernel

theorem w287_ok : (w287.S0.reg .rax == some (.load 0 112 8) && w287.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w287.S0 0 pushes32 && writesWithin w287.S0 [] && w287.S0.regions == [248] &&
    w287.S1.reg .rcx == some (.reg .rbx) && w287.S1.reg .rdx == some (.reg .r12) &&
    w287.S1.reg .rsi == some (.reg .r13) && w287.S1.reg .rdi == some (.ptr 0 104) &&
    w287.S1.reg .rsp == some (.ptr 0 24) && w287.S1.reg .r8 == some (.un .trunc .W32 (.reg .r14)) &&
    w287.S1.reg .r9 == some (.load 0 48 4) && w287.S1.reg .r15 == some (.ptr 0 104) &&
    w287.S1.reg .rbx == some (.reg .rbx) && w287.S1.reg .rbp == some (.reg .rbp) &&
    w287.S1.reg .r12 == some (.reg .r12) && w287.S1.reg .r13 == some (.reg .r13) &&
    w287.S1.reg .r14 == some (.reg .r14) &&
    loadSym w287.S1.mem 0 64 8 == .load 0 120 8 && loadSym w287.S1.mem 0 72 8 == .load 0 112 8 &&
    loadSym w287.S1.mem 0 56 8 == .load 0 56 8 && loadSym w287.S1.mem 0 88 8 == .load 0 88 8 &&
    writesWithin w287.S1 [(0, 24, 40), (0, 64, 80)] && w287.S1.regions == [248]) = true := by
  decide +kernel

theorem w564_ok : (w564.S0.reg .rbx == some (.load 0 88 8) && w564.S0.reg .rsp == some (.ptr 0 0) &&
    w564.S0.reg .r15 == some (.ptr 0 104) && w564.S0.reg .rdi == some (.reg .rdi) &&
    w564.S0.reg .rsi == some (.reg .rsi) && w564.S0.reg .rdx == some (.reg .rdx) &&
    w564.S0.reg .rcx == some (.reg .rcx) && w564.S0.reg .r8 == some (.reg .r8) &&
    w564.S0.reg .r9 == some (.reg .r9) && w564.S0.reg .rbp == some (.reg .rbp) &&
    loadSym w564.S0.mem 0 0 8 == .retAddr && loadSym w564.S0.mem 0 8 8 == .load 0 56 8 &&
    loadSym w564.S0.mem 0 16 8 == .load 0 88 8 &&
    writesWithin w564.S0 [(0, 0, 24)] && w564.S0.regions == [248]) = true := by
  decide +kernel

theorem w569_ok : (w569.S0.reg .rax == some (.load 0 112 8) && w569.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w569.S0 0 pushes32 && writesWithin w569.S0 [] && w569.S0.regions == [248] &&
    w569.S1.reg .rcx == some (.load 0 72 8) && w569.S1.reg .rdx == some (.un .trunc .W32 (.reg .rbx)) &&
    w569.S1.reg .rsi == some (.load 0 108 4) && w569.S1.reg .rdi == some (.reg .rbp) &&
    w569.S1.reg .rsp == some (.ptr 0 240) && w569.S1.reg .r8 == some (.load 0 64 8) &&
    popsOk w569.S1 0 pushes32 && writesWithin w569.S1 [] && w569.S1.regions == [248]) = true := by
  decide +kernel

end

end X86.Pilot.AHxBd
