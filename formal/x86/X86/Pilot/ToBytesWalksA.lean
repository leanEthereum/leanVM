module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.To_bytes
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# The walks of `AggregateProof::to_bytes`: the entry, the point, the stream, the exit

Drafted by `scripts/walkgen.py To_bytes --no-unroll --cuts ...` (the cuts are the contract's cut points). Walk `wI`
starts at directive `I`; region 0 is the stack, 288 bytes up to the return address's end (`B G m`), RSP at its
offset; further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The cuts. -/
def cuts : List Nat :=
  [28, 38, 70, 86, 102, 131, 145, 156, 161, 170, 191, 203, 215, 223, 234, 251, 266, 284, 314, 328, 343, 351, 382, 411,
    430, 442, 453, 466, 485, 501, 513]

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := ((init [288, 24] [(.rsp, .ptr 0 280)]).withAlign 0 4).withAlias (.reg .rsi) 1 0
/-- Walk `w15` from directive 15, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S15 : SState := ((init [288, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- Walk `w28` from directive 28, `.LTo_bytes_3:`; regions 1 at `.reg .rbx`. -/
def S28 : SState := ((init [288, 16] [(.r12, .ptr 0 32), (.r14, .ptr 0 48), (.r15, .ptr 0 120), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w35` from directive 35, `addq $16, %rbx`. -/
def S35 : SState := (init [288] [(.r12, .ptr 0 32), (.r14, .ptr 0 48), (.r15, .ptr 0 120), (.rsp, .ptr 0
    16)]).withAlign 0 4
/-- Walk `w38` from directive 38, `.LTo_bytes_4:`; regions 1 at `.reg .rbp`. -/
def S38 : SState := ((init [288, 72] [(.r12, .ptr 0 32), (.r15, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.reg .rbp) 1 0
/-- Walk `w60` from directive 60, `testq %rbx, %rbx`; regions 1 at `.load 0 24 8`. -/
def S60 : SState := ((init [288, 40] [(.r12, .ptr 0 32), (.r15, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.load 0 24 8) 1 0
/-- Walk `w70` from directive 70, `.LTo_bytes_8:`; regions 1 at `.reg .rbp`. -/
def S70 : SState := ((init [288, 8] [(.r12, .ptr 0 120), (.r13, .ptr 0 32), (.r14, .ptr 0 40), (.r15, .ptr 0 40),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w77` from directive 77, `movq 8(%rbp), %rax`; regions 1 at `.reg .rbp`. -/
def S77 : SState := ((init [288, 16] [(.r12, .ptr 0 120), (.r13, .ptr 0 32), (.r14, .ptr 0 40), (.r15, .ptr 0 40),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w83` from directive 83, `addq $16, %rbp`. -/
def S83 : SState := (init [288] [(.r12, .ptr 0 120), (.r13, .ptr 0 32), (.r14, .ptr 0 40), (.r15, .ptr 0 40), (.rsp,
    .ptr 0 16)]).withAlign 0 4
/-- Walk `w86` from directive 86, `.LTo_bytes_9:`. -/
def S86 : SState := (init [288] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w93` from directive 93, `testq %rbx, %rbx`; regions 1 at `.load 0 24 8`. -/
def S93 : SState := ((init [288, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 24 8) 1 0
/-- Walk `w513` from directive 513, `.LTo_bytes_79:`; regions 1 at `.load 0 176 8`. -/
def S513 : SState := ((init [288, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 176 8) 1 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w15 := run code jumps cuts 15 S15
sym_walk w28 := run code jumps cuts 28 S28
sym_walk w35 := run code jumps cuts 35 S35
sym_walk w38 := run code jumps cuts 38 S38
sym_walk w60 := run code jumps cuts 60 S60
sym_walk w70 := run code jumps cuts 70 S70
sym_walk w77 := run code jumps cuts 77 S77
sym_walk w83 := run code jumps cuts 83 S83
sym_walk w86 := run code jumps cuts 86 S86
sym_walk w93 := run code jumps cuts 93 S93
sym_walk w513 := run code jumps cuts 513 S513

theorem w0_ok : (keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w0.S0.reg .rbx == some (.load 1 8 8) && w0.S0.reg .rdi == some (.lit 8) && w0.S0.reg .rbp == some (.reg .rsi) &&
    w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r13 == some (.load 1 16 8) && w0.S0.reg .r14 == some (.lit 8) &&
    loadSym w0.S0.mem 0 8 8 == .retAddr && loadSym w0.S0.mem 0 176 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 232 8 == .reg .rbx && loadSym w0.S0.mem 0 240 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 248 8 == .reg .r13 && loadSym w0.S0.mem 0 256 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 264 8 == .reg .r15 && loadSym w0.S0.mem 0 272 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 8, 16), (0, 176, 184), (0, 232, 280)] && w0.S0.regions == [288, 24]) = true := by
  decide +kernel

theorem w15_ok : (csOk w15.S0 && keeps w15.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w15.S0.reg .rsp == some (.ptr 0 16) && w15.S0.mem == [] && w15.S0.regions == [288, 8] && csOk w15.S1 &&
    keeps w15.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w15.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w15.S1.mem 0 136 8 == .reg .r14 && loadSym w15.S1.mem 1 0 8 == .reg .r13 &&
    loadSym w15.S1.mem 0 128 8 == .reg .rax && loadSym w15.S1.mem 0 120 8 == .reg .r14 &&
    writesWithin w15.S1 [(0, 120, 144), (1, 0, 8)] && w15.S1.regions == [288, 8] &&
    keeps w15.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w15.S2.reg .rsp == some (.ptr 0 16) && w15.S2.reg .r12 == some (.ptr 0 32) &&
    w15.S2.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.reg .r13) (.lit 4))) &&
    w15.S2.reg .r14 == some (.ptr 0 48) && w15.S2.reg .r15 == some (.ptr 0 120) &&
    loadSym w15.S2.mem 0 136 8 == .reg .r14 && loadSym w15.S2.mem 1 0 8 == .reg .r13 &&
    loadSym w15.S2.mem 0 128 8 == .reg .rax && loadSym w15.S2.mem 0 120 8 == .reg .r14 &&
    writesWithin w15.S2 [(0, 120, 144), (1, 0, 8)] && w15.S2.regions == [288, 8]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w28.S0.reg .rdx == some (.ptr 0 48) && w28.S0.reg .rsi == some (.ptr 0 32) &&
    w28.S0.reg .rdi == some (.ptr 0 120) && w28.S0.reg .rsp == some (.ptr 0 8) &&
    w28.S0.reg .r12 == some (.ptr 0 32) && w28.S0.reg .r14 == some (.ptr 0 48) &&
    w28.S0.reg .r15 == some (.ptr 0 120) && loadSym w28.S0.mem 0 8 8 == .retAddr &&
    loadSym w28.S0.mem 0 40 8 == .load 1 8 8 && loadSym w28.S0.mem 0 32 8 == .load 1 0 8 &&
    writesWithin w28.S0 [(0, 8, 16), (0, 32, 48)] && w28.S0.regions == [288, 16]) = true := by
  decide +kernel

theorem w35_ok : (keeps w35.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w35.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w35.S0.reg .rsp == some (.ptr 0 16) &&
    w35.S0.reg .r12 == some (.ptr 0 32) && w35.S0.reg .r14 == some (.ptr 0 48) &&
    w35.S0.reg .r15 == some (.ptr 0 120) && w35.S0.mem == [] && w35.S0.regions == [288]) = true := by
  decide +kernel

theorem w38_ok : (keeps w38.S0 [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w38.S0.reg .rdx == some (.load 1 64 8) && w38.S0.reg .rsp == some (.ptr 0 16) &&
    w38.S0.reg .r12 == some (.ptr 0 32) && w38.S0.reg .r15 == some (.ptr 0 120) && w38.S0.mem == [] &&
    w38.S0.regions == [288, 72] && keeps w38.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
w38.S1.reg .rax == some (.ite (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.load 1 40 8) (.lit 32)) (.bin .shr .W64
      (.load 1 40 8) (.lit 32))) (.lit 0)) (.bin .shl .W64 (.load 1 40 8) (.lit 32)) (.lit 513)) &&
    w38.S1.reg .rbx == some (.load 1 40 8) && w38.S1.reg .rcx == some (.bin .shl .W64 (.load 1 40 8) (.lit 32)) &&
    w38.S1.reg .rdx == some (.load 1 64 8) && w38.S1.reg .rsp == some (.ptr 0 16) &&
    w38.S1.reg .r12 == some (.ptr 0 32) && w38.S1.reg .r15 == some (.ptr 0 120) && w38.S1.mem == [] &&
    w38.S1.regions == [288, 72] && keeps w38.S2 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w38.S2.reg .rbx == some (.load 1 40 8) && w38.S2.reg .rcx == some (.bin .shl .W64 (.load 1 40 8) (.lit 32)) &&
    w38.S2.reg .rdx == some (.ptr 0 36) && w38.S2.reg .rsi == some (.ptr 0 32) &&
    w38.S2.reg .rdi == some (.ptr 0 120) && w38.S2.reg .rsp == some (.ptr 0 8) &&
    w38.S2.reg .r12 == some (.ptr 0 32) && w38.S2.reg .r15 == some (.ptr 0 120) &&
    loadSym w38.S2.mem 0 8 8 == .retAddr && loadSym w38.S2.mem 0 24 8 == .reg .rbp &&
    loadSym w38.S2.mem 0 72 8 == .load 1 64 8 && writesWithin w38.S2 [(0, 8, 16), (0, 24, 36), (0, 72, 80)] &&
    w38.S2.regions == [288, 72]) = true := by
  decide +kernel

theorem w60_ok : (keeps w60.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w60.S0.reg .rsp == some (.ptr 0 16) && w60.S0.reg .r12 == some (.ptr 0 32) &&
    w60.S0.reg .r15 == some (.ptr 0 120) && w60.S0.mem == [] && w60.S0.regions == [288, 40] &&
    keeps w60.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w60.S1.reg .rax == some (.load 0 24 8) &&
    w60.S1.reg .rbx == some (.bin .add .W64 (.load 1 32 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))) &&
    w60.S1.reg .rbp == some (.load 1 32 8) && w60.S1.reg .rsp == some (.ptr 0 16) &&
    w60.S1.reg .r12 == some (.ptr 0 120) && w60.S1.reg .r13 == some (.ptr 0 32) &&
    w60.S1.reg .r14 == some (.ptr 0 40) && w60.S1.reg .r15 == some (.ptr 0 40) && w60.S1.mem == [] &&
    w60.S1.regions == [288, 40]) = true := by
  decide +kernel

theorem w70_ok : (keeps w70.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11] && w70.S0.reg .rax == some (.load 1 0 8) &&
    w70.S0.reg .rdx == some (.ptr 0 40) && w70.S0.reg .rsi == some (.ptr 0 32) &&
    w70.S0.reg .rdi == some (.ptr 0 120) && w70.S0.reg .rsp == some (.ptr 0 8) &&
    w70.S0.reg .r12 == some (.ptr 0 120) && w70.S0.reg .r13 == some (.ptr 0 32) &&
    w70.S0.reg .r14 == some (.ptr 0 40) && w70.S0.reg .r15 == some (.ptr 0 40) &&
    loadSym w70.S0.mem 0 8 8 == .retAddr && loadSym w70.S0.mem 0 32 8 == .load 1 0 8 &&
    writesWithin w70.S0 [(0, 8, 16), (0, 32, 40)] && w70.S0.regions == [288, 8]) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11] && w77.S0.reg .rax == some (.load 1 8 8) &&
    w77.S0.reg .rdx == some (.ptr 0 40) && w77.S0.reg .rsi == some (.ptr 0 32) &&
    w77.S0.reg .rdi == some (.ptr 0 120) && w77.S0.reg .rsp == some (.ptr 0 8) &&
    w77.S0.reg .r12 == some (.ptr 0 120) && w77.S0.reg .r13 == some (.ptr 0 32) &&
    w77.S0.reg .r14 == some (.ptr 0 40) && w77.S0.reg .r15 == some (.ptr 0 40) &&
    loadSym w77.S0.mem 0 8 8 == .retAddr && loadSym w77.S0.mem 0 32 8 == .load 1 8 8 &&
    writesWithin w77.S0 [(0, 8, 16), (0, 32, 40)] && w77.S0.regions == [288, 16]) = true := by
  decide +kernel

theorem w83_ok : (keeps w83.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w83.S0.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w83.S0.reg .rsp == some (.ptr 0 16) &&
    w83.S0.reg .r12 == some (.ptr 0 120) && w83.S0.reg .r13 == some (.ptr 0 32) &&
    w83.S0.reg .r14 == some (.ptr 0 40) && w83.S0.reg .r15 == some (.ptr 0 40) && w83.S0.mem == [] &&
    w83.S0.regions == [288]) = true := by
  decide +kernel

theorem w86_ok : (keeps w86.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w86.S0.reg .rbx == some (.load 0 72 8) && w86.S0.reg .rdx == some (.ptr 0 36) &&
    w86.S0.reg .rsi == some (.ptr 0 32) && w86.S0.reg .rdi == some (.ptr 0 120) &&
    w86.S0.reg .rsp == some (.ptr 0 8) && loadSym w86.S0.mem 0 8 8 == .retAddr &&
    loadSym w86.S0.mem 0 32 4 == .un .trunc .W32 (.load 0 72 8) && writesWithin w86.S0 [(0, 8, 16), (0, 32, 36)] &&
    w86.S0.regions == [288]) = true := by
  decide +kernel

theorem w93_ok : (csOk w93.S0 && keeps w93.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w93.S0.reg .rsp == some (.ptr 0 16) && w93.S0.mem == [] && w93.S0.regions == [288, 64] &&
    keeps w93.S1 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w93.S1.reg .rax == some (.lit 0) && w93.S1.reg .rsi == some (.load 1 56 8) &&
    w93.S1.reg .rsp == some (.ptr 0 16) && w93.S1.reg .r14 == some (.ptr 0 36) &&
loadSym w93.S1.mem 0 168 8 == .bin .add .W64 (.load 1 56 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul
      .W64 (.reg .rbx) (.lit 2))) (.lit 8)) && writesWithin w93.S1 [(0, 168, 176)] &&
    w93.S1.regions == [288, 64]) = true := by
  decide +kernel

theorem w513_ok : (keeps w513.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w513.S0.reg .rax == some (.load 0 136 8) && w513.S0.reg .rbx == some (.load 0 232 8) &&
    w513.S0.reg .rcx == some (.load 0 176 8) && w513.S0.reg .rbp == some (.load 0 272 8) &&
    w513.S0.reg .rsp == some (.ptr 0 288) && w513.S0.reg .r12 == some (.load 0 240 8) &&
    w513.S0.reg .r13 == some (.load 0 248 8) && w513.S0.reg .r14 == some (.load 0 256 8) &&
    w513.S0.reg .r15 == some (.load 0 264 8) && loadSym w513.S0.mem 1 8 8 == .load 0 128 8 &&
    loadSym w513.S0.mem 1 0 8 == .load 0 120 8 && loadSym w513.S0.mem 1 16 8 == .load 0 136 8 &&
    writesWithin w513.S0 [(1, 0, 24)] && w513.S0.regions == [288, 24]) = true := by
  decide +kernel

/-- `w38` from directive 38 with RSP alone: the registers the point loop sets are not the entry's on the short path. -/
def S38b : SState := ((init [288, 72] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0

sym_walk w38b := run code jumps cuts 38 S38b

/-- `usize::try_from` into `u32` as the binary computes it: the value shifted up when it fits, else 513. -/
def cvt (x : Sym) : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 x (.lit 32)) (.bin .shr .W64 x (.lit 32))) (.lit 0))
    (.bin .shl .W64 x (.lit 32)) (.lit 513)

theorem w38b_ok : (w38b.S2.reg .rbx == some (.load 1 40 8) && w38b.S2.reg .rdx == some (.ptr 0 36) &&
    w38b.S2.reg .rsi == some (.ptr 0 32) && w38b.S2.reg .rdi == some (.ptr 0 120) &&
    w38b.S2.reg .rsp == some (.ptr 0 8) && keeps w38b.S2 [.rbp, .r12, .r13, .r14, .r15] &&
    loadSym w38b.S2.mem 0 8 8 == .retAddr && loadSym w38b.S2.mem 0 24 8 == .reg .rbp &&
    loadSym w38b.S2.mem 0 72 8 == .load 1 64 8 &&
    loadSym w38b.S2.mem 0 32 4 == .un .trunc .W32 (.bin .shr .W64 (cvt (.load 1 40 8)) (.lit 32)) &&
    writesWithin w38b.S2 [(0, 8, 16), (0, 24, 36), (0, 72, 80)] && w38b.S2.regions == [288, 72]) = true := by
  decide +kernel

/-- `w60` from directive 60 with RSP alone (as `w38b`). -/
def S60b : SState := ((init [288, 40] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 24 8) 1 0

sym_walk w60b := run code jumps cuts 60 S60b

theorem w60b_ok : (w60b.S0.reg .rsp == some (.ptr 0 16) && w60b.S0.mem == [] && w60b.S0.regions == [288, 40] &&
    w60b.S1.reg .rbp == some (.load 1 32 8) &&
    w60b.S1.reg .rbx == some (.bin .add .W64 (.load 1 32 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))) &&
    w60b.S1.reg .rsp == some (.ptr 0 16) && w60b.S1.reg .r12 == some (.ptr 0 120) &&
    w60b.S1.reg .r13 == some (.ptr 0 32) && w60b.S1.reg .r14 == some (.ptr 0 40) &&
    w60b.S1.reg .r15 == some (.ptr 0 40) && w60b.S1.mem == [] && w60b.S1.regions == [288, 40]) = true := by
  decide +kernel

/-- The exit's pops. -/
def pops : List (Reg64 × Nat) := [(.rbx, 232), (.r12, 240), (.r13, 248), (.r14, 256), (.r15, 264), (.rbp, 272)]

theorem w513_pops : popsOk w513.S0 0 pops = true := by decide +kernel

theorem w0_ret : (loadSym w0.S0.mem 0 280 8 == .load 0 280 8) = true := by decide +kernel

end

end X86.Pilot.ToBytesWalksA
