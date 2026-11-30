module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Try_map_cffc5a46
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# The walks of `[&[Block]; 3]::map(layout)` (`Try_map`)

Region 0 is the stack: 216 bytes up to the return address's end (its base `B` is the callees' RSP). Cuts: the turn's
head (13), the copy loop's head (42), the call to `stack_offsets` (52), the stores after the turn's calls (67). `wS0`,
`wS1`, `wS2` are the stores of turns 0, 1, 2 (RBP the turn, so the slot's address folds); the last returns.
-/

namespace X86.Pilot.TmWalks

open X86 X86.Sym X86.Code.F.Try_map_cffc5a46

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [13, 42, 52, 67]

/-- `isize::MAX - 7`, the largest byte size of a `Vec<usize>`. -/
def K : Nat := 9223372036854775800

def S0 : SState := init [216] [(.rsp, .ptr 0 208)]
def S13 : SState :=
  (init [216, 16] [(.rbx, .ptr 0 32), (.rsp, .ptr 0 8), (.rcx, .lit K)]).withAlias (.reg .r14) 1 0
def S28 : SState := init [216] [(.rbx, .ptr 0 32), (.rsp, .ptr 0 8)]
def S42 : SState := ((init [216, 8, 8] [(.rbx, .ptr 0 32), (.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias
    (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rax) (.lit 8))) 2 0
def S52 : SState := init [216] [(.rbx, .ptr 0 32), (.rsp, .ptr 0 8)]
def S57 : SState := init [216] [(.rsp, .ptr 0 8)]
def SS0 : SState := init [216] [(.rsp, .ptr 0 8), (.rbp, .lit 0)]
def SS1 : SState := init [216] [(.rsp, .ptr 0 8), (.rbp, .lit 1)]
def SS2 : SState := (init [216, 96] [(.rsp, .ptr 0 8), (.rbp, .lit 2)]).withAlias (.load 0 16 8) 1 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w13 := run code jumps cuts 13 S13
sym_walk w28 := run code jumps cuts 28 S28
sym_walk w42 := run code jumps cuts 42 S42
sym_walk w52 := run code jumps cuts 52 S52
sym_walk w57 := run code jumps cuts 57 S57
sym_walk w66 := run code jumps cuts 66 S57
sym_walk wS0 := run code jumps cuts 67 SS0
sym_walk wS1 := run code jumps cuts 67 SS1
sym_walk wS2 := run code jumps cuts 67 SS2

/-- `8 n` as the binary computes it, `n` the slice's length. -/
def m8 : Sym := .bin .mul .W64 (.load 1 8 8) (.lit 8)
/-- The overflow test: `n >> 61 != 0` or `8 n > isize::MAX - 7`, as a byte flag. -/
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit K) (.ite (.and
    (.not (.cmp .ult .W64 m8 (.lit K))) (.not (.cmp .eq .W64 m8 (.lit K))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.load 1 8 8) (.lit 61))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.load 1 8 8) (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

theorem w0_ok : (keeps w0.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S0.reg .rbx == some (.ptr 0 32) && w0.S0.reg .rcx == some (.lit K) &&
    w0.S0.reg .rbp == some (.lit 0) && w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r14 == some (.reg .rsi) &&
    loadSym w0.S0.mem 0 16 8 == .reg .rdi && loadSym w0.S0.mem 0 160 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 168 8 == .reg .r12 && loadSym w0.S0.mem 0 176 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 184 8 == .reg .r14 && loadSym w0.S0.mem 0 192 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 200 8 == .reg .rbp && loadSym w0.S0.mem 0 208 8 == .load 0 208 8 &&
    writesWithin w0.S0 [(0, 16, 24), (0, 160, 208)] &&
    w0.S0.regions == [216]) = true := by
  decide +kernel

theorem w13_ok : (w13.S0.regions == [216, 16] &&
    keeps w13.S1 [.rbp, .r14] && w13.S1.reg .rbx == some (.ptr 0 32) && w13.S1.reg .rsp == some (.ptr 0 8) &&
    w13.S1.reg .r13 == some (.lit 8) && w13.S1.reg .r12 == some (.lit 0) &&
    loadSym w13.S1.mem 0 24 8 == .lit 0 && writesWithin w13.S1 [(0, 24, 32)] && w13.S1.regions == [216, 16] &&
    w13.S2.regions == [216, 16] &&
    keeps w13.S3 [.rbp, .r14] && w13.S3.reg .rbx == some (.ptr 0 32) && w13.S3.reg .rdi == some m8 &&
    w13.S3.reg .rsi == some (.lit 8) && w13.S3.reg .rsp == some (.ptr 0 0) &&
    w13.S3.reg .r12 == some (.load 1 8 8) && w13.S3.reg .r15 == some (.load 1 0 8) &&
    loadSym w13.S3.mem 0 0 8 == .retAddr && writesWithin w13.S3 [(0, 0, 8)] &&
    w13.S3.regions == [216, 16]) = true := by
  decide +kernel

theorem w28_ok : (w28.S0.regions == [216] && w28.S1.regions == [216] &&
    keeps w28.S2 [.rbp, .r12, .r14] && w28.S2.reg .rax == some (.lit 0) &&
    w28.S2.reg .rbx == some (.ptr 0 32) && w28.S2.reg .rsp == some (.ptr 0 8) &&
    w28.S2.reg .r13 == some (.reg .rax) && w28.S2.reg .r15 == some (.bin .add .W64 (.lit 64) (.reg .r15)) &&
    loadSym w28.S2.mem 0 24 8 == .reg .r12 && writesWithin w28.S2 [(0, 24, 32)] &&
    w28.S2.regions == [216]) = true := by
  decide +kernel

theorem w42_ok : (keeps w42.S0 [.rbp, .r12, .r13, .r14] &&
    w42.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && w42.S0.reg .rbx == some (.ptr 0 32) &&
    w42.S0.reg .rsp == some (.ptr 0 8) && w42.S0.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w42.S0.mem 2 0 8 == .load 1 0 8 && writesWithin w42.S0 [(2, 0, 8)] &&
    w42.S0.regions == [216, 8, 8]) = true := by
  decide +kernel

theorem w52_ok : (keeps w52.S0 [.rbp, .r12, .r13, .r14] && w52.S0.reg .rdx == some (.reg .r12) &&
    w52.S0.reg .rsi == some (.reg .r13) && w52.S0.reg .rdi == some (.ptr 0 32) &&
    w52.S0.reg .rsp == some (.ptr 0 0) && loadSym w52.S0.mem 0 0 8 == .retAddr &&
    writesWithin w52.S0 [(0, 0, 8)] && w52.S0.regions == [216]) = true := by
  decide +kernel

theorem w57_ok : (keeps w57.S0 [.rbp, .r13, .r14] && w57.S0.reg .rbx == some (.load 0 48 8) &&
    w57.S0.reg .rcx == some (.load 0 56 8) && w57.S0.reg .rsp == some (.ptr 0 8) &&
    w57.S0.reg .r12 == some (.load 0 40 8) && w57.S0.reg .r15 == some (.load 0 32 8) &&
    w57.S0.mem == [] && w57.S0.regions == [216] &&
    keeps w57.S1 [.rbp, .r14] && w57.S1.reg .rbx == some (.load 0 48 8) &&
    w57.S1.reg .rdi == some (.reg .r13) && w57.S1.reg .rsp == some (.ptr 0 0) &&
    w57.S1.reg .r12 == some (.load 0 40 8) && w57.S1.reg .r13 == some (.load 0 56 8) &&
    w57.S1.reg .r15 == some (.load 0 32 8) && loadSym w57.S1.mem 0 0 8 == .retAddr &&
    writesWithin w57.S1 [(0, 0, 8)] && w57.S1.regions == [216]) = true := by
  decide +kernel

theorem w66_ok : (keeps w66.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w66.S0.reg .rcx == some (.reg .r13) &&
    w66.S0.reg .rsp == some (.ptr 0 8) && w66.S0.mem == [] && w66.S0.regions == [216]) = true := by
  decide +kernel

theorem wS0_ok : (keeps wS0.S0 [.r12, .r13, .r15] && wS0.S0.reg .rbx == some (.ptr 0 32) &&
    wS0.S0.reg .rcx == some (.lit K) && wS0.S0.reg .rbp == some (.lit 1) && wS0.S0.reg .rsp == some (.ptr 0 8) &&
    wS0.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    loadSym wS0.S0.mem 0 64 8 == .reg .r15 && loadSym wS0.S0.mem 0 72 8 == .reg .r12 &&
    loadSym wS0.S0.mem 0 80 8 == .reg .rbx && loadSym wS0.S0.mem 0 88 8 == .reg .rcx &&
    writesWithin wS0.S0 [(0, 64, 96)] && wS0.S0.regions == [216]) = true := by
  decide +kernel

theorem wS1_ok : (keeps wS1.S0 [.r12, .r13, .r15] && wS1.S0.reg .rbx == some (.ptr 0 32) &&
    wS1.S0.reg .rcx == some (.lit K) && wS1.S0.reg .rbp == some (.lit 2) && wS1.S0.reg .rsp == some (.ptr 0 8) &&
    wS1.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    loadSym wS1.S0.mem 0 96 8 == .reg .r15 && loadSym wS1.S0.mem 0 104 8 == .reg .r12 &&
    loadSym wS1.S0.mem 0 112 8 == .reg .rbx && loadSym wS1.S0.mem 0 120 8 == .reg .rcx &&
    writesWithin wS1.S0 [(0, 96, 128)] && wS1.S0.regions == [216]) = true := by
  decide +kernel

theorem wS2_ok : (wS2.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk wS2.S0 0 [(.rbx, 160), (.r12, 168), (.r13, 176), (.r14, 184), (.r15, 192), (.rbp, 200)] &&
    (List.range 8).all (fun t => loadSym wS2.S0.mem 1 (8 * t) 8 == .load 0 (64 + 8 * t) 8) &&
    loadSym wS2.S0.mem 1 64 8 == .reg .r15 && loadSym wS2.S0.mem 1 72 8 == .reg .r12 &&
    loadSym wS2.S0.mem 1 80 8 == .reg .rbx && loadSym wS2.S0.mem 1 88 8 == .reg .rcx &&
    writesWithin wS2.S0 [(0, 128, 160), (1, 0, 96)] && wS2.S0.regions == [216, 96]) = true := by
  decide +kernel

end

end X86.Pilot.TmWalks
