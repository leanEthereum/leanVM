module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.ColKappaWalks
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Pilot.ColKappaWalks
public meta import X86.Sym

/-!
# The walks of `cpu::finish_claims`

Region 0 is the frame: 192 bytes from 8 below RSP after the prologue (the call slot) to the stack argument's end.
`w0`: the entry, to the bus loop's head (31) or the tables' (50); `w31`: a bus claim's bounds test and the call of
`push_claim`; `w41`: the bus loop's increment; `w50`: a table's base and width (regions 1 and 2 the tables' entries);
`w56`: a column's test, the bounds test of `taus[t]` (region 1 from `l + 8 t`) and the call; `w69`: the column's
increment; `w73`: the table's increment, the call of `from_elem`; `w83`: its result, `point[0] = r`; `w97a`, `w97b`:
the two public-input claims' calls; `w106a`, `w106b`: the loop's test, the result moved to `out` (region 1), `free`.
-/

namespace X86.Pilot.SweepFCWalks

open X86.Sym X86.Cfg X86.Code.F.Cpu_finish_claims_232c408a X86.Pilot.ColKappa

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [31, 50, 56, 73, 97]

/-- The bus claim at `claims + 16 j`. -/
def busA : Sym := .bin .add .W64 (.reg .rbp) (.reg .rbx)
/-- `GLOBAL_COLUMN_BASES[t]` and `TABLE_WIDTHS[t]`. -/
def tA : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.label t8L)
def tB : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.label t9L)
/-- `l + 8 t`, `taus[t]` at 112. -/
def tauA : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r13) (.lit 8))

def S0 : SState := init [192, 48, 96] [(.rsp, .ptr 0 176), (.rdx, .ptr 1 0), (.rsi, .ptr 2 0)]
def S31 : SState := (init [192, 16] [(.rsp, .ptr 0 8)]).withAlias busA 1 0
def S41 : SState := init [192] [(.rsp, .ptr 0 8)]
def S50 : SState := ((init [192, 8, 8] [(.rsp, .ptr 0 8)]).withAlias tA 1 0).withAlias tB 2 0
def S56 : SState := (init [192, 120] [(.rsp, .ptr 0 8)]).withAlias tauA 1 0
def S69 : SState := init [192] [(.rsp, .ptr 0 8)]
def S73 : SState := init [192, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def S83 : SState := (init [192, 16] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 8)]).withAlias (.load 0 104 8) 1 0
def S97a : SState := init [192] [(.rsp, .ptr 0 8), (.rbp, .lit 0), (.r13, .ptr 0 24)]
def S97b : SState := init [192] [(.rsp, .ptr 0 8), (.rbp, .lit 1), (.r13, .ptr 0 24)]
def S106a : SState := init [192] [(.rsp, .ptr 0 8), (.rbp, .lit 1)]
def S106b : SState := (init [192, 24] [(.rsp, .ptr 0 8), (.rbp, .lit 2)]).withAlias (.load 0 64 8) 1 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w31 := run code jumps cuts 31 S31
sym_walk w41 := run code jumps cuts 41 S41
sym_walk w50 := run code jumps cuts 50 S50
sym_walk w56 := run code jumps cuts 56 S56
sym_walk w69 := run code jumps cuts 69 S69
sym_walk w73 := run code jumps cuts 73 S73
sym_walk w83 := run code jumps cuts 83 S83
sym_walk w97a := run code jumps cuts 97 S97a
sym_walk w97b := run code jumps cuts 97 S97b
sym_walk w106a := run code jumps cuts 106 S106a
sym_walk w106b := run code jumps cuts 106 S106b

/-- The entry's writes: `chi`'s length, the empty vector, `r_pi`, `out`, `chi`'s pointer, the pushes. -/
def wr0 : List (Nat × Sym) :=
  [(16, .reg .r8), (24, .lit 0), (32, .lit 8), (40, .lit 0), (48, .load 0 184 8), (56, .reg .r9), (64, .reg .rdi),
    (88, .reg .rcx), (128, .reg .rbx), (136, .reg .r12), (144, .reg .r13), (152, .reg .r14), (160, .reg .r15),
    (168, .reg .rbp)]

def pushes : List (Reg64 × Nat) := [(.rbx, 128), (.r12, 136), (.r13, 144), (.r14, 152), (.r15, 160), (.rbp, 168)]

theorem w0_ok : (w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r12 == some (.ptr 2 0) &&
    w0.S0.reg .r13 == some (.lit 0) && w0.S0.reg .r14 == some (.load 2 80 8) &&
    w0.S0.reg .r15 == some (.load 2 88 8) && symsAt w0.S0 0 192 wr0 &&
    writesWithin w0.S0 [(0, 16, 72), (0, 88, 96), (0, 128, 176)] && w0.S0.regions == [192, 48, 96] &&
    w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .rbx == some (.lit 0) &&
    w0.S1.reg .rbp == some (.load 1 8 8) && w0.S1.reg .r12 == some (.ptr 2 0) &&
    w0.S1.reg .r13 == some (.bin .shl .W64 (.load 1 16 8) (.lit 4)) && w0.S1.reg .r14 == some (.load 2 80 8) &&
    w0.S1.reg .r15 == some (.load 2 88 8) && symsAt w0.S1 0 192 (wr0 ++ [(72, .load 1 32 8), (80, .load 1 40 8)]) &&
    writesWithin w0.S1 [(0, 16, 96), (0, 128, 176)] && w0.S1.regions == [192, 48, 96]) = true := by
  decide +kernel

/-- A call of `push_claim` from the frame's base, the header at 24. -/
def callOk (S : SState) (r8 r9 rcx : Sym) : Bool :=
  S.reg .rdi == some (.ptr 0 24) && S.reg .rsi == some (.reg .r14) && S.reg .rdx == some (.reg .r15) &&
    S.reg .rcx == some rcx && S.reg .r8 == some r8 && S.reg .r9 == some r9 && S.reg .rsp == some (.ptr 0 0) &&
    loadSym S.mem 0 0 8 == .retAddr && writesWithin S [(0, 0, 8)]

theorem w31_ok : (callOk w31.S1 (.load 0 72 8) (.load 1 8 8) (.load 1 0 8) && csOk w31.S1 &&
    w31.S1.regions == [192, 16]) = true := by
  decide +kernel

theorem w41_ok : (w41.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) &&
    w41.S0.reg .r13 == some (.lit 0) && w41.S0.reg .rsp == some (.ptr 0 8) && keeps w41.S0 [.r12, .r14, .r15] &&
    w41.S0.mem == [] && w41.S1.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) &&
    w41.S1.reg .rsp == some (.ptr 0 8) && keeps w41.S1 [.rbp, .r12, .r13, .r14, .r15] && w41.S1.mem == []) =
    true := by
  decide +kernel

theorem w50_ok : (w50.S0.reg .rbx == some (.load 1 0 8) && w50.S0.reg .rbp == some (.load 2 0 8) &&
    w50.S0.reg .rsp == some (.ptr 0 8) && keeps w50.S0 [.r12, .r13, .r14, .r15] && w50.S0.mem == []) = true := by
  decide +kernel

theorem w56_ok : (w56.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w56.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w56.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w56.S0 [.r12, .r13, .r14, .r15] && w56.S0.mem == [] &&
    callOk w56.S2 (.load 0 88 8) (.load 1 112 8) (.reg .rbx) && csOk w56.S2 && w56.S2.regions == [192, 120]) =
    true := by
  decide +kernel

theorem w69_ok : (w69.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w69.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w69.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w69.S0 [.r12, .r13, .r14, .r15] && w69.S0.mem == []) = true := by
  decide +kernel

theorem w73_ok : (w73.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w73.S0.reg .rsp == some (.ptr 0 8) && keeps w73.S0 [.r12, .r15] && w73.S0.reg .r14 == some (.ptr 1 0) &&
    w73.S0.mem == [] &&
    w73.S2.reg .rbx == some (.ptr 0 96) && w73.S2.reg .rdi == some (.ptr 0 96) &&
    w73.S2.reg .rsi == some (.load 1 0 8) && w73.S2.reg .rsp == some (.ptr 0 0) &&
    keeps w73.S2 [.r12, .r15] && w73.S2.reg .r14 == some (.ptr 1 0) && loadSym w73.S2.mem 0 0 8 == .retAddr &&
    writesWithin w73.S2 [(0, 0, 8)] &&
    w73.S2.regions == [192, 8]) = true := by
  decide +kernel

theorem w83_ok : (w83.S1.reg .rbx == some (.load 0 104 8) && w83.S1.reg .rbp == some (.lit 0) &&
    w83.S1.reg .r12 == some (.load 0 112 8) && w83.S1.reg .r13 == some (.ptr 0 24) &&
    w83.S1.reg .rsp == some (.ptr 0 8) && keeps w83.S1 [.r14, .r15] &&
    symsAt w83.S1 0 192 [(16, .load 0 96 8), (112, .lit 0), (120, .lit 1)] &&
    symsAt w83.S1 1 16 [(0, .load 0 56 8), (8, .load 0 48 8)] &&
    writesWithin w83.S1 [(0, 16, 24), (0, 112, 128), (1, 0, 16)] && w83.S1.regions == [192, 16]) = true := by
  decide +kernel

/-- A public-input claim's call: column `load 0 o 8`, the point the `F128` vector in RBX, R12. -/
def piOk (S : SState) (o j : Nat) : Bool :=
  callOk S (.reg .rbx) (.reg .r12) (.load 0 o 8) && S.reg .rbp == some (.lit j) && S.reg .r13 == some (.ptr 0 24) &&
    keeps S [.rbx, .r12, .r14, .r15] && S.regions == [192]

theorem w97a_ok : piOk w97a.S0 112 1 = true := by decide +kernel
theorem w97b_ok : piOk w97b.S0 120 2 = true := by decide +kernel

theorem w106a_ok : (w106a.S0.reg .rbp == some (.lit 1) && w106a.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w106a.S0 [.rbx, .r12, .r13, .r14, .r15] && w106a.S0.mem == []) = true := by
  decide +kernel

/-- The exit's writes: the vector to `out`. -/
def outOk (S : SState) : Bool :=
  symsAt S 1 24 [(0, .load 0 24 8), (8, .load 0 32 8), (16, .load 0 40 8)] && writesWithin S [(1, 0, 24)] &&
    popsOk S 0 pushes && S.regions == [192, 24]

theorem w106b_ok : (outOk w106b.S0 && w106b.S0.reg .rsp == some (.ptr 0 184) && outOk w106b.S1 &&
    w106b.S1.reg .rsp == some (.ptr 0 176) && w106b.S1.reg .rdi == some (.reg .rbx)) = true := by
  decide +kernel

end

end X86.Pilot.SweepFCWalks
