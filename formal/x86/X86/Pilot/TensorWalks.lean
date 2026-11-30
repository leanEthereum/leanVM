module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.XmulXAt
public import X86.Code.F.Whir_induce_tensor_7ea3d1ab
public meta import X86.Code.F.Whir_induce_tensor_7ea3d1ab
public meta import X86.Sym

/-!
# The walks of `whir_induce::tensor`

Region 0 is the stack: 104 bytes up to the return address's end (the return slot of the calls, the locals
`cap, ptr, len, out, end` at 8 to 40, the pushes, the return address). Cuts: the outer loop's head (27) and the
multiply loop's (46).
-/

namespace X86.Pilot.TensorWalks

open X86 X86.Sym X86.Code.F.Whir_induce_tensor_7ea3d1ab

@[expose] public section

def cuts : List Nat := [27, 34, 46]

/-- The entry. -/
def S0 : SState := init [104] [(.rsp, .ptr 0 96)]
/-- Back from `malloc`: the block (region 1), `out` (region 2). -/
def S13 : SState := ((init [104, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0).withAlias (.reg .rbx) 2 0
/-- The outer head: `s[i]` (region 1). -/
def S27 : SState := (init [104, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
/-- Before `memcpy`. -/
def S34 : SState := init [104] [(.rsp, .ptr 0 8)]
/-- Back from `memcpy`: `out` (region 1). -/
def S39 : SState := (init [104, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 32 8) 1 0
/-- The multiply loop's head: the element (region 1), `out` (region 2), `x` in XMM0. -/
def S46 : SState := (((init [104, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r12) (.reg .rax)) 1
    0).withAlias (.load 0 32 8) 2 0).setVReg .mm0 (some (.lanes4 (.reg .r15) (.lit 0) (.lit 0) (.lit 0)))
/-- Back from `grow_amortized`. -/
def S83 : SState := init [104] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w13 := run code jumps cuts 13 S13
sym_walk w27 := run code jumps cuts 27 S27
sym_walk w34 := run code jumps cuts 34 S34
sym_walk w39 := run code jumps cuts 39 S39
sym_walk w46 := run code jumps cuts 46 S46
sym_walk w83 := run code jumps cuts 83 S83

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The exit's pops. -/
def pops : List (Reg64 × Nat) := [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]

/-- `x` in XMM0, as `vmovq` leaves it. -/
def xV : VSym := .lanes4 (.reg .r15) (.lit 0) (.lit 0) (.lit 0)

/-- The product stored at the element. -/
def prodS : Sym := XmulXAt.redT (.load 1 0 8) (.reg .r15)

theorem w0_ok : (w0.S0.reg .rsp == some (.ptr 0 0) && w0.S0.reg .rdi == some (.lit 8) &&
    w0.S0.reg .rbx == some (.reg .rdi) && w0.S0.reg .r14 == some (.reg .rsi) && w0.S0.reg .r15 == some (.reg .rdx) &&
    keeps w0.S0 [.rbp, .r12, .r13] && loadSym w0.S0.mem 0 48 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 56 8 == .reg .r12 && loadSym w0.S0.mem 0 64 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 72 8 == .reg .r14 && loadSym w0.S0.mem 0 80 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 88 8 == .reg .rbp && loadSym w0.S0.mem 0 96 8 == .load 0 96 8 &&
    writesWithin w0.S0 [(0, 0, 8), (0, 48, 96)] &&
    w0.S0.regions == [104]) = true := by
  decide +kernel

theorem w13_ok : (w13.S1.reg .rsp == some (.ptr 0 104) && popsOk w13.S1 0 pops &&
    loadSym w13.S1.mem 2 0 8 == .lit 1 && loadSym w13.S1.mem 2 8 8 == .reg .rax &&
    loadSym w13.S1.mem 2 16 8 == .lit 1 && loadSym w13.S1.mem 1 0 8 == .lit 1 &&
    writesWithin w13.S1 [(0, 8, 48), (1, 0, 8), (2, 0, 24)] && w13.S1.regions == [104, 8, 24] &&
    w13.S2.reg .rsp == some (.ptr 0 8) && w13.S2.reg .rbx == some (.lit 1) && w13.S2.reg .rbp == some (.lit 1) &&
    w13.S2.reg .r12 == some (.reg .rax) && keeps w13.S2 [.r13, .r14, .r15] &&
    loadSym w13.S2.mem 0 8 8 == .lit 1 && loadSym w13.S2.mem 0 16 8 == .reg .rax &&
    loadSym w13.S2.mem 0 24 8 == .lit 1 && loadSym w13.S2.mem 0 32 8 == .reg .rbx &&
    loadSym w13.S2.mem 0 40 8 == .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r15) (.lit 8)) &&
    loadSym w13.S2.mem 1 0 8 == .lit 1 && writesWithin w13.S2 [(0, 8, 48), (1, 0, 8)] &&
    w13.S2.regions == [104, 8, 24]) = true := by
  decide +kernel

theorem w27_ok : (w27.S0.reg .rsp == some (.ptr 0 0) && w27.S0.reg .rdi == some (.ptr 0 8) &&
    w27.S0.reg .rsi == some (.reg .rbp) && w27.S0.reg .rdx == some (.reg .rbp) && w27.S0.reg .rcx == some (.lit 8) &&
    w27.S0.reg .r8 == some (.lit 8) && w27.S0.reg .r13 == some (.reg .rbp) &&
    w27.S0.reg .r15 == some (.load 1 0 8) && keeps w27.S0 [.rbx, .rbp, .r12, .r14] &&
    writesWithin w27.S0 [(0, 0, 8)] && w27.S0.regions == [104, 8] &&
    w27.S1.reg .rsp == some (.ptr 0 8) && w27.S1.reg .r13 == some (.reg .rbp) &&
    w27.S1.reg .r15 == some (.load 1 0 8) && keeps w27.S1 [.rbx, .rbp, .r12, .r14] &&
    w27.S1.mem == [] && w27.S1.regions == [104, 8]) = true := by
  decide +kernel

theorem w83_ok : (w83.S1.reg .rsp == some (.ptr 0 8) && w83.S1.reg .rbx == some (.load 0 8 8) &&
    w83.S1.reg .r12 == some (.load 0 16 8) && w83.S1.reg .r13 == some (.load 0 24 8) &&
    keeps w83.S1 [.rbp, .r14, .r15] && w83.S1.mem == [] && w83.S1.regions == [104]) = true := by
  decide +kernel

theorem w34_ok : (w34.S0.reg .rsp == some (.ptr 0 0) &&
    w34.S0.reg .rdi == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r13) (.lit 8))) &&
    w34.S0.reg .rsi == some (.reg .r12) && w34.S0.reg .rdx == some (.bin .mul .W64 (.reg .rbp) (.lit 8)) &&
    csOk w34.S0 && writesWithin w34.S0 [(0, 0, 8)] && w34.S0.regions == [104]) = true := by
  decide +kernel

theorem w39_ok : (w39.S2.reg .rsp == some (.ptr 0 8) &&
    w39.S2.reg .rax == some (.bin .and .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.reg .rbp)) (.lit 4))
      (.lit 18446744073709551608)) &&
    w39.S2.reg .rcx == some (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.reg .rbp)) (.lit 8)) &&
    w39.S2.reg .rbp == some (.bin .add .W64 (.reg .r13) (.reg .rbp)) && keeps w39.S2 [.rbx, .r12, .r13, .r14, .r15] &&
    loadSym w39.S2.mem 0 24 8 == .bin .add .W64 (.reg .r13) (.reg .rbp) && w39.S2.vreg .mm0 == some xV &&
    writesWithin w39.S2 [(0, 24, 32)] && w39.S2.regions == [104, 24]) = true := by
  decide +kernel

theorem w46_ok : (w46.S0.reg .rsp == some (.ptr 0 8) && w46.S0.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    keeps w46.S0 [.rcx, .rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w46.S0.mem 1 0 8 == prodS &&
    w46.S0.vreg .mm0 == some xV && writesWithin w46.S0 [(1, 0, 8)] && w46.S0.regions == [104, 8, 24] &&
    w46.S1.reg .rsp == some (.ptr 0 8) && w46.S1.reg .r14 == some (.bin .add .W64 (.lit 8) (.reg .r14)) &&
    keeps w46.S1 [.rbx, .rbp, .r12, .r13, .r15] && loadSym w46.S1.mem 1 0 8 == prodS &&
    writesWithin w46.S1 [(1, 0, 8)] && w46.S1.regions == [104, 8, 24] &&
    w46.S2.reg .rsp == some (.ptr 0 104) && popsOk w46.S2 0 pops && loadSym w46.S2.mem 1 0 8 == prodS &&
    loadSym w46.S2.mem 2 0 8 == .load 0 8 8 && loadSym w46.S2.mem 2 8 8 == .load 0 16 8 &&
    loadSym w46.S2.mem 2 16 8 == .load 0 24 8 && writesWithin w46.S2 [(1, 0, 8), (2, 0, 24)] &&
    w46.S2.regions == [104, 8, 24]) = true := by
  decide +kernel

end

end X86.Pilot.TensorWalks
