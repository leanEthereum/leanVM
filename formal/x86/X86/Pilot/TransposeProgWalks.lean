module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Spec.CallFrame
public import X86.Code.F.Transpose
public import X86.Code.F.New_call_32
public meta import X86.Code.F.Transpose
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# The walks of `Folded::transpose` (`Transpose`)

Region 0 is the stack, 136 bytes up to the return address's end: the call's return slot at 0, the frame `R` from 8
(`len` at 8, `stride` at 16, `n_lanes` at 24, the closure at 32, the pushes from 80, the return address at 128). The
entry `w0` to the `DIV`; `w13` after it to `__rust_alloc`, to the join (a zero size) or to the capacity trap; `w40`
after `__rust_alloc` to the join or the null trap; `w49` from the join to `dispatch`; `w63` after it to the return,
region 1 the result.
-/

namespace X86.Pilot.TransposeProgWalks

open X86 X86.Sym X86.Code.F.Transpose

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_32.sym

def S0 : SState := init [136] [(.rsp, .ptr 0 128)]
sym_walk w0 := run code jumps [12, 49] 0 S0
/-- Past the `DIV`. -/
def S13 : SState := (divState .W64 .rcx (leafState (run code jumps [12, 49] 0 S0) 0 S0)).getD S0
sym_walk w13 := run code jumps [12, 49] 13 S13
def S40 : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w40 := run code jumps [49] 40 S40
def S49 : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w49 := run code jumps [] 49 S49
def S63 : SState := (init [136, 40] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
sym_walk w63 := run code jumps [] 63 S63

/-- `len`, `stride`, `n_lanes * stride`, its bytes, the chunks, over the entry's registers. -/
def lS : Sym := .bin .udiv .W64 (.reg .rdx) (.reg .rcx)
def strS : Sym := .bin .and .W64 (.bin .add .W64 (.lit 7) lS) (.lit 1152921504606846968)
def totS : Sym := .bin .mul .W64 strS (.reg .rcx)
def byS : Sym := .bin .shl .W64 totS (.lit 4)
def chS : Sym := .bin .shr .W64 totS (.lit 3)
/-- `x > c`, from `seta`. -/
def gtC (x : Sym) (c : Nat) : SBool := .and (.not (.cmp .ult .W64 x (.lit c))) (.not (.cmp .eq .W64 x (.lit c)))
/-- The capacity check's flag byte zero. -/
def capC : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (gtC byS 9223372036854775800) (.lit 1)
    (.lit 0))) (.bin .merge .W8 (.lit 1152921504606846968) (.ite (gtC totS 1152921504606846968) (.lit 1) (.lit 0))))
    (.lit 0)
/-- The size zero. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 byS byS) (.lit 0)

/-- The frame's words before the closure. -/
def frameOk (S : SState) : Bool :=
  loadSym S.mem 0 8 8 == lS && loadSym S.mem 0 16 8 == strS && loadSym S.mem 0 24 8 == .reg .rcx &&
    loadSym S.mem 0 80 8 == .reg .rbx && loadSym S.mem 0 88 8 == .reg .r12 && loadSym S.mem 0 96 8 == .reg .r13 &&
    loadSym S.mem 0 104 8 == .reg .r14 && loadSym S.mem 0 112 8 == .reg .r15 && loadSym S.mem 0 120 8 == .reg .rbp &&
    loadSym S.mem 0 128 8 == .load 0 128 8

theorem w0_ok : (w0.S0.getR (.low .rdx .W64) == some (.lit 0) && keeps w0.S0 [.rcx]) = true := by
  decide +kernel

theorem w0_d : (divState .W64 .rcx w0.S0).isSome = true := by decide +kernel
theorem l0 : leafState (run code jumps [12, 49] 0 S0) 0 S0 = w0.S0 := by rw [w0]; rfl

theorem w13_ok : (w13.S0.reg .rbx == some (.reg .rdi) && w13.S0.reg .rbp == some (.lit 8) &&
    w13.S0.reg .r12 == some chS && w13.S0.reg .r13 == some (.lit 0) && w13.S0.reg .r14 == some totS &&
    w13.S0.reg .r15 == some (.reg .rdx) && keeps w13.S0 [.rsi] && w13.S0.reg .rsp == some (.ptr 0 8) &&
    frameOk w13.S0 && writesWithin w13.S0 [(0, 8, 32), (0, 80, 128)] && w13.S0.regions == [136] &&
    w13.S1.reg .rdi == some byS && w13.S1.reg .rsi == some (.lit 8) && w13.S1.reg .rbx == some (.reg .rdi) &&
    w13.S1.reg .r12 == some chS && w13.S1.reg .r13 == some (.reg .rsi) && w13.S1.reg .r14 == some totS &&
    w13.S1.reg .r15 == some (.reg .rdx) && keeps w13.S1 [.rbp] && w13.S1.reg .rsp == some (.ptr 0 0) &&
    frameOk w13.S1 && writesWithin w13.S1 [(0, 0, 32), (0, 80, 128)] && w13.S1.regions == [136]) = true := by
  decide +kernel

theorem w40_ok : (w40.S0.reg .rsi == some (.reg .r13) && w40.S0.reg .rbp == some (.reg .rax) &&
    w40.S0.reg .r13 == some (.reg .r12) && w40.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w40.S0 [.rbx, .r12, .r14, .r15] && w40.S0.mem == [] && w40.S0.regions == [136]) = true := by
  decide +kernel

theorem w49_ok : (w49.S0.reg .rdi == some (.reg .r12) && w49.S0.reg .rsi == some (.un .trunc .W32 (.label taskL)) &&
    w49.S0.reg .rdx == some (.ptr 0 32) && w49.S0.reg .rsp == some (.ptr 0 0) &&
    keeps w49.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w49.S0.mem 0 32 8 == .ptr 0 16 &&
    loadSym w49.S0.mem 0 40 8 == .ptr 0 8 && loadSym w49.S0.mem 0 48 8 == .reg .rsi &&
    loadSym w49.S0.mem 0 56 8 == .reg .r15 && loadSym w49.S0.mem 0 64 8 == .ptr 0 24 &&
    loadSym w49.S0.mem 0 72 8 == .reg .rbp && writesWithin w49.S0 [(0, 0, 8), (0, 32, 80)] &&
    w49.S0.regions == [136]) = true := by
  decide +kernel

/-- The pops: each callee-saved register from its push. -/
def pops : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

theorem w63_ok : (w63.S0.reg .rsp == some (.ptr 0 136) && popsOk w63.S0 0 pops &&
    loadSym w63.S0.mem 1 0 8 == .bin .shl .W64 (.reg .r13) (.lit 3) && loadSym w63.S0.mem 1 8 8 == .reg .rbp &&
    loadSym w63.S0.mem 1 16 8 == .reg .r14 && loadSym w63.S0.mem 1 24 8 == .load 0 8 8 &&
    loadSym w63.S0.mem 1 32 8 == .load 0 16 8 && writesWithin w63.S0 [(1, 0, 40)] &&
    w63.S0.regions == [136, 40]) = true := by
  decide +kernel

end

end X86.Pilot.TransposeProgWalks
