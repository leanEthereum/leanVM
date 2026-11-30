module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Code.F.New_call_7e7516b8
public meta import X86.Code.F.New_call_7e7516b8
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# The walks of `New_call_26`, the pool task of `top_layers`

Cut at the loop's head (26) and the division (38). Region 0 is the stack: 88 bytes up to the return address's end,
RSP at its offset in each walk; region 1 the closure at the entry, `&n_runs`'s target at the head; region 2 `&layer`'s
target at the head. The walk past the division (`wD`) starts from the head walk's leaf through `divState`, in the
head's environment.
-/

namespace X86.Pilot.NC26Walks

open X86.Sym X86.Code.F.New_call_7e7516b8

@[expose] public section

def cuts : List Nat := [26, 38]

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SE : SState := init [88, 48] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]
def SH : SState := ((init [88, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.load 0 16 8) 1 0).withAlias (.reg .rbp) 2 0
def SD : SState := (divState .W64 .rsi (leafState (run code jumps cuts 26 SH) 1 SH)).getD SH
def SB : SState := init [88] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wH := run code jumps cuts 26 SH
sym_walk wD := run code jumps cuts 39 SD
sym_walk wB := run code jumps cuts 44 SB

def pops : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

/-- The chunk's runs, `min(width, rem)`. -/
def minS : Sym := .ite (.cmp .ult .W64 (.reg .rbx) (.reg .r8)) (.reg .rbx) (.reg .r8)

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 88) && writesWithin wE.S0 [(0, 24, 80)] &&
    wE.S0.regions == [88, 48] &&
    wE.S1.reg .rax == some (.reg .rsi) &&
    wE.S1.reg .rbx == some (.load 1 32 8) && wE.S1.reg .rbp == some (.load 1 8 8) &&
    wE.S1.reg .rsp == some (.ptr 0 8) &&
    wE.S1.reg .r8 == some (.bin .sub .W64 (.load 1 40 8) (.bin .mul .W64 (.load 1 32 8) (.reg .rsi))) &&
    wE.S1.reg .r13 == some (.bin .shl .W64 (.load 1 32 8) (.lit 4)) &&
    wE.S1.reg .r15 == some (.bin .add .W64 (.load 1 24 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 32 8)
      (.reg .rsi)) (.lit 4))) && loadSym wE.S1.mem 0 8 8 == .load 1 0 8 && loadSym wE.S1.mem 0 16 8 == .load 1 16 8 &&
    loadSym wE.S1.mem 0 24 8 == .reg .rdx && loadSym wE.S1.mem 0 32 8 == .reg .rbx &&
    loadSym wE.S1.mem 0 40 8 == .reg .r12 && loadSym wE.S1.mem 0 48 8 == .reg .r13 &&
    loadSym wE.S1.mem 0 56 8 == .reg .r14 && loadSym wE.S1.mem 0 64 8 == .reg .r15 &&
    loadSym wE.S1.mem 0 72 8 == .reg .rbp && writesWithin wE.S1 [(0, 8, 80)] &&
    wE.S1.regions == [88, 48]) = true := by
  decide +kernel

theorem wH_ok : (wH.S0.reg .rsp == some (.ptr 0 8) && wH.S1.getR (.low .rdx .W64) == some (.lit 0) &&
    wH.S1.reg .rsi == some (.load 1 0 8) && wH.S1.reg .rsp == some (.ptr 0 8) && wH.S1.mem == []) = true := by
  decide +kernel

theorem wH_d : (divState .W64 .rsi wH.S1).isSome = true := by decide +kernel
theorem lH1 : leafState (run code jumps cuts 26 SH) 1 SH = wH.S1 := by rw [wH]; rfl

theorem wD_ok : (keeps wD.S0 [.rbx, .rbp, .r13, .r15] && wD.S0.reg .rdx == some minS &&
    wD.S0.reg .rsi == some (.reg .r15) && wD.S0.reg .rdi == some (.load 0 8 8) &&
    wD.S0.reg .rcx == some (.load 2 0 8) && wD.S0.reg .rsp == some (.ptr 0 0) &&
    wD.S0.reg .r8 == some (.bin .udiv .W64 (.reg .rax) (.load 1 0 8)) &&
    wD.S0.reg .r12 == some (.un .neg .W64 (.bin .sub .W64 (.reg .rbx) (.reg .r8))) &&
    wD.S0.reg .r14 == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    loadSym wD.S0.mem 0 0 8 == .retAddr && loadSym wD.S0.mem 0 8 8 == .load 0 8 8 &&
    loadSym wD.S0.mem 0 16 8 == .load 0 16 8 && loadSym wD.S0.mem 0 24 8 == .load 0 24 8 &&
    writesWithin wD.S0 [(0, 0, 8)] &&
    wD.S0.regions == [88, 8, 8]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.rbx, .rbp, .r12, .r13, .r14] && wB.S0.reg .rax == some (.reg .r14) &&
    wB.S0.reg .rsp == some (.ptr 0 8) &&
    wB.S0.reg .r8 == some (.reg .r12) && wB.S0.reg .r15 == some (.bin .add .W64 (.reg .r13) (.reg .r15)) &&
    wB.S0.mem == [] && popsOk wB.S1 0 pops && wB.S1.reg .rsp == some (.ptr 0 88) && wB.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.NC26Walks
