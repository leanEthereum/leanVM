module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.GrindFrom0
public import X86.Code.F.Round_2cec2052
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# The walks of `Sumcheck::round`

Region 0 is the frame with the stack arguments: 144 bytes from the calls' return slot (`ps` saved at 8, the
coefficients at 16, the pushes at 64, the return address at 112, `infinity`'s high half at 120, `r` at 128). The
prologue and the tag test (`wA`, `one` region 1); `None` to `F128::inv` (`wN`, the `Sumcheck` region 1); `Some` to
`add_round_poly` (`wS`); back from `inv` to `mul` (`wB`); back from `mul` to `add_round_poly` (`wC`); to `sample`
(`wD`); to `poly_eval` (`wE`); `value` written and
the capacity test (`wF`, the `Sumcheck` region 1: the store's point or `grow_one`); the store and the return (`wG`).
-/

namespace X86.Pilot.RoundWalks

open X86 X86.Sym X86.Code.F.Round_2cec2052
open X86.Pilot.GrindFrom0 (keeps)

@[expose] public section

def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .r12) (.lit 4))

def SA : SState := init [144, 24] [(.rsp, .ptr 0 112), (.r8, .ptr 1 0)]
def SN : SState := init [144, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def SS : SState := init [144, 24] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0)]
def SB : SState := init [144] [(.rsp, .ptr 0 8)]
def SF : SState := init [144, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def SG : SState := (init [144, 40, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wA := run code jumps [16, 21] 0 SA
sym_walk wN := run code jumps [] 21 SN
sym_walk wS := run code jumps [] 16 SS
sym_walk wB := run code jumps [] 30 SB
sym_walk wC := run code jumps [] 36 SB
sym_walk wD := run code jumps [] 52 SB
sym_walk wE := run code jumps [] 54 SB
sym_walk wF := run code jumps [68] 61 SF
sym_walk wG := run code jumps [] 68 SG

/-- The pushes' words. -/
def pushesOk (S : SState) : Bool :=
  loadSym S.mem 0 64 8 == .reg .rbx && loadSym S.mem 0 72 8 == .reg .r12 && loadSym S.mem 0 80 8 == .reg .r13 &&
    loadSym S.mem 0 88 8 == .reg .r14 && loadSym S.mem 0 96 8 == .reg .r15 && loadSym S.mem 0 104 8 == .reg .rbp &&
    loadSym S.mem 0 112 8 == .load 0 112 8

def xorS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The prologue and the tag test: `None` (at 21), `Some` (at 16), one state. -/
theorem wA_ok : (wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r12 == some (.reg .rcx) &&
    wA.S0.reg .r13 == some (.reg .rdx) && wA.S0.reg .r14 == some (.reg .rsi) && wA.S0.reg .r15 == some (.reg .r9) &&
    wA.S0.reg .rcx == some (.load 0 120 8) && wA.S0.reg .rsp == some (.ptr 0 8) &&
    wA.S0.reg .r8 == some (.ptr 1 0) &&
    keeps wA.S0 [.rdi, .rsi, .rdx, .r9] && pushesOk wA.S0 && writesWithin wA.S0 [(0, 64, 112)] &&
    wA.S0.regions == [144, 24]) = true := by
  decide +kernel

/-- `None`: at the call to `inv`. -/
theorem wN_ok : (keeps wN.S0 [.r12, .r13, .r15] && wN.S0.reg .rbx == some (.ptr 1 0) &&
    wN.S0.reg .rdi == some (.load 0 128 8) &&
    wN.S0.reg .rsi == some (.load 0 136 8) && wN.S0.reg .rbp == some (xorS (.load 1 24 8) (.reg .r13)) &&
    wN.S0.reg .r14 == some (xorS (.load 1 32 8) (.reg .r12)) && wN.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wN.S0.mem 0 0 8 == .retAddr && loadSym wN.S0.mem 0 8 8 == .reg .r14 &&
    writesWithin wN.S0 [(0, 0, 16)] && wN.S0.regions == [144, 40]) = true := by
  decide +kernel

/-- `Some`: at the call to `add_round_poly`. -/
theorem wS_ok : (keeps wS.S0 [.rbx, .r14] && wS.S0.reg .rdi == some (.reg .r14) &&
    wS.S0.reg .rsi == some (.ptr 0 16) && wS.S0.reg .rdx == some (.lit 3) && wS.S0.reg .rcx == some (.lit 1) &&
    wS.S0.reg .r12 == some (.ptr 0 16) && wS.S0.reg .rsp == some (.ptr 0 0) && loadSym wS.S0.mem 0 0 8 == .retAddr &&
    loadSym wS.S0.mem 0 16 8 == .reg .r13 && loadSym wS.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wS.S0.mem 0 32 8 == xorS (xorS (.load 1 8 8) (.reg .r13)) (.reg .r15) &&
    loadSym wS.S0.mem 0 40 8 == xorS (xorS (.load 1 16 8) (.reg .r12)) (.reg .rcx) &&
    loadSym wS.S0.mem 0 48 8 == .reg .r15 && loadSym wS.S0.mem 0 56 8 == .reg .rcx &&
    writesWithin wS.S0 [(0, 0, 64)] && wS.S0.regions == [144, 24]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.rbx, .r12, .r13, .r15] && wB.S0.reg .rcx == some (.reg .rdx) &&
    wB.S0.reg .rdx == some (.reg .rax) && wB.S0.reg .rsi == some (.reg .r14) && wB.S0.reg .rdi == some (.reg .rbp) &&
    wB.S0.reg .r14 == some (.load 0 8 8) && wB.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wB.S0.mem 0 0 8 == .retAddr && writesWithin wB.S0 [(0, 0, 8)] && wB.S0.regions == [144]) = true := by
  decide +kernel

theorem wC_ok : (keeps wC.S0 [.rbx, .r13, .r14, .r15] && wC.S0.reg .rdi == some (.reg .r14) &&
    wC.S0.reg .rsi == some (.ptr 0 16) && wC.S0.reg .rdx == some (.lit 3) && wC.S0.reg .rcx == some (.lit 1) &&
    wC.S0.reg .r12 == some (.ptr 0 16) && wC.S0.reg .rsp == some (.ptr 0 0) && loadSym wC.S0.mem 0 0 8 == .retAddr &&
    loadSym wC.S0.mem 0 16 8 == .reg .r13 && loadSym wC.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wC.S0.mem 0 32 8 == xorS (.reg .rax) (.reg .r15) &&
    loadSym wC.S0.mem 0 40 8 == xorS (.reg .rdx) (.load 0 120 8) &&
    loadSym wC.S0.mem 0 48 8 == .reg .r15 && loadSym wC.S0.mem 0 56 8 == .load 0 120 8 &&
    writesWithin wC.S0 [(0, 0, 64)] && wC.S0.regions == [144]) = true := by
  decide +kernel

theorem wD_ok : (keeps wD.S0 [.rbx, .r12, .r14] && wD.S0.reg .rdi == some (.reg .r14) &&
    wD.S0.reg .rsp == some (.ptr 0 0) && loadSym wD.S0.mem 0 0 8 == .retAddr && writesWithin wD.S0 [(0, 0, 8)] &&
    wD.S0.regions == [144]) = true := by
  decide +kernel

theorem wE_ok : (keeps wE.S0 [.rbx, .r12] && wE.S0.reg .rcx == some (.reg .rdx) &&
    wE.S0.reg .rdx == some (.reg .rax) && wE.S0.reg .rsi == some (.lit 3) && wE.S0.reg .rdi == some (.reg .r12) &&
    wE.S0.reg .r14 == some (.reg .rax) && wE.S0.reg .r15 == some (.reg .rdx) && wE.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wE.S0.mem 0 0 8 == .retAddr && writesWithin wE.S0 [(0, 0, 8)] && wE.S0.regions == [144]) = true := by
  decide +kernel

theorem wF_ok : (keeps wF.S0 [.r14, .r15] && wF.S0.reg .rbx == some (.ptr 1 0) &&
    wF.S0.reg .r12 == some (.load 1 16 8) && wF.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym wF.S0.mem 1 24 8 == .reg .rax && loadSym wF.S0.mem 1 32 8 == .reg .rdx &&
    writesWithin wF.S0 [(1, 24, 40)] && wF.S0.regions == [144, 40] &&
    keeps wF.S1 [.r14, .r15] && wF.S1.reg .rbx == some (.ptr 1 0) && wF.S1.reg .rdi == some (.ptr 1 0) &&
    wF.S1.reg .r12 == some (.load 1 16 8) && wF.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym wF.S1.mem 0 0 8 == .retAddr && loadSym wF.S1.mem 1 24 8 == .reg .rax &&
    loadSym wF.S1.mem 1 32 8 == .reg .rdx && writesWithin wF.S1 [(0, 0, 8), (1, 24, 40)] &&
    wF.S1.regions == [144, 40]) = true := by
  decide +kernel

def pops : List (Reg64 × Nat) := [(.rbx, 64), (.r12, 72), (.r13, 80), (.r14, 88), (.r15, 96), (.rbp, 104)]

theorem wG_ok : (wG.S0.reg .rax == some (.reg .r14) && wG.S0.reg .rdx == some (.reg .r15) &&
    wG.S0.reg .rsp == some (.ptr 0 120) && popsOk wG.S0 0 pops &&
    loadSym wG.S0.mem 1 16 8 == .bin .add .W64 (.reg .r12) (.lit 1) && loadSym wG.S0.mem 2 0 8 == .reg .r14 &&
    loadSym wG.S0.mem 2 8 8 == .reg .r15 && writesWithin wG.S0 [(1, 16, 24), (2, 0, 16)] &&
    wG.S0.regions == [144, 40, 16]) = true := by
  decide +kernel

end

end X86.Pilot.RoundWalks
