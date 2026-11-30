module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.EqTableSerialMul
public import X86.Code.F.Multilinear_eq_table_serial
public meta import X86.Code.F.Multilinear_eq_table_serial
public meta import X86.Sym
public meta import X86.Sym.Facts
public meta import X86.Pilot.EqTableSerialMul

/-!
# The walks of `multilinear::eq_table_serial`

Region 0 is the frame, 56 bytes from 48 below the return address (`calloc`'s return address, the pushes of RAX, RBX,
R12, R14, R15, the return address). `wE` runs from the entry to `calloc` (or the size check's `ud2`); `wB` from its
return (region 1 the output `Vec`, region 2 `eq[0]`, region 3 the reduction table) to the outer head (49) or the return
of `r = []`; `wO` from the outer head (region 1 `r[i]`) to the inner head (68); `wI` one inner turn (region 1 `eq[j]` at
R10 - 8, region 2 `eq[2^i + j]` at R10 + R8 - 8) to the next turn, the next outer head or the return.
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Code.F.Multilinear_eq_table_serial
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def tblL : Label := ".LCPI289_0"

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
def SB : SState := ((((init [56, 24, 16, 16] [(.rsp, .ptr 0 8)] [(tblL, 3)]).withAlign 3 4).withKnownList
  [⟨3, 0, 8, .lit G0⟩, ⟨3, 8, 8, .lit G1⟩]).withAlias (.reg .r15) 1 0).withAlias (.reg .rax) 2 0
def SO : SState := ((init [56, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).setVReg .mm0 (some tV)
/-- `eq[2^i + j]`'s address plus 8. -/
def hS : Sym := .bin .add .W64 (.reg .r10) (.reg .r8)
def SI : SState := ((((init [56, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r10) 1 8).withAlias hS 2 8).setVReg .mm0
  (some tV)).setVReg .mm1 (some aV) |>.setVReg .mm2 (some a2V)

sym_walk wE := run code jumps [] 0 SE
sym_walk wB := run code jumps [49, 68] 25 SB
sym_walk wO := run code jumps [49, 68] 49 SO
sym_walk wI := run code jumps [49, 68] 68 SI

/-- `n & 63`, the shift count of `1 << n`. -/
def kS : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 63)
/-- The size check: `n & 63 < 60` and `16 << (n & 63) < isize::MAX - 6`. -/
def okS : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.lit 16) (.ite (.cmp .ult .W64 kS (.lit 60)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 (.bin .shl .W64 (.lit 16) kS)
    (.lit 9223372036854775801)) (.lit 1) (.lit 0)))) (.lit 0))

/-- The pushed registers' slots. -/
def pops : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)]

theorem wE_ok : (wE.S0.reg .rdi == some (.bin .shl .W64 (.lit 16) kS) && wE.S0.reg .rsi == some (.lit 1) &&
    wE.S0.reg .rsp == some (.ptr 0 0) && wE.S0.reg .r15 == some (.reg .rdi) && wE.S0.reg .r14 == some (.reg .rsi) &&
    wE.S0.reg .rbx == some (.reg .rdx) && wE.S0.reg .r12 == some kS && keeps wE.S0 [.rbp, .r13] &&
    loadSym wE.S0.mem 0 16 8 == .reg .rbx && loadSym wE.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r14 && loadSym wE.S0.mem 0 40 8 == .reg .r15 &&
    loadSym wE.S0.mem 0 48 8 == .load 0 48 8 && writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by
  decide +kernel

/-- The header and `eq[0]`'s low word, as `wB` writes them. -/
def hdr (S : SState) : Bool :=
  loadSym S.mem 1 0 8 == .bin .shl .W64 (.lit 1) (.reg .r12) && loadSym S.mem 1 8 8 == .reg .rax &&
    loadSym S.mem 1 16 8 == .bin .shl .W64 (.lit 1) (.reg .r12) && loadSym S.mem 2 0 8 == .lit 1 &&
    writesWithin S [(1, 0, 24), (2, 0, 8)] && S.regions == [56, 24, 16, 16]

theorem wB_ok : (hdr wB.S1 && wB.S1.reg .rsp == some (.ptr 0 56) && popsOk wB.S1 0 pops && keeps wB.S1 [.rbp, .r13] &&
    hdr wB.S2 && wB.S2.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    wB.S2.reg .rbx == some (.bin .add .W64 (.reg .r14) (.bin .shl .W64 (.reg .rbx) (.lit 4))) &&
    wB.S2.reg .rcx == some (.bin .shl .W64 (.lit 1) (.reg .r12)) && wB.S2.reg .rdx == some (.lit 0) &&
    wB.S2.reg .rsi == some (.lit 2) && wB.S2.reg .rdi == some (.lit 16) && wB.S2.reg .rsp == some (.ptr 0 8) &&
    keeps wB.S2 [.rbp, .r12, .r13, .r14, .r15] && wB.S2.vreg .mm0 == some tV) = true := by
  decide +kernel

/-- The outer head's tests: `2 << i > cap` traps, `i == 63` traps, `i > 59` skips the level. -/
def c51 : SBool := .and (.not (.cmp .ult .W64 (.bin .shl .W64 (.reg .rsi) (.reg .rdx)) (.reg .rcx)))
  (.not (.cmp .eq .W64 (.bin .shl .W64 (.reg .rsi) (.reg .rdx)) (.reg .rcx)))
def c63 : SBool := .cmp .eq .W64 (.reg .rdx) (.lit 63)
def c59 : SBool := .and (.not (.cmp .ult .W64 (.reg .rdx) (.lit 59))) (.not (.cmp .eq .W64 (.reg .rdx) (.lit 59)))

/-- `16 << i`, the level's half in bytes. -/
def r8S : Sym := .bin .shl .W64 (.reg .rdi) (.reg .rdx)
/-- `max(1, (16 << i) >> 4)`, the inner count. -/
def r9S : Sym := .bin .add .W64 (.bin .shr .W64 r8S (.lit 4))
  (.ite (.cmp .ult .W64 (.bin .shr .W64 r8S (.lit 4)) (.lit 1)) (.lit 1) (.lit 0))
/-- `r[i]` into XMM1, its words' XOR below its high word in XMM2. -/
def m1S : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.load 1 0 8) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))
def m2S : VSym := .bin .xor .W128 m1S (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))

def kO : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r14, .rbp, .r12, .r13, .r15]

theorem wO_ok : (wO.S4.reg .r8 == some r8S && wO.S4.reg .r9 == some r9S && wO.S4.reg .r10 == some (.reg .rax) &&
    wO.S4.reg .rsp == some (.ptr 0 8) && keeps wO.S4 kO && wO.S4.vreg .mm0 == some tV &&
    wO.S4.vreg .mm1 == some m1S && wO.S4.vreg .mm2 == some m2S && wO.S4.mem == []) = true := by
  decide +kernel

/-- A turn's stores: `eq[2^i + j] = l * r`, `eq[j] = l + l * r`. -/
def stores (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .vlane SV 0 && loadSym S.mem 2 8 8 == .vlane SV 1 &&
    loadSym S.mem 1 0 8 == .bin .xor .W64 (.load 1 0 8) (.vlane RV 0) &&
    loadSym S.mem 1 8 8 == .bin .xor .W64 (.load 1 8 8) (.vlane RV 1) &&
    writesWithin S [(1, 0, 16), (2, 0, 16)] && S.regions == [56, 16, 16]

theorem wI_st0 : stores wI.S0 = true := by decide +kernel
theorem wI_st1 : stores wI.S1 = true := by decide +kernel
theorem wI_st2 : stores wI.S2 = true := by decide +kernel

def kI : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r14, .rbp, .r12, .r13]

theorem wI_ok : (wI.S0.reg .r10 == some (.bin .add .W64 (.lit 16) (.reg .r10)) &&
    wI.S0.reg .r9 == some (.bin .sub .W64 (.reg .r9) (.lit 1)) && keeps wI.S0 kI && wI.S0.reg .rsp == some (.ptr 0 8) &&
    wI.S0.vreg .mm0 == some tV && wI.S0.vreg .mm1 == some aV && wI.S0.vreg .mm2 == some a2V &&
    wI.S1.reg .rsp == some (.ptr 0 56) && popsOk wI.S1 0 pops && keeps wI.S1 [.rbp, .r13] &&
    wI.S2.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    wI.S2.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    keeps wI.S2 [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r12, .r13] && wI.S2.reg .rsp == some (.ptr 0 8) &&
    wI.S2.vreg .mm0 == some tV) = true := by
  decide +kernel

end

end X86.Pilot.EqTableSerial
