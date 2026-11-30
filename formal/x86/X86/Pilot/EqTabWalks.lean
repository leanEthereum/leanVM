module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.EqTabMul
public import X86.Code.F.Multilinear_eq_table
public import X86.Code.F.Multilinear_eq_table_serial
public import X86.Code.F.New_call_38
public meta import X86.Code.F.Multilinear_eq_table
public meta import X86.Sym
public meta import X86.Sym.Facts
public meta import X86.Pilot.EqTabMul

/-!
# The walks of `multilinear::eq_table`

Region 0 is the frame, 120 bytes from 112 below the return address: the callees' return slot (0), `low`'s header
(8), the closure (32), `high`'s header (56), the pushes of RBX, R12, R14, R15 (80 to 104), the return address (112).
`wE` runs from the entry to `calloc` or the tail jump to `eq_table_serial`; `wB` from `calloc`'s return (region 1
`low[0]`, region 2 the reduction table) to the outer head (33); `wO` from the outer head (region 1 `r[i]`) to the inner
head (44); `wI` one inner turn (region 1 `low[j]`, region 2 `low[2^i + j]`) to the next turn, the next outer head or
the recursive call; `wR` from its return to `malloc`; `wM` from `malloc`'s return (region 1 the output `Vec`) to
`dispatch`; `wD` from its return (region 1 the output `Vec`) to `free(high)` (a cut at its return, 121, where an
empty `high` skips it); `wF` to `free(low)`; `wX` to the return.
-/

namespace X86.Pilot.EqTabWalks

open X86 X86.Sym X86.Code.F.Multilinear_eq_table
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.EqTab (aV a2V SV RV)

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def tblL : Label := ".LCPI288_0"
def serialL : Label := X86.Code.F.Multilinear_eq_table_serial.sym
def selfL : Label := sym
def taskL : Label := X86.Code.F.New_call_38.sym

def SE : SState := init [120] [(.rsp, .ptr 0 112)]
def SB : SState := (((init [120, 16, 16] [(.rsp, .ptr 0 8)] [(tblL, 2)]).withAlign 2 4).withKnownList
  [⟨2, 0, 8, .lit G0⟩, ⟨2, 8, 8, .lit G1⟩]).withAlias (.reg .rax) 1 0
/-- `r[i]`'s address. -/
def rS : Sym := .bin .add .W64 (.reg .rsi) (.reg .rcx)
def SO : SState := ((init [120, 16] [(.rsp, .ptr 0 8)]).withAlias rS 1 0).setVReg .mm0 (some tV)
/-- `low[2^i + j]`'s address plus 8. -/
def hS : Sym := .bin .add .W64 (.reg .r10) (.reg .r8)
def SI : SState := ((((init [120, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r10) 1 8).withAlias hS 2 8).setVReg .mm0
  (some tV)).setVReg .mm1 (some aV) |>.setVReg .mm2 (some a2V)
def SR : SState := init [120] [(.rsp, .ptr 0 8)]
def SM : SState := (init [120, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
def SD : SState := (init [120, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
def SF : SState := init [120] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps [] 0 SE
sym_walk wB := run code jumps [33, 44] 22 SB
sym_walk wO := run code jumps [33, 44] 33 SO
sym_walk wI := run code jumps [33, 44] 44 SI
sym_walk wR := run code jumps [] 85 SR
sym_walk wM := run code jumps [] 102 SM
sym_walk wD := run code jumps [121] 116 SD
sym_walk wF := run code jumps [] 121 SF
sym_walk wX := run code jumps [] 126 SF

/-- The entry: the pushes, then `calloc(16384, 1)` or (below 16 variables) the pops and the tail jump. -/
theorem wE_ok : (wE.S0.reg .rdi == some (.lit 16384) && wE.S0.reg .rsi == some (.lit 1) &&
    wE.S0.reg .rsp == some (.ptr 0 0) && wE.S0.reg .r15 == some (.reg .rdi) && wE.S0.reg .r14 == some (.reg .rsi) &&
    wE.S0.reg .rbx == some (.reg .rdx) && keeps wE.S0 [.rbp, .r12, .r13] &&
    loadSym wE.S0.mem 0 80 8 == .reg .rbx && loadSym wE.S0.mem 0 88 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 96 8 == .reg .r14 && loadSym wE.S0.mem 0 104 8 == .reg .r15 &&
    loadSym wE.S0.mem 0 112 8 == .load 0 112 8 && writesWithin wE.S0 [(0, 0, 112)] && wE.S0.regions == [120] &&
    wE.S1.reg .rsp == some (.ptr 0 112) && keeps wE.S1 [.rdi, .rsi, .rdx, .rbx, .rbp, .r12, .r13, .r14, .r15] &&
    writesWithin wE.S1 [(0, 80, 112)] && wE.S1.regions == [120]) = true := by
  decide +kernel

/-- After `calloc`: `low[0]`'s low word, the first outer head. -/
theorem wB_ok : (loadSym wB.S1.mem 1 0 8 == .lit 1 && writesWithin wB.S1 [(1, 0, 8)] &&
    wB.S1.regions == [120, 16, 16] && wB.S1.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    wB.S1.reg .rcx == some (.lit 0) && wB.S1.reg .rdx == some (.lit 16) && wB.S1.reg .rsi == some (.reg .r14) &&
    wB.S1.reg .rdi == some (.lit 0) && wB.S1.reg .rsp == some (.ptr 0 8) && wB.S1.reg .r12 == some (.reg .rax) &&
    keeps wB.S1 [.rbx, .rbp, .r13, .r14, .r15] && wB.S1.vreg .mm0 == some tV) = true := by
  decide +kernel

/-- `16 << i`, the level's half in bytes. -/
def r8S : Sym := .bin .shl .W64 (.reg .rdx) (.reg .rdi)
/-- `max(1, (16 << i) >> 4)`, the inner count. -/
def r9S : Sym := .bin .add .W64 (.bin .shr .W64 r8S (.lit 4))
  (.ite (.cmp .ult .W64 (.bin .shr .W64 r8S (.lit 4)) (.lit 1)) (.lit 1) (.lit 0))
/-- `r[i]` in XMM1, its words' XOR below its high word in XMM2. -/
def m1S : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0)
def m2S : VSym := .bin .xor .W128 m1S (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))

def kO : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r12, .r13, .r15]

theorem wO_ok : (wO.S0.reg .r8 == some r8S && wO.S0.reg .r9 == some r9S && wO.S0.reg .r10 == some (.reg .rax) &&
    wO.S0.reg .rsp == some (.ptr 0 8) && keeps wO.S0 kO && wO.S0.vreg .mm0 == some tV &&
    wO.S0.vreg .mm1 == some m1S && wO.S0.vreg .mm2 == some m2S && wO.S0.mem == []) = true := by
  decide +kernel

/-- A turn's stores: `low[2^i + j] = l * r`, `low[j] = l + l * r`. -/
def stores (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .vlane SV 0 && loadSym S.mem 2 8 8 == .vlane SV 1 &&
    loadSym S.mem 1 0 8 == .bin .xor .W64 (.load 1 0 8) (.vlane RV 0) &&
    loadSym S.mem 1 8 8 == .bin .xor .W64 (.load 1 8 8) (.vlane RV 1) &&
    writesWithin S [(0, 0, 8), (1, 0, 16), (2, 0, 16)] && S.regions == [120, 16, 16]

theorem wI_st0 : stores wI.S0 = true := by decide +kernel
theorem wI_st1 : stores wI.S1 = true := by decide +kernel
theorem wI_st2 : stores wI.S2 = true := by decide +kernel

def kI : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .rbp, .r12, .r13, .r15]
def kI1 : List Reg64 := [.rax, .rbx, .rdx, .rsi, .rbp, .r12, .r13, .r15]

theorem wI_ok : (wI.S0.reg .r10 == some (.bin .add .W64 (.lit 16) (.reg .r10)) &&
    wI.S0.reg .r9 == some (.bin .sub .W64 (.reg .r9) (.lit 1)) && keeps wI.S0 kI && wI.S0.reg .rsp == some (.ptr 0 8) &&
    wI.S0.vreg .mm0 == some tV && wI.S0.vreg .mm1 == some aV && wI.S0.vreg .mm2 == some a2V &&
    wI.S1.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) &&
    wI.S1.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    keeps wI.S1 kI1 && wI.S1.reg .rsp == some (.ptr 0 8) && wI.S1.vreg .mm0 == some tV &&
    wI.S2.reg .rsi == some (.bin .add .W64 (.lit 160) (.reg .rsi)) &&
    wI.S2.reg .rdx == some (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551606)) &&
    wI.S2.reg .rdi == some (.ptr 0 56) && wI.S2.reg .r14 == some (.ptr 0 56) && wI.S2.reg .rsp == some (.ptr 0 0) &&
    keeps wI.S2 [.rbx, .rbp, .r12, .r13, .r15] && loadSym wI.S2.mem 0 0 8 == .retAddr) = true := by
  decide +kernel

/-- After the recursive call: `low`'s header, then `malloc(16 << n)`. -/
theorem wR_ok : (loadSym wR.S0.mem 0 8 8 == .lit 1024 && loadSym wR.S0.mem 0 16 8 == .reg .r12 &&
    loadSym wR.S0.mem 0 24 8 == .lit 1024 && loadSym wR.S0.mem 0 0 8 == .retAddr &&
    writesWithin wR.S0 [(0, 0, 32)] && wR.S0.regions == [120] && wR.S0.reg .rsp == some (.ptr 0 0) &&
    wR.S0.reg .rdi == some (.bin .shl .W64 (.lit 16) (.bin .and .W32 (.reg .rbx) (.lit 63))) &&
    wR.S0.reg .rbx == some (.bin .and .W32 (.reg .rbx) (.lit 63)) &&
    keeps wR.S0 [.rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

/-- After `malloc`: the output's capacity and pointer, the closure, then `dispatch`. -/
theorem wM_ok : (loadSym wM.S1.mem 1 0 8 == .bin .shl .W64 (.lit 1) (.reg .rbx) &&
    loadSym wM.S1.mem 1 8 8 == .reg .rax && loadSym wM.S1.mem 0 32 8 == .reg .r14 &&
    loadSym wM.S1.mem 0 40 8 == .ptr 0 8 && loadSym wM.S1.mem 0 48 8 == .reg .rax &&
    loadSym wM.S1.mem 0 0 8 == .retAddr && writesWithin wM.S1 [(0, 0, 8), (0, 32, 56), (1, 0, 16)] &&
    wM.S1.regions == [120, 16] && wM.S1.reg .rsp == some (.ptr 0 0) &&
    wM.S1.reg .rdi == some (.bin .shl .W64 (.lit 1) (.reg .rbx)) &&
    wM.S1.reg .rsi == some (.un .trunc .W32 (.label taskL)) && wM.S1.reg .rdx == some (.ptr 0 32) &&
    wM.S1.reg .rbx == some (.bin .shl .W64 (.lit 1) (.reg .rbx)) &&
    keeps wM.S1 [.rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

/-- After `dispatch`: the output's length, then `free(high)`. -/
theorem wD_ok : (loadSym wD.S1.mem 1 16 8 == .reg .rbx && loadSym wD.S1.mem 0 0 8 == .retAddr &&
    writesWithin wD.S1 [(0, 0, 8), (1, 16, 24)] && wD.S1.regions == [120, 24] &&
    wD.S1.reg .rsp == some (.ptr 0 0) && wD.S1.reg .rdi == some (.load 0 64 8) &&
    keeps wD.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

/-- After `free(high)`: `free(low)`. -/
theorem wF_ok : (loadSym wF.S1.mem 0 0 8 == .retAddr && writesWithin wF.S1 [(0, 0, 8)] && wF.S1.regions == [120] &&
    wF.S1.reg .rsp == some (.ptr 0 0) && wF.S1.reg .rdi == some (.load 0 16 8) &&
    keeps wF.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

/-- The return: the pops. -/
theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 120) && popsOk wX.S0 0
    [(.rbx, 80), (.r12, 88), (.r14, 96), (.r15, 104)] && keeps wX.S0 [.rbp, .r13] && wX.S0.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.EqTabWalks
