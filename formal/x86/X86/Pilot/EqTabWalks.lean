module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.EqTabMul
public import X86.Code.F.Multilinear_eq_table_522dbc3e
public import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public import X86.Code.F.New_call_4da59e2b
public meta import X86.Code.F.Multilinear_eq_table_522dbc3e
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

open X86 X86.Sym X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.EqTab (aV a2V SV RV)

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def tblL : Label := ".LCPI.Leaves_4f5325c5.5"
def serialL : Label := X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.sym
def selfL : Label := sym
def taskL : Label := X86.Code.F.New_call_4da59e2b.sym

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
/-- `16 << i`, the level's half in bytes. -/
def r8S : Sym := .bin .shl .W64 (.reg .rdx) (.reg .rdi)
/-- `max(1, (16 << i) >> 4)`, the inner count. -/
def r9S : Sym := .bin .add .W64 (.bin .shr .W64 r8S (.lit 4))
  (.ite (.cmp .ult .W64 (.bin .shr .W64 r8S (.lit 4)) (.lit 1)) (.lit 1) (.lit 0))
/-- `r[i]` in XMM1, its words' XOR below its high word in XMM2. -/
def m1S : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0)
def m2S : VSym := .bin .xor .W128 m1S (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))

def kO : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r12, .r13, .r15]

/-- A turn's stores: `low[2^i + j] = l * r`, `low[j] = l + l * r`. -/
def stores (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .vlane SV 0 && loadSym S.mem 2 8 8 == .vlane SV 1 &&
    loadSym S.mem 1 0 8 == .bin .xor .W64 (.load 1 0 8) (.vlane RV 0) &&
    loadSym S.mem 1 8 8 == .bin .xor .W64 (.load 1 8 8) (.vlane RV 1) &&
    writesWithin S [(0, 0, 8), (1, 0, 16), (2, 0, 16)] && S.regions == [120, 16, 16]

def kI : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .rbp, .r12, .r13, .r15]
def kI1 : List Reg64 := [.rax, .rbx, .rdx, .rsi, .rbp, .r12, .r13, .r15]

end

end X86.Pilot.EqTabWalks
