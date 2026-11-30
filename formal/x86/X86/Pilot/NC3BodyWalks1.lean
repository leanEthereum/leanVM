module

public import X86.Pilot.NC3Walks
public import X86.Sym.Div
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body's walks, stage 1

From task `j`'s head (67) to row 0's head (145): the bits (`calloc` on the first task), `memset` of `block`,
`layer.task(j)` (the division, `Layer::state`), `memset` of `e`, the rows' counters. Regions from 93: the closure
(2, from frame word 88), the layer (3), the witness (4), the maps' vector (5).
-/

namespace X86.Pilot.NC3BodyWalks1

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

/-- The task's head: on, or `calloc` of the bits. -/
def ST : SState := fr []
sym_walk wT := run code jumps [87] 67 ST

theorem wT_ok : (frOk wT.S0 && kp wT.S0 [.rbx, .r12, .r13, .r14, .r15, .rcx] && loadSym wT.S0.mem 0 96 8 == .reg .rcx &&
    writesWithin wT.S0 [(0, 96, 104)] && callOk wT.S1 && wT.S1.reg .rdi == some (.lit 307200) &&
    wT.S1.reg .rsi == some (.lit 1) && kp wT.S1 [.rbx, .r12, .r13, .r14, .rcx] &&
    loadSym wT.S1.mem 0 96 8 == .reg .rcx &&
    writesWithin wT.S1 [(0, 24, 32), (0, 96, 104)] && wT.S0.regions == [35584, 56] && wT.S1.regions == [35584, 56]) =
    true := by decide +kernel

/-- Back from `calloc`. -/
def SC : SState := fr []
sym_walk wC := run code jumps [87] 75 SC

theorem wC_ok : (frOk wC.S1 && wC.S1.reg .r12 == some (.reg .rax) && wC.S1.reg .r15 == some (.lit 38400) &&
    kp wC.S1 [.rbx, .r13, .r14] && loadSym wC.S1.mem 0 56 8 == .reg .rax && loadSym wC.S1.mem 0 64 8 == .lit 38400 &&
    writesWithin wC.S1 [(0, 56, 72)] && wC.S1.regions == [35584, 56]) = true := by decide +kernel

/-- `memset` of `block`. -/
def SB : SState := fr []
sym_walk wB := run code jumps [] 87 SB

theorem wB_ok : (callOk wB.S0 && wB.S0.reg .rdi == some (.ptr 0 10984) && wB.S0.reg .rsi == some (.lit 0) &&
    wB.S0.reg .rdx == some (.lit 24576) && kp wB.S0 [.rbx, .r12, .r13, .r14, .r15] &&
    writesWithin wB.S0 [(0, 24, 32)] && wB.S0.regions == [35584, 56]) = true := by decide +kernel

/-- From 93: the closure, the layer, the witness, the maps. -/
def SV : SState :=
  ((((fr [32, 16, 56, 24]).withAlias (.load 0 88 8) 2 0).withAlias (.load 2 8 8) 3 0).withAlias (.load 3 0 8) 4
    0).withAlias (.load 2 0 8) 5 0
sym_walk wV := run code jumps [112, 119] 93 SV

theorem lV1 : leafState (run code jumps [112, 119] 93 SV) 1 SV = wV.S1 := by rw [wV]; rfl
theorem lV2 : leafState (run code jumps [112, 119] 93 SV) 2 SV = wV.S2 := by rw [wV]; rfl

-- Past each `DIV`: `Layer::state(W, step, quotient, remainder)`.
sym_walk wV64 := run code jumps [] 113 ((divState .W64 .rcx (leafState (run code jumps [112, 119] 93 SV) 2 SV)).getD SV)
sym_walk wV32 := run code jumps [] 120 ((divState .W32 .rcx (leafState (run code jumps [112, 119] 93 SV) 1 SV)).getD SV)

def q64 : Sym := .bin .udiv .W64 (.load 0 96 8) (.load 4 16 8)
def r64 : Sym := .bin .umod .W64 (.load 0 96 8) (.load 4 16 8)
def q32 : Sym := .bin .udiv .W32 (.un .trunc .W32 (.load 0 96 8)) (.load 4 16 8)
def r32 : Sym := .bin .umod .W32 (.un .trunc .W32 (.load 0 96 8)) (.load 4 16 8)

/-- What `Layer::state` sees, the quotient and remainder `q`, `r`. -/
def vOk (S : SState) (q r : Sym) : Bool :=
  callOk S && S.reg .rdi == some (.load 3 0 8) && S.reg .rsi == some (.load 3 8 8) && S.reg .rdx == some q &&
    S.reg .rcx == some r && S.reg .r12 == some (.ptr 0 736) && kp S [.rbx, .r13, .r14, .r15] &&
    loadSym S.mem 0 152 8 == .bin .add .W64 (.load 0 96 8) (.lit 1) && loadSym S.mem 0 184 8 == .load 5 8 8 &&
    loadSym S.mem 0 176 8 == .load 5 16 8 && writesWithin S [(0, 24, 32), (0, 152, 160), (0, 176, 192)] &&
    S.regions == [35584, 56, 32, 16, 56, 24]

theorem wV64_ok : vOk wV64.S0 q64 r64 = true := by decide +kernel
theorem wV32_ok : vOk wV32.S0 q32 r32 = true := by decide +kernel

/-- Back from `Layer::state`: `memset` of `e`. -/
def SL : SState := fr []
sym_walk wL := run code jumps [] 127 SL

theorem wL_ok : (callOk wL.S0 && wL.S0.reg .rdi == some (.reg .r12) && wL.S0.reg .rsi == some (.lit 0) &&
    wL.S0.reg .rdx == some (.lit 10240) && loadSym wL.S0.mem 0 224 8 == .reg .rax &&
    kp wL.S0 [.rbx, .r12, .r13, .r14, .r15] && writesWithin wL.S0 [(0, 24, 32), (0, 224, 232)] &&
    wL.S0.regions == [35584, 56]) = true := by decide +kernel

/-- Back from `memset`: the rows' counters. -/
def SR : SState := fr [] [(.r15, .lit 38400)]
sym_walk wR := run code jumps [145] 132 SR

theorem wR_ok : (frOk wR.S0 && wR.S0.reg .rax == some (.lit 0) && wR.S0.reg .rcx == some (.lit 0) &&
    wR.S0.reg .r15 == some (.lit 38400) && loadSym wR.S0.mem 0 160 8 == .lit 38400 &&
    loadSym wR.S0.mem 0 168 8 == .lit 38400 && loadSym wR.S0.mem 0 216 8 == .lit 200 &&
    kp wR.S0 [.rbx, .r12, .r13, .r14] && writesWithin wR.S0 [(0, 160, 176), (0, 216, 224)] &&
    wR.S0.regions == [35584, 56]) = true := by decide +kernel

end

end X86.Pilot.NC3BodyWalks1
