module

public import X86.Pilot.NC3Walks
public import X86.Sym.Div
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body's walks, stage 1

From task `j`'s head (67) to row 0's head (145): the bits (`calloc` on the first task), `memset` of `block`,
`layer.task(j)` (the division, `Layer::state`), `memset` of `e`, the rows' counters. Regions from 93: the closure
(2, from frame word 88), the layer (3), the witness (4), the maps' vector (5).
-/

namespace X86.Pilot.NC3BodyWalks1

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

/-- The task's head: on, or `calloc` of the bits. -/
def ST : SState := fr []
sym_walk wT := run code jumps [87] 67 ST

/-- Back from `calloc`. -/
def SC : SState := fr []
sym_walk wC := run code jumps [87] 75 SC

/-- `memset` of `block`. -/
def SB : SState := fr []
sym_walk wB := run code jumps [] 87 SB

/-- From 93: the closure, the layer, the witness, the maps. -/
def SV : SState :=
  ((((fr [32, 16, 56, 24]).withAlias (.load 0 88 8) 2 0).withAlias (.load 2 8 8) 3 0).withAlias (.load 3 0 8) 4
    0).withAlias (.load 2 0 8) 5 0
sym_walk wV := run code jumps [112, 119] 93 SV

theorem lV1 : leafState (run code jumps [112, 119] 93 SV) 1 SV = wV.S1 := by rw [wV]; rfl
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

/-- Back from `Layer::state`: `memset` of `e`. -/
def SL : SState := fr []
sym_walk wL := run code jumps [] 127 SL

/-- Back from `memset`: the rows' counters. -/
def SR : SState := fr [] [(.r15, .lit 38400)]
sym_walk wR := run code jumps [145] 132 SR

end

end X86.Pilot.NC3BodyWalks1
