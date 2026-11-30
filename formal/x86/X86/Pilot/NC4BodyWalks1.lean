module

public import X86.Pilot.NC4Walks
public import X86.Sym.Div
public meta import X86.Pilot.NC4Walks
public meta import X86.Sym.Div

/-!
# The walks of `skip::sums`' fold body (`New_call_4`), stage 1: the `block` array zeroed, `layer.task(j)`

Frame offsets are RSP's plus 32, as in `NC4Walks`. From the task's head (48): the 256 zero bytes at 6752 (`wZ0`);
each row of the zeroing loop (61), the row at `58592 + RAX` a region of its own, region 0 the frame below the rows
(`wZ`); from 81, the closure's words (region 2), the layer (3), the witness (4), to the `DIV`s (`wV`); past each, to
`Layer::state` (`wV64`, `wV32`).
-/

namespace X86.Pilot.NC4BodyWalks1

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks

@[expose] public section

def lsL : Label := "_RNvMNtCs115nMNGgPDe_17stable_keccak_gkr5layerNtB2_5Layer5state"

/-- The task's head: the zero source. -/
def SZ0 : SState := fr []
sym_walk wZ0 := run code jumps [61] 48 SZ0

theorem wZ0_ok : (frOk wZ0.S0 && wZ0.S0.reg .rax == some (.lit 0) && kp wZ0.S0 [.r8, .r12] &&
    (List.range 32).all (fun x => loadSym wZ0.S0.mem 0 (6752 + 8 * x) 8 == .lit 0) &&
    writesWithin wZ0.S0 [(0, 6752, 7008)] && wZ0.S0.regions == [92032, 56]) = true := by decide +kernel

/-- A row: `RSP + RAX` region 2 at `-58560`, the frame below the rows region 0. -/
def rowS : Sym := .bin .add .W64 (.ptr 0 32) (.reg .rax)
def SZ : SState :=
  (((init [58592, 56, 256] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]).withAlign 0 5).withAlias rowS 2 (-58560)).withAlign
    2 5
sym_walk wZ := run code jumps [61, 81] 61 SZ

def cZ : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 256) (.reg .rax)) (.lit 33280))

theorem wZ_ok : (frOk wZ.S0 && wZ.S0.reg .rax == some (.bin .add .W64 (.lit 256) (.reg .rax)) &&
    kp wZ.S0 [.r8, .r12] && (List.range 32).all (fun x => loadSym wZ.S0.mem 2 (8 * x) 8 == .load 0 (6752 + 8 * x) 8) &&
    writesWithin wZ.S0 [(2, 0, 256)] && wZ.S0.regions == [58592, 56, 256]) = true := by decide +kernel

/-- From 81: the closure (region 2), the layer (3), the witness (4). -/
def SV : SState :=
  (((fr [40, 16, 56]).withAlias (.load 0 32 8) 2 0).withAlias (.load 2 0 8) 3 0).withAlias (.load 3 0 8) 4 0
sym_walk wV := run code jumps [94, 101] 81 SV

def cV0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 4 16 8) (.load 4 16 8)) (.lit 0)
def cV1 : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .r8) (.load 4 16 8)) (.lit 32)) (.lit 0)

theorem wV_ok : (wV.S1.reg .rax == some (.un .trunc .W32 (.reg .r8)) && wV.S2.reg .rax == some (.reg .r8) &&
    wV.S1.reg .rcx == some (.load 4 16 8) && wV.S2.reg .rcx == some (.load 4 16 8) &&
    wV.S1.reg .rdx == some (.lit 0) && wV.S2.reg .rdx == some (.lit 0) &&
    wV.S1.mem == [] && wV.S2.mem == []) = true := by decide +kernel

theorem wV_dx : (wV.S1.getR (.low .rdx .W32) == some (.lit 0) && wV.S2.getR (.low .rdx .W64) == some (.lit 0)) =
    true := by decide +kernel

theorem wV_d64 : (divState .W64 .rcx wV.S2).isSome = true := by decide +kernel
theorem wV_d32 : (divState .W32 .rcx wV.S1).isSome = true := by decide +kernel
theorem lV1 : leafState (run code jumps [94, 101] 81 SV) 1 SV = wV.S1 := by rw [wV]; rfl
theorem lV2 : leafState (run code jumps [94, 101] 81 SV) 2 SV = wV.S2 := by rw [wV]; rfl

-- Past each `DIV`: `Layer::state(W, step, quotient, remainder)`.
sym_walk wV64 := run code jumps [] 95 ((divState .W64 .rcx (leafState (run code jumps [94, 101] 81 SV) 2 SV)).getD SV)
sym_walk wV32 := run code jumps [] 102 ((divState .W32 .rcx (leafState (run code jumps [94, 101] 81 SV) 1 SV)).getD SV)

def q64 : Sym := .bin .udiv .W64 (.reg .r8) (.load 4 16 8)
def r64 : Sym := .bin .umod .W64 (.reg .r8) (.load 4 16 8)
def q32 : Sym := .bin .udiv .W32 (.un .trunc .W32 (.reg .r8)) (.load 4 16 8)
def r32 : Sym := .bin .umod .W32 (.un .trunc .W32 (.reg .r8)) (.load 4 16 8)

/-- What the call sees, the quotient and remainder `q`, `r`. -/
def vOk (S : SState) (q r : Sym) : Bool :=
  callOk S && S.reg .rdi == some (.load 3 0 8) && S.reg .rsi == some (.load 3 8 8) && S.reg .rdx == some q &&
    S.reg .rcx == some r && kp S [.r12] && loadSym S.mem 0 64 8 == .bin .add .W64 (.reg .r8) (.lit 1) &&
    loadSym S.mem 0 72 8 == .reg .r8 && writesWithin S [(0, 24, 32), (0, 64, 80)] &&
    S.regions == [92032, 56, 40, 16, 56]

theorem wV64_ok : vOk wV64.S0 q64 r64 = true := by decide +kernel
theorem wV32_ok : vOk wV32.S0 q32 r32 = true := by decide +kernel

/-- Back from `Layer::state`: the slice to frame word 136, the weights' words (closure word 8, region 2) to R13,
`memset` of `extended`. -/
def SL : SState := (fr [40]).withAlias (.load 0 32 8) 2 0
sym_walk wL := run code jumps [] 110 SL

theorem wL_ok : (callOk wL.S0 && wL.S0.reg .rdi == some (.ptr 0 6752) && wL.S0.reg .rsi == some (.lit 0) &&
    wL.S0.reg .rdx == some (.lit 51840) && wL.S0.reg .r13 == some (.load 2 8 8) && kp wL.S0 [.r12] &&
    loadSym wL.S0.mem 0 136 8 == .reg .rax && writesWithin wL.S0 [(0, 24, 32), (0, 136, 144)] &&
    wL.S0.regions == [92032, 56, 40]) = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks1
