module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s turns for θ (`C`, `D`), ρ and π

The walks `wC x`, `wD x` and `wP l` of `NC7Walks` unroll 64 positions each; these replace them by a turn per
position. `C` (directives 327 to 360): the head of `x` (`wCx`, 327), the turn at `z` (`wCt`, 333: `C[x][z]` is the
XOR of the state's position `64 x + z` in rows `y = 0..4`), the end of `x` (`wCe`, 352, to the next `x` or
`memset`). `D` (366 to 406): the setup of `x` (`wDs x`), the turn at `z` (`wDt`, 383:
`D[x][z] = C[x + 1][z - 1] ^ C[x - 1][z]`), the end of `x` (`wDe`, 397). ρ and π (406 to 446): the lane's setup
(`wPs l`, one walk per lane, its tables known), the turn at `z` (`wPt`, 424: `u`'s position `ρ(l) + z` of lane
`π(l)` is the state's position `z` of lane `l` XOR `D[l % 5][z]`), the lane's end (`wPe`, 438, to the next lane or
χ at 446).

A turn's state has its own regions at the addresses the executor builds: for `C` the slot `C[x][z]` (0, at
`rsp + 64 (z + 64 x) + 696`) and the window of the state from position `64 x + z` through row 4 (1, `rsi` at 20512);
for `D` the two positions of `C` (0 at `r8 + ((r9 & 63) << 6)`, 1 at `rdi + r10`) and `D[x][z]` (2,
`rcx + r10 - 32`); for ρ and π the state's position (0, `rcx + r9 - 32`), `D`'s (1, `rdi + r9 - 32`) and `u`'s
target (2, `rsi + ((r8 & 63) << 6)`).
-/

namespace X86.Pilot.NC7Turns

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

@[expose] public section

/-! ## `C` -/

/-- The byte offset of position `z + 64 x`, `rdx = 64 x`. -/
def r8S : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .rdi) (.reg .rdx)) (.lit 6)

/-- `C`'s turn at `z`: the slot (0) and the state's window (1). -/
def SCt : SState := (((init [64, 81984] []).withAlias (.bin .add .W64 (.reg .rsp) r8S) 0 (-696)).withAlias
  (.bin .add .W64 (.reg .r12) r8S) 1 0).withAlias (.reg .rsi) 1 20512

/-- `C[x][z]`'s word `j`: the window's word `j` of rows 0 to 4. -/
def cS (j : Nat) : Sym :=
  (List.range 4).foldl (fun acc y => .bin .xor .W64 acc (.load 1 (20480 * (y + 1) + 8 * j) 8)) (.load 1 (8 * j) 8)

/-! ## `D` -/

/-- `C[x + 1]`'s byte offset of position `(r9 & 63)`, R9 from 63: `z - 1` mod 64. -/
def zmS : Sym := .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r9)) (.lit 63)) (.lit 6)

/-- `D`'s turn at `z`: `C[x + 1][z - 1]` (0), `C[x - 1][z]` (1), `D[x][z]` (2). -/
def SDt : SState := (((init [64, 64, 64] []).withAlias (.bin .add .W64 (.reg .r8) zmS) 0 0).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r10)) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.reg .r10)) 2 32

/-- `D[x]`'s setup. -/
def wDs (x : Nat) : Option (List Leaf) := run code jumps [383] 366 (SD x)

/-- The setup's one leaf at the turn: `C[x - 1]` in RDI, `C[x + 1]` in R8 (`C` at frame offset 696), `D[x]` plus 32
in RCX (`D` at 21176), R9 at 63, R10 at 0. -/
def dsOk (x : Nat) : Bool :=
  match wDs x with
  | some [lf] => lf.stop == .at 383 && lf.conds == [] && lf.S.reg .rdi == some (.ptr 0 (704 + 4096 * ((x + 4) % 5))) &&
    lf.S.reg .r8 == some (.ptr 0 (704 + 4096 * ((x + 1) % 5))) && lf.S.reg .rcx == some (.ptr 0 (21216 + 4096 * x)) &&
    lf.S.reg .r9 == some (.lit 63) && lf.S.reg .r10 == some (.lit 0) && lf.S.reg .rsi == some (.lit (x + 1)) &&
    lf.S.reg .rdx == some (.lit (x + 4)) && lf.S.reg .rax == some (.ptr 0 (17088 + 4096 * x)) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbx == some (.lit 0) && lf.S.reg .r15 == some (.lit mag5) &&
    [Reg64.rbp, .r12, .r13, .r14].all (fun q => lf.S.reg q == some (.reg q)) &&
    lf.S.mem == [] && lf.S.regions == [41720]
  | _ => false

/-! ## ρ and π -/

/-- `u`'s byte offset of position `r8 & 63` in its lane. -/
def zS : Sym := .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r8)) (.lit 63)) (.lit 6)

/-- ρ and π's turn at `z`: the state's position (0), `D`'s (1), `u`'s target (2). -/
def SPt : SState := (((init [64, 64, 64] []).withAlias (.bin .add .W64 (.reg .rcx) (.reg .r9)) 0 32).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r9)) 1 32).withAlias (.bin .add .W64 (.reg .rsi) zS) 2 0

/-- Lane `l`'s setup. -/
def wPs (l : Nat) : Option (List Leaf) := run code jumps [424] 406 (SP l)

/-- The setup's one leaf at the turn: the state's lane `l` (+ 32), `D[l % 5]` (+ 32, frame offset 21176), `u`'s lane
`π(l)`, `ρ(l)` in R8. -/
def psOk (l : Nat) : Bool :=
  match wPs l with
  | some [lf] => lf.stop == .at 424 && lf.conds == [] && lf.S.reg .rcx == some (.ptr 1 (32 + 4096 * l)) &&
    lf.S.reg .rdi == some (.ptr 0 (21216 + 4096 * (l % 5))) && lf.S.reg .rsi == some (.ptr 2 (4096 * keccakPi l)) &&
    lf.S.reg .r8 == some (.lit (keccakRho.getD l 0)) && lf.S.reg .r9 == some (.lit 0) &&
    lf.S.reg .rdx == some (.lit (l + 1)) && lf.S.reg .rax == some (.ptr 0 (21216 + 4096 * l)) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .r12 == some (.ptr 1 0) && lf.S.reg .r15 == some (.lit mag5) &&
    [Reg64.rbx, .rbp, .r13, .r14].all (fun q => lf.S.reg q == some (.reg q)) &&
    lf.S.mem == [] && lf.S.regions == [41720, 102400, 102400, 200, 100]
  | _ => false

end

end X86.Pilot.NC7Turns
