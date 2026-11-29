module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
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

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

/-! ## `C` -/

/-- The byte offset of position `z + 64 x`, `rdx = 64 x`. -/
def r8S : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .rdi) (.reg .rdx)) (.lit 6)

/-- `C`'s turn at `z`: the slot (0) and the state's window (1). -/
def SCt : SState := (((init [64, 81984] []).withAlias (.bin .add .W64 (.reg .rsp) r8S) 0 (-696)).withAlias
  (.bin .add .W64 (.reg .r12) r8S) 1 0).withAlias (.reg .rsi) 1 20512

sym_walk wCx := run code jumps [333] 327 SF
sym_walk wCt := run code jumps [333, 352] 333 SCt
sym_walk wCe := run code jumps [327] 352 SF

/-- `C[x][z]`'s word `j`: the window's word `j` of rows 0 to 4. -/
def cS (j : Nat) : Sym :=
  (List.range 4).foldl (fun acc y => .bin .xor .W64 acc (.load 1 (20480 * (y + 1) + 8 * j) 8)) (.load 1 (8 * j) 8)

theorem wCx_0 : (wCx.S0.reg .rdx == some (.bin .shl .W64 (.reg .rcx) (.lit 6)) &&
    wCx.S0.reg .rsi == some (.reg .rax) && wCx.S0.reg .rdi == some (.lit 0) && wCx.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wCx.S0.reg q == some (.reg q)) &&
    wCx.S0.mem == [] && wCx.S0.regions == [41720]) = true := by decide +kernel

theorem wCt_0 : ((List.range 8).all (fun j => loadSym wCt.S0.mem 0 (8 * j) 8 == cS j) &&
    wCt.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    wCt.S0.reg .rsi == some (.bin .add .W64 (.lit 64) (.reg .rsi)) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rbp, .rsp, .r12, .r13, .r14, .r15].all (fun q => wCt.S0.reg q == some (.reg q)) &&
    writesWithin wCt.S0 [(0, 0, 64)] && wCt.S0.regions == [64, 81984]) = true := by decide +kernel

theorem wCe_0 : (wCe.S0.reg .rax == some (.bin .add .W64 (.lit 4096) (.reg .rax)) &&
    wCe.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && wCe.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wCe.S0.reg q == some (.reg q)) &&
    wCe.S0.mem == [] && wCe.S0.regions == [41720]) = true := by decide +kernel

/-- `memset(D, 0, 20480)`, `D` at frame offset 21176. -/
theorem wCe_1 : (wCe.S1.reg .rdi == some (.ptr 0 21184) && wCe.S1.reg .rsi == some (.lit 0) &&
    wCe.S1.reg .rdx == some (.lit 20480) && wCe.S1.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wCe.S1.reg q == some (.reg q)) &&
    loadSym wCe.S1.mem 0 0 8 == .retAddr && writesWithin wCe.S1 [(0, 0, 8)] && wCe.S1.regions == [41720]) = true := by
  decide +kernel

/-! ## `D` -/

/-- `C[x + 1]`'s byte offset of position `(r9 & 63)`, R9 from 63: `z - 1` mod 64. -/
def zmS : Sym := .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r9)) (.lit 63)) (.lit 6)

/-- `D`'s turn at `z`: `C[x + 1][z - 1]` (0), `C[x - 1][z]` (1), `D[x][z]` (2). -/
def SDt : SState := (((init [64, 64, 64] []).withAlias (.bin .add .W64 (.reg .r8) zmS) 0 0).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r10)) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.reg .r10)) 2 32

sym_walk wDt := run code jumps [383, 397] 383 SDt
sym_walk wDe := run code jumps [366, 406] 397 SF

theorem wDt_0 : ((List.range 8).all (fun j =>
      loadSym wDt.S0.mem 2 (8 * j) 8 == .bin .xor .W64 (.load 0 (8 * j) 8) (.load 1 (8 * j) 8)) &&
    wDt.S0.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    wDt.S0.reg .r10 == some (.bin .add .W64 (.lit 64) (.reg .r10)) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r8, .r12, .r13, .r14, .r15].all
      (fun q => wDt.S0.reg q == some (.reg q)) &&
    writesWithin wDt.S0 [(2, 0, 64)] && wDt.S0.regions == [64, 64, 64]) = true := by decide +kernel

theorem wDe_0 : (wDe.S0.reg .rax == some (.bin .add .W64 (.lit 4096) (.reg .rax)) &&
    wDe.S0.reg .rcx == some (.bin .add .W64 (.lit 4096) (.reg .rcx)) &&
    wDe.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && wDe.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rsi, .rbp, .r12, .r13, .r14, .r15].all (fun q => wDe.S0.reg q == some (.reg q)) &&
    wDe.S0.mem == [] && wDe.S0.regions == [41720]) = true := by decide +kernel

/-- To ρ and π: `D` (RBP) in RAX, the state's lane 0 plus 32 (frame word 176) in RCX, the lane 0 in RDX. -/
theorem wDe_1 : (wDe.S1.reg .rax == some (.reg .rbp) && wDe.S1.reg .rcx == some (.load 0 176 8) &&
    wDe.S1.reg .rdx == some (.lit 0) && wDe.S1.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wDe.S1.reg q == some (.reg q)) &&
    wDe.S1.mem == [] && wDe.S1.regions == [41720]) = true := by decide +kernel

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

theorem ds_ok : (List.range 5).all dsOk = true := by decide +kernel

/-! ## ρ and π -/

/-- `u`'s byte offset of position `r8 & 63` in its lane. -/
def zS : Sym := .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r8)) (.lit 63)) (.lit 6)

/-- ρ and π's turn at `z`: the state's position (0), `D`'s (1), `u`'s target (2). -/
def SPt : SState := (((init [64, 64, 64] []).withAlias (.bin .add .W64 (.reg .rcx) (.reg .r9)) 0 32).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r9)) 1 32).withAlias (.bin .add .W64 (.reg .rsi) zS) 2 0

sym_walk wPt := run code jumps [424, 438] 424 SPt
sym_walk wPe := run code jumps [406, 446] 438 SF

theorem wPt_0 : ((List.range 8).all (fun j =>
      loadSym wPt.S0.mem 2 (8 * j) 8 == .bin .xor .W64 (.load 0 (8 * j) 8) (.load 1 (8 * j) 8)) &&
    wPt.S0.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    wPt.S0.reg .r9 == some (.bin .add .W64 (.lit 64) (.reg .r9)) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r12, .r13, .r14, .r15].all
      (fun q => wPt.S0.reg q == some (.reg q)) &&
    writesWithin wPt.S0 [(2, 0, 64)] && wPt.S0.regions == [64, 64, 64]) = true := by decide +kernel

theorem wPe_0 : (wPe.S0.reg .rax == some (.bin .add .W64 (.lit 4096) (.reg .rax)) &&
    wPe.S0.reg .rcx == some (.bin .add .W64 (.lit 4096) (.reg .rcx)) && wPe.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rdx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wPe.S0.reg q == some (.reg q)) &&
    wPe.S0.mem == [] && wPe.S0.regions == [41720]) = true := by decide +kernel

/-- To χ: `u` (frame word 40) in RBX, the state in RBP, the lane in R15. -/
theorem wPe_1 : (wPe.S1.reg .rbx == some (.load 0 40 8) && wPe.S1.reg .rbp == some (.reg .r12) &&
    wPe.S1.reg .r15 == some (.lit 0) && wPe.S1.reg .rsp == some (.ptr 0 8) &&
    [Reg64.r12, .r13, .r14].all (fun q => wPe.S1.reg q == some (.reg q)) &&
    wPe.S1.mem == [] && wPe.S1.regions == [41720]) = true := by decide +kernel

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

theorem ps_ok : (List.range 25).all psOk = true := by decide +kernel

end

end X86.Pilot.NC7Turns
