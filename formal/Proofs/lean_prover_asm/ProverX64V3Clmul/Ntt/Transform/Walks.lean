module

public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Div
public import ProverX64V3Clmul.Ntt.Transform.ValPlan
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `transform`'s plan: the walks between its cuts

Each walk of `transform`'s plan (directives 0 to 196 and 430), from a cut (`Ntt.Transform.Cuts`) to
the next cuts and stops, checked by the kernel, and each leaf's edge to the cut it reaches
(`edgeOk2`). A division (`div`, which the executor does not follow) is continued from the state
`step_div` leaves (`afterDiv`): a walk from the directive after it, or, where that directive is a
cut, the edge from that state itself. The divisions and their ghosts (quotient, remainder):

| directive | form | ghosts | continued by |
| --- | --- | --- | --- |
| 25 | `divq %rcx` | 40, 41 | `w26` to `c66` |
| 48 | `divl %ecx` | 42, 43 | `w49` to `c66` |
| 82 | `divl %esi` | 44, 45 | `w83` to `c106` |
| 97 (from `c66`) | `divl %esi` | 46, 47 | `w98a` to `c106` |
| 97 (from `w83`) | `divl %esi` | 48, 49 | `w98b` to `c106` |
| 156 | `divl 64(%rsp)` | 50, 51 | the edge to `c157` |
| 190 | `divq %rcx` | 52, 53 | `w191` to `c196` |
| 195 | `divl %ecx` | 54, 55 | the edge to `c196` |

The leaves at the calls of stop entries (`stopSites`: 1538, 1544, 1549, 1911, 1914) are stops.
An edge's ghosts name the leaf's values (`regV`, `memV`), so that each is read off the walk's state.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Register `r`'s value in the state `S` (`0` if unknown). -/
def regV (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The value the state `S` wrote at offset `o` of region `r` (`0` if none). -/
def memV (S : SState) (r o : Nat) : Sym := ((findWrite r o S.mem).map (·.1)).getD (.lit 0)

/-- Where a walk of the plan writes: the frame below the return address. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 624)]

/-! ## The entry to `.L…_11` (`c66`) -/

sym_walk wE := run code jt cuts entry.i entry.S

sym_walk w26 := run code jt cuts 26 (afterDiv 40 41 wE.S1)

sym_walk w49 := run code jt cuts 49 (afterDiv 42 43 wE.S1)

/-- The edge into `c66`: the stack argument's region (ghost `19`, the frame's offset `632`), the
quotient `q` of the message's length by `n_lanes`, `log_d = start + tz(q)`, `num_ntts`. -/
def σ66 (q : Nat) : List (Nat × Sym) :=
  [(19, .ptr 0 632), (20, .var q), (21, .bin .add .W64 (.var 2) (.un .ctz .W64 (.var q))), (29, .load 1 16 8)]

theorem w26_0 : edgeOk2 (σ66 40) entry c66 6 w26.S0 limF = true := by
  decide +kernel

theorem w49_1 : edgeOk2 (σ66 42) entry c66 6 w49.S1 limF = true := by
  decide +kernel

/-- The entry walk's leaves: RSP 8 into the frame at the panics and the divisions, and the divisions'
operands, the message's length (RAX), `0` (RDX) and the lane count (RCX). -/
theorem wE_regs : wE.S0.reg .rsp = some (.ptr 0 8) ∧ wE.S1.reg .rsp = some (.ptr 0 8) ∧
    wE.S1.reg .rax = some (.load 3 16 8) ∧ wE.S1.reg .rdx = some (.lit 0) ∧
    wE.S1.reg .rcx = some (.load 3 24 8) ∧ w26.S1.reg .rsp = some (.ptr 0 8) ∧
    w49.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The entry's state reads none of the divisions' ghosts 40 to 43. -/
theorem entry_free : stFree (some 40) entry.S = true ∧ stFree (some 41) entry.S = true ∧
    stFree (some 42) entry.S = true ∧ stFree (some 43) entry.S = true := by
  decide +kernel

/-- The divisions of the entry walk: `divq %rcx` (25), `divl %ecx` (48). -/
theorem code_divE : code[25]? = some (divDir .W64 .rcx) ∧ code[48]? = some (divDir .W32 .rcx) := by
  decide +kernel

/-! ## `.L…_11` to `.L…_22` (`c106`) -/

sym_walk w66 := run code jt cuts c66.i c66.S

sym_walk w83 := run code jt cuts 83 (afterDiv 44 45 w66.S6)

sym_walk w98a := run code jt cuts 98 (afterDiv 46 47 w66.S5)

sym_walk w98b := run code jt cuts 98 (afterDiv 48 49 w83.S2)

/-- The edge into `c106`: the plan's first bound on a group's layers, R15. -/
def σ106 (S : SState) : List (Nat × Sym) := [(22, regV S .r15)]

theorem w66_3 : edgeOk2 (σ106 w66.S3) c66 c106 7 w66.S3 limF = true := by
  decide +kernel

theorem w66_4 : edgeOk2 (σ106 w66.S4) c66 c106 7 w66.S4 limF = true := by
  decide +kernel

theorem w83_0 : edgeOk2 (σ106 w83.S0) c66 c106 7 w83.S0 limF = true := by
  decide +kernel

theorem w83_1 : edgeOk2 (σ106 w83.S1) c66 c106 7 w83.S1 limF = true := by
  decide +kernel

theorem w98a_0 : edgeOk2 (σ106 w98a.S0) c66 c106 7 w98a.S0 limF = true := by
  decide +kernel

theorem w98b_0 : edgeOk2 (σ106 w98b.S0) c66 c106 7 w98b.S0 limF = true := by
  decide +kernel

/-! ## `.L…_22` to `.L…_27` (`c140`) -/

sym_walk w106 := run code jt cuts c106.i c106.S

/-- The edge into `c140`: the thread count's bound on the deep pass, RCX. -/
def σ140 (S : SState) : List (Nat × Sym) := [(23, regV S .rcx)]

theorem w106_0 : edgeOk2 (σ140 w106.S0) c106 c140 7 w106.S0 limF = true := by
  decide +kernel

theorem w106_2 : edgeOk2 (σ140 w106.S2) c106 c140 7 w106.S2 limF = true := by
  decide +kernel

/-! ## `.L…_27` to `.L…_29` (`c157`) -/

sym_walk w140 := run code jt cuts c140.i c140.S

/-- The edge into `c157`: RAX (`L2 / num_ntts`, or not computed), the plan's `deep_start` (RBP) and
its start (`56(%rsp)`). -/
def σ157 (S : SState) : List (Nat × Sym) := [(24, regV S .rax), (25, regV S .rbp), (26, memV S 0 64)]

theorem w140_0 : edgeOk2 (σ157 w140.S0) c140 c157 7 w140.S0 limF = true := by
  decide +kernel

/-- The division at 156, continued at the cut `c157`. -/
theorem w140_1 : edgeOk2 (σ157 (afterDiv 50 51 w140.S1)) c140 c157 7 (afterDiv 50 51 w140.S1) limF = true := by
  decide +kernel

/-! ## `.L…_29` to `.L…_33` (`c180`) and `.L…_75` (`c430`) -/

sym_walk w157 := run code jt cuts c157.i c157.S

/-- The edge into `c180` and `c430`: `max_g`'s bound (`160(%rsp)`). -/
def σ180 (S : SState) : List (Nat × Sym) := [(27, memV S 0 168)]

theorem w157_0 : edgeOk2 (σ180 w157.S0) c157 c180 7 w157.S0 limF = true := by
  decide +kernel

theorem w157_1 : edgeOk2 (σ180 w157.S1) c157 c180 7 w157.S1 limF = true := by
  decide +kernel

/-- Into `c430` with the source's tag `3` (`Lanes`). -/
theorem w157_2 : edgeOk2 (σ180 w157.S2 ++ [(32, .lit 3)]) c157 c430 7 w157.S2 limF = true := by
  decide +kernel

theorem w157_3 : edgeOk2 (σ180 w157.S2) c157 c180 7 w157.S2 limF = true := by
  decide +kernel

/-! ## `.L…_33` to `.L…_36` (`c196`) -/

sym_walk w180 := run code jt cuts c180.i c180.S

sym_walk w191 := run code jt cuts 191 (afterDiv 52 53 w180.S1)

theorem w191_0 : edgeOk2 [(28, .var 52)] c180 c196 7 w191.S0 limF = true := by
  decide +kernel

/-- The division at 195, continued at the cut `c196`. -/
theorem w180_0 : edgeOk2 [(28, .var 54)] c180 c196 7 (afterDiv 54 55 w180.S0) limF = true := by
  decide +kernel

/-! ## The plan's leaves: stops, divisions -/

/-- `w66`'s and `w83`'s leaves: RSP 8 into the frame at the panics and the divisions; the divisions of
`2^18` (82) and `2^17` (97) by `num_ntts` (ghost `29`, ESI), RDX zero. -/
theorem w66_regs : w66.S0.reg .rsp = some (.ptr 0 8) ∧ w66.S1.reg .rsp = some (.ptr 0 8) ∧
    w66.S2.reg .rsp = some (.ptr 0 8) ∧
    w66.S5.reg .rsp = some (.ptr 0 8) ∧ w66.S5.reg .rax = some (.lit 131072) ∧
    w66.S5.reg .rdx = some (.lit 0) ∧ w66.S5.reg .rsi = some (.var 29) ∧
    w66.S6.reg .rsp = some (.ptr 0 8) ∧ w66.S6.reg .rax = some (.lit 262144) ∧
    w66.S6.reg .rdx = some (.lit 0) ∧ w66.S6.reg .rsi = some (.var 29) ∧
    w83.S2.reg .rsp = some (.ptr 0 8) ∧ w83.S2.reg .rax = some (.lit 131072) ∧
    w83.S2.reg .rdx = some (.lit 0) ∧ w83.S2.reg .rsi = some (.var 29) := by
  decide +kernel

/-- `w106`'s panic, `w140`'s division of `2^17` by `num_ntts` at `64(%rsp)` (156), `w180`'s of the
window's length by `num_ntts` (190 `divq %rcx`, 195 `divl %ecx`). -/
theorem w106_regs : w106.S1.reg .rsp = some (.ptr 0 8) ∧
    w140.S1.reg .rsp = some (.ptr 0 8) ∧ w140.S1.reg .rax = some (.lit 131072) ∧
    w140.S1.reg .rdx = some (.lit 0) ∧
    w180.S0.reg .rsp = some (.ptr 0 8) ∧ w180.S0.reg .rax = some (.un .trunc .W32 (.load 1 8 8)) ∧
    w180.S0.reg .rdx = some (.lit 0) ∧ w180.S0.reg .rcx = some (.var 29) ∧
    w180.S1.reg .rsp = some (.ptr 0 8) ∧ w180.S1.reg .rax = some (.load 1 8 8) ∧
    w180.S1.reg .rdx = some (.lit 0) ∧ w180.S1.reg .rcx = some (.var 29) := by
  decide +kernel

/-- `num_ntts` at `64(%rsp)`, four bytes: the divisor at 156. -/
abbrev div156 : RegOrMem .W32 := .mem ⟨some (.reg .rsp), none, .int64 64⟩

/-- The divisor at 156: `num_ntts`'s four low bytes. -/
theorem w140_rm : w140.S1.readRM div156 = some (.un (.bytes 0 4) .W64 (.var 29)) := by
  decide +kernel

/-- The plan's divisions: 82 and 97 (`divl %esi`), 156 (`divl 64(%rsp)`), 190 (`divq %rcx`), 195
(`divl %ecx`). -/
theorem code_divP : code[82]? = some (divDir .W32 .rsi) ∧ code[97]? = some (divDir .W32 .rsi) ∧
    code[156]? = some (.instr (.regular .W64 .W32 (.div div156))) ∧ code[190]? = some (divDir .W64 .rcx) ∧
    code[195]? = some (divDir .W32 .rcx) := by
  decide +kernel

/-- The cuts' states read none of their divisions' ghosts. -/
theorem plan_free : stFree (some 44) c66.S = true ∧ stFree (some 45) c66.S = true ∧
    stFree (some 46) c66.S = true ∧ stFree (some 47) c66.S = true ∧ stFree (some 48) c66.S = true ∧
    stFree (some 49) c66.S = true ∧ stFree (some 50) c140.S = true ∧ stFree (some 51) c140.S = true ∧
    stFree (some 52) c180.S = true ∧ stFree (some 53) c180.S = true ∧ stFree (some 54) c180.S = true ∧
    stFree (some 55) c180.S = true := by
  decide +kernel


/-- The plan's edges' ghosts, as `ValPlan` names their values: `deep` into `c106` (`22`), `par_log` into
`c140` (`23`), `L2 / num_ntts`, `max(par_log, log_d ∸ deep)` and `deep_start` into `c157` (`24` to `26`),
`max_g` into `c180` and `c430` (`27`). -/
theorem σ_plan : σ106 w66.S3 = [(22, .lit 1)] ∧ σ106 w66.S4 = [(22, .lit 1)] ∧
    σ106 w83.S0 = [(22, fitS (.var 44) (.var 15))] ∧ σ106 w83.S1 = [(22, .lit 1)] ∧
    σ106 w98b.S0 = [(22, fitS (.var 48) (fitS (.var 44) (.var 15)))] ∧
    σ140 w106.S0 = [(23, .lit 0)] ∧ σ140 w106.S2 = [(23, parS)] ∧
    σ157 w140.S0 = [(24, .lit 0), (25, g25S), (26, g26S)] ∧
    σ157 (afterDiv 50 51 w140.S1) = [(24, .var 50), (25, g25S), (26, g26S)] ∧
    σ180 w157.S0 = [(27, fitS (.var 24) (.var 24))] ∧ σ180 w157.S1 = [(27, fitS (.var 24) (.var 24))] ∧
    σ180 w157.S2 = [(27, fitS (.var 24) (.var 24))] := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
