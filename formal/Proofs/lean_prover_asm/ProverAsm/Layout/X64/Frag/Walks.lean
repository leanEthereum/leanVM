module

public import ProverAsm.Layout.X64.Frag.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Frag.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The `layout_of` fragment's walks between its cuts (`ProverAsm.Layout.X64.Frag.Cuts`)

- `w0` from `c0`: a length that is not a power of two (the program's, `S0`; the memory's, `S1`) reaches the call
  of `panic_fmt` (1266); else the call of `layout_of` (`S2`), its arguments the `Layout`'s slot `2432(%rsp)`
  (RDI), the lengths' `tzcnt` (RSI, RDX), the row counts' array `480(%rsp)` (RCX), the row counts copied there
  from the execution's bytes `80` to `240`;
- `wL` from `cL`: `mu < 31` reaches `.LBB325_19` (118, `S0`), else the `Err` writes and the call of
  `drop_glue::<Layout>` (112, `S1`);
- `wStop` from the stop call (1266): `panic_fmt`.
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wL := run code jt cuts cL.i cL.S
sym_walk wStop := run code jt [] 1266 stopS

/-- The program's length, `16(%rsi)`. -/
abbrev progS : Sym := .load 1 0 8

/-- The memory's length, `24(exec)`. -/
abbrev memS : Sym := .load 2 0 8

/-- The row count of table `t`, `80 + 32 t` of the execution. -/
abbrev rowS (t : Nat) : Sym := .load 2 (56 + 32 * t) 8

/-- `w0`'s two panics jump to the stop call with RSP as at the start, the lengths' tests failed: the program's
(`S0`), the memory's (`S1`, the program's passed). -/
theorem w0_stops : w0.S0.reg .rsp = some (.ptr 0 8) ∧ w0.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `layout_of`'s call leaf of `w0`: the `Layout`'s slot (RDI), the lengths' `tzcnt` (RSI, RDX), the row counts'
array (RCX), RSP the callees' return slot. -/
theorem w0_call_regs : w0.S2.reg .rdi = some (.ptr 0 2440) ∧ w0.S2.reg .rsi = some (.un .ctz .W64 progS) ∧
    w0.S2.reg .rdx = some (.un .ctz .W64 memS) ∧ w0.S2.reg .rcx = some (.ptr 0 488) ∧
    w0.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- The row counts at `480(%rsp)` (`488` in the frame region) at `layout_of`'s call. -/
theorem w0_rows : ∀ t < 6, ∀ i < 8, findWrite 0 (488 + 8 * t + i) w0.S2.mem = some (rowS t, i) := by
  decide +kernel

/-- The ghosts at `cL`: `log2` of the program's length (21), the length (23). -/
def σL : List (Nat × Sym) := [(21, .un .ctz .W64 progS), (23, progS)]

/-- The writes of `w0`'s path to `layout_of`'s call. -/
def limL : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 120, 128), (0, 480, 488), (0, 488, 536), (0, 1352, 1360)]

/-- **`layout_of`'s call to `cL`**: no register or memory result, `layout_of` writing the `Layout` (`2432`,
`2440` in the frame); the walk's writes in `limL`, all in `cL`'s dirty ranges. -/
theorem w0_call_ok : callOk2 σL [] [] c0 cL 4 w0.S2 limL [(0, 2440, 2648)] [] = true ∧
    (c0.dirty ++ limL ++ [(0, 2440, 2648)]).all (covered σL [] c0 cL) = true ∧ writesWithin w0.S2 limL = true := by
  decide +kernel

/-- `wL`'s exits: RSP as at the start, RBX, RBP, R12, R13, R14, R15 as at `cL`; at the `Err` exit RDI the
`Layout` (`2432(%rsp)`). -/
theorem wL_regs : ∀ S ∈ [wL.S0, wL.S1], S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rbx = some (.var Reg64.rcx.idx) ∧ S.reg .rbp = some (.var 21) ∧ S.reg .r12 = some (.ptr 1 (-16)) ∧
    S.reg .r13 = some (.var Reg64.r9.idx) ∧ S.reg .r14 = some (.ptr 3 0) ∧
    S.reg .r15 = some (.var Reg64.r15.idx) := by
  decide +kernel

theorem wL_rdi : wL.S1.reg .rdi = some (.ptr 0 2440) := by
  decide +kernel

/-- `wL`'s writes: none on the `Ok` path; the result's tag (`2^63 + 3`) and `mu` (the `Layout`'s word `96`,
`2528(%rsp)`, `2536` in the frame region) on the `Err` path. -/
theorem wL_writes : writesWithin wL.S0 [] = true ∧ writesWithin wL.S1 [(3, 0, 16)] = true ∧
    (∀ t < 8, findWrite 3 (0 + t) wL.S1.mem = some (.lit 9223372036854775811, t)) ∧
    (∀ t < 8, findWrite 3 (8 + t) wL.S1.mem = some (.load 0 2536 8, t)) := by
  decide +kernel

end

end ProverAsm.Layout.X64.Frag
