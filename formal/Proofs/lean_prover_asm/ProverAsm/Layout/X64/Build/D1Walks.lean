module

public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D1InlineCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' dispatch (D1): its walks and edge checks

- `wT` from `cT`: `IN_TASK` set (else `panic_fmt`, 1296), to `cD`, where the `Pool` and `.LCPI325_0` become regions
  (`cDb`: their words and the statics' are the edge's facts, not the leaf's);
- `wD` from `cD`: the inline path (377, two leaves: fewer than `4097` words, fewer than two threads), the
  publication, then a workers' array of one (to `drain`'s call `cS`), of more (the wake loop `cWH`), or of none
  (`slice_index_fail`, 1347);
- `wWH`, `wWP`, `wWF`: the wake loop, a parked started worker (its parker word, region `rD + 1`), the futex wake;
- `wS`: `drain`'s call; `wJ1` from `cJ`: the join, to `split_stack`'s start `c339`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wT := run code jt cutsD cT.i cT.S
sym_walk wD := run code jt cutsD cD.i cD.S
sym_walk wWH := run code jt cutsD cWH.i cWH.S
sym_walk wWP := run code jt cutsD cWP.i cWP.S
sym_walk wWF := run code jt cutsD cWF.i cWF.S
sym_walk wS := run code jt cutsD cS.i cS.S
sym_walk wJ1 := run code jt cutsD cJ.i cJ.S

/-! ## The edges' ghosts -/

/-- `cT` to `cD`: the constant's base, its label. -/
def σTD : List (Nat × Sym) := [(87, .label ".LCPI325_0")]

/-- The wake loop's limit `24 (T - 1)`, as RBX holds it. -/
def limS : Sym :=
  .bin .add .W64 (.lit 18446744073709551592)
    (.bin .add .W64 (.bin .shl .W64 nThreads (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 nThreads (.lit 3)) (.lit 2)))

/-- `cD` to the wake loop's head: worker `1`, the counter `0`, the limit. -/
def σDW : List (Nat × Sym) := [(88, .bin .add .W64 (.var 86) (.lit 24)), (89, .lit 0), (90, limS)]

/-- The wake loop's next head: the next worker, the counter `24` more. -/
def σWW : List (Nat × Sym) :=
  [(88, .bin .add .W64 (.bin .add .W64 (.var 86) (.var 89)) (.lit 48)), (89, .bin .add .W64 (.lit 24) (.var 89))]

/-- The head to a parked started worker: its thread's handle, the worker's word `0`, and its parker word. -/
def σWP : List (Nat × Sym) := [(92, .load rD 0 8), (91, .bin .add .W64 (.load rD 0 8) (.lit 40))]

/-- `cT`'s walk's writes: the frame, `IN_TASK`. -/
def limT : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1)]

/-- A parked worker's walk's writes: D1's, and its parker word, outer memory. -/
def limP : List (Nat × Nat × Nat) := dirtyD ++ [(rD + 1, 0, 4)]

/-! ## The edge checks, each in the module of its walk -/

/-- The stop calls' leaves (`panic_fmt` at 1296, `slice_index_fail` at 1347): RSP as at the start. -/
theorem stopsD_rsp : wT.S0.reg .rsp = some (.ptr 0 8) ∧ wD.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`IN_TASK` set, to `cD`**: the `Pool` and the constant new (from `rPool`). -/
theorem wT_d_ok : edgeOk2 σTD cT cDb rPool wT.S1 limT = true ∧
    (cT.dirty ++ limT).all (covered σTD [] cT cDb) = true := by
  decide +kernel

/-- **A single thread's dispatch, to `drain`'s call.** -/
theorem wD_s_ok : edgeOk2 [] cD cS rD wD.S3 dirtyD = true ∧ (dirtyD ++ dirtyD).all (covered [] [] cD cS) = true := by
  decide +kernel

/-- **To the wake loop**: worker `1` new (region `rD`). -/
theorem wD_w_ok : edgeOk2 σDW cD cWH rD wD.S2 dirtyD = true ∧
    (dirtyD ++ dirtyD).all (covered σDW [] cD cWH) = true := by
  decide +kernel

/-- **A worker not parked or not started**: to `drain`'s call, or the next worker's head. -/
theorem wWH_ok : edgeOk2 [] cWH cS rD wWH.S0 dirtyD = true ∧ edgeOk2 [] cWH cS rD wWH.S1 dirtyD = true ∧
    edgeOk2 σWW cWH cWH rD wWH.S0 dirtyD = true ∧ edgeOk2 σWW cWH cWH rD wWH.S1 dirtyD = true ∧
    (dirtyD ++ dirtyD).all (covered [] [] cWH cS) = true ∧ (dirtyD ++ dirtyD).all (covered σWW [] cWH cWH) = true := by
  decide +kernel

/-- **A parked started worker**: its parker word new (region `rD + 1`). -/
theorem wWH_p_ok : edgeOk2 σWP cWH cWP (rD + 1) wWH.S2 dirtyD = true ∧
    (dirtyD ++ dirtyD).all (covered σWP [] cWH cWP) = true := by
  decide +kernel

/-- **A parker word that was not `-1`**: to `drain`'s call or the next head; the parker word is outer memory. -/
theorem wWP_ok : edgeOk2 [] cWP cS rD wWP.S0 limP = true ∧ edgeOk2 σWW cWP cWH rD wWP.S0 limP = true ∧
    (dirtyD ++ dirtyD).all (covered [] [] cWP cS) = true ∧ (dirtyD ++ dirtyD).all (covered σWW [] cWP cWH) = true := by
  decide +kernel

/-- The futex wake's call leaf: `SYS_futex` (RDI `202`), `FUTEX_WAKE | FUTEX_PRIVATE_FLAG` (RDX `129`), RSP the
callees' return slot. -/
theorem wWP_futex_regs : wWP.S1.reg .rdi = some (.lit 202) ∧ wWP.S1.reg .rdx = some (.lit 129) ∧
    wWP.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **The futex wake's call to `cWF`**: no result, no write but the parker word. -/
theorem wWP_futex_ok : callOk2 [] [] [] cWP cWF rD wWP.S1 limP [] [] = true ∧
    (dirtyD ++ dirtyD).all (covered [] [] cWP cWF) = true := by
  decide +kernel

/-- **After the futex wake**: to `drain`'s call or the next head. -/
theorem wWF_ok : edgeOk2 [] cWF cS rD wWF.S0 dirtyD = true ∧ edgeOk2 σWW cWF cWH rD wWF.S0 dirtyD = true ∧
    (dirtyD ++ dirtyD).all (covered [] [] cWF cS) = true ∧ (dirtyD ++ dirtyD).all (covered σWW [] cWF cWH) = true := by
  decide +kernel

/-- `drain`'s call leaf: the `Pool` (RDI), RSP the callees' return slot. -/
theorem wS_drain_regs : wS.S0.reg .rdi = some (.var 83) ∧ wS.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `drain`'s call leaf writes only the frame's first 8 bytes (the return address). -/
theorem wS_mem : wS.S0.mem.all (fun w => w.r == 0 && decide (w.off + w.n ≤ 8)) = true := by
  decide +kernel

/-- **`drain`'s call to `cJ`**: `drain` writes the `Pool` below `entry` (and the buffer, outer memory). -/
theorem wS_drain_ok : callOk2 [] [] [] cS cJ rD wS.S0 dirtyD [(rPool, 0, 256)] [] = true ∧
    (dirtyD ++ dirtyD ++ [(rPool, 0, 256)]).all (covered [] [] cS cJ) = true := by
  decide +kernel

/-- The inline path's edge's ghosts: task `0`. -/
def σDI : List (Nat × Sym) := [(93, .lit 0)]

/-- **The inline path**: fewer than `4097` words, or fewer than two threads, to the tasks' loop at task `0`;
it writes only the frame. -/
theorem wD_i_ok : edgeOk2 σDI cD c377 rD wD.S0 dirtyB = true ∧
    (dirtyD ++ dirtyB).all (covered σDI [] cD c377) = true := by
  decide +kernel

/-- **The join, to `split_stack`'s start.** -/
theorem wJ_ok : edgeOk2 [] cJ c339 rD wJ1.S0 dirtyD = true ∧ (dirtyD ++ dirtyD).all (covered [] [] cJ c339) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
