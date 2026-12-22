module

public import ProverAsm.Commit.X64.Keep.NewArgs
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Keep.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `commit_keeping`'s walks between its cuts (`ProverAsm.Commit.X64.Keep.Cuts`)

One walk from each cut but the stop calls' (`stopSites`, `Keep.Stops`), and from each division the executor
stops at (`stuck`), one from the directive after it in the state `divS` gives (the quotient and the remainder
fresh variables, as `step_div` leaves them):

- `w0` from `c0`: panics, or `new`;
- `wN` from `cN`: `standard`;
- `wS` from `cS`: the length's division by `n_lanes`, 64-bit (3329, state `S2`) or 32-bit (3335, `S1`); `wS2d`,
  `wS1d` from after it to `cQ`;
- `wQ` from `cQ`: panics, the plan without the deep pass (`cP`), or the division at 3361 (`S3`); `wQ3d` from
  after it to `cR` or the division by `row_words` in memory at 3370 (`S1`), `wQ3d1d` from after that to `cR`;
- `wR` from `cR`: `cP`, or the division at 3422 (`S2`, `S6`); `wR2d`, `wR6d` from after it to `cP`;
- `wP` from `cP`: panics, `handle_error`, `malloc`, or the window's division (3530 `S2`, 3525 `S3`); `wP2d`,
  `wP3d` to `cL`;
- `wM` from `cM`: `handle_error` (a null block), or the window's division (3530 `S3`, 3525 `S4`); `wM3d`, `wM4d`
  to `cL`;
- `wL` from `cL`: `transform`;
- `wT` from `cT`: back to `cL`, `free`'s call (`cFr`), or `memcpy`; `wFr` from `cFr`: `free`;
- `wF` from `cF`: `memcpy`; `wC`, `wC2` from `cC`, `cC2`: `finish`;
- `wX`, `wX2` from `cX`, `cX2`: a panic (no root), or the stop (3673).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wN := run code jt cuts cN.i cN.S
sym_walk wS := run code jt cuts cS.i cS.S
sym_walk wS1d := run code jt cuts 3336 (divS wS.S1 40)
sym_walk wS2d := run code jt cuts 3330 (divS wS.S2 40)
sym_walk wQ := run code jt cuts cQ.i cQ.S
sym_walk wQ3d := run code jt cuts 3362 (divS wQ.S3 40)
sym_walk wQ3d1d := run code jt cuts 3371 (divS wQ3d.S1 42)
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wR2d := run code jt cuts 3423 (divS wR.S2 40)
sym_walk wR6d := run code jt cuts 3423 (divS wR.S6 40)
sym_walk wP := run code jt cuts cP.i cP.S
sym_walk wP2d := run code jt cuts 3531 (divS wP.S2 40)
sym_walk wP3d := run code jt cuts 3526 (divS wP.S3 40)
sym_walk wM := run code jt cuts cM.i cM.S
sym_walk wM3d := run code jt cuts 3531 (divS wM.S3 50)
sym_walk wM4d := run code jt cuts 3526 (divS wM.S4 50)
sym_walk wL := run code jt cuts cL.i cL.S
sym_walk wT := run code jt cuts cT.i cT.S
sym_walk wFr := run code jt cuts cFr.i cFr.S
sym_walk wF := run code jt cuts cF.i cF.S
sym_walk wC := run code jt cuts cC.i cC.S
sym_walk wC2 := run code jt cuts cC2.i cC2.S
sym_walk wX := run code jt cuts cX.i cX.S
sym_walk wX2 := run code jt cuts cX2.i cX2.S

/-! ## The edge checks, each in the module of its walk -/

/-- `w0`'s panics jump to their calls with RSP as at the start. -/
theorem w0_stop_rsp : w0.S0.reg .rsp = some (.ptr 0 8) ∧ w0.S1.reg .rsp = some (.ptr 0 8) ∧
    w0.S2.reg .rsp = some (.ptr 0 8) ∧ w0.S3.reg .rsp = some (.ptr 0 8) ∧ w0.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `new`'s call leaf of `w0`: the builder at `1344` (RDI), `num_leaves`, `row_words`, `n_lanes`, `64` (RSI, RDX,
RCX, R8), RSP the callees' return slot; RBX, R12, R15 the ghosts' values (`Keep.NewArgs`). -/
theorem w0_new_regs : w0.S5.reg .rdi = some (.ptr 0 1352) ∧ w0.S5.reg .rsi = some leavesS ∧
    w0.S5.reg .rdx = some rowS ∧ w0.S5.reg .rcx = some lanesS ∧ w0.S5.reg .r8 = some (.lit 64) ∧
    w0.S5.reg .rsp = some (.ptr 0 0) ∧ w0.S5.reg .rbx = some logS ∧ w0.S5.reg .r12 = some lanes1S ∧
    w0.S5.reg .r15 = some log63S := by
  decide +kernel

/-- The ghosts from `new`'s call on: RBX `log_n - 6 + log_inv_rate` (29), R12 `n_lanes - 1` (30), R15 RBX's
low six bits (31), `n_lanes` (32, in RCX, `data_words`), `row_words` (33, in RDX). -/
def σN : List (Nat × Sym) := [(29, logS), (30, lanes1S), (31, log63S), (32, lanesS), (33, rowS)]

/-- The writes of `w0`'s path to `new`'s call. -/
def limN : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 120, 128), (0, 152, 160), (0, 168, 176), (0, 200, 208), (0, 488, 496), (0, 1352, 1360)]

/-- **`new`'s call to `cN`**: no register or memory result, `new` writing the builder (`1344`, `1352` in the
frame); the leaf's and the callee's ranges in `cN`'s dirty ones, the walk's writes in `limN`. -/
theorem w0_new_ok : callOk2 σN [] [] c0 cN 5 w0.S5 limN [(0, 1352, 1680)] [] = true ∧
    (limN ++ [(0, 1352, 1680)]).all (covered σN [] c0 cN) = true ∧ writesWithin w0.S5 limN = true := by
  decide +kernel

/-- `wN`'s one leaf, `standard`'s call: the table at `1712` (RDI), `dim` the codeword's log (RSI, ghost 29), RSP
the callees' return slot. -/
theorem wN_std_regs : wN.S0.reg .rdi = some (.ptr 0 1720) ∧ wN.S0.reg .rsi = some (.var 29) ∧
    wN.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`standard`'s call to `cS`**: no result, `standard` writing the table (`1712`, `1720` in the frame); `cN`'s,
the leaf's and the callee's ranges in `cS`'s dirty ones, the walk's writes the return slot. -/
theorem wN_std_ok : callOk2 [] [] [] cN cS 5 wN.S0 [(0, 0, 8)] [(0, 1720, 1768)] [] = true ∧
    (cN.dirty ++ [(0, 0, 8)] ++ [(0, 1720, 1768)]).all (covered [] [] cN cS) = true ∧
    writesWithin wN.S0 [(0, 0, 8)] = true := by
  decide +kernel

/-- `wS`'s leaves: the panic with RSP as at the start; the divisions of the message's length (ghost 24, RAX
truncated for the 32-bit one) by `n_lanes` (ghost 32, RSI), RDX zero. -/
theorem wS_regs : wS.S0.reg .rsp = some (.ptr 0 8) ∧
    wS.S1.reg .rax = some (.un .trunc .W32 (.var 24)) ∧ wS.S1.reg .rdx = some (.lit 0) ∧
    wS.S1.reg .rsi = some (.var 32) ∧
    wS.S2.reg .rax = some (.var 24) ∧ wS.S2.reg .rdx = some (.lit 0) ∧ wS.S2.reg .rsi = some (.var 32) := by
  decide +kernel

/-- The divisions at 3335 (`divl %esi`) and 3329 (`divq %rsi`). -/
theorem code_divS : code[3335]? = some (divDir .W32 .rsi) ∧ code[3329]? = some (divDir .W64 .rsi) := by
  decide +kernel

/-- `cS` reads neither ghost 40 nor 41, the divisions' results. -/
theorem cS_free : stFree (some 40) cS.S = true ∧ stFree (some 41) cS.S = true := by
  decide +kernel

/-- The ghosts at `cQ` from the 32-bit division: the quotient's low half (34). -/
def σQ1 : List (Nat × Sym) := [(34, .un .trunc .W32 (.var 40))]

/-- The ghosts at `cQ` from the 64-bit division: the quotient (34). -/
def σQ2 : List (Nat × Sym) := [(34, .var 40)]

/-- **The edges to `cQ`** after the divisions, the walks writing the builder's address at `304`. -/
theorem wSd_ok : edgeOk2 σQ1 cS cQ 5 wS1d.S0 [(0, 304, 312)] = true ∧
    (cS.dirty ++ [(0, 304, 312)]).all (covered σQ1 [] cS cQ) = true ∧
    edgeOk2 σQ2 cS cQ 5 wS2d.S0 [(0, 304, 312)] = true ∧
    (cS.dirty ++ [(0, 304, 312)]).all (covered σQ2 [] cS cQ) = true := by
  decide +kernel

end

end ProverAsm.Commit.X64.Keep
