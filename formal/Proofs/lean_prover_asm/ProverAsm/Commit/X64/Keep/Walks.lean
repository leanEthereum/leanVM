module

public import ProverAsm.Commit.X64.Keep.NewArgs
public import ProverAsm.Commit.X64.Keep.PlanArith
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
- `wR` from `cR`: `cD` past `TOPOLOGY`'s thread count, a panic, or, below `2^12` rows (no thread count), `cP`
  or the division at 3422 (`S2`); `wRd` from after it to `cP`;
- `wD` from `cD`: `cP`, or the division at 3422; `wDd` from after it to `cP`;
- `wP` from `cP`: panics, `handle_error`, `malloc`, or the window's division (3530 `S2`, 3525 `S3`); `wP2d`,
  `wP3d` to `cL`;
- `wM` from `cM`: `handle_error` (a null block), or the window's division (3530 `S3`, 3525 `S4`); `wM3d`, `wM4d`
  to `cL`;
- `wL` from `cL`: `transform`;
- `wT` from `cT`: back to `cL`, `free`'s call (`cFr`), or `memcpy`; `wFr` from `cFr`: `free`;
- `wF` from `cF`: `memcpy`; `wC`, `wC2` from `cC`, `cC2`: `finish`;
- `wX`, `wX2` from `cX`, `cX2`: a panic (no node), or the root's load (`cY`, `cY2`);
- `wY`, `wY2` from `cY`, `cY2`: the stop (3673).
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
sym_walk wRd := run code jt cuts 3423 (divS wR.S2 40)
sym_walk wD := run code jt cuts cD.i cD.S
sym_walk wDd := run code jt cuts 3423 (divS wD.S2 40)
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
sym_walk wY := run code jt cuts cY.i cY.S
sym_walk wY2 := run code jt cuts cY2.i cY2.S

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


/-! ### The plan: `cQ` to `cR`, `cD`, `cP` -/

/-- `cQ`, `cR` and `cD` read none of ghosts 40 to 43, the divisions' results. -/
theorem plan_free : stFree (some 40) cQ.S = true ∧ stFree (some 41) cQ.S = true ∧ stFree (some 42) cQ.S = true ∧
    stFree (some 43) cQ.S = true ∧ stFree (some 40) cR.S = true ∧ stFree (some 41) cR.S = true ∧
    stFree (some 40) cD.S = true ∧ stFree (some 41) cD.S = true := by
  decide +kernel

/-- `row_words` at `192(%rsp)`, four bytes: the divisor at 3370. -/
abbrev divMem : RegOrMem .W32 := .mem ⟨some (.reg .rsp), none, .int64 192⟩

/-- The divisions at 3361 and 3422 (`divl %edi`) and at 3370 (`divl 192(%rsp)`). -/
theorem code_divP : code[3361]? = some (divDir .W32 .rdi) ∧ code[3422]? = some (divDir .W32 .rdi) ∧
    code[3370]? = some (.instr (.regular .W64 .W32 (.div divMem))) := by
  decide +kernel

/-- `wQ`'s and `wQ3d`'s leaves: the panics with RSP as at the start; the divisions of `2^18` (3361) and `2^17`
(3370) by `row_words` (ghost 33, RDI or its four bytes at `192`), RDX zero. -/
theorem wQ_regs : wQ.S0.reg .rsp = some (.ptr 0 8) ∧ wQ.S1.reg .rsp = some (.ptr 0 8) ∧
    wQ.S3.reg .rax = some (.lit 262144) ∧ wQ.S3.reg .rdx = some (.lit 0) ∧ wQ.S3.reg .rdi = some (.var 33) ∧
    wQ3d.S1.reg .rax = some (.lit 131072) ∧ wQ3d.S1.reg .rdx = some (.lit 0) ∧
    wQ3d.S1.readRM divMem = some (.un (.bytes 0 4) .W64 (.var 33)) := by
  decide +kernel

/-- The plan without the deep pass's arithmetic (`Keep::BeforeDeep`): the by-halves flag `0`, RCX the constant
`2^32 + 1`, RBP the start's. -/
def σP0 : List (Nat × Sym) := [(38, .lit 0), (39, .lit 4294967297), (44, .var Reg64.rbp.idx)]

/-- The writes from `cQ`: `log_n` at `120`, `n_rows` at `320`, `n_rows · n_lanes` at `480` (`+ 8`). -/
def limQ : List (Nat × Nat × Nat) := [(0, 128, 136), (0, 328, 336), (0, 488, 496)]

/-- `cR`'s ghosts: `log_n - 6` (35), the deep pass's layers `s` (36), the codeword's log (37). -/
def σR (s : Sym) : List (Nat × Sym) := [(35, logRowsS), (36, s), (37, codeLogS)]

/-- **The edges from `cQ`**: to `cP` keeping before the deep pass, to `cR` with the `2^18` budget or the
`2^17` one. -/
theorem wQ_ok : edgeOk2 σP0 cQ cP 5 wQ.S2 limQ = true ∧ (cQ.dirty ++ limQ).all (covered σP0 [] cQ cP) = true ∧
    edgeOk2 (σR deep18S) cQ cR 5 wQ3d.S0 limQ = true ∧
    (cQ.dirty ++ limQ).all (covered (σR deep18S) [] cQ cR) = true ∧
    edgeOk2 (σR deep17S) cQ cR 5 wQ3d1d.S0 limQ = true ∧
    (cQ.dirty ++ limQ).all (covered (σR deep17S) [] cQ cR) = true := by
  decide +kernel

/-- `wR`'s and `wD`'s leaves: the panic with RSP as at the start; the divisions of `2^17` by `row_words` (ghost
33, RDI) at 3422, RDX zero. -/
theorem wR_regs : wR.S3.reg .rsp = some (.ptr 0 8) ∧ wR.S2.reg .rax = some (.lit 131072) ∧
    wR.S2.reg .rdx = some (.lit 0) ∧ wR.S2.reg .rdi = some (.var 33) ∧ wD.S2.reg .rax = some (.lit 131072) ∧
    wD.S2.reg .rdx = some (.lit 0) ∧ wD.S2.reg .rdi = some (.var 33) := by
  decide +kernel

/-- `cP`'s ghosts with the by-halves flag `0`, RCX `x`. -/
def σPlit (x : Sym) : List (Nat × Sym) := [(38, .lit 0), (39, x), (44, .lit 2305843009213693951)]

/-- `cP`'s ghosts with the by-halves flag computed (`r15S a`), `a` the parallel log. -/
def σPr (a : Sym) : List (Nat × Sym) := [(38, r15S a), (39, yS a), (44, .lit 2305843009213693951)]

/-- `TOPOLOGY`'s thread count's write at `320` (`+ 8`). -/
def limR : List (Nat × Nat × Nat) := [(0, 328, 336)]

/-- **The edges from `cR`**: below `2^12` rows to `cP`, the flag `0` or computed; else to `cD`, `planParLog` in
ghost 45. -/
theorem wR_ok : edgeOk2 (σPlit (xS (.lit 0))) cR cP 5 wR.S0 limR = true ∧
    (cR.dirty ++ limR).all (covered (σPlit (xS (.lit 0))) [] cR cP) = true ∧
    edgeOk2 (σPlit (yS (.lit 0))) cR cP 5 wR.S1 limR = true ∧
    (cR.dirty ++ limR).all (covered (σPlit (yS (.lit 0))) [] cR cP) = true ∧
    edgeOk2 (σPr (.lit 0)) cR cP 5 wRd.S0 limR = true ∧
    (cR.dirty ++ limR).all (covered (σPr (.lit 0)) [] cR cP) = true ∧
    edgeOk2 [(45, parS)] cR cD 5 wR.S4 limR = true ∧
    (cR.dirty ++ limR).all (covered [(45, parS)] [] cR cD) = true := by
  decide +kernel

/-- **The edges from `cD`** to `cP`, the flag `0` or computed. -/
theorem wD_ok : edgeOk2 (σPlit (xS (.var 45))) cD cP 5 wD.S0 [] = true ∧
    (cD.dirty ++ []).all (covered (σPlit (xS (.var 45))) [] cD cP) = true ∧
    edgeOk2 (σPlit (yS (.var 45))) cD cP 5 wD.S1 [] = true ∧
    (cD.dirty ++ []).all (covered (σPlit (yS (.var 45))) [] cD cP) = true ∧
    edgeOk2 (σPr (.var 45)) cD cP 5 wDd.S0 [] = true ∧
    (cD.dirty ++ []).all (covered (σPr (.var 45)) [] cD cP) = true := by
  decide +kernel

/-! ### The window's buffer: `cP` to `cM` -/

/-- `wP`'s leaves: the panics (7211, 7851) and `handle_error` (3487) with RSP as at the start; `malloc`'s call with
the window's bytes in RDI, RSP the callees' return slot. -/
theorem wP_regs : wP.S0.reg .rsp = some (.ptr 0 8) ∧ wP.S1.reg .rsp = some (.ptr 0 8) ∧
    wP.S5.reg .rsp = some (.ptr 0 8) ∧ wP.S4.reg .rdi = some bytesS ∧ wP.S4.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `cM`'s ghost from `cP`: the window's word count (43). -/
def σM : List (Nat × Sym) := [(43, wordsS)]

/-- The writes of `wP`'s path to `malloc`: the callees' return slot, the word count at `104` (`+ 8`). -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 112, 120)]

/-- **`malloc`'s call to `cM`**: RAX the block (ghost 42), `malloc` writing nothing of the frame; `cP`'s and the
walk's ranges in `cM`'s dirty ones. -/
theorem wP_ok : callOk2 σM [(.rax, 42)] [] cP cM 5 wP.S4 limP [] [] = true ∧
    (cP.dirty ++ limP ++ []).all (covered σM [42] cP cM) = true ∧ writesWithin wP.S4 limP = true := by
  decide +kernel

/-! ### The windows' loop: `cM` to `cL` -/

/-- `wM`'s leaves: `handle_error` (3487) and the panics (7211, 7851) with RSP as at the start; the division of the
window's words (ghost 43) by `row_words` (ghost 33, RDI), 32-bit (`S3`, RAX truncated) or 64-bit (`S4`), RDX zero;
the panic (7219) after either with RSP as at the start. -/
theorem wM_regs : wM.S0.reg .rsp = some (.ptr 0 8) ∧ wM.S1.reg .rsp = some (.ptr 0 8) ∧
    wM.S2.reg .rsp = some (.ptr 0 8) ∧ wM.S3.reg .rax = some (.un .trunc .W32 (.var 43)) ∧
    wM.S3.reg .rdx = some (.lit 0) ∧ wM.S3.reg .rdi = some (.var 33) ∧ wM.S4.reg .rax = some (.var 43) ∧
    wM.S4.reg .rdx = some (.lit 0) ∧ wM.S4.reg .rdi = some (.var 33) ∧ wM3d.S0.reg .rsp = some (.ptr 0 8) ∧
    wM4d.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The divisions at 3530 (`divl %edi`) and 3525 (`divq %rdi`). -/
theorem code_divM : code[3530]? = some (divDir .W32 .rdi) ∧ code[3525]? = some (divDir .W64 .rdi) := by
  decide +kernel

/-- `cM` reads neither ghost 50 nor 51, the division's results. -/
theorem cM_free : stFree (some 50) cM.S = true ∧ stFree (some 51) cM.S = true := by
  decide +kernel

/-- `cL`'s ghosts from `cM`: RBP (46), a window's rows (47), the windows (48), the by-halves flag's byte (49). -/
def σL : List (Nat × Sym) :=
  [(46, onRowsS), (47, winRowsS), (48, winsS), (49, .un (.zext .W8) .W32 (.var 38))]

/-- The writes from `cM`: the flag at `80`, the block at `96` (`+ 8`). -/
def limM : List (Nat × Nat × Nat) := [(0, 88, 96), (0, 104, 112)]

/-- **The edges from `cM` to `cL`** after either division, `TOPOLOGY` dropped. -/
theorem wMd_ok : edgeOk2 σL cM cL 4 wM3d.S1 limM = true ∧ (cM.dirty ++ limM).all (covered σL [] cM cL) = true ∧
    edgeOk2 σL cM cL 4 wM4d.S1 limM = true := by
  decide +kernel

/-! ### `transform`'s call: `cL` to `cT` -/

/-- `wL`'s one leaf, `transform`'s call: the result at `480` (RDI), the table at `1712` (RSI), the window at `320`
(RDX), `log_inv_rate` (RCX, ghost 22), the source at `240` (R8), the sink's environment at `296` (R9), RSP the
callees' return slot. -/
theorem wL_regs : wL.S0.reg .rdi = some (.ptr 0 488) ∧ wL.S0.reg .rsi = some (.ptr 0 1720) ∧
    wL.S0.reg .rdx = some (.ptr 0 328) ∧ wL.S0.reg .rcx = some (.var 22) ∧ wL.S0.reg .r8 = some (.ptr 0 248) ∧
    wL.S0.reg .r9 = some (.ptr 0 304) ∧ wL.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- The closure's vtable, `transform`'s stack argument. -/
def closureVtable : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.188"

/-- **The words `wL` writes**: the closure's vtable at `0` (`8` in the frame); the source at `240` (tag `3`, the
message's buffer and length, `n_lanes`); the window at `320` (the buffer, its words, `row_words`, the first row
`a window's rows · (windows left − 1)`, and the byte of `on_rows`). -/
theorem wL_words :
    (∀ i ∈ List.range 8, findWrite 0 (8 + i) wL.S0.mem = some (.label closureVtable, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (248 + i) wL.S0.mem = some (.lit 3, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (256 + i) wL.S0.mem = some (.var 23, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (264 + i) wL.S0.mem = some (.var 24, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (272 + i) wL.S0.mem = some (.var 32, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (328 + i) wL.S0.mem = some (.var 42, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (336 + i) wL.S0.mem = some (.var 43, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (344 + i) wL.S0.mem = some (.var 33, i)) ∧
    (∀ i ∈ List.range 8, findWrite 0 (352 + i) wL.S0.mem =
      some (.bin .mul .W64 (.var 47) (.bin .sub .W64 (.var 48) (.lit 1)), i)) ∧
    findWrite 0 360 wL.S0.mem = some (.un .trunc .W8 (.var 46), 0) := by
  decide +kernel

/-- `cT`'s ghost from `cL`: the windows left after this one (48). -/
def σT : List (Nat × Sym) := [(48, .bin .sub .W64 (.var 48) (.lit 1))]

/-- The writes of `wL`: the callees' return slot, the stack argument, the source and the window. -/
def limL : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 8, 16), (0, 248, 280), (0, 328, 361)]

/-- What `transform` writes of the frame: its by-value source at `240` (`248`), its result at `480` (`488`) and,
through the sink, the builder at `1344` (`1352`). -/
def climL : List (Nat × Nat × Nat) := [(0, 248, 280), (0, 488, 536), (0, 1352, 1680)]

/-- **`transform`'s call to `cT`**: no register or memory result, R15 one window fewer. -/
theorem wL_ok : callOk2 σT [] [] cL cT 4 wL.S0 limL climL [] = true ∧
    (cL.dirty ++ limL ++ climL).all (covered σT [] cL cT) = true ∧ writesWithin wL.S0 limL = true := by
  decide +kernel

/-! ### After `transform`: `cT` to `cL`, `cFr` or `memcpy` -/

/-- `wT`'s leaves: the panic (7851) with RSP as at the start; the `memcpy` calls of the builder at `1344` (RSI) to
`480` (RDI), `328` bytes (RDX), RSP the callees' return slot, from `S2` (the plan before its deep layers) and `S5`
(the whole codeword). `S3` (nothing kept, the window empty) is dead. -/
theorem wT_regs : wT.S1.reg .rsp = some (.ptr 0 8) ∧
    wT.S2.reg .rdi = some (.ptr 0 488) ∧ wT.S2.reg .rsi = some (.ptr 0 1352) ∧ wT.S2.reg .rdx = some (.lit 328) ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧
    wT.S5.reg .rdi = some (.ptr 0 488) ∧ wT.S5.reg .rsi = some (.ptr 0 1352) ∧ wT.S5.reg .rdx = some (.lit 328) ∧
    wT.S5.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- The ghosts of the plan `transform` returned, the words at `480` (`488` in the frame) to `512`: `log_d`,
`num_ntts`, `start`, `deep_start`, `max_g` (52 to 56). -/
def σFr : List (Nat × Sym) :=
  [(52, .load 0 488 8), (53, .load 0 496 8), (54, .load 0 504 8), (55, .load 0 512 8), (56, .load 0 520 8)]

/-- The plan's ghosts and the codeword's tag `t` (50). -/
def σC (t : Nat) : List (Nat × Sym) := (50, .lit t) :: σFr

/-- The writes of `wT`'s leaves but the loop's: the callees' return slot, the codeword at `320` (`328`), the
copies' tags at `1264` (`1272`). -/
def limT : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 328, 400), (0, 1272, 1312)]

/-- What `memcpy` writes of the frame: the builder's copy at `480` (`488`). -/
def climC : List (Nat × Nat × Nat) := [(0, 488, 816)]

/-- **`wT`'s edges**: back to `cL` (`S0`, the result's copy at `1264` written), and to `cFr` (`S4`); its `memcpy`
calls to `cC` (`S2` tag `1`, `S5` tag `0`). -/
theorem wT_ok : (edgeOk2 [] cT cL 4 wT.S0 [(0, 1272, 1312)] = true ∧ writesWithin wT.S0 [(0, 1272, 1312)] = true ∧
      (cT.dirty ++ [(0, 1272, 1312)]).all (covered [] [] cT cL) = true) ∧
    (edgeOk2 σFr cT cFr 4 wT.S4 limT = true ∧ writesWithin wT.S4 limT = true ∧
      (cT.dirty ++ limT).all (covered σFr [] cT cFr) = true) ∧
    (callOk2 (σC 1) [] [] cT cC 4 wT.S2 limT climC [] = true ∧ writesWithin wT.S2 limT = true ∧
      (cT.dirty ++ limT ++ climC).all (covered (σC 1) [] cT cC) = true) ∧
    (callOk2 (σC 0) [] [] cT cC 4 wT.S5 limT climC [] = true ∧ writesWithin wT.S5 limT = true ∧
      (cT.dirty ++ limT ++ climC).all (covered (σC 0) [] cT cC) = true) := by
  decide +kernel

/-! ### The plan keeping nothing: `free` from `cFr`, `memcpy` from `cF` -/

/-- `wFr`'s one leaf, `free`'s call of the window's buffer (ghost 42), RSP the callees' return slot. -/
theorem wFr_regs : wFr.S0.reg .rdi = some (.var 42) ∧ wFr.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `cF`**: no result, the callees' return slot written. -/
theorem wFr_ok : callOk2 [] [] [] cFr cF 4 wFr.S0 [(0, 0, 8)] [] [] = true ∧
    writesWithin wFr.S0 [(0, 0, 8)] = true ∧ (cFr.dirty ++ [(0, 0, 8)] ++ []).all (covered [] [] cFr cF) = true := by
  decide +kernel

/-- `wF`'s one leaf, `memcpy` of the builder at `1344` (RSI) to `480` (RDI), `328` bytes (RDX). -/
theorem wF_regs : wF.S0.reg .rdi = some (.ptr 0 488) ∧ wF.S0.reg .rsi = some (.ptr 0 1352) ∧
    wF.S0.reg .rdx = some (.lit 328) ∧ wF.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`wF`'s `memcpy` call to `cC2`**, writing what `wT`'s leaves but the loop's write. -/
theorem wF_ok : callOk2 [] [] [] cF cC2 4 wF.S0 limT climC [] = true ∧ writesWithin wF.S0 limT = true ∧
    (cF.dirty ++ limT ++ climC).all (covered [] [] cF cC2) = true := by
  decide +kernel

/-! ### `finish`, the root's load -/

/-- `wC`'s and `wC2`'s one leaf, `finish`'s call: the tree at `240` (RDI), the builder's copy at `480` (RSI). -/
theorem wC_regs : wC.S0.reg .rdi = some (.ptr 0 248) ∧ wC.S0.reg .rsi = some (.ptr 0 488) ∧
    wC.S0.reg .rsp = some (.ptr 0 0) ∧ wC2.S0.reg .rdi = some (.ptr 0 248) ∧
    wC2.S0.reg .rsi = some (.ptr 0 488) ∧ wC2.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- What `finish` writes of the frame: the tree at `240` (`248`). -/
def climX : List (Nat × Nat × Nat) := [(0, 248, 288)]

/-- `finish`'s result words the cuts after it name: the nodes' buffer (`248`, ghost 57) and their count (`256`,
ghost 58). -/
def resX : List (Nat × Nat × Nat) := [(0, 256, 57), (0, 264, 58)]

/-- **`finish`'s calls to `cX`, `cX2`**, the callees' return slot written. -/
theorem wC_ok : (callOk2 [] [] resX cC cX 4 wC.S0 [(0, 0, 8)] climX [] = true ∧
      writesWithin wC.S0 [(0, 0, 8)] = true ∧
      (cC.dirty ++ [(0, 0, 8)] ++ climX).all (covered [] (exOf [] resX) cC cX) = true) ∧
    (callOk2 [] [] resX cC2 cX2 4 wC2.S0 [(0, 0, 8)] climX [] = true ∧
      writesWithin wC2.S0 [(0, 0, 8)] = true ∧
      (cC2.dirty ++ [(0, 0, 8)] ++ climX).all (covered [] (exOf [] resX) cC2 cX2) = true) := by
  decide +kernel

/-- The root's address, ghost 59. -/
def σY : List (Nat × Sym) := [(59, .bin .add .W64 (.var 57) rootOffS)]

/-- **`wX`'s, `wX2`'s leaves**: the panic (7856, no node) with RSP as at the start, and the root's load. -/
theorem wX_ok : wX.S0.reg .rsp = some (.ptr 0 8) ∧ wX2.S0.reg .rsp = some (.ptr 0 8) ∧
    (edgeOk2 σY cX cY 4 wX.S1 [] = true ∧ writesWithin wX.S1 [] = true ∧
      cX.dirty.all (covered σY [] cX cY) = true) ∧
    (edgeOk2 σY cX2 cY2 4 wX2.S1 [] = true ∧ writesWithin wX2.S1 [] = true ∧
      cX2.dirty.all (covered σY [] cX2 cY2) = true) := by
  decide +kernel

/-! ### The results' copies, `wY` and `wY2` to the stop -/

/-- Each `(o, v)` of `ws` is a word `S` wrote at offset `o` of region 0: `v`, all 8 bytes. -/
def WordsIs (S : SState) (ws : List (Nat × Sym)) : Bool :=
  ws.all fun w => (List.range 8).all fun t => decide (findWrite 0 (w.1 + t) S.mem = some (w.2, t))

/-- `S` wrote none of the 8 bytes at each offset `o ∈ os` of region 0. -/
def Untouched (S : SState) (os : List Nat) : Bool :=
  os.all fun o => (List.range 8).all fun t => decide (findWrite 0 (o + t) S.mem = none)

theorem WordsIs.get {S : SState} {ws : List (Nat × Sym)} (h : WordsIs S ws = true) {o : Nat} {v : Sym}
    (hw : (o, v) ∈ ws) : ∀ t < 8, findWrite 0 (o + t) S.mem = some (v, t) := fun t ht => by
  simp only [WordsIs, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h _ hw t ht

theorem Untouched.get {S : SState} {os : List Nat} (h : Untouched S os = true) {o : Nat} (ho : o ∈ os) :
    ∀ t < 8, findWrite 0 (o + t) S.mem = none := fun t ht => by
  simp only [Untouched, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h _ ho t ht

/-- The words `wY` and `wY2` both leave, at offsets of region 0 (the frame's `+ 8`): the root's 32 bytes at `2688`
from region 4; the plan at `2728` (`2720 + 8`, ghosts 52 to 56); the table's 48 bytes at `2792` from `1712`; the
tree's 40 bytes at `2840` from `240`, its nodes' buffer and count the ghosts 57, 58; `row_words` at `2880`. -/
def outW : List (Nat × Sym) :=
  [(2696, .load 4 0 8), (2704, .load 4 8 8), (2712, .load 4 16 8), (2720, .load 4 24 8),
   (2736, .var 52), (2744, .var 53), (2752, .var 54), (2760, .var 55), (2768, .var 56),
   (2800, .load 0 1720 8), (2808, .load 0 1728 8), (2816, .load 0 1736 8), (2824, .load 0 1744 8),
   (2832, .load 0 1752 8), (2840, .load 0 1760 8),
   (2848, .load 0 248 8), (2856, .var 57), (2864, .var 58), (2872, .load 0 272 8), (2880, .load 0 280 8),
   (2888, .var 33)]

/-- The codeword's other words when it keeps the buffer: the tag (ghost 50) and its `Vec` (capacity, buffer,
length: ghosts 43, 42, 43). -/
def keptOutW : List (Nat × Sym) := [(2728, .var 50), (2776, .var 43), (2784, .var 42), (2792, .var 43)]

/-- The codeword's other words when it keeps nothing: the tag `2` and `n_lanes` (ghost 32). -/
def nothingOutW : List (Nat × Sym) := [(2728, .lit 2), (2776, .var 32)]

/-- What `wY` and `wY2` write of the frame: the scratch at `480` and the results. -/
def limY : List (Nat × Nat × Nat) :=
  [(0, 488, 816), (0, 2696, 2728), (0, 2728, 2800), (0, 2800, 2848), (0, 2848, 2888), (0, 2888, 2896)]

/-- **`wY`'s, `wY2`'s one leaf**, the stop (3673): RSP as at the start, RBP, R13, R14 the live-ins `1696`, `136`,
`1840` (ghosts 28, 22, 24), the results' words, `log_n` at `120` and the message's buffer at `160` untouched. -/
theorem wY_ok : (wY.S0.reg .rsp = some (.ptr 0 8) ∧ wY.S0.reg .rbp = some (.var 28) ∧
      wY.S0.reg .r13 = some (.var 22) ∧ wY.S0.reg .r14 = some (.var 24) ∧ WordsIs wY.S0 (outW ++ keptOutW) = true ∧
      Untouched wY.S0 [128, 168] = true ∧ writesWithin wY.S0 limY = true) ∧
    (wY2.S0.reg .rsp = some (.ptr 0 8) ∧ wY2.S0.reg .rbp = some (.var 28) ∧
      wY2.S0.reg .r13 = some (.var 22) ∧ wY2.S0.reg .r14 = some (.var 24) ∧
      WordsIs wY2.S0 (outW ++ nothingOutW) = true ∧ Untouched wY2.S0 [128, 168] = true ∧
      writesWithin wY2.S0 limY = true) := by
  decide +kernel

end

end ProverAsm.Commit.X64.Keep
