module

public import ProverAsm.Commit.X64.Keep.Cuts
public import Elf.X64.Sym.WalkCmd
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

end

end ProverAsm.Commit.X64.Keep
