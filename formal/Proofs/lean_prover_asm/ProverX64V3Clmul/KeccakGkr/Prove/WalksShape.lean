module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the shape, the segment, the point's buffer

The walks of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts` from the entry through the shape's checks, the
first two divisions, `sample_vec` and the point's `malloc`, to the point's buffer (directive `104`).
With each walk, the checks of its leaves against the cuts they reach (`edgeOkF`, `callOk2`) and that
the cut reached covers the ranges written (`covered`). One module per stretch keeps a build's memory
under its cap; the checks stay with their walks, whose states the kernel would otherwise unfold
again.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk wEntry := run code jt ([32, 54] ++ stopSites) entryC.i entryC.S
sym_walk w33 := run code jt ([54] ++ stopSites) c33.i c33.S
sym_walk w55 := run code jt stopSites c55.i c55.S
sym_walk w64 := run code jt ([104] ++ stopSites) c64.i c64.S
sym_walk w94 := run code jt ([104] ++ stopSites) c94.i c94.S

end

@[expose] public section

/-- `depth`, `n_log`, AX before the first division and its quotient `24 / depth`. -/
def σ32 : List (Nat × Sym) :=
  [(30, .load 2 72 8), (31, .load 2 64 8), (57, regOf wEntry.S2 .rax),
    (32, quotS (.load 2 72 8))]

/-- AX before the second division and its quotient. -/
def σ54 : List (Nat × Sym) := [(58, regOf w33.S1 .rax), (34, quotS (.var 30))]

end

public section

theorem e32 : edgeOkF 18 σ32 entryC c32 8 wEntry.S2 lim0 = true := by heavy_decide
theorem e32_cov : (entryC.dirty ++ lim0).all (covered σ32 [] entryC c32) = true := by heavy_decide
/-- The entry walk's leaves: RSP at the stops, the writes in the frame, AX `24` at the first
division. -/
theorem wEntry_ok :
    wEntry.S0.reg .rsp = some (.ptr 0 16) ∧ wEntry.S1.reg .rsp = some (.ptr 0 16) ∧
    wEntry.S3.reg .rsp = some (.ptr 0 16) ∧ writesWithin wEntry.S2 lim0 = true ∧
    isZ24 (regOf wEntry.S2 .rax) = true := by
  heavy_decide
/-- The first division's edge: RAX its result (ghost `32`). -/
theorem e33 : edgeOkF 18 [] c32 c33 8 (afterDivb c32.S 32) [] = true := by heavy_decide
theorem e33_cov : (c32.dirty ++ []).all (covered [] [] c32 c33) = true := by heavy_decide
/-- `w33`'s leaves: RSP at the stop, the writes in the frame, AX `24` at the second division. -/
theorem w33_ok :
    w33.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w33.S1 lim0 = true ∧
    isZ24 (regOf w33.S1 .rax) = true := by
  heavy_decide
/-- `w33`'s call of `sample_vec` (`depth` above `12`): RSP, `out`, the transcript, no
challenge; the writes in the frame. -/
theorem w33_call :
    w33.S2.reg .rsp = some (.ptr 0 8) ∧ w33.S2.reg .rdi = some (.ptr 0 488) ∧
    w33.S2.reg .rsi = some (.ptr 3 0) ∧ w33.S2.reg .rdx = some (.lit 0) ∧
    writesWithin w33.S2 lim0 = true := by
  heavy_decide
/-- `w55`'s call of `sample_vec`: RSP, `out`, the transcript, `seg_log` challenges; the writes
in the frame. -/
theorem w55_call :
    w55.S0.reg .rsp = some (.ptr 0 8) ∧ w55.S0.reg .rdi = some (.ptr 0 488) ∧
    w55.S0.reg .rsi = some (.ptr 3 0) ∧ w55.S0.reg .rdx = some segS ∧
    writesWithin w55.S0 lim0 = true := by
  heavy_decide
/-- The second division's edge: RAX its result (ghost `34`). -/
theorem e55 : edgeOkF 18 [] c54 c55 8 (afterDivb c54.S 34) [] = true := by heavy_decide
theorem e55_cov : (c54.dirty ++ []).all (covered [] [] c54 c55) = true := by heavy_decide
theorem e54 : edgeOkF 18 σ54 c33 c54 8 w33.S1 lim0 = true := by heavy_decide
theorem e54_cov : (c33.dirty ++ lim0).all (covered σ54 [] c33 c54) = true := by heavy_decide
theorem e64a : callOk2 [] [] segRes c33 c64 8 w33.S2 lim0 segClim [] = true := by heavy_decide
theorem e64a_cov :
    (c33.dirty ++ lim0 ++ segClim).all (covered [] (exOf [] segRes) c33 c64) = true := by
  heavy_decide
theorem e64b : callOk2 [] [] segRes c55 c64 8 w55.S0 lim0 segClim [] = true := by heavy_decide
theorem e64b_cov :
    (c55.dirty ++ lim0 ++ segClim).all (covered [] (exOf [] segRes) c55 c64) = true := by
  heavy_decide
theorem e94 : callOk2 σ94 [(.rax, 38)] [] c64 c94 8 w64.S2 lim0 [cstk] [] = true := by heavy_decide
theorem e94_cov :
    (c64.dirty ++ lim0 ++ [cstk]).all (covered σ94 (exOf [(.rax, 38)] []) c64 c94) = true := by
  heavy_decide
/-- `w64`'s leaves: RSP at the stops, the point's `malloc` of `24 L` bytes. -/
theorem w64_ok :
    w64.S0.reg .rsp = some (.ptr 0 16) ∧ w64.S3.reg .rsp = some (.ptr 0 16) ∧
    w64.S2.reg .rsp = some (.ptr 0 8) ∧ w64.S2.reg .rdi = some (times24 lenS) ∧
    writesWithin w64.S2 lim0 = true := by
  heavy_decide
/-- `w94`'s stop leaf: RSP. -/
theorem w94_ok : w94.S1.reg .rsp = some (.ptr 0 16) := by heavy_decide
/-- `w94`'s leaf at `104`: the writes in the frame. -/
theorem w94_leaf0 : writesWithin w94.S0 lim0 = true := by heavy_decide
theorem e104 : edgeOkF 18 [(39, .var 40)] c94 c104 8 w94.S0 lim0 = true := by heavy_decide
theorem e104_cov : (c94.dirty ++ lim0).all (covered [(39, .var 40)] [] c94 c104) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
