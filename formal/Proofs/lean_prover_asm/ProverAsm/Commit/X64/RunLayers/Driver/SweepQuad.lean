module

public import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: the radix-4 sweep's loops

Every block: `c261` calls the closure on block `j` (ghost `26`), which returns to `c265` with `j + 1`; on
to `c261`, or, the blocks done, to the next head `c44` or the return. The live rows' blocks: `c173` reads
a run's first row; `c180` the run's next rows while they fall in its block; the call on the run's block
returns to `c171`, on to the next run or the next head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

sym_walk w261 := run code jt cuts c261.i c261.S
sym_walk w265 := run code jt cuts c265.i c265.S
sym_walk w173 := run code jt cuts c173.i c173.S
sym_walk w180 := run code jt cuts c180.i c180.S
sym_walk w171 := run code jt cuts c171.i c171.S

theorem e261 : callOk2 [(26, .bin .add .W64 (.var 26) (.lit 1))] [] [] c261 c265 3 w261.S0 [(0, 0, 224)] [] [] =
    true := by decide +kernel
theorem c261c : (c261.dirty ++ [(0, 0, 224)] ++ []).all
    (covered [(26, .bin .add .W64 (.var 26) (.lit 1))] (exOf [] []) c261 c265) = true := by decide +kernel
theorem r261 : w261.S0.reg .rsp = some (.ptr 0 0) ∧ w261.S0.reg .rdi = some (.ptr 0 56) ∧
    w261.S0.reg .rsi = some (.var 26) := by decide +kernel
theorem k261 : (swW ++ capsQ).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w261.S0.mem ++ w261.S0.known) == some (w.v, u))) = true := by
  decide +kernel
theorem e265a : edgeOkF 20 [] c265 c261 3 w265.S0 [] = true := by decide +kernel
theorem x265 : exitOk 224 c265.toCut w265.S1 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem v265a : (c265.dirty ++ []).all (covered [] [] c265 c261) = true := by decide +kernel
theorem v265b : (c265.dirty ++ [(0, 0, 224)]).all (covered (σNext 2) [] c265 c44) = true := by decide +kernel
theorem e265b : edgeOkF 20 (σNext 2) c265 c44 3 w265.S2 [(0, 0, 224)] = true := by decide +kernel

theorem e173a : callOk2 [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)] [] [] c173 c171 3 w173.S0
    [(0, 0, 224)] [] [] = true := by decide +kernel
theorem e173b : edgeOkF 20 [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8), (32, rowAt (.var 27) (.lit 1))]
    c173 c180 3 w173.S1 [] = true := by decide +kernel

theorem e180a : callOk2 [(27, rowAt (.var 27) (.var 29))] [] [] c180 c171 3 w180.S1 [(0, 0, 224)] [] [] =
    true := by decide +kernel
theorem e180b : edgeOkF 20 [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))] c180 c180 3 w180.S2 [] = true := by decide +kernel
theorem e180c : callOk2 [(27, rowAt (.var 27) (.var 28)), (29, .var 28)] [] [] c180 c171 3 w180.S3
    [(0, 0, 224)] [] [] = true := by decide +kernel

theorem e171a : edgeOkF 20 (σNext 2) c171 c44 3 w171.S1 [(0, 0, 224)] = true := by decide +kernel
theorem e171b : edgeOkF 20 [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)] c171 c173 3 w171.S2 [] =
    true := by decide +kernel


theorem c173c : (c173.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)]
    (exOf [] []) c173 c171) = true := by decide +kernel
theorem r173 : w173.S0.reg .rsp = some (.ptr 0 0) ∧ w173.S0.reg .rdi = some (.ptr 0 56) ∧
    w173.S0.reg .rsi = some (.bin .shr .W64 (.load 3 0 8) (.var 25)) := by decide +kernel
theorem k173 : (swW ++ capsQ).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w173.S0.mem ++ w173.S0.known) == some (w.v, u))) = true := by
  decide +kernel
theorem v173b : (c173.dirty ++ []).all (covered [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8),
    (32, rowAt (.var 27) (.lit 1))] [] c173 c180) = true := by decide +kernel

theorem s180 : w180.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem c180a : (c180.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, rowAt (.var 27) (.var 29))] (exOf [] [])
    c180 c171) = true := by decide +kernel
theorem r180a : w180.S1.reg .rsp = some (.ptr 0 0) ∧ w180.S1.reg .rdi = some (.ptr 0 56) ∧
    w180.S1.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25)) := by decide +kernel
theorem k180a : (swW ++ capsQ).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w180.S1.mem ++ w180.S1.known) == some (w.v, u))) = true := by
  decide +kernel
theorem v180b : (c180.dirty ++ []).all (covered [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))] [] c180 c180) = true := by decide +kernel
theorem c180c : (c180.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, rowAt (.var 27) (.var 28)), (29, .var 28)]
    (exOf [] []) c180 c171) = true := by decide +kernel
theorem r180c : w180.S3.reg .rsp = some (.ptr 0 0) ∧ w180.S3.reg .rdi = some (.ptr 0 56) ∧
    w180.S3.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25)) := by decide +kernel
theorem k180c : (swW ++ capsQ).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w180.S3.mem ++ w180.S3.known) == some (w.v, u))) = true := by
  decide +kernel

theorem x171 : exitOk 224 c171.toCut w171.S0 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem v171a : (c171.dirty ++ [(0, 0, 224)]).all (covered (σNext 2) [] c171 c44) = true := by decide +kernel
theorem v171b : (c171.dirty ++ []).all (covered [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)] []
    c171 c173) = true := by decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Driver
