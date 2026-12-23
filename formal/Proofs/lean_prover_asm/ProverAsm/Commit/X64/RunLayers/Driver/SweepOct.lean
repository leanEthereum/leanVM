module

public import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: the radix-8 sweep's loops

Every block: `c250` calls the closure on block `j` (ghost `26`), which returns to `c254` with `j + 1`; on
to `c250`, or, the blocks done, to the next head `c44` or the return. The live rows' blocks: `c117` reads
a run's first row; `c124` the run's next rows while they fall in its block; the call on the run's block
returns to `c115`, on to the next run or the next head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

sym_walk w250 := run code jt cuts c250.i c250.S
sym_walk w254 := run code jt cuts c254.i c254.S
sym_walk w117 := run code jt cuts c117.i c117.S
sym_walk w124 := run code jt cuts c124.i c124.S
sym_walk w115 := run code jt cuts c115.i c115.S

theorem e250 : callOk2 [(26, .bin .add .W64 (.var 26) (.lit 1))] [] [] c250 c254 3 w250.S0 [(0, 0, 224)] [] [] =
    true := by decide +kernel
theorem c250c : (c250.dirty ++ [(0, 0, 224)] ++ []).all
    (covered [(26, .bin .add .W64 (.var 26) (.lit 1))] (exOf [] []) c250 c254) = true := by decide +kernel
theorem r250 : w250.S0.reg .rsp = some (.ptr 0 0) ∧ w250.S0.reg .rdi = some (.ptr 0 56) ∧
    w250.S0.reg .rsi = some (.var 26) := by decide +kernel
theorem k250 : (swW ++ capsO).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w250.S0.mem ++ w250.S0.known) == some (w.v, u))) = true := by
  decide +kernel
theorem e254a : edgeOkF 20 [] c254 c250 3 w254.S0 [] = true := by decide +kernel
theorem x254 : exitOk 224 c254.toCut w254.S1 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem v254a : (c254.dirty ++ []).all (covered [] [] c254 c250) = true := by decide +kernel
theorem v254b : (c254.dirty ++ [(0, 0, 224)]).all (covered (σNext 3) [] c254 c44) = true := by decide +kernel
theorem e254b : edgeOkF 20 (σNext 3) c254 c44 3 w254.S2 [(0, 0, 224)] = true := by decide +kernel

theorem e117a : callOk2 [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)] [] [] c117 c115 3 w117.S0
    [(0, 0, 224)] [] [] = true := by decide +kernel
theorem e117b : edgeOkF 20 [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8), (32, rowAt (.var 27) (.lit 1))]
    c117 c124 3 w117.S1 [] = true := by decide +kernel

theorem e124a : callOk2 [(27, rowAt (.var 27) (.var 29))] [] [] c124 c115 3 w124.S1 [(0, 0, 224)] [] [] =
    true := by decide +kernel
theorem e124b : edgeOkF 20 [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))] c124 c124 3 w124.S2 [] = true := by decide +kernel
theorem e124c : callOk2 [(27, rowAt (.var 27) (.var 28)), (29, .var 28)] [] [] c124 c115 3 w124.S3
    [(0, 0, 224)] [] [] = true := by decide +kernel

theorem e115a : edgeOkF 20 (σNext 3) c115 c44 3 w115.S1 [(0, 0, 224)] = true := by decide +kernel
theorem e115b : edgeOkF 20 [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)] c115 c117 3 w115.S2 [] =
    true := by decide +kernel


theorem c117c : (c117.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)]
    (exOf [] []) c117 c115) = true := by decide +kernel
theorem r117 : w117.S0.reg .rsp = some (.ptr 0 0) ∧ w117.S0.reg .rdi = some (.ptr 0 56) ∧
    w117.S0.reg .rsi = some (.bin .shr .W64 (.load 3 0 8) (.var 25)) := by decide +kernel
theorem k117 : (swW ++ capsO).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w117.S0.mem ++ w117.S0.known) == some (w.v, u))) = true := by
  decide +kernel
theorem v117b : (c117.dirty ++ []).all (covered [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8),
    (32, rowAt (.var 27) (.lit 1))] [] c117 c124) = true := by decide +kernel

theorem s124 : w124.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem c124a : (c124.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, rowAt (.var 27) (.var 29))] (exOf [] [])
    c124 c115) = true := by decide +kernel
theorem r124a : w124.S1.reg .rsp = some (.ptr 0 0) ∧ w124.S1.reg .rdi = some (.ptr 0 56) ∧
    w124.S1.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25)) := by decide +kernel
theorem k124a : (swW ++ capsO).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w124.S1.mem ++ w124.S1.known) == some (w.v, u))) = true := by
  decide +kernel
theorem v124b : (c124.dirty ++ []).all (covered [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))] [] c124 c124) = true := by decide +kernel
theorem c124c : (c124.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, rowAt (.var 27) (.var 28)), (29, .var 28)]
    (exOf [] []) c124 c115) = true := by decide +kernel
theorem r124c : w124.S3.reg .rsp = some (.ptr 0 0) ∧ w124.S3.reg .rdi = some (.ptr 0 56) ∧
    w124.S3.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25)) := by decide +kernel
theorem k124c : (swW ++ capsO).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w124.S3.mem ++ w124.S3.known) == some (w.v, u))) = true := by
  decide +kernel

theorem x115 : exitOk 224 c115.toCut w115.S0 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem v115a : (c115.dirty ++ [(0, 0, 224)]).all (covered (σNext 3) [] c115 c44) = true := by decide +kernel
theorem v115b : (c115.dirty ++ []).all (covered [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)] []
    c115 c117) = true := by decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Driver
