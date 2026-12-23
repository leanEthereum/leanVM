module

public import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: the lone-layer sweep's loops

Every block: `c275` calls the closure on block `j` (ghost `26`), which returns to `c279` with `j + 1`; on
to `c275`, or, the blocks done, to the next head `c44` or the return. The live rows' blocks: `c229` reads
a run's first row; `c236` the run's next rows while they fall in its block; the call on the run's block
returns to `c227`, on to the next run or the next head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

sym_walk w275 := run code jt cuts c275.i c275.S
sym_walk w279 := run code jt cuts c279.i c279.S
sym_walk w229 := run code jt cuts c229.i c229.S
sym_walk w236 := run code jt cuts c236.i c236.S
sym_walk w227 := run code jt cuts c227.i c227.S

theorem e275 : callOk2 [(26, .bin .add .W64 (.var 26) (.lit 1))] [] [] c275 c279 3 w275.S0 [(0, 0, 224)] [] [] =
    true := by decide +kernel
theorem c275c : (c275.dirty ++ [(0, 0, 224)] ++ []).all
    (covered [(26, .bin .add .W64 (.var 26) (.lit 1))] (exOf [] []) c275 c279) = true := by decide +kernel
theorem r275 : w275.S0.reg .rsp = some (.ptr 0 0) ∧ w275.S0.reg .rdi = some (.ptr 0 56) ∧
    w275.S0.reg .rsi = some (.var 26) := by decide +kernel
theorem k275 : (swW ++ capsL).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w275.S0.mem ++ w275.S0.known) == some (w.v, u))) = true := by
  decide +kernel
theorem e279a : edgeOkF 20 [] c279 c275 3 w279.S0 [] = true := by decide +kernel
theorem x279 : exitOk 224 c279.toCut w279.S1 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem v279a : (c279.dirty ++ []).all (covered [] [] c279 c275) = true := by decide +kernel
theorem v279b : (c279.dirty ++ [(0, 0, 224)]).all (covered (σNext 1) [] c279 c44) = true := by decide +kernel
theorem e279b : edgeOkF 20 (σNext 1) c279 c44 3 w279.S2 [(0, 0, 224)] = true := by decide +kernel

theorem e229a : callOk2 [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)] [] [] c229 c227 3 w229.S0
    [(0, 0, 224)] [] [] = true := by decide +kernel
theorem e229b : edgeOkF 20 [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8), (32, rowAt (.var 27) (.lit 1))]
    c229 c236 3 w229.S1 [] = true := by decide +kernel

theorem e236a : callOk2 [(27, rowAt (.var 27) (.var 29))] [] [] c236 c227 3 w236.S1 [(0, 0, 224)] [] [] =
    true := by decide +kernel
theorem e236b : edgeOkF 20 [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))] c236 c236 3 w236.S2 [] = true := by decide +kernel
theorem e236c : callOk2 [(27, rowAt (.var 27) (.var 28)), (29, .var 28)] [] [] c236 c227 3 w236.S3
    [(0, 0, 224)] [] [] = true := by decide +kernel

theorem e227a : edgeOkF 20 (σNext 1) c227 c44 3 w227.S1 [(0, 0, 224)] = true := by decide +kernel
theorem e227b : edgeOkF 20 [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)] c227 c229 3 w227.S2 [] =
    true := by decide +kernel


theorem c229c : (c229.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)]
    (exOf [] []) c229 c227) = true := by decide +kernel
theorem r229 : w229.S0.reg .rsp = some (.ptr 0 0) ∧ w229.S0.reg .rdi = some (.ptr 0 56) ∧
    w229.S0.reg .rsi = some (.bin .shr .W64 (.load 3 0 8) (.var 25)) := by decide +kernel
theorem k229 : (swW ++ capsL).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w229.S0.mem ++ w229.S0.known) == some (w.v, u))) = true := by
  decide +kernel
theorem v229b : (c229.dirty ++ []).all (covered [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8),
    (32, rowAt (.var 27) (.lit 1))] [] c229 c236) = true := by decide +kernel

theorem s236 : w236.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem c236a : (c236.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, rowAt (.var 27) (.var 29))] (exOf [] [])
    c236 c227) = true := by decide +kernel
theorem r236a : w236.S1.reg .rsp = some (.ptr 0 0) ∧ w236.S1.reg .rdi = some (.ptr 0 56) ∧
    w236.S1.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25)) := by decide +kernel
theorem k236a : (swW ++ capsL).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w236.S1.mem ++ w236.S1.known) == some (w.v, u))) = true := by
  decide +kernel
theorem v236b : (c236.dirty ++ []).all (covered [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))] [] c236 c236) = true := by decide +kernel
theorem c236c : (c236.dirty ++ [(0, 0, 224)] ++ []).all (covered [(27, rowAt (.var 27) (.var 28)), (29, .var 28)]
    (exOf [] []) c236 c227) = true := by decide +kernel
theorem r236c : w236.S3.reg .rsp = some (.ptr 0 0) ∧ w236.S3.reg .rdi = some (.ptr 0 56) ∧
    w236.S3.reg .rsi = some (.bin .shr .W64 (.var 31) (.var 25)) := by decide +kernel
theorem k236c : (swW ++ capsL).all (fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (w236.S3.mem ++ w236.S3.known) == some (w.v, u))) = true := by
  decide +kernel

theorem x227 : exitOk 224 c227.toCut w227.S0 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem v227a : (c227.dirty ++ [(0, 0, 224)]).all (covered (σNext 1) [] c227 c44) = true := by decide +kernel
theorem v227b : (c227.dirty ++ []).all (covered [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)] []
    c227 c229) = true := by decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Driver
