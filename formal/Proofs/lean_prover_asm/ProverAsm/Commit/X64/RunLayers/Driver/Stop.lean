module

public import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public import ProverAsm.Commit.X64.RunLayers.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: the panic block `.LBB633_49`

A live loop's run whose rows are out of order reaches `.LBB633_49` (295), which calls `panic_fmt`, a stop entry: its
walk from `pcut`, for `At2.stop` (`RunLayers/Layout.lean`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

sym_walk wP295 := run code (jumpTable code) [] 295 (ProverAsm.Commit.X64.RunLayers.pcut 295 300).S

end ProverAsm.Commit.X64.RunLayers.Driver
