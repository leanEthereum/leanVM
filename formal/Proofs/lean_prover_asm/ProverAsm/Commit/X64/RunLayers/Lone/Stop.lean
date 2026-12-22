module

public import ProverAsm.Commit.X64.RunLayers.Lone.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: its panic blocks

Each panic block (`panics`) loads its arguments and calls `slice_index_fail` or `panic_fmt`, a stop
entry: its walk from `pcut`, for `stop_of` and `At2.stop` (`RunLayers/Layout.lean`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.RunLayersClosure4

set_option Elab.async false

sym_walk wP328 := run code (jumpTable code) [] 328 (pcut 328 335).S
sym_walk wP335 := run code (jumpTable code) [] 335 (pcut 335 340).S
sym_walk wP340 := run code (jumpTable code) [] 340 (pcut 340 345).S
sym_walk wP345 := run code (jumpTable code) [] 345 (pcut 345 350).S
sym_walk wP350 := run code (jumpTable code) [] 350 (pcut 350 355).S
sym_walk wP355 := run code (jumpTable code) [] 355 (pcut 355 360).S
sym_walk wP360 := run code (jumpTable code) [] 360 (pcut 360 364).S

end ProverAsm.Commit.X64.RunLayers.Lone
