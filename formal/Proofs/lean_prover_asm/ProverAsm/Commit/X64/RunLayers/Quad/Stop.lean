module

public import ProverAsm.Commit.X64.RunLayers.Quad.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: its panic blocks

Each panic block (`panics`) loads its arguments and calls `slice_index_fail` or `panic_fmt`, a stop
entry: its walk from `pcut`, for `stop_of` and `At2.stop` (`RunLayers/Layout.lean`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

sym_walk wP109 := run code (jumpTable code) [] 109 (pcut 109 113).S
sym_walk wP1441 := run code (jumpTable code) [] 1441 (pcut 1441 1447).S
sym_walk wP1447 := run code (jumpTable code) [] 1447 (pcut 1447 1454).S
sym_walk wP1454 := run code (jumpTable code) [] 1454 (pcut 1454 1458).S
sym_walk wP1458 := run code (jumpTable code) [] 1458 (pcut 1458 1464).S
sym_walk wP1464 := run code (jumpTable code) [] 1464 (pcut 1464 1470).S
sym_walk wP1470 := run code (jumpTable code) [] 1470 (pcut 1470 1476).S
sym_walk wP1476 := run code (jumpTable code) [] 1476 (pcut 1476 1482).S
sym_walk wP1482 := run code (jumpTable code) [] 1482 (pcut 1482 1486).S
sym_walk wP1486 := run code (jumpTable code) [] 1486 (pcut 1486 1489).S
sym_walk wP1489 := run code (jumpTable code) [] 1489 (pcut 1489 1496).S
sym_walk wP1496 := run code (jumpTable code) [] 1496 (pcut 1496 1500).S
sym_walk wP1500 := run code (jumpTable code) [] 1500 (pcut 1500 1505).S
sym_walk wP1505 := run code (jumpTable code) [] 1505 (pcut 1505 1509).S

end ProverAsm.Commit.X64.RunLayers.Quad
