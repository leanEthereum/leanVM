module

public import ProverAsm.Commit.X64.RunLayers.Oct.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: its panic blocks

Each panic block (`panics`) loads its arguments and calls `slice_index_fail`, `unwrap_failed`, `panic` or `panic_fmt`, a stop
entry: its walk from `pcut`, for `stop_of` and `At2.stop` (`RunLayers/Layout.lean`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

sym_walk wP3002 := run code (jumpTable code) [] 3002 (pcut 3002 3006).S
sym_walk wP3006 := run code (jumpTable code) [] 3006 (pcut 3006 3010).S
sym_walk wP3010 := run code (jumpTable code) [] 3010 (pcut 3010 3013).S
sym_walk wP3018 := run code (jumpTable code) [] 3018 (pcut 3018 3021).S
sym_walk wP3021 := run code (jumpTable code) [] 3021 (pcut 3021 3025).S
sym_walk wP3025 := run code (jumpTable code) [] 3025 (pcut 3025 3030).S
sym_walk wP3030 := run code (jumpTable code) [] 3030 (pcut 3030 3035).S
sym_walk wP2988 := run code (jumpTable code) [] 2988 (pcut 2988 2991).S
sym_walk wP3013 := run code (jumpTable code) [] 3013 (pcut 3013 3018).S
sym_walk wP174 := run code (jumpTable code) [] 174 (pcut 174 178).S
sym_walk wP2950 := run code (jumpTable code) [] 2950 (pcut 2950 2955).S
sym_walk wP2955 := run code (jumpTable code) [] 2955 (pcut 2955 2960).S
sym_walk wP2960 := run code (jumpTable code) [] 2960 (pcut 2960 2964).S
sym_walk wP2964 := run code (jumpTable code) [] 2964 (pcut 2964 2970).S
sym_walk wP2970 := run code (jumpTable code) [] 2970 (pcut 2970 2976).S
sym_walk wP2976 := run code (jumpTable code) [] 2976 (pcut 2976 2982).S
sym_walk wP2982 := run code (jumpTable code) [] 2982 (pcut 2982 2988).S
sym_walk wP2991 := run code (jumpTable code) [] 2991 (pcut 2991 2998).S
sym_walk wP2998 := run code (jumpTable code) [] 2998 (pcut 2998 3002).S

end ProverAsm.Commit.X64.RunLayers.Oct
