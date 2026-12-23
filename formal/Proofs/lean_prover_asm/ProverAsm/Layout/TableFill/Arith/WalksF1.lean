module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: windows `1` to `7`'s walks, `is_xor` `false`

Each window's walk and its check (`wOk`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wWF1n := run code jt cuts (cW false 1 true).i (cW false 1 true).S
theorem wF1n : wOk false 1 true := by
  rw [wOk, show (W false).cw 1 true = cW false 1 true from rfl, wWF1n]; decide +kernel
sym_walk wWF1e := run code jt cuts (cW false 1 false).i (cW false 1 false).S
theorem wF1e : wOk false 1 false := by
  rw [wOk, show (W false).cw 1 false = cW false 1 false from rfl, wWF1e]; decide +kernel
sym_walk wWF2n := run code jt cuts (cW false 2 true).i (cW false 2 true).S
theorem wF2n : wOk false 2 true := by
  rw [wOk, show (W false).cw 2 true = cW false 2 true from rfl, wWF2n]; decide +kernel
sym_walk wWF2e := run code jt cuts (cW false 2 false).i (cW false 2 false).S
theorem wF2e : wOk false 2 false := by
  rw [wOk, show (W false).cw 2 false = cW false 2 false from rfl, wWF2e]; decide +kernel
sym_walk wWF3n := run code jt cuts (cW false 3 true).i (cW false 3 true).S
theorem wF3n : wOk false 3 true := by
  rw [wOk, show (W false).cw 3 true = cW false 3 true from rfl, wWF3n]; decide +kernel
sym_walk wWF3e := run code jt cuts (cW false 3 false).i (cW false 3 false).S
theorem wF3e : wOk false 3 false := by
  rw [wOk, show (W false).cw 3 false = cW false 3 false from rfl, wWF3e]; decide +kernel
sym_walk wWF4n := run code jt cuts (cW false 4 true).i (cW false 4 true).S
theorem wF4n : wOk false 4 true := by
  rw [wOk, show (W false).cw 4 true = cW false 4 true from rfl, wWF4n]; decide +kernel
sym_walk wWF4e := run code jt cuts (cW false 4 false).i (cW false 4 false).S
theorem wF4e : wOk false 4 false := by
  rw [wOk, show (W false).cw 4 false = cW false 4 false from rfl, wWF4e]; decide +kernel
sym_walk wWF5n := run code jt cuts (cW false 5 true).i (cW false 5 true).S
theorem wF5n : wOk false 5 true := by
  rw [wOk, show (W false).cw 5 true = cW false 5 true from rfl, wWF5n]; decide +kernel
sym_walk wWF5e := run code jt cuts (cW false 5 false).i (cW false 5 false).S
theorem wF5e : wOk false 5 false := by
  rw [wOk, show (W false).cw 5 false = cW false 5 false from rfl, wWF5e]; decide +kernel
sym_walk wWF6n := run code jt cuts (cW false 6 true).i (cW false 6 true).S
theorem wF6n : wOk false 6 true := by
  rw [wOk, show (W false).cw 6 true = cW false 6 true from rfl, wWF6n]; decide +kernel
sym_walk wWF6e := run code jt cuts (cW false 6 false).i (cW false 6 false).S
theorem wF6e : wOk false 6 false := by
  rw [wOk, show (W false).cw 6 false = cW false 6 false from rfl, wWF6e]; decide +kernel
sym_walk wWF7n := run code jt cuts (cW false 7 true).i (cW false 7 true).S
theorem wF7n : wOk false 7 true := by
  rw [wOk, show (W false).cw 7 true = cW false 7 true from rfl, wWF7n]; decide +kernel
sym_walk wWF7e := run code jt cuts (cW false 7 false).i (cW false 7 false).S
theorem wF7e : wOk false 7 false := by
  rw [wOk, show (W false).cw 7 false = cW false 7 false from rfl, wWF7e]; decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
