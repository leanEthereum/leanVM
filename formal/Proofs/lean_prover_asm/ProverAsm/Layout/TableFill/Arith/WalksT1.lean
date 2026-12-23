module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: windows `1` to `7`'s walks, `is_xor` `true`

Each window's walk and its check (`wOk`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wWT1n := run code jt cuts (cW true 1 true).i (cW true 1 true).S
theorem wT1n : wOk true 1 true := by
  rw [wOk, show (W true).cw 1 true = cW true 1 true from rfl, wWT1n]; decide +kernel
sym_walk wWT1e := run code jt cuts (cW true 1 false).i (cW true 1 false).S
theorem wT1e : wOk true 1 false := by
  rw [wOk, show (W true).cw 1 false = cW true 1 false from rfl, wWT1e]; decide +kernel
sym_walk wWT2n := run code jt cuts (cW true 2 true).i (cW true 2 true).S
theorem wT2n : wOk true 2 true := by
  rw [wOk, show (W true).cw 2 true = cW true 2 true from rfl, wWT2n]; decide +kernel
sym_walk wWT2e := run code jt cuts (cW true 2 false).i (cW true 2 false).S
theorem wT2e : wOk true 2 false := by
  rw [wOk, show (W true).cw 2 false = cW true 2 false from rfl, wWT2e]; decide +kernel
sym_walk wWT3n := run code jt cuts (cW true 3 true).i (cW true 3 true).S
theorem wT3n : wOk true 3 true := by
  rw [wOk, show (W true).cw 3 true = cW true 3 true from rfl, wWT3n]; decide +kernel
sym_walk wWT3e := run code jt cuts (cW true 3 false).i (cW true 3 false).S
theorem wT3e : wOk true 3 false := by
  rw [wOk, show (W true).cw 3 false = cW true 3 false from rfl, wWT3e]; decide +kernel
sym_walk wWT4n := run code jt cuts (cW true 4 true).i (cW true 4 true).S
theorem wT4n : wOk true 4 true := by
  rw [wOk, show (W true).cw 4 true = cW true 4 true from rfl, wWT4n]; decide +kernel
sym_walk wWT4e := run code jt cuts (cW true 4 false).i (cW true 4 false).S
theorem wT4e : wOk true 4 false := by
  rw [wOk, show (W true).cw 4 false = cW true 4 false from rfl, wWT4e]; decide +kernel
sym_walk wWT5n := run code jt cuts (cW true 5 true).i (cW true 5 true).S
theorem wT5n : wOk true 5 true := by
  rw [wOk, show (W true).cw 5 true = cW true 5 true from rfl, wWT5n]; decide +kernel
sym_walk wWT5e := run code jt cuts (cW true 5 false).i (cW true 5 false).S
theorem wT5e : wOk true 5 false := by
  rw [wOk, show (W true).cw 5 false = cW true 5 false from rfl, wWT5e]; decide +kernel
sym_walk wWT6n := run code jt cuts (cW true 6 true).i (cW true 6 true).S
theorem wT6n : wOk true 6 true := by
  rw [wOk, show (W true).cw 6 true = cW true 6 true from rfl, wWT6n]; decide +kernel
sym_walk wWT6e := run code jt cuts (cW true 6 false).i (cW true 6 false).S
theorem wT6e : wOk true 6 false := by
  rw [wOk, show (W true).cw 6 false = cW true 6 false from rfl, wWT6e]; decide +kernel
sym_walk wWT7n := run code jt cuts (cW true 7 true).i (cW true 7 true).S
theorem wT7n : wOk true 7 true := by
  rw [wOk, show (W true).cw 7 true = cW true 7 true from rfl, wWT7n]; decide +kernel
sym_walk wWT7e := run code jt cuts (cW true 7 false).i (cW true 7 false).S
theorem wT7e : wOk true 7 false := by
  rw [wOk, show (W true).cw 7 false = cW true 7 false from rfl, wWT7e]; decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
