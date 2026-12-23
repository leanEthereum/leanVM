module

public import ProverAsm.Layout.TableFill.Arith.WalksT1
public meta import ProverAsm.Layout.TableFill.Arith.WalksT1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: windows `8` to `14`'s walks, `is_xor` `true`

Each window's walk and its check (`wOk`), `walksT`.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wWT8n := run code jt cuts (cW true 8 true).i (cW true 8 true).S
theorem wT8n : wOk true 8 true := by
  rw [wOk, show (W true).cw 8 true = cW true 8 true from rfl, wWT8n]; decide +kernel
sym_walk wWT8e := run code jt cuts (cW true 8 false).i (cW true 8 false).S
theorem wT8e : wOk true 8 false := by
  rw [wOk, show (W true).cw 8 false = cW true 8 false from rfl, wWT8e]; decide +kernel
sym_walk wWT9n := run code jt cuts (cW true 9 true).i (cW true 9 true).S
theorem wT9n : wOk true 9 true := by
  rw [wOk, show (W true).cw 9 true = cW true 9 true from rfl, wWT9n]; decide +kernel
sym_walk wWT9e := run code jt cuts (cW true 9 false).i (cW true 9 false).S
theorem wT9e : wOk true 9 false := by
  rw [wOk, show (W true).cw 9 false = cW true 9 false from rfl, wWT9e]; decide +kernel
sym_walk wWT10n := run code jt cuts (cW true 10 true).i (cW true 10 true).S
theorem wT10n : wOk true 10 true := by
  rw [wOk, show (W true).cw 10 true = cW true 10 true from rfl, wWT10n]; decide +kernel
sym_walk wWT10e := run code jt cuts (cW true 10 false).i (cW true 10 false).S
theorem wT10e : wOk true 10 false := by
  rw [wOk, show (W true).cw 10 false = cW true 10 false from rfl, wWT10e]; decide +kernel
sym_walk wWT11n := run code jt cuts (cW true 11 true).i (cW true 11 true).S
theorem wT11n : wOk true 11 true := by
  rw [wOk, show (W true).cw 11 true = cW true 11 true from rfl, wWT11n]; decide +kernel
sym_walk wWT11e := run code jt cuts (cW true 11 false).i (cW true 11 false).S
theorem wT11e : wOk true 11 false := by
  rw [wOk, show (W true).cw 11 false = cW true 11 false from rfl, wWT11e]; decide +kernel
sym_walk wWT12n := run code jt cuts (cW true 12 true).i (cW true 12 true).S
theorem wT12n : wOk true 12 true := by
  rw [wOk, show (W true).cw 12 true = cW true 12 true from rfl, wWT12n]; decide +kernel
sym_walk wWT12e := run code jt cuts (cW true 12 false).i (cW true 12 false).S
theorem wT12e : wOk true 12 false := by
  rw [wOk, show (W true).cw 12 false = cW true 12 false from rfl, wWT12e]; decide +kernel
sym_walk wWT13n := run code jt cuts (cW true 13 true).i (cW true 13 true).S
theorem wT13n : wOk true 13 true := by
  rw [wOk, show (W true).cw 13 true = cW true 13 true from rfl, wWT13n]; decide +kernel
sym_walk wWT13e := run code jt cuts (cW true 13 false).i (cW true 13 false).S
theorem wT13e : wOk true 13 false := by
  rw [wOk, show (W true).cw 13 false = cW true 13 false from rfl, wWT13e]; decide +kernel
sym_walk wWT14n := run code jt cuts (cW true 14 true).i (cW true 14 true).S
theorem wT14n : wOk true 14 true := by
  rw [wOk, show (W true).cw 14 true = cW true 14 true from rfl, wWT14n]; decide +kernel
sym_walk wWT14e := run code jt cuts (cW true 14 false).i (cW true 14 false).S
theorem wT14e : wOk true 14 false := by
  rw [wOk, show (W true).cw 14 false = cW true 14 false from rfl, wWT14e]; decide +kernel

/-- **The windows' checks' walks** pass `WinSite.leafOk`. -/
theorem walksT : (W true).Walks code jt cuts := by
  intro j hj1 hjn ne
  change j < 15 at hjn
  interval_cases j <;> cases ne
  exacts [wT1e, wT1n, wT2e, wT2n, wT3e, wT3n, wT4e, wT4n, wT5e, wT5n, wT6e, wT6n, wT7e, wT7n, wT8e, wT8n, wT9e, wT9n,
    wT10e, wT10n, wT11e, wT11n, wT12e, wT12n, wT13e, wT13n, wT14e, wT14n]

end

end ProverAsm.Layout.TableFill.Arith
