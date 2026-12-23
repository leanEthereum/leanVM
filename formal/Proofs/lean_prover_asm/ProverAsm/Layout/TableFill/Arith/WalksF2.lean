module

public import ProverAsm.Layout.TableFill.Arith.WalksF1
public meta import ProverAsm.Layout.TableFill.Arith.WalksF1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: windows `8` to `14`'s walks, `is_xor` `false`

Each window's walk and its check (`wOk`), `walksF`.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wWF8n := run code jt cuts (cW false 8 true).i (cW false 8 true).S
theorem wF8n : wOk false 8 true := by
  rw [wOk, show (W false).cw 8 true = cW false 8 true from rfl, wWF8n]; decide +kernel
sym_walk wWF8e := run code jt cuts (cW false 8 false).i (cW false 8 false).S
theorem wF8e : wOk false 8 false := by
  rw [wOk, show (W false).cw 8 false = cW false 8 false from rfl, wWF8e]; decide +kernel
sym_walk wWF9n := run code jt cuts (cW false 9 true).i (cW false 9 true).S
theorem wF9n : wOk false 9 true := by
  rw [wOk, show (W false).cw 9 true = cW false 9 true from rfl, wWF9n]; decide +kernel
sym_walk wWF9e := run code jt cuts (cW false 9 false).i (cW false 9 false).S
theorem wF9e : wOk false 9 false := by
  rw [wOk, show (W false).cw 9 false = cW false 9 false from rfl, wWF9e]; decide +kernel
sym_walk wWF10n := run code jt cuts (cW false 10 true).i (cW false 10 true).S
theorem wF10n : wOk false 10 true := by
  rw [wOk, show (W false).cw 10 true = cW false 10 true from rfl, wWF10n]; decide +kernel
sym_walk wWF10e := run code jt cuts (cW false 10 false).i (cW false 10 false).S
theorem wF10e : wOk false 10 false := by
  rw [wOk, show (W false).cw 10 false = cW false 10 false from rfl, wWF10e]; decide +kernel
sym_walk wWF11n := run code jt cuts (cW false 11 true).i (cW false 11 true).S
theorem wF11n : wOk false 11 true := by
  rw [wOk, show (W false).cw 11 true = cW false 11 true from rfl, wWF11n]; decide +kernel
sym_walk wWF11e := run code jt cuts (cW false 11 false).i (cW false 11 false).S
theorem wF11e : wOk false 11 false := by
  rw [wOk, show (W false).cw 11 false = cW false 11 false from rfl, wWF11e]; decide +kernel
sym_walk wWF12n := run code jt cuts (cW false 12 true).i (cW false 12 true).S
theorem wF12n : wOk false 12 true := by
  rw [wOk, show (W false).cw 12 true = cW false 12 true from rfl, wWF12n]; decide +kernel
sym_walk wWF12e := run code jt cuts (cW false 12 false).i (cW false 12 false).S
theorem wF12e : wOk false 12 false := by
  rw [wOk, show (W false).cw 12 false = cW false 12 false from rfl, wWF12e]; decide +kernel
sym_walk wWF13n := run code jt cuts (cW false 13 true).i (cW false 13 true).S
theorem wF13n : wOk false 13 true := by
  rw [wOk, show (W false).cw 13 true = cW false 13 true from rfl, wWF13n]; decide +kernel
sym_walk wWF13e := run code jt cuts (cW false 13 false).i (cW false 13 false).S
theorem wF13e : wOk false 13 false := by
  rw [wOk, show (W false).cw 13 false = cW false 13 false from rfl, wWF13e]; decide +kernel
sym_walk wWF14n := run code jt cuts (cW false 14 true).i (cW false 14 true).S
theorem wF14n : wOk false 14 true := by
  rw [wOk, show (W false).cw 14 true = cW false 14 true from rfl, wWF14n]; decide +kernel
sym_walk wWF14e := run code jt cuts (cW false 14 false).i (cW false 14 false).S
theorem wF14e : wOk false 14 false := by
  rw [wOk, show (W false).cw 14 false = cW false 14 false from rfl, wWF14e]; decide +kernel

/-- **The windows' checks' walks** pass `WinSite.leafOk`. -/
theorem walksF : (W false).Walks code jt cuts := by
  intro j hj1 hjn ne
  change j < 15 at hjn
  interval_cases j <;> cases ne
  exacts [wF1e, wF1n, wF2e, wF2n, wF3e, wF3n, wF4e, wF4n, wF5e, wF5n, wF6e, wF6n, wF7e, wF7n, wF8e, wF8n, wF9e, wF9n,
    wF10e, wF10n, wF11e, wF11n, wF12e, wF12n, wF13e, wF13n, wF14e, wF14n]

end

end ProverAsm.Layout.TableFill.Arith
