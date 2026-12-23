module

public import ProverAsm.Layout.TableFill.Deref.WalksA
public meta import ProverAsm.Layout.TableFill.Deref.WalksA

public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2

/-!
# `DerefTable::fill`: windows `7` to `14`'s walks, `walks`

Each window's walk and its check (`wOk`); `walks` assembles the windows' checks (`WalksA`'s too).
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill2 (code)

set_option Elab.async false

@[expose] public section

sym_walk wW7n := run code jt cuts (cW 7 true).i (cW 7 true).S
theorem w7n : wOk 7 true := by
  rw [wOk, show (W.cw 7 true) = cW 7 true from rfl, wW7n]; decide +kernel
sym_walk wW7e := run code jt cuts (cW 7 false).i (cW 7 false).S
theorem w7e : wOk 7 false := by
  rw [wOk, show (W.cw 7 false) = cW 7 false from rfl, wW7e]; decide +kernel
sym_walk wW8n := run code jt cuts (cW 8 true).i (cW 8 true).S
theorem w8n : wOk 8 true := by
  rw [wOk, show (W.cw 8 true) = cW 8 true from rfl, wW8n]; decide +kernel
sym_walk wW8e := run code jt cuts (cW 8 false).i (cW 8 false).S
theorem w8e : wOk 8 false := by
  rw [wOk, show (W.cw 8 false) = cW 8 false from rfl, wW8e]; decide +kernel
sym_walk wW9n := run code jt cuts (cW 9 true).i (cW 9 true).S
theorem w9n : wOk 9 true := by
  rw [wOk, show (W.cw 9 true) = cW 9 true from rfl, wW9n]; decide +kernel
sym_walk wW9e := run code jt cuts (cW 9 false).i (cW 9 false).S
theorem w9e : wOk 9 false := by
  rw [wOk, show (W.cw 9 false) = cW 9 false from rfl, wW9e]; decide +kernel
sym_walk wW10n := run code jt cuts (cW 10 true).i (cW 10 true).S
theorem w10n : wOk 10 true := by
  rw [wOk, show (W.cw 10 true) = cW 10 true from rfl, wW10n]; decide +kernel
sym_walk wW10e := run code jt cuts (cW 10 false).i (cW 10 false).S
theorem w10e : wOk 10 false := by
  rw [wOk, show (W.cw 10 false) = cW 10 false from rfl, wW10e]; decide +kernel
sym_walk wW11n := run code jt cuts (cW 11 true).i (cW 11 true).S
theorem w11n : wOk 11 true := by
  rw [wOk, show (W.cw 11 true) = cW 11 true from rfl, wW11n]; decide +kernel
sym_walk wW11e := run code jt cuts (cW 11 false).i (cW 11 false).S
theorem w11e : wOk 11 false := by
  rw [wOk, show (W.cw 11 false) = cW 11 false from rfl, wW11e]; decide +kernel
sym_walk wW12n := run code jt cuts (cW 12 true).i (cW 12 true).S
theorem w12n : wOk 12 true := by
  rw [wOk, show (W.cw 12 true) = cW 12 true from rfl, wW12n]; decide +kernel
sym_walk wW12e := run code jt cuts (cW 12 false).i (cW 12 false).S
theorem w12e : wOk 12 false := by
  rw [wOk, show (W.cw 12 false) = cW 12 false from rfl, wW12e]; decide +kernel
sym_walk wW13n := run code jt cuts (cW 13 true).i (cW 13 true).S
theorem w13n : wOk 13 true := by
  rw [wOk, show (W.cw 13 true) = cW 13 true from rfl, wW13n]; decide +kernel
sym_walk wW13e := run code jt cuts (cW 13 false).i (cW 13 false).S
theorem w13e : wOk 13 false := by
  rw [wOk, show (W.cw 13 false) = cW 13 false from rfl, wW13e]; decide +kernel
sym_walk wW14n := run code jt cuts (cW 14 true).i (cW 14 true).S
theorem w14n : wOk 14 true := by
  rw [wOk, show (W.cw 14 true) = cW 14 true from rfl, wW14n]; decide +kernel
sym_walk wW14e := run code jt cuts (cW 14 false).i (cW 14 false).S
theorem w14e : wOk 14 false := by
  rw [wOk, show (W.cw 14 false) = cW 14 false from rfl, wW14e]; decide +kernel

/-- **The windows' checks' walks** pass `WinSite.leafOk`. -/
theorem walks : W.Walks code jt cuts := by
  intro j hj1 hjn ne
  change j < 15 at hjn
  interval_cases j <;> cases ne
  exacts [w1e, w1n, w2e, w2n, w3e, w3n, w4e, w4n, w5e, w5n, w6e, w6n, w7e, w7n, w8e, w8n, w9e, w9n, w10e, w10n, w11e,
    w11n, w12e, w12n, w13e, w13n, w14e, w14n]

end

end ProverAsm.Layout.TableFill.Deref
