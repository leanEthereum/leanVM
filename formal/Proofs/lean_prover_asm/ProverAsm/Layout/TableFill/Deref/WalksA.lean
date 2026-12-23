module

public import ProverAsm.Layout.TableFill.Deref.Walks
public meta import ProverAsm.Layout.TableFill.Deref.Walks

public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2

/-!
# `DerefTable::fill`: windows `1` to `6`'s walks

Each window's walk and its check (`wOk`), in its own module (`Layout.TableFill.Deref.Walks`).
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill2 (code)

set_option Elab.async false

@[expose] public section

sym_walk wW1n := run code jt cuts (cW 1 true).i (cW 1 true).S
theorem w1n : wOk 1 true := by
  rw [wOk, show (W.cw 1 true) = cW 1 true from rfl, wW1n]; decide +kernel
sym_walk wW1e := run code jt cuts (cW 1 false).i (cW 1 false).S
theorem w1e : wOk 1 false := by
  rw [wOk, show (W.cw 1 false) = cW 1 false from rfl, wW1e]; decide +kernel
sym_walk wW2n := run code jt cuts (cW 2 true).i (cW 2 true).S
theorem w2n : wOk 2 true := by
  rw [wOk, show (W.cw 2 true) = cW 2 true from rfl, wW2n]; decide +kernel
sym_walk wW2e := run code jt cuts (cW 2 false).i (cW 2 false).S
theorem w2e : wOk 2 false := by
  rw [wOk, show (W.cw 2 false) = cW 2 false from rfl, wW2e]; decide +kernel
sym_walk wW3n := run code jt cuts (cW 3 true).i (cW 3 true).S
theorem w3n : wOk 3 true := by
  rw [wOk, show (W.cw 3 true) = cW 3 true from rfl, wW3n]; decide +kernel
sym_walk wW3e := run code jt cuts (cW 3 false).i (cW 3 false).S
theorem w3e : wOk 3 false := by
  rw [wOk, show (W.cw 3 false) = cW 3 false from rfl, wW3e]; decide +kernel
sym_walk wW4n := run code jt cuts (cW 4 true).i (cW 4 true).S
theorem w4n : wOk 4 true := by
  rw [wOk, show (W.cw 4 true) = cW 4 true from rfl, wW4n]; decide +kernel
sym_walk wW4e := run code jt cuts (cW 4 false).i (cW 4 false).S
theorem w4e : wOk 4 false := by
  rw [wOk, show (W.cw 4 false) = cW 4 false from rfl, wW4e]; decide +kernel
sym_walk wW5n := run code jt cuts (cW 5 true).i (cW 5 true).S
theorem w5n : wOk 5 true := by
  rw [wOk, show (W.cw 5 true) = cW 5 true from rfl, wW5n]; decide +kernel
sym_walk wW5e := run code jt cuts (cW 5 false).i (cW 5 false).S
theorem w5e : wOk 5 false := by
  rw [wOk, show (W.cw 5 false) = cW 5 false from rfl, wW5e]; decide +kernel
sym_walk wW6n := run code jt cuts (cW 6 true).i (cW 6 true).S
theorem w6n : wOk 6 true := by
  rw [wOk, show (W.cw 6 true) = cW 6 true from rfl, wW6n]; decide +kernel
sym_walk wW6e := run code jt cuts (cW 6 false).i (cW 6 false).S
theorem w6e : wOk 6 false := by
  rw [wOk, show (W.cw 6 false) = cW 6 false from rfl, wW6e]; decide +kernel

end

end ProverAsm.Layout.TableFill.Deref
