/-
  Rv64mc.Proof.Layout.BusColsPlFit

  Ties track B3f's `PlFitM` to `verify_bus_balance`'s `BusBalBC.PlFit` (the premise of `ClaimOk` in its fourth
  no-abort contract), so an edit to either definition breaks the build: they are the same proposition
  (`plFit_iff`), and `buildLayoutRust_plFit` gives `PlFit` from `build_layout`'s Model value.

  ## Main results

  * `plFit_iff`, `buildLayoutRust_plFit`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Layout.BusCols

namespace Rv64mc.Proof.Layout.BusColsPlFit

open RiscvZkvm.Rv64 Rv64mc.Model LeanVM.Protocol.Verifier Rv64mc.Spec.Layout.BuildLayout
open Rv64mc.Proof.Layout.LayoutOkB (PlFitM buildLayoutRust_plFitM)

/-- `verify_bus_balance`'s `PlFit` is B3f's `PlFitM`. -/
theorem plFit_iff (m M : MachineState) (la : Word) : Proof.Bus.BusBalBC.PlFit m M la ↔ PlFitM m M la :=
  Iff.rfl

/-- **`PlFit` of every layout `build_layout` returns**, at its entry `LayoutAt` and its built memory. -/
theorem buildLayoutRust_plFit {env : Env} {m M : MachineState} {la : Word} {len : ℕ} {lm : BitVec 64}
    {rows : List (BitVec 64)} {l : LayoutRust} {bc bc' : BytecodeRust} (h : buildLayoutRust len lm rows = some l)
    (hrows : rows.length = 6) (hm : Spec.Bus.LayoutAt env m la l bc) (hM : BuiltLayoutAt env M la l bc') :
    Proof.Bus.BusBalBC.PlFit m M la :=
  (plFit_iff m M la).2 (buildLayoutRust_plFitM h hrows hm hM)

end Rv64mc.Proof.Layout.BusColsPlFit

/-- info: 'Rv64mc.Proof.Layout.BusColsPlFit.plFit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BusColsPlFit.plFit_iff

/--
info: 'Rv64mc.Proof.Layout.BusColsPlFit.buildLayoutRust_plFit' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.BusColsPlFit.buildLayoutRust_plFit
