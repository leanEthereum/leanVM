module

public import ProverAsm.Layout.TableFill.Deref.Cuts
public meta import ProverAsm.Layout.TableFill.Deref.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public import ProverAsm.Layout.TableFill.WinWalk
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2

/-!
# `DerefTable::fill`: the walks of the windows' checks (`Layout.TableFill.Deref.Cuts`)

The entry's walk to the head (`wE_0`, under `σE`), the head's and the windows' walks by `WinSite`'s checker
(`headWalk`, `walks`), the stop calls' sites (`stops_ok`).
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill2 (code)

set_option Elab.async false

@[expose] public section

/-- The address slots' words as the entry holds them (`slots`). -/
def σx : List (Nat × Sym) :=
  [(120, .load 0 168 8), (121, .load 0 160 8), (122, .load 0 152 8), (123, .load 0 144 8), (124, .load 0 136 8), (125, .load 0 128 8), (126, .load 0 120 8), (127, .load 0 112 8), (128, .load 0 104 8), (129, .load 0 96 8)]

/-- The entry to the head: the new regions' bases (`σ1`), `σx`. -/
def σE : List (Nat × Sym) := σ1 O ++ σx

/-- **`DEREF`'s windows' checks** (`WinSite`): fifteen windows, the ghosts `100 + j`, `120 + j`, `140 + j`, the height
`60`; an empty window `j` from `10` on leaves in its address's ghost what its register held. -/
def W : WinSite where
  O := O
  n := 15
  G := ⟨100, 120, 140, 60⟩
  cw := cW
  cJ := cJ
  σE j := match j with
    | 10 => [(130, .var 13)]
    | 11 => [(131, .var 151)]
    | 12 => [(132, .reg .r9)]
    | 13 => [(133, .var 153)]
    | 14 => [(134, .ptr 2 0)]
    | _ => []
  stops := stops
  head := head
  xH := [(61, .load 8 0 8), (62, .bin .add .W64 (.lit 96) (.load 1 24 8))]

theorem W_ok : W.Ok = true := by decide +kernel

sym_walk wE := run code jt cuts entry.i entry.S
theorem wE_cov : [(0, 0, O.fsz)].all (covered σE [] entry head) = true := by
  decide +kernel
theorem wE_0 : edgeOk2 σE entry head 8 wE.S0 fr = true := by
  decide +kernel
sym_walk wH := run code jt cuts head.i head.S
theorem headWalk : W.HeadWalk code jt cuts := by
  rw [WinSite.HeadWalk, show W.head = head from rfl, wH]
  decide +kernel
sym_walk wW1n := run code jt cuts (cW 1 true).i (cW 1 true).S
sym_walk wW1e := run code jt cuts (cW 1 false).i (cW 1 false).S
sym_walk wW2n := run code jt cuts (cW 2 true).i (cW 2 true).S
sym_walk wW2e := run code jt cuts (cW 2 false).i (cW 2 false).S
sym_walk wW3n := run code jt cuts (cW 3 true).i (cW 3 true).S
sym_walk wW3e := run code jt cuts (cW 3 false).i (cW 3 false).S
sym_walk wW4n := run code jt cuts (cW 4 true).i (cW 4 true).S
sym_walk wW4e := run code jt cuts (cW 4 false).i (cW 4 false).S
sym_walk wW5n := run code jt cuts (cW 5 true).i (cW 5 true).S
sym_walk wW5e := run code jt cuts (cW 5 false).i (cW 5 false).S
sym_walk wW6n := run code jt cuts (cW 6 true).i (cW 6 true).S
sym_walk wW6e := run code jt cuts (cW 6 false).i (cW 6 false).S
sym_walk wW7n := run code jt cuts (cW 7 true).i (cW 7 true).S
sym_walk wW7e := run code jt cuts (cW 7 false).i (cW 7 false).S
sym_walk wW8n := run code jt cuts (cW 8 true).i (cW 8 true).S
sym_walk wW8e := run code jt cuts (cW 8 false).i (cW 8 false).S
sym_walk wW9n := run code jt cuts (cW 9 true).i (cW 9 true).S
sym_walk wW9e := run code jt cuts (cW 9 false).i (cW 9 false).S
sym_walk wW10n := run code jt cuts (cW 10 true).i (cW 10 true).S
sym_walk wW10e := run code jt cuts (cW 10 false).i (cW 10 false).S
sym_walk wW11n := run code jt cuts (cW 11 true).i (cW 11 true).S
sym_walk wW11e := run code jt cuts (cW 11 false).i (cW 11 false).S
sym_walk wW12n := run code jt cuts (cW 12 true).i (cW 12 true).S
sym_walk wW12e := run code jt cuts (cW 12 false).i (cW 12 false).S
sym_walk wW13n := run code jt cuts (cW 13 true).i (cW 13 true).S
sym_walk wW13e := run code jt cuts (cW 13 false).i (cW 13 false).S
sym_walk wW14n := run code jt cuts (cW 14 true).i (cW 14 true).S
sym_walk wW14e := run code jt cuts (cW 14 false).i (cW 14 false).S

/-- **The windows' checks' walks** pass `WinSite.leafOk`. -/
theorem walks : W.Walks code jt cuts := by
  intro j hj1 hjn ne
  change j < 15 at hjn
  interval_cases j <;> cases ne
  · rw [show (W.cw 1 false) = cW 1 false from rfl, wW1e]; decide +kernel
  · rw [show (W.cw 1 true) = cW 1 true from rfl, wW1n]; decide +kernel
  · rw [show (W.cw 2 false) = cW 2 false from rfl, wW2e]; decide +kernel
  · rw [show (W.cw 2 true) = cW 2 true from rfl, wW2n]; decide +kernel
  · rw [show (W.cw 3 false) = cW 3 false from rfl, wW3e]; decide +kernel
  · rw [show (W.cw 3 true) = cW 3 true from rfl, wW3n]; decide +kernel
  · rw [show (W.cw 4 false) = cW 4 false from rfl, wW4e]; decide +kernel
  · rw [show (W.cw 4 true) = cW 4 true from rfl, wW4n]; decide +kernel
  · rw [show (W.cw 5 false) = cW 5 false from rfl, wW5e]; decide +kernel
  · rw [show (W.cw 5 true) = cW 5 true from rfl, wW5n]; decide +kernel
  · rw [show (W.cw 6 false) = cW 6 false from rfl, wW6e]; decide +kernel
  · rw [show (W.cw 6 true) = cW 6 true from rfl, wW6n]; decide +kernel
  · rw [show (W.cw 7 false) = cW 7 false from rfl, wW7e]; decide +kernel
  · rw [show (W.cw 7 true) = cW 7 true from rfl, wW7n]; decide +kernel
  · rw [show (W.cw 8 false) = cW 8 false from rfl, wW8e]; decide +kernel
  · rw [show (W.cw 8 true) = cW 8 true from rfl, wW8n]; decide +kernel
  · rw [show (W.cw 9 false) = cW 9 false from rfl, wW9e]; decide +kernel
  · rw [show (W.cw 9 true) = cW 9 true from rfl, wW9n]; decide +kernel
  · rw [show (W.cw 10 false) = cW 10 false from rfl, wW10e]; decide +kernel
  · rw [show (W.cw 10 true) = cW 10 true from rfl, wW10n]; decide +kernel
  · rw [show (W.cw 11 false) = cW 11 false from rfl, wW11e]; decide +kernel
  · rw [show (W.cw 11 true) = cW 11 true from rfl, wW11n]; decide +kernel
  · rw [show (W.cw 12 false) = cW 12 false from rfl, wW12e]; decide +kernel
  · rw [show (W.cw 12 true) = cW 12 true from rfl, wW12n]; decide +kernel
  · rw [show (W.cw 13 false) = cW 13 false from rfl, wW13e]; decide +kernel
  · rw [show (W.cw 13 true) = cW 13 true from rfl, wW13n]; decide +kernel
  · rw [show (W.cw 14 false) = cW 14 false from rfl, wW14e]; decide +kernel
  · rw [show (W.cw 14 true) = cW 14 true from rfl, wW14n]; decide +kernel

/-- The stop calls' sites each call a stop entry. -/
theorem stops_ok : stops.all (stopOk code jt) = true := by
  decide +kernel

end

end ProverAsm.Layout.TableFill.Deref
