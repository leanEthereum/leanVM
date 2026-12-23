module

public import ProverAsm.Layout.TableFill.Set.Cuts
public meta import ProverAsm.Layout.TableFill.Set.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public import ProverAsm.Layout.TableFill.WinWalk
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill

/-!
# `SetTable::fill`: the walks between its cuts (`Layout.TableFill.Set.Cuts`)

One walk from each cut up to the dispatch, each ending at cuts, at `__tls_get_addr`'s call or at a stop (a panic's
call). Then each edge, a walk's leaf at a cut (`edgeOk2`) or the call's return to one (`callOk2`: `__tls_get_addr`'s
result in RAX, ghost `63`), checked here with the walks' states (`w<A>_<j>`, `j` the leaf), under the ghosts the
edge gives (`σE`, `σJ`); the head's and the windows' walks by `WinSite`'s checker (`headWalk`, `walks`). The walk from
`cD` returns (`wD_exit`).
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill (code)

set_option Elab.async false

@[expose] public section

/-- The entry to the head: the new regions' bases (`σ1`), the slots' words as the entry holds them. -/
def σE : List (Nat × Sym) := σ1 O ++ [(50, .load 0 16 8), (51, .load 0 8 8), (52, .load 0 88 8)]

/-- The windows' checks' end to `__tls_get_addr`'s return: the tasks' count, the padding row's words. -/
def σJ : List (Nat × Sym) := (64, tasksS) :: (List.range 8).map fun c => (80 + c, .load 9 (8 * c) 8)

/-- **`SET`'s windows' checks** (`WinSite`): eight windows, the ghosts `30 + j`, `50 + j`, `70 + j`, the height `60`; an
empty window `j` leaves in its address's ghost what its slot or register held (`53` to `57`); the windows'
`assert_failed` (449), the column count's (456) and the rows' `panic_fmt` (461) unreachable. -/
def W : WinSite where
  O := O
  n := 8
  G := ⟨30, 50, 70, 60⟩
  cw := cW
  cJ := cJ
  σE j := match j with
    | 3 => [(53, .var 1)]
    | 4 => [(54, .var 15)]
    | 5 => [(55, .var 13)]
    | 6 => [(56, .var 76)]
    | 7 => [(57, .var 60)]
    | _ => []
  stops := stops
  head := head
  xH := [(61, .load 8 0 8), (62, .bin .add .W64 (.lit 64) (.load 1 24 8))]
  panics := [449, 456, 461]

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

/-- **The windows' checks' walks** pass `WinSite.leafOk`. -/
theorem walks : W.Walks code jt cuts := by
  intro j hj1 hjn ne
  change j < 8 at hjn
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
sym_walk wJ := run code jt cuts cJ.i cJ.S
theorem wJ_1 : callOk2 σJ [(.rax, 63)] [] cJ cT 11 wJ.S1 frF [] [] = true := by
  decide +kernel
theorem wJ_1cov : (cJ.dirty ++ frF).all (covered σJ [63] cJ cT) = true := by
  decide +kernel
theorem wJ_1regs : wJ.S1.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    wJ.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel
theorem wJ_0 : wJ.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The stop calls' sites each call a stop entry. -/
theorem stops_ok : stops.all (stopOk code jt) = true := by
  decide +kernel
sym_walk wD := run code jt cuts cD.i cD.S
theorem wD_exit : exitOk O.fsz cD.toCut wD.S0 (.var 16) [] = true := by
  decide +kernel

end

end ProverAsm.Layout.TableFill.Set
