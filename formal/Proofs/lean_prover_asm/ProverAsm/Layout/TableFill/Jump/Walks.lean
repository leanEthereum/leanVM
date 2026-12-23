module

public import ProverAsm.Layout.TableFill.Jump.Cuts
public meta import ProverAsm.Layout.TableFill.Jump.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public import ProverAsm.Layout.TableFill.WinWalk
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3

/-!
# `JumpTable::fill`: the walks of the windows' checks (`Layout.TableFill.Jump.Cuts`)

The entry's walk to the head (`wE_0`, under `σE`), the head's walk by `WinSite`'s checker (`headWalk`), the stop
calls' sites (`stops_ok`). The windows' walks (`wOk`) are in `WalksA` and `WalksB`, the walks from the checks' end in
`WalksC`, each module small enough for one build worker.
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill3 (code)

set_option Elab.async false

@[expose] public section

/-- The address slots' words as the entry holds them (`slots`). -/
def σx : List (Nat × Sym) :=
  [(120, .load 0 152 8), (121, .load 0 144 8), (122, .load 0 136 8), (123, .load 0 128 8), (124, .load 0 120 8),
    (125, .load 0 112 8), (126, .load 0 104 8), (127, .load 0 96 8), (128, .load 0 88 8)]

/-- The entry to the head: the new regions' bases (`σ1`), `σx`. -/
def σE : List (Nat × Sym) := σ1 O ++ σx

/-- **`JUMP`'s windows' checks** (`WinSite`): fourteen windows, the ghosts `100 + j`, `120 + j`, `140 + j`, the height
`60`; an empty window `j` from `9` on leaves in its address's ghost what its register held. -/
def W : WinSite where
  O := O
  n := 14
  G := ⟨100, 120, 140, 60⟩
  cw := cW
  cJ := cJ
  σE j := match j with
    | 9 => [(129, .var 15)]
    | 10 => [(130, .var 13)]
    | 11 => [(131, .var 151)]
    | 12 => [(132, .reg .r9)]
    | 13 => [(133, .ptr 2 0)]
    | _ => []
  stops := stops
  panics := [534, 541, 546]
  head := head
  xH := [(61, .load 8 0 8), (62, .bin .sub .W64 (.load 1 24 8) (.lit 18446744073709551488)), (65, .load 1 32 8),
    (66, .load 1 56 8), (67, .load 1 64 8)]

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
/-- Window `j`'s walk (`1 ≤ j < 14`) passes `WinSite.leafOk` (`WinSite.Walks`' clause). -/
def wOk (j : Nat) (ne : Bool) : Prop :=
  (match run code jt cuts (W.cw j ne).i (W.cw j ne).S with
    | some lv => lv.all (W.leafOk j ne)
    | none => false) = true

/-- The windows' checks' end to `memcpy`'s return: the padding row's words. -/
def σJ : List (Nat × Sym) := (List.range 14).map fun j => (160 + j, .load 9 (8 * j) 8)

/-- `memcpy`'s return to `__tls_get_addr`'s: the tasks' count. -/
def σT : List (Nat × Sym) := [(64, Set.tasksS)]

/-- `memcpy`'s range: the padding block's copy. -/
def clim : List (Nat × Nat × Nat) := [(0, 448, 4032)]

/-- The stop calls' sites each call a stop entry. -/
theorem stops_ok : stops.all (stopOk code jt) = true := by
  decide +kernel

end

end ProverAsm.Layout.TableFill.Jump
