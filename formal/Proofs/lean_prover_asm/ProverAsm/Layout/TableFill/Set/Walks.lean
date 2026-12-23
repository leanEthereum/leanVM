module

public import ProverAsm.Layout.TableFill.Set.Cuts
public meta import ProverAsm.Layout.TableFill.Set.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill

/-!
# `SetTable::fill`: the walks between its cuts (`Layout.TableFill.Set.Cuts`)

One walk from each cut up to the dispatch, each ending at cuts, at `__tls_get_addr`'s call or at a stop (a panic's
call). Then each edge, a walk's leaf at a cut (`edgeOk2`) or the call's return to one (`callOk2`: `__tls_get_addr`'s
result in RAX, ghost `63`), checked here with the walks' states (`w<A>_<j>`, `j` the leaf), under the ghosts the
edge gives (`σE`, `σH`, `σJ`, or written out). The walk from `cD` returns (`wD_exit`).
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill (code)

set_option Elab.async false

@[expose] public section

/-- The entry to the head: the new regions' bases (`σ1`), the slots' words as the entry holds them. -/
def σE : List (Nat × Sym) := σ1 O ++ [(50, .load 0 16 8), (51, .load 0 8 8), (52, .load 0 88 8)]

/-- The head to window `1`'s test: the height, window `0`'s length and tag, its address when it is of the height
(`ne`), the rows' count, the table's rows. -/
def σH (ne : Bool) : List (Nat × Sym) :=
  [(60, .load 1 88 8), (71, .load 2 24 8), (30, .lit (if ne then 1 else 0))] ++
    (if ne then [(50, .load 2 0 8)] else []) ++
    [(61, .load 8 0 8), (62, .bin .add .W64 (.lit 64) (.load 1 24 8))]

/-- The windows' checks' end to `__tls_get_addr`'s return: the tasks' count, the padding row's words. -/
def σJ : List (Nat × Sym) := (64, tasksS) :: (List.range 8).map fun c => (80 + c, .load 9 (8 * c) 8)

sym_walk wE := run code jt cuts entry.i entry.S
theorem wE_0 : edgeOk2 σE entry head 8 wE.S0 fr = true := by
  decide +kernel
sym_walk wH := run code jt cuts head.i head.S
theorem wH_2 : edgeOk2 (σH false) head (cW 1 true) 11 wH.S2 fr = true := by
  decide +kernel
theorem wH_3 : edgeOk2 (σH false) head (cW 1 false) 11 wH.S2 fr = true := by
  decide +kernel
theorem wH_5 : edgeOk2 (σH true) head (cW 1 false) 11 wH.S4 fr = true := by
  decide +kernel
theorem wH_6 : edgeOk2 (σH true) head (cW 1 true) 11 wH.S4 fr = true := by
  decide +kernel
sym_walk wW1n := run code jt cuts (cW 1 true).i (cW 1 true).S
theorem wW1n_1 :
    edgeOk2 [(72, .load 2 40 8), (31, .lit 1), (51, .load 2 16 8)] (cW 1 true) (cW 2 false) 11 wW1n.S1 fr = true := by
  decide +kernel
theorem wW1n_2 :
    edgeOk2 [(72, .load 2 40 8), (31, .lit 1), (51, .load 2 16 8)] (cW 1 true) (cW 2 true) 11 wW1n.S1 fr = true := by
  decide +kernel
sym_walk wW1e := run code jt cuts (cW 1 false).i (cW 1 false).S
theorem wW1e_0 : edgeOk2 [(72, .load 2 40 8), (31, .lit 0)] (cW 1 false) (cW 2 true) 11 wW1e.S0 fr = true := by
  decide +kernel
theorem wW1e_1 : edgeOk2 [(72, .load 2 40 8), (31, .lit 0)] (cW 1 false) (cW 2 false) 11 wW1e.S0 fr = true := by
  decide +kernel
sym_walk wW2n := run code jt cuts (cW 2 true).i (cW 2 true).S
theorem wW2n_1 :
    edgeOk2 [(73, .load 2 56 8), (32, .lit 1), (52, .load 2 32 8)] (cW 2 true) (cW 3 false) 11 wW2n.S1 fr = true := by
  decide +kernel
theorem wW2n_2 :
    edgeOk2 [(73, .load 2 56 8), (32, .lit 1), (52, .load 2 32 8)] (cW 2 true) (cW 3 true) 11 wW2n.S1 fr = true := by
  decide +kernel
sym_walk wW2e := run code jt cuts (cW 2 false).i (cW 2 false).S
theorem wW2e_0 : edgeOk2 [(73, .load 2 56 8), (32, .lit 0)] (cW 2 false) (cW 3 true) 11 wW2e.S0 fr = true := by
  decide +kernel
theorem wW2e_1 : edgeOk2 [(73, .load 2 56 8), (32, .lit 0)] (cW 2 false) (cW 3 false) 11 wW2e.S0 fr = true := by
  decide +kernel
sym_walk wW3n := run code jt cuts (cW 3 true).i (cW 3 true).S
theorem wW3n_1 :
    edgeOk2 [(74, .load 2 72 8), (33, .lit 1), (53, .load 2 48 8)] (cW 3 true) (cW 4 false) 11 wW3n.S1 fr = true := by
  decide +kernel
theorem wW3n_2 :
    edgeOk2 [(74, .load 2 72 8), (33, .lit 1), (53, .load 2 48 8)] (cW 3 true) (cW 4 true) 11 wW3n.S1 fr = true := by
  decide +kernel
sym_walk wW3e := run code jt cuts (cW 3 false).i (cW 3 false).S
theorem wW3e_0 :
    edgeOk2 [(74, .load 2 72 8), (33, .lit 0), (53, .var 1)] (cW 3 false) (cW 4 true) 11 wW3e.S0 fr = true := by
  decide +kernel
theorem wW3e_1 :
    edgeOk2 [(74, .load 2 72 8), (33, .lit 0), (53, .var 1)] (cW 3 false) (cW 4 false) 11 wW3e.S0 fr = true := by
  decide +kernel
sym_walk wW4n := run code jt cuts (cW 4 true).i (cW 4 true).S
theorem wW4n_1 :
    edgeOk2 [(75, .load 2 88 8), (34, .lit 1), (54, .load 2 64 8)] (cW 4 true) (cW 5 false) 11 wW4n.S1 fr = true := by
  decide +kernel
theorem wW4n_2 :
    edgeOk2 [(75, .load 2 88 8), (34, .lit 1), (54, .load 2 64 8)] (cW 4 true) (cW 5 true) 11 wW4n.S1 fr = true := by
  decide +kernel
sym_walk wW4e := run code jt cuts (cW 4 false).i (cW 4 false).S
theorem wW4e_0 :
    edgeOk2 [(75, .load 2 88 8), (34, .lit 0), (54, .var 15)] (cW 4 false) (cW 5 true) 11 wW4e.S0 fr = true := by
  decide +kernel
theorem wW4e_1 :
    edgeOk2 [(75, .load 2 88 8), (34, .lit 0), (54, .var 15)] (cW 4 false) (cW 5 false) 11 wW4e.S0 fr = true := by
  decide +kernel
sym_walk wW5n := run code jt cuts (cW 5 true).i (cW 5 true).S
theorem wW5n_1 :
    edgeOk2 [(76, .load 2 104 8), (35, .lit 1), (55, .load 2 80 8)] (cW 5 true) (cW 6 false) 11 wW5n.S1 fr = true := by
  decide +kernel
theorem wW5n_2 :
    edgeOk2 [(76, .load 2 104 8), (35, .lit 1), (55, .load 2 80 8)] (cW 5 true) (cW 6 true) 11 wW5n.S1 fr = true := by
  decide +kernel
sym_walk wW5e := run code jt cuts (cW 5 false).i (cW 5 false).S
theorem wW5e_0 :
    edgeOk2 [(76, .load 2 104 8), (35, .lit 0), (55, .var 13)] (cW 5 false) (cW 6 true) 11 wW5e.S0 fr = true := by
  decide +kernel
theorem wW5e_1 :
    edgeOk2 [(76, .load 2 104 8), (35, .lit 0), (55, .var 13)] (cW 5 false) (cW 6 false) 11 wW5e.S0 fr = true := by
  decide +kernel
sym_walk wW6n := run code jt cuts (cW 6 true).i (cW 6 true).S
theorem wW6n_1 :
    edgeOk2 [(77, .load 2 120 8), (36, .lit 1), (56, .load 2 96 8)] (cW 6 true) (cW 7 false) 11 wW6n.S1 fr = true := by
  decide +kernel
theorem wW6n_2 :
    edgeOk2 [(77, .load 2 120 8), (36, .lit 1), (56, .load 2 96 8)] (cW 6 true) (cW 7 true) 11 wW6n.S1 fr = true := by
  decide +kernel
sym_walk wW6e := run code jt cuts (cW 6 false).i (cW 6 false).S
theorem wW6e_0 :
    edgeOk2 [(77, .load 2 120 8), (36, .lit 0), (56, .var 76)] (cW 6 false) (cW 7 true) 11 wW6e.S0 fr = true := by
  decide +kernel
theorem wW6e_1 :
    edgeOk2 [(77, .load 2 120 8), (36, .lit 0), (56, .var 76)] (cW 6 false) (cW 7 false) 11 wW6e.S0 fr = true := by
  decide +kernel
sym_walk wW7n := run code jt cuts (cW 7 true).i (cW 7 true).S
theorem wW7n_1 : edgeOk2 [(37, .lit 1), (57, .load 2 112 8)] (cW 7 true) cJ 11 wW7n.S1 fr = true := by
  decide +kernel
sym_walk wW7e := run code jt cuts (cW 7 false).i (cW 7 false).S
theorem wW7e_0 : edgeOk2 [(37, .lit 0), (57, .var 60)] (cW 7 false) cJ 11 wW7e.S0 fr = true := by
  decide +kernel
sym_walk wJ := run code jt cuts cJ.i cJ.S
theorem wJ_1 : callOk2 σJ [(.rax, 63)] [] cJ cT 11 wJ.S1 frF [] [] = true := by
  decide +kernel
sym_walk wD := run code jt cuts cD.i cD.S
theorem wD_exit : exitOk O.fsz cD.toCut wD.S0 (.var 16) [(11, 0, 1)] = true := by
  decide +kernel

end

end ProverAsm.Layout.TableFill.Set
