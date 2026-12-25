/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.Data

  `opening_queries`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of its count of
  iterations `n_iters_g` and of the level's last query `n_last`, constants of `level_queries`,
  carried down from its callers and along its loops (`CoreMode.carryExpB`); its semantic contract,
  every query's fold (`CoreMode/Fam/FoldDefs.lean`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.FoldDefs
public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.B1.Opening.QueriesLoops
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.opening_queries__L_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L0_L4_L24_L6_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L0_L4_L24_L12_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L0_L4_L24_L18_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L0_L4_L24_L24_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L1_L6_L32_L12_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L1_L6_L32_L18_loop0
import LeanVM.Guest.Data.ValNames.opening_queries__L1_L6_L32_L24_loop0
public import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.StackedWhirOpening

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Core LeanVM.Guest
open LeanVM.Guest.B1 (qFold)

@[expose] public section

/-- Its specializations. -/
def fns : List FnId :=
  [fn_idx% «opening_queries__L0_L4_L24_L6», fn_idx% «opening_queries__L0_L4_L24_L12»,
    fn_idx% «opening_queries__L0_L4_L24_L18», fn_idx% «opening_queries__L0_L4_L24_L24»,
    fn_idx% «opening_queries__L1_L6_L32_L12», fn_idx% «opening_queries__L1_L6_L32_L18»,
    fn_idx% «opening_queries__L1_L6_L32_L24»]

/-- Their loops. -/
def loops : List FnId :=
  [fn_idx% «opening_queries__L0_L4_L24_L6_loop0», fn_idx% «opening_queries__L0_L4_L24_L12_loop0»,
    fn_idx% «opening_queries__L0_L4_L24_L18_loop0», fn_idx% «opening_queries__L0_L4_L24_L24_loop0»,
    fn_idx% «opening_queries__L1_L6_L32_L12_loop0», fn_idx% «opening_queries__L1_L6_L32_L18_loop0»,
    fn_idx% «opening_queries__L1_L6_L32_L24_loop0»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site
passing a value its caller pins so (`level_queries`: constants) or its own parameter so bounded (the
loops' tail calls). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% opening_queries "n_iters_g", 0, 268435456)) ++
    ((fns).map fun k ↦ (k, param% opening_queries "n_last", 0, guest_const% LIG_POS_CAP)) ++
    ((loops).map fun k ↦
        (k, valf% «opening_queries» «_loop0» "n_last", 0, guest_const% LIG_POS_CAP))

/-- **Its exponent facts**, the carried bounds' upper ones. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% opening_queries "n_iters_g", none, 268435456)) ++
    ((fns).map fun k ↦ (k, param% opening_queries "n_last", none, guest_const% LIG_POS_CAP)) ++
    ((loops).map fun k ↦
        (k, valf% «opening_queries» «_loop0» "n_last", none, guest_const% LIG_POS_CAP))

/-- **Its loops' ghost words** (`CoreMode.vgK`), values of its body: the run of the path before,
read back from the links (`prev`), and that path's tie (`slot[1]`), at level 0 of an iteration's
first path only (its second is tied to the first's run, the frame's own). The cells its path reads
through `prev` are its semantic precondition's (`CFun.xpre`): there where the tie's exponent is not
`0`, as `prev` is `0` on a level's first path. -/
def vgLoops : List (FnId × List ℕ) :=
  [(fn_idx% «opening_queries__L0_L4_L24_L6_loop0»,
      [val% «opening_queries__L0_L4_L24_L6_loop0» "s0.e.s1.i0:opening_query.s5#2",
        val% «opening_queries__L0_L4_L24_L6_loop0» "slot[1]"]),
    (fn_idx% «opening_queries__L0_L4_L24_L12_loop0»,
      [val% «opening_queries__L0_L4_L24_L12_loop0» "s0.e.s1.i0:opening_query.s5#2",
        val% «opening_queries__L0_L4_L24_L12_loop0» "slot[1]"]),
    (fn_idx% «opening_queries__L0_L4_L24_L18_loop0»,
      [val% «opening_queries__L0_L4_L24_L18_loop0» "s0.e.s1.i0:opening_query.s5#2",
        val% «opening_queries__L0_L4_L24_L18_loop0» "slot[1]"]),
    (fn_idx% «opening_queries__L0_L4_L24_L24_loop0»,
      [val% «opening_queries__L0_L4_L24_L24_loop0» "s0.e.s1.i0:opening_query.s5#2",
        val% «opening_queries__L0_L4_L24_L24_loop0» "slot[1]"]),
    (fn_idx% «opening_queries__L1_L6_L32_L12_loop0»,
      [val% «opening_queries__L1_L6_L32_L12_loop0» "s0.t.s9#2",
        val% «opening_queries__L1_L6_L32_L12_loop0» "slot[1]@1"]),
    (fn_idx% «opening_queries__L1_L6_L32_L18_loop0»,
      [val% «opening_queries__L1_L6_L32_L18_loop0» "s0.t.s9#2",
        val% «opening_queries__L1_L6_L32_L18_loop0» "slot[1]@1"]),
    (fn_idx% «opening_queries__L1_L6_L32_L24_loop0»,
      [val% «opening_queries__L1_L6_L32_L24_loop0» "s0.t.s9#2",
        val% «opening_queries__L1_L6_L32_L24_loop0» "slot[1]@1"])]

/-- **Its callers and its loops'** (`Res.callersM`): the `level_queries` specializations call a
specialization, which enters its loop. -/
def glCallers : List (FnId × List FnId) :=
  (fns.map (·, B1.Whir.lqTable.map (·.1))) ++ (loops.zip fns).map fun p ↦ (p.1, [p.2])

/-- `opening_queries`' contract over its slots
`cap, flags, coefs, queries, tabs, n_iters_g, odd_g, n_last, zeros`: every query's fold at return.
-/
def oqSem : SemC :=
  ⟨9, 0, fun _ _ _ ↦ False,
      FoldsAt (param% opening_queries "queries") (param% opening_queries "n_last"), none⟩

/-- `opening_queries`' run exempt at return: every query's fold, `queries·g^(qFold + j)`, `j` up to
`n_last`'s exponent. -/
def oqXpost : CRun :=
  ⟨⟨[(param% opening_queries "queries", 1)], qFold⟩, 1, .num 0,
      .mono ⟨[(param% opening_queries "n_last", 1)], 1⟩⟩

/-- **Its semantic contracts** (`FnReg.semOf`): each specialization's (`oqSem`), its loop's
(`oqLoopSem`), and the level-0 rows' functions' (`l0RowSem`, `l0RowsSem`), whose stores leave the
level-0 folds. -/
def sems : List (FnId × SemC) :=
  B1.openingQueriesLoops.map (fun p ↦ (p.1, oqSem)) ++
    B1.openingQueriesLoops.map (fun p ↦ (p.2.1, oqLoopSem p.2.2.2.base p.2.2.2.pd)) ++
    B1.level0RowFns.map (·, l0RowSem) ++ B1.level0RowsFns.map (·, l0RowsSem)

/-- **Their obligations are proved by hand** (`CoreMode.semB`): each specialization with its run
exempt at return, each loop with the run before's windows exempt at entry (`oqXpre`), the others
with no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  B1.openingQueriesLoops.map (fun p ↦ (p.1, (fun _ ↦ false), (· == oqXpost))) ++
    B1.openingQueriesLoops.map (fun p ↦ (p.2.1, oqXpre 10 p.2.2.2.pd, fun _ ↦ false)) ++
    (B1.level0RowFns ++ B1.level0RowsFns).map (·, (fun _ ↦ false), fun _ ↦ false)

end

end LeanVM.Guest.CoreMode.Own.opening_queries
