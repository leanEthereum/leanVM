/-
  LeanVM.Guest.CoreMode.Fn.level_repeats.Data

  `level_repeats`'s own routing data (`CoreMode/FnReg.lean`): the exponent bound of the level's last query `n_last`, a
  constant of `level_queries`, carried down from its caller and along its loop (`CoreMode.carryExpB`); its semantic
  contracts, the folds of the level's queries (`CoreMode/Fam/FoldDefs.lean`); its callers and its loop's.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.FoldDefs
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.level_repeats_loop0
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.Data.Source

namespace LeanVM.Guest.CoreMode.Own.level_repeats

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1 (qFold)

@[expose] public section

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site passing a value its
caller pins so (`level_queries`, a constant) or its own parameter so bounded (the loop's entry and tail call). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «level_repeats», param% level_repeats "n_last", 0, guest_const% LIG_POS_CAP),
    (fn_idx% «level_repeats_loop0», val% «level_repeats_loop0» "n_last", 0, guest_const% LIG_POS_CAP)]

/-- **Its exponent facts**, the carried bounds' upper ones. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «level_repeats», param% level_repeats "n_last", none, guest_const% LIG_POS_CAP),
    (fn_idx% «level_repeats_loop0», val% «level_repeats_loop0» "n_last", none, guest_const% LIG_POS_CAP)]

/-- **Its loop's ghost word**: the opener's hinted slot `pair[1]`, a value of the loop's body, at whose fold cell the
loop reads (`CoreMode.vgK`; the cell is its semantic contract's, `CFun.xpre`). -/
def vgLoops : List (FnId × List ℕ) :=
  [(fn_idx% «level_repeats_loop0», [val% «level_repeats_loop0» "pair[1]"])]

/-- **Its callers and its loop's** (`Res.callersM`): each `level_queries` specialization calls `level_repeats`, which
calls its loop. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «level_repeats», B1.Whir.lqTable.map (·.1)), (fn_idx% «level_repeats_loop0», [fn_idx% «level_repeats»])]

/-- `level_repeats`' contract over its slots `queries, repeats_g, n_last`: the opened queries' folds at entry. -/
def lrpSem : SemC :=
  ⟨3, 0, OpenedAt (param% level_repeats "queries") (param% level_repeats "n_last"), fun _ _ _ ↦ False⟩

/-- Its loop's contract over its slots `xd, bound, n_last, queries`: the opened queries' folds at entry, the folds of
the repeats from `xd`'s on at return. -/
def lrpLoopSem : SemC :=
  ⟨4, 0, OpenedAt (val% «level_repeats_loop0» "queries") (val% «level_repeats_loop0» "n_last"),
    RepeatedAt (val% «level_repeats_loop0» "queries") (val% «level_repeats_loop0» "n_last")
      (val% «level_repeats_loop0» "xd") (val% «level_repeats_loop0» "bound")⟩

/-- `level_repeats`' run exempt at return: every query's fold, `queries·g^(qFold + j)`, `j` up to `n_last`'s
exponent. -/
def lrpXpost : CRun :=
  ⟨⟨[(param% level_repeats "queries", 1)], qFold⟩, 1, .num 0, .mono ⟨[(param% level_repeats "n_last", 1)], 1⟩⟩

/-- The loop's run exempt at entry: the opener's fold, the one cell `queries·w·g^qFold` at the ghost word `w`, the
slot after its four parameters. -/
def lrpLoopXpre : CRun := ⟨⟨[(val% «level_repeats_loop0» "queries", 1), (4, 1)], qFold⟩, 1, .num 0, .num 1⟩

/-- **Its semantic contracts** (`FnReg.semOf`). -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «level_repeats», lrpSem), (fn_idx% «level_repeats_loop0», lrpLoopSem)]

/-- **Its obligations are proved by hand** (`CoreMode.semB`): `level_repeats` with its run exempt at return, its loop
with its run exempt at entry. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «level_repeats», (fun _ ↦ false), (· == lrpXpost)),
    (fn_idx% «level_repeats_loop0», (· == lrpLoopXpre), fun _ ↦ false)]

/-- **Its loop's proofs take its certificate as a word's pass** (`CoreMode.semB`). -/
def semWo : List FnId := [fn_idx% «level_repeats_loop0»]

end

end LeanVM.Guest.CoreMode.Own.level_repeats
