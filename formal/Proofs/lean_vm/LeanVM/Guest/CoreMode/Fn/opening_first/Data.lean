/-
  LeanVM.Guest.CoreMode.Fn.opening_first.Data

  `opening_first`'s own routing data (`CoreMode/FnReg.lean`): the exponent bound of the level's last query `n_last`, carried down from `opening_queries` (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.B1.Opening.QueriesLoops
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.opening_first__L6_L32_L12
import LeanVM.Guest.Data.ValNames.opening_first__L6_L32_L18
import LeanVM.Guest.Data.ValNames.opening_first__L6_L32_L24
public import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.StackedWhirOpening

namespace LeanVM.Guest.CoreMode.Own.opening_first

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- Its specializations. -/
def fns : List FnId :=
  [fn_idx% «opening_first__L6_L32_L12», fn_idx% «opening_first__L6_L32_L18», fn_idx% «opening_first__L6_L32_L24»]

/-- **Its carried exponent bound**: callee, parameter, lower and upper bound, every call site passing its caller's
own parameter so bounded (`opening_queries`). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  (fns).map fun k ↦ (k, param% opening_first "n_last", 0, guest_const% LIG_POS_CAP)

/-- **Its exponent facts**, the carried bound's upper one. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  (fns).map fun k ↦ (k, param% opening_first "n_last", none, guest_const% LIG_POS_CAP)

/-- **Its ghost words** (`CoreMode.vgK`), values of its body: the run of the path before, read back from the links
(`prev`), and that path's tie (`slot[1]`). The cells its path reads through `prev` are its semantic precondition's
(`CFun.xpre`): there where the tie's exponent is not `0`, as `prev` is `0` on a level's first path. -/
def vgLoops : List (FnId × List ℕ) :=
  [(fn_idx% «opening_first__L6_L32_L12»,
      [val% «opening_first__L6_L32_L12» "s0.i0:opening_query.s5#2",
        val% «opening_first__L6_L32_L12» "slot[1]"]),
    (fn_idx% «opening_first__L6_L32_L18»,
      [val% «opening_first__L6_L32_L18» "s0.i0:opening_query.s5#2",
        val% «opening_first__L6_L32_L18» "slot[1]"]),
    (fn_idx% «opening_first__L6_L32_L24»,
      [val% «opening_first__L6_L32_L24» "s0.i0:opening_query.s5#2",
        val% «opening_first__L6_L32_L24» "slot[1]"])]

/-- **Its callers** (`Res.callersM`): each specialization's level-0 `opening_queries`. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «opening_first__L6_L32_L12», [fn_idx% «opening_queries__L1_L6_L32_L12»]),
    (fn_idx% «opening_first__L6_L32_L18», [fn_idx% «opening_queries__L1_L6_L32_L18»]),
    (fn_idx% «opening_first__L6_L32_L24», [fn_idx% «opening_queries__L1_L6_L32_L24»])]

/-- **Its semantic contracts** (`FnReg.semOf`): each specialization's (`oqFirstSem`), at its path depth. -/
def sems : List (FnId × SemC) :=
  (B1.openingQueriesLoops.filter (·.2.2.2.base == 1)).map fun p ↦ (p.2.2.1, oqFirstSem p.2.2.2.pd)

/-- **Their obligations are proved by hand** (`CoreMode.semB`), the run before's windows exempt at entry
(`oqXpre`). -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  (B1.openingQueriesLoops.filter (·.2.2.2.base == 1)).map fun p ↦ (p.2.2.1, oqXpre 8 p.2.2.2.pd, fun _ ↦ false)

end

end LeanVM.Guest.CoreMode.Own.opening_first
