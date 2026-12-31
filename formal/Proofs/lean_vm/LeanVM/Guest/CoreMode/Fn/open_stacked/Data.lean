/-
  LeanVM.Guest.CoreMode.Fn.open_stacked.Data

  `open_stacked`'s own routing data (`CoreMode/FnReg.lean`): its nonzero divisors, its callers and its
  `level_queries`' callers.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.Renumber
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«open_stacked__L»
import LeanVM.Guest.Data.ValNames.«open_stacked__L0»
import LeanVM.Guest.Data.ValNames.«open_stacked__L1»
import LeanVM.Guest.Data.ValNames.«open_stacked__L2»
import LeanVM.Guest.Data.ValNames.«open_stacked__L3»
import LeanVM.Guest.Data.ValNames.«open_stacked__L4»
import LeanVM.Guest.Data.ValNames.«open_stacked__L5»
import LeanVM.Guest.Data.ValNames.«open_stacked__L6»
import LeanVM.Guest.Data.ValNames.«open_stacked__L7»
import LeanVM.Guest.Data.ValNames.«open_stacked__L8»
import LeanVM.Guest.Data.ValNames.«open_stacked__L9»
import LeanVM.Guest.Data.ValNames.«open_stacked__L10»
import LeanVM.Guest.Data.ValNames.«open_stacked__L11»
import LeanVM.Guest.Data.ValNames.«open_stacked__L12»

namespace LeanVM.Guest.CoreMode.Own.open_stacked

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its divisors, nonzero** (`CoreMode.coreNzs`): each arm's `g_total` (`spread = over · g_total`)
and its last `spread` (`g_rounded = rest · spread`), the lane count's two back-solved products. -/
def nzs : List (FnId × V) :=
  [(fn_idx% «open_stacked__L0», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L0», .n (val% «open_stacked__L0» "spread@14")),
    (fn_idx% «open_stacked__L1», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L1», .n (val% «open_stacked__L1» "spread@15")),
    (fn_idx% «open_stacked__L2», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L2», .n (val% «open_stacked__L2» "spread@16")),
    (fn_idx% «open_stacked__L3», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L3», .n (val% «open_stacked__L3» "spread@17")),
    (fn_idx% «open_stacked__L4», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L4», .n (val% «open_stacked__L4» "spread@18")),
    (fn_idx% «open_stacked__L5», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L5», .n (val% «open_stacked__L5» "spread@19")),
    (fn_idx% «open_stacked__L6», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L6», .n (val% «open_stacked__L6» "spread@20")),
    (fn_idx% «open_stacked__L7», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L7», .n (val% «open_stacked__L7» "spread@21")),
    (fn_idx% «open_stacked__L8», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L8», .n (val% «open_stacked__L8» "spread@22")),
    (fn_idx% «open_stacked__L9», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L9», .n (val% «open_stacked__L9» "spread@23")),
    (fn_idx% «open_stacked__L10», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L10», .n (val% «open_stacked__L10» "spread@24")),
    (fn_idx% «open_stacked__L11», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L11», .n (val% «open_stacked__L11» "spread@25")),
    (fn_idx% «open_stacked__L12», .n (valf% «open_stacked» "g_total")),
    (fn_idx% «open_stacked__L12», .n (val% «open_stacked__L12» "spread@26"))]

/-- Its arms, by stack log. -/
def arms : List FnId :=
  [fn_idx% «open_stacked__L0», fn_idx% «open_stacked__L1», fn_idx% «open_stacked__L2», fn_idx% «open_stacked__L3»,
    fn_idx% «open_stacked__L4», fn_idx% «open_stacked__L5», fn_idx% «open_stacked__L6», fn_idx% «open_stacked__L7»,
    fn_idx% «open_stacked__L8», fn_idx% «open_stacked__L9», fn_idx% «open_stacked__L10», fn_idx% «open_stacked__L11»,
    fn_idx% «open_stacked__L12»]

/-- **Its callers and its `level_queries`' callers** (`Res.callersM`): `verify_sub` calls each arm, the arms each
`level_queries` specialization. -/
def glCallers : List (FnId × List FnId) :=
  arms.map (·, [fn_idx% «verify_sub»]) ++ B1.Whir.lqTable.map fun e ↦ (e.1, arms)

end

end LeanVM.Guest.CoreMode.Own.open_stacked
