/-
  Aggregation.Guest.CoreMode.Fn.gkr_layers.Data

  `gkr_layers`'s own routing data (`CoreMode/FnReg.lean`): its exponent facts and its callers.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
public import Aggregation.Guest.CoreMode.Fam.ParamRef
import Aggregation.Guest.Data.Source

namespace LeanVM.Guest.CoreMode.Own.gkr_layers

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its exponent facts**: `gkr_layers__L{o}`'s `n_four` and `rem_g`, below `4` (`EndExec.GlsQ`). -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «gkr_layers__L0», param% gkr_layers "n_four", none, 4),
    (fn_idx% «gkr_layers__L0», param% gkr_layers "rem_g", none, 4),
    (fn_idx% «gkr_layers__L1», param% gkr_layers "n_four", none, 4),
    (fn_idx% «gkr_layers__L1», param% gkr_layers "rem_g", none, 4)]

/-- **Its callers** (`Res.callersM`): `gkr_layers__L{o}` called by `verify_bus_gkr`, its loop by it. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «gkr_layers__L0», [fn_idx% «verify_bus_gkr»]),
    (fn_idx% «gkr_layers__L0_loop0», [fn_idx% «gkr_layers__L0»]),
    (fn_idx% «gkr_layers__L1», [fn_idx% «verify_bus_gkr»]),
    (fn_idx% «gkr_layers__L1_loop0», [fn_idx% «gkr_layers__L1»])]

end

end LeanVM.Guest.CoreMode.Own.gkr_layers
