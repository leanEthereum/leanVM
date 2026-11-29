/-
  Aggregation.Guest.CoreMode.Fn.rs_eq_run.Fam

  `rs_eq_run`'s own residual families (`CoreMode/FnReg.lean`): its `count = q^8·r` split from hinted bits.
-/

module

public import Aggregation.Guest.CoreMode.CoreRes
public meta import Aggregation.Guest.CoreRef
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«rs_eq_run»
public import Aggregation.Guest.Data.NameStrings

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- `rs_eq_run`'s `count = q^8·r`, `q = q_g@1·q_g@2~3·q_g@3~3` and `r = r_g@3 = r_g@1·r_g@2~3·r_g@3~3`
(`EndExecCoreSplit`). -/
def spRs : SplitC :=
  ⟨[(val% «rs_eq_run» "q_g@1", 1), (val% «rs_eq_run» "q_g@2~3", 1), (val% «rs_eq_run» "q_g@3~3", 1)],
    [(val% «rs_eq_run» "r_g@1", 1), (val% «rs_eq_run» "r_g@2~3", 1), (val% «rs_eq_run» "r_g@3~3", 1)], val% «rs_eq_run» "r_g@3", val% «rs_eq_run» "count_g", 8, 8⟩

end

end LeanVM.Guest.CoreMode

namespace LeanVM.Guest.CoreMode.Own.rs_eq_run

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its family**: the residuals its split gives (`splitRes`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «rs_eq_run», fun _ r ↦ splitRes spRs [] r)]

end

end LeanVM.Guest.CoreMode.Own.rs_eq_run
