/-
  LeanVM.Guest.CoreMode.Fn.verify_tables.Data

  `verify_tables`'s own routing data (`CoreMode/FnReg.lean`): its exponent facts, its rounds loop's reads of the proof stream, its nonzero divisors, its callers.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.Renumber
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.InnerProofVerification
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
import LeanVM.Guest.Data.ValNames.«verify_tables_loop0»

namespace LeanVM.Guest.CoreMode.Own.verify_tables

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its exponent facts**: `g_bus_mu = g^|point|`, `|point| < 33`, `dims_g`'s first word `g^logMem`, `logMem ≤ 32`,
which its precondition bounds (`EndExec.VtPQ`), and its other `N_TABLES`, the tables' log-heights below `31`, which its body
bounds (`B1.Tables.vt_pads`). -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «verify_tables», param% verify_tables "g_bus_mu", none, 33),
    (fn_idx% «verify_tables», param% verify_tables "dims_g", some 0, 33)] ++
  (List.range (guest_const% N_TABLES)).map fun k ↦ (fn_idx% «verify_tables», param% verify_tables "dims_g", some (k + 1), 31)

/-- **Its word `g_zc_n = g^n`, `n < 34`** (`EndExec.VtQ`). -/
def expVals : List (FnId × ℕ × ℕ) := [(fn_idx% «verify_tables», val% «verify_tables» "g_zc_n", 34)]

/-- **Its rounds loop reads the proof stream past its cursor** (`CoreMode.stLoops`): the stream its caller's cell
(`2 +` the value `stream`), the cursor its value `s1#0`, `3` words an iteration. -/
def stLoops : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «verify_tables_loop0», 2 + val% «verify_tables» "stream", val% «verify_tables_loop0» "s1#0", 3)]

/-- **Its divisors, nonzero** (`CoreMode.coreNzs`): its values `key@2` and `key@11`, the tables' `kb[2 + t]`, and the
dividend `g_bus_mu` of its quotients by `kb[1]` and `g_zc_n` (a nonzero product's factors are nonzero, `Res.mulNzAtom`). -/
def nzs : List (FnId × V) := [(fn_idx% «verify_tables», .n (val% «verify_tables» "key@2")), (fn_idx% «verify_tables», .n (val% «verify_tables» "key@11")),
  (fn_idx% «verify_tables», .n (val% «verify_tables» "kb[2]")), (fn_idx% «verify_tables», .n (val% «verify_tables» "kb[3]")),
  (fn_idx% «verify_tables», .n (val% «verify_tables» "kb[4]")), (fn_idx% «verify_tables», .n (val% «verify_tables» "kb[5]")),
  (fn_idx% «verify_tables», .n (val% «verify_tables» "kb[6]")), (fn_idx% «verify_tables», .n (val% «verify_tables» "kb[7]")),
  (fn_idx% «verify_tables», .n (val% «verify_tables» "g_bus_mu"))]

/-- **Its callers and its rounds loop's** (`Res.callersG`): `verify_sub`, and itself. -/
def stCallers : List (FnId × FnId) :=
  [(fn_idx% «verify_tables», fn_idx% «verify_sub»), (fn_idx% «verify_tables_loop0», fn_idx% «verify_tables»)]

end

end LeanVM.Guest.CoreMode.Own.verify_tables
