/-
  LeanVM.Guest.CoreMode.Fn.verify_shift.Fam

  `verify_shift`'s own residual family (`CoreMode/FnReg.lean`): its output words' reads at its last record's cursor
  and its table's log-height.
-/

module

public meta import LeanVM.Guest.CoreRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_shift
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.HeapCSig

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- The largest log-height `τ` of the KECCAK table at an instance of `verify_shift` (`EndExec.VshQ`). -/
def vshTauMax : ℕ := 28

/-- **`verify_shift`'s family** (`EndExec.VshQ`): its read of `I` at its last record's cursor
`s25#0`, the run `cursor·tau_g^2·[0, 1)`; `e(tau_g) < n`, `vshTauMax < n`; either under branch
conditions. -/
def vshQC (fn : Fn) : CRes → Bool
  | .sub c q => fn.id == fn_idx% «verify_shift» && decide (c.bases = [(val% «verify_shift» "s25#0", 1)]) &&
      decide (c.off < 1) &&
      decide (q = ⟨⟨[(val% «verify_shift» "cursor", 1), (val% «verify_shift» "tau_g", 2)], 0⟩, 1, .num 0,
        .num 1⟩)
  | .lt (.val x) (.num n) => fn.id == fn_idx% «verify_shift» && Nat.beq x (val% «verify_shift» "tau_g") &&
      decide (vshTauMax < n) && decide (n < capE)
  | .under _ r => vshQC fn r
  | _ => false

end

end LeanVM.Guest.CoreMode

namespace LeanVM.Guest.CoreMode.Own.verify_shift

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its family** (`vshQC`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «verify_shift», vshQC)]

end

end LeanVM.Guest.CoreMode.Own.verify_shift
