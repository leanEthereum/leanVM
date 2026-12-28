/-
  LeanVM.Guest.CoreMode.Fn.verify_keccak.Data

  `verify_keccak`'s own routing data (`CoreMode/FnReg.lean`): its exponent fact, its loop's reads of the proof stream, its callers.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.InnerProofVerification
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.Data.ValNames.verify_keccak_loop0
public import LeanVM.Core

namespace LeanVM.Guest.CoreMode.Own.verify_keccak

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- The largest log-height of its table, `τ` (`tau_g = g^τ`, `EndExec.VkQ`). -/
def vkTauMax : ℕ := 28

/-- **Its exponent fact**: `tau_g`'s, at most `vkTauMax` (`EndExec.VkQ`). -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «verify_keccak», param% verify_keccak "tau_g", none, vkTauMax + 1)]

/-- **Its loop reads the proof stream past its record's cursor** (`CoreMode.stLoops`): the stream its caller's cell (`2 +`
the value `stream`), the cursor its value `cur`, two words an iteration. -/
def stLoops : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «verify_keccak_loop0», 2 + val% «verify_keccak» "stream", val% «verify_keccak_loop0» "cur", 2)]

/-- **Its callers and its loop's** (`Res.callersG`): `verify_sub`, and itself. -/
def stCallers : List (FnId × FnId) :=
  [(fn_idx% «verify_keccak», fn_idx% «verify_sub»), (fn_idx% «verify_keccak_loop0», fn_idx% «verify_keccak»)]

end

end LeanVM.Guest.CoreMode.Own.verify_keccak
