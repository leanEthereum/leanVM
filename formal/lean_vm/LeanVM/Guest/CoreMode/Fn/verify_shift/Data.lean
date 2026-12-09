/-
  LeanVM.Guest.CoreMode.Fn.verify_shift.Data

  `verify_shift`'s own routing data (`CoreMode/FnReg.lean`): its loop's semantic contract, the stream words at the
  cursors of the records it has still to run; the runs its obligations take as written at entry; its caller.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_shift_loop0
public import LeanVM.Guest.CoreMode.Fn.shift_round.Data
public import LeanVM.Guest.Data.Source

namespace LeanVM.Guest.CoreMode.Own.verify_shift

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.CoreMode.Own.shift_round (CurWords)

@[expose] public section

/-- Its loop's contract over its slots `xk, bound, rounds, chi, rho, tabs`: at entry, the stream words at the cursor of
each record `rounds·(xk·g^j)^SHIFT_SLOTS` the loop still runs (`xk·g^(i+1) ≠ bound`, `i < j`). -/
def vshLoopSem : SemC :=
  ⟨6, 0, fun rd ws y ↦ ∃ j, (∀ i < j, ws.getD (val% «verify_shift_loop0» "xk") 0 * gen ^ (i + 1) ≠
      ws.getD (val% «verify_shift_loop0» "bound") 0) ∧
    CurWords rd (ws.getD (val% «verify_shift_loop0» "rounds") 0 *
      (ws.getD (val% «verify_shift_loop0» "xk") 0 * gen ^ j) ^ guest_const% SHIFT_SLOTS) y,
    fun _ _ _ ↦ False⟩

/-- **Its loop's semantic contract** (`FnReg.semOf`). -/
def sems : List (FnId × SemC) := [(fn_idx% «verify_shift_loop0», vshLoopSem)]

/-- **Their obligations are proved by hand** (`CoreMode.semB`), no run exempt: `verify_shift` calls its loop, which
calls `shift_round`. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «verify_shift», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «verify_shift_loop0», (fun _ ↦ false), fun _ ↦ false)]

/-- The stream words of its rounds at the cursor's words `2j + d`, `j` up to `tau_g`'s exponent: a run of its heap
signature's preconditions. -/
def vshReq (d : ℕ) : CRun :=
  ⟨⟨[(param% verify_shift "cursor", 1)], d⟩, 2, .num 0, .val (param% verify_shift "tau_g")⟩

/-- **The runs its obligations take as written at entry** (`FnReg.semReqOf`): its rounds' stream words, which its
loop's contract asks at its call. -/
def semReqs : List (FnId × List CRun) := [(fn_idx% «verify_shift», [vshReq 0, vshReq 1])]

/-- **Its caller** (`Res.callersG`): `verify_sub`. -/
def stCallers : List (FnId × FnId) := [(fn_idx% «verify_shift», fn_idx% «verify_sub»)]

end

end LeanVM.Guest.CoreMode.Own.verify_shift
