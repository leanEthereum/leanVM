/-
  LeanVM.Guest.CoreMode.Fn.shift_round.Data

  `shift_round`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract, the two stream words at its record's
  cursor, which its round reads.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.shift_round
public import LeanVM.Guest.CoreMode.Core

namespace LeanVM.Guest.CoreMode.Own.shift_round

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its ghost word** (`CoreMode.vgK`), a value of its body: its record's cursor `rd[ROUND_CURSOR]`, at whose two words
its round reads the stream (`CFun.xpre`). -/
def vgLoops : List (FnId × List ℕ) :=
  [(fn_idx% «shift_round», [val% «shift_round» "f~5"])]

/-- **The stream words at a record's cursor**: the cursor `c` held at the record `rd` (slot `ROUND_CURSOR`), and its
two words `c·g^o`, `o < 2`. -/
def CurWords (rd : Reader) (R : E) (y : K) : Prop :=
  ∃ c, LoadHolds rd R (guest_const% ROUND_CURSOR) c ∧ ∃ o < 2, y = c.limb 0 * addressOfIndex o

/-- `shift_round`'s contract over its slots `rd, chi_k, rho, xk, tabs`: the stream words at its record's cursor at
entry. -/
def srSem : SemC :=
  ⟨5, 0, fun rd ws y ↦ CurWords rd (ws.getD 0 0) y, fun _ _ _ ↦ False⟩

/-- Its runs exempt at entry: the cursor's word `o`, the one cell `w·g^o` at the ghost word `w`, the slot after its
five parameters. -/
def srXpre (o : ℕ) : CRun := ⟨⟨[(5, 1)], o⟩, 1, .num 0, .num 1⟩

/-- **Its semantic contract** (`FnReg.semOf`). -/
def sems : List (FnId × SemC) := [(fn_idx% «shift_round», srSem)]

/-- **Its obligations are proved by hand** (`CoreMode.semB`), with its runs exempt at entry. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «shift_round», (fun q ↦ q.eqK (srXpre 0) || q.eqK (srXpre 1)), fun _ ↦ false)]

end

end LeanVM.Guest.CoreMode.Own.shift_round
