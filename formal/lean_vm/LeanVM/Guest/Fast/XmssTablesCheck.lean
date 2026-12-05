module

public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.B1.Sig.XmssSegT
public import LeanVM.Guest.B1.Sig.WotsSound
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# leanXMSS's tables, checked

The literal tables of `Fast/XmssTables.lean` are the template's numbers, by kernel evaluation.
The arms of a codeword group (`armT`, `B1/Sig/WotsT.lean`) take a number of values that
depends on the steps' sizes (`lxSizes`: chain `0`'s step, in the first group, is one value shorter),
the group's digits and whether it folds the encoding alone, so their bases from the group's
(`lxArmOff`, one pass over the `256` arms: `lxRowAux`) and the chain starts in them (`lxStartRel`,
`armStart`'s cell) are numbers relative to the group's base: the tables are those rows (`lxFold_eq`,
`lxRest_eq`), the groups' sizes (`lxGroup0_size`, `lxGroup_size`), and the path's window bases are
the reader's (`lxWinBases`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Sig

@[expose] public section

/-- The base after arm `k` from `b` in a group of `n` digits, its `r`-th chain's step of size `s r`
(`armT`'s next base, plus the two outputs arm `0` allocates: `armsT`). -/
def lxArmNext (s : ℕ → ℕ) (n : ℕ) (fold : Bool) (k b : ℕ) : ℕ :=
  let e := walkBase (fun r ↦ if k = 0 then s r + 1 else s r) k 0 n b
  let e := if fold || k = 0 then e else e + 1
  if k = 0 then e + 2 else e

/-- The base of arm `k + j`, arm `k` at `b` (`armBase`'s). -/
def lxArmOff (s : ℕ → ℕ) (n : ℕ) (fold : Bool) : ℕ → ℕ → ℕ → ℕ
  | _, 0, b => b
  | k, j + 1, b => lxArmOff s n fold (k + 1) j (lxArmNext s n fold k b)

/-- The fresh values of the chains before the `r`-th in arm `0` (`chainOff`). -/
def lxChainOff (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => lxChainOff s r + (1 + 3 * (s r + 1))

/-- Chain `r`'s start in arm `k` at `a`, relative to the group's base (`armStart`'s cell). -/
def lxStartRel (s : ℕ → ℕ) (_fold : Bool) (k a r : ℕ) : ℕ :=
  if k / 4 ^ r % 4 = 3 then 6 + lxChainOff s r + 1 + (s r + 1) * 2 + s r
  else walkBase (fun r ↦ if k = 0 then s r + 1 else s r) k 0 r a

/-- Row `r` of a group's chain starts, arms `k ..< k + m`, arm `k` at `a`. -/
def lxRowAux (s : ℕ → ℕ) (n : ℕ) (fold : Bool) (r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m + 1, k, a => lxStartRel s fold k a r :: lxRowAux s n fold r m (k + 1) (lxArmNext s n fold k a)

/-- The steps' sizes in a group, by the chain's place: the first group's are chains `0` to `3`'s
(`sSize`), the others' `2`. -/
def lxSizes (fold : Bool) (r : ℕ) : ℕ := if fold then sSize r else 2

/-- A group's table of chain starts: `n` rows over the `256` arms, arm `0` at `6`. -/
def lxRows (n : ℕ) (fold : Bool) : List (List ℕ) :=
  (List.range n).map fun r ↦ lxRowAux (lxSizes fold) n fold r 256 0 6

theorem lxFold_eq : lxFold = lxRows 4 true := by decide +kernel

theorem lxRest_eq : lxRest = lxRows 4 false := by decide +kernel

theorem lxGroup0_size : lxArmOff (lxSizes true) 4 true 0 256 6 = 3470 + 6 := by decide +kernel

theorem lxGroup_size : lxArmOff (lxSizes false) 4 false 0 256 6 = 4109 + 6 := by decide +kernel

/-- The bases of the path's four windows. -/
theorem lxWinBases : (List.range 4).map (fun w ↦ (sWinIn (val% «main_loop2» "rho") w).1) =
    [65408, 77700, 89992, 102284] := by
  decide +kernel

end
end LeanVM.Guest.Fast
