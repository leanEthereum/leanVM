/-
  LeanVM.Guest.B1.Pcs.FoldRoundsComplete

  `pcs_fold_rounds`, completely: on a memory holding the rounds' honest words, chain and states,
  the function relates its arguments to the last sponge, the cursor past the words and the last
  claim.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRounds
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.B1.Whir.CLoop
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `pcs_fold_rounds`, completely

The converse of `FoldRounds.lean`, at the relation: where the memory holds what an honest run
writes, every specialization's relation holds.

* `RoundHeld bits rd chain cursor alphas j fs claim S r c S' fs'`: the honest memory of the round
  at `g^j`: the chain's four cells, the capacity of `S` at the sponge's pointer, the round's words
  at its cursor, its challenge at `alphas·g^j`, and a run of the state left at the next pointer.
* `plainLoop_iter`, `grindLoop_iter`: on it, the loop's iteration holds of a valuation, the honest
  one (`grindAt`, then the grind's `gcVals` and the round's tail).
* `RoundsHeld`: the rounds' honest memory in order.

A grind's window range checks pass on a memory defined below `2^κ`, `11 ≤ κ` (`LowDef`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Whir (FnIs osParams AllOk loop_complete holdsList_flat)

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## One iteration -/

/-- **The honest memory of the round at `g^j`**: the chain's cells `2j`, `2j + 1` hold the sponge's
pointer and the claim, the pointer the capacity of `S`; the round's words are at its cursor, the
round runs from `S` to `S'` with the challenge `c`, stored at `alphas·g^j`; the chain's next two
cells hold a pointer to a run of `S'` and the folded claim. -/
def RoundHeld (bits : ℕ) (rd : Reader) (chain cursor alphas : E) (j : ℕ) (fs claim : E)
    (S : KeccakState) (r : E × E × E) (c : E) (S' : KeccakState) (fs' : E) : Prop :=
  LoadHolds rd chain (2 * j) fs ∧ LoadHolds rd chain (2 * j + 1) claim ∧ PtrAt rd fs S ∧
    foldStep bits S r = some (c, S') ∧
    ReadsAt rd (cursor * gen ^ (roundLen bits * j)) (roundWords bits r) ∧
    LoadHolds rd alphas j c ∧ LoadHolds rd chain (2 * j + 2) fs' ∧
    LoadHolds rd chain (2 * j + 3) (r.1 + c * (claim + (1 + c) * r.2.1)) ∧ StateAt rd fs' S'

/-- The honest value `k < 74` of a grinding round's iteration, before its `grind_check`: the
parameters, the chain's cells and the cursor, the three scalars packed (`fsPackVals`), the capacity
of `S`, the tail run, the padding run, the permutation's run of `S'` and its lanes
(`challengeLanesVals`). -/
def grindAt (x N chain cursor tabs alphas fs claim : E) (r : E × E × E) (S S' : KeccakState) :
    ℕ → E
  | 0 => x
  | 1 => N
  | 2 => chain
  | 3 => cursor
  | 4 => tabs
  | 5 => alphas
  | 6 => x * x
  | 7 => chain * (x * x)
  | 8 => fs
  | 9 => x * x
  | 10 => x * x * x
  | 11 => cursor * (x * x * x)
  | 12 => claim
  | 13 => r.1
  | 14 => fsPackVals r.1 dsObserve 0
  | 15 => fsPackVals r.1 dsObserve 1
  | 16 => fsPackVals r.1 dsObserve 2
  | 17 => fsPackVals r.1 dsObserve 3
  | 18 => fsPackVals r.1 dsObserve 4
  | 19 => fsPackVals r.1 dsObserve 5
  | 20 => fsPackVals r.1 dsObserve 6
  | 21 => fsPackVals r.1 dsObserve 7
  | 22 => r.2.1
  | 23 => fsPackVals r.2.1 dsObserve 0
  | 24 => fsPackVals r.2.1 dsObserve 1
  | 25 => fsPackVals r.2.1 dsObserve 2
  | 26 => fsPackVals r.2.1 dsObserve 3
  | 27 => fsPackVals r.2.1 dsObserve 4
  | 28 => fsPackVals r.2.1 dsObserve 5
  | 29 => fsPackVals r.2.1 dsObserve 6
  | 30 => fsPackVals r.2.1 dsObserve 7
  | 31 => r.2.2
  | 32 => fsPackVals r.2.2 dsPowNonce 0
  | 33 => fsPackVals r.2.2 dsPowNonce 1
  | 34 => fsPackVals r.2.2 dsPowNonce 2
  | 35 => fsPackVals r.2.2 dsPowNonce 3
  | 36 => fsPackVals r.2.2 dsPowNonce 4
  | 37 => fsPackVals r.2.2 dsPowNonce 5
  | 38 => fsPackVals r.2.2 dsPowNonce 6
  | 39 => fsPackVals r.2.2 dsPowNonce 7
  | 40 => cellsOfState S false 8
  | 41 => cellsOfState S false 9
  | 42 => cellsOfState S false 10
  | 43 => cellsOfState S false 11
  | 44 => cellsOfState S false 12
  | 45 => (Keccak.scalarCells r.2.2 dsPowNonce).1
  | 46 => (Keccak.scalarCells r.2.2 dsPowNonce).2
  | 47 => 0
  | 48 => 0
  | 49 => keccakPadValue
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => cellsOfState S' false 0
  | 55 => cellsOfState S' false 1
  | 56 => cellsOfState S' false 2
  | 57 => cellsOfState S' false 3
  | 58 => cellsOfState S' false 4
  | 59 => cellsOfState S' false 5
  | 60 => cellsOfState S' false 6
  | 61 => cellsOfState S' false 7
  | 62 => cellsOfState S' false 8
  | 63 => cellsOfState S' false 9
  | 64 => cellsOfState S' false 10
  | 65 => cellsOfState S' false 11
  | 66 => cellsOfState S' false 12
  | 67 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 0
  | 68 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 1
  | 69 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 2
  | 70 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 3
  | 71 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 4
  | 72 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 5
  | 73 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 6
  | _ => 0

/-- The honest values of a grinding round's tail, from the value after its `grind_check`: the
folded claim's terms, the next pointer, the challenge's address and the loop's step. -/
def grindTailVals (x N alphas claim : E) (r : E × E × E) (c fs' : E) : List E :=
  [1, 1 + c, (1 + c) * r.2.1, claim + (1 + c) * r.2.1, c * (claim + (1 + c) * r.2.1),
    r.1 + c * (claim + (1 + c) * r.2.1), fs', alphas * x, gen, x * gen, x * gen + N, gen, x * gen]

/-- **The honest valuation of a grinding round's iteration**: `grindAt`, the grind's own values
(`gcVals` on the permutation's proof-of-work lane), then `grindTailVals`. -/
noncomputable def grindVal (rd : Reader) (bits : ℕ) (x N chain cursor tabs alphas fs claim : E)
    (r : E × E × E) (S S' : KeccakState) (fs' : E) : Val :=
  setl (setv (fun v ↦ grindAt x N chain cursor tabs alphas fs claim r S S' v.idx) 74
      (gcLen bits - 2) (fun i ↦ gcVals rd bits (powLane S') tabs (i + 2)))
    (grindEnd bits) (grindTailVals x N alphas claim r (challengeOf S') fs')

section GrindVal

variable {bits : ℕ} {x N chain cursor tabs alphas fs claim : E} {r : E × E × E}
  {S S' : KeccakState} {fs' : E}

theorem grindVal_low {k : ℕ} (hk : k < 74) :
    grindVal rd bits x N chain cursor tabs alphas fs claim r S S' fs' (.n k) =
      grindAt x N chain cursor tabs alphas fs claim r S S' k := by
  unfold grindVal setl
  rw [set_n_lt (by unfold grindEnd gcLen; omega), set_n_lt hk]

theorem grindVal_gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < gcLen bits) :
    grindVal rd bits x N chain cursor tabs alphas fs claim r S S' fs' (.n (74 + k - 2)) =
      gcVals rd bits (powLane S') tabs k := by
  unfold grindVal setl
  rw [set_n_lt (by unfold grindEnd; omega), set_n_in (by omega) (by omega),
    show 74 + k - 2 - 74 + 2 = k by omega]

theorem grindVal_tail {i : ℕ} (hi : i < 13) :
    grindVal rd bits x N chain cursor tabs alphas fs claim r S S' fs' (.n (grindEnd bits + i)) =
      (grindTailVals x N alphas claim r (challengeOf S') fs').getD i 0 := by
  have hlen : (grindTailVals x N alphas claim r (challengeOf S') fs').length = 13 := rfl
  unfold grindVal setl
  rw [set_n_in (Nat.le_add_right _ _) (by rw [hlen]; omega), Nat.add_sub_cancel_left]

end GrindVal

/-! ## The rounds in order -/

/-- **The honest memory of the rounds from round `j`**, the sponge's pointer `fs` naming `S` and
the claim `claim` in the chain's cells `2j`, `2j + 1`: each round's `RoundHeld`, in order, to the
chain's last two cells. -/
def RoundsHeld (bits : ℕ) (rd : Reader) (chain cursor alphas : E) :
    ℕ → List (E × E × E) → E → E → KeccakState → Prop
  | j, [], fs, claim, _ => LoadHolds rd chain (2 * j) fs ∧ LoadHolds rd chain (2 * j + 1) claim
  | j, r :: rest, fs, claim, S => ∃ c S' fs',
      RoundHeld bits rd chain cursor alphas j fs claim S r c S' fs' ∧
        RoundsHeld bits rd chain cursor alphas (j + 1) rest fs'
          (r.1 + c * (claim + (1 + c) * r.2.1)) S'

/-! ## The function -/

end
end LeanVM.Guest.B1.Pcs
