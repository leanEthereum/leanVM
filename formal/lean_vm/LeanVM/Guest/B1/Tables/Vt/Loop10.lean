/-
  LeanVM.Guest.B1.Tables.Vt.Loop10

  `verify_tables`' table sumcheck loop `verify_tables_loop0`: one inlined `sumcheck_round4` a record, its
  challenge stored in round order, and the running product of the challenges.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.verify_tables_loop0
public import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Common.Run
public import LeanVM.Guest.B1.Sumcheck.MeaningP
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.CoreData
import LeanVM.Guest.Vc
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The table sumcheck's rounds (`verify_tables_loop0`)

`verify_tables_loop0(x, g^n, rounds, tabs, rk, cprod)` at `x = g^j`: the record `rounds·x^3`
(token `0`, cursor `1`, claim `2`) runs the inlined `sumcheck_round4` (`MeaningSumcheckRound4`),
whose token, cursor and claim go to the next record; its challenge `r_j` is stored at `rk[x]`, and
`cprod[x·g] = cprod[x]·r_j`. `l10_step`: an iteration's facts (`L10B`) and the next iteration's
call.
-/

/-!
# `sumcheck_round4`

`sumcheck_round4` is inlined into its caller: the record's token, cursor and claim loaded, the
three stream words read and packed, the permutation (`fs_grind_squeeze` at zero bits), the next
token stored into the next record, the challenge (cell `0`) and the fold, in the guest's Horner
form (`round4_eval`). The window table is not read.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem word_eight : word 8 0 = gen ^ 3 := word_two_pow (a := 3) (by decide)

/-- The round's polynomial at `y`, in the guest's Horner form. -/
theorem round4_eval (c0 c2 c3 claim y : E) :
    c0 + y * (claim + (1 + y) * (c2 + (1 + y) * c3)) =
      polyEval [c0, claim + sumE [c2, c3], c2, c3] y := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  simp only [polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  linear_combination (y ^ 2 * c3) * h2

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `verify_tables_loop0`'s atoms, `sumcheck_round4` inlined on the record `rounds·x^3` (value `8`). -/
def l10Atoms : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 6) (.n 0)), .atom (.mul (.n 8) (.n 2) (.n 7)),
    .atom (.load (.n 9) (.n 8) 1), .atom (.load (.n 10) (.n 8) 2), .atom (.load (.n 11) (.n 8) 0),
    .atom (.load (.n 12) (.n 9) 0), .atom (.copy (.n 13) (.n 12)), .atom (.const (.n 14) (word 0 1)),
    .atom (.load (.n 15) (.n 9) 1), .atom (.copy (.n 16) (.n 15)), .atom (.const (.n 17) (word 0 1)),
    .atom (.load (.n 18) (.n 9) 2), .atom (.copy (.n 19) (.n 18)), .atom (.const (.n 20) (word 0 1)),
    .atom (.const (.n 21) (word 1 0)), .atom (.const (.n 22) (word 0 0)), .atom (.const (.n 23) (word 0 0)),
    permA [.n 13, .n 14, .n 16, .n 17, .n 19, .n 20, .n 22, .n 23, .n 22] (.n 11) [.n 24, .n 25, .n 26],
    .atom (.load (.n 26) (.n 8) 3),
    .atom (.const (.n 27) (word 1 0)), .atom (.add (.n 28) (.n 27) (.n 24)), .atom (.mul (.n 29) (.n 28) (.n 18)),
    .atom (.add (.n 30) (.n 15) (.n 29)), .atom (.mul (.n 31) (.n 28) (.n 30)), .atom (.add (.n 32) (.n 10) (.n 31)),
    .atom (.mul (.n 33) (.n 24) (.n 32)), .atom (.add (.n 34) (.n 12) (.n 33)),
    .atom (.mul (.n 35) (.n 4) (.n 0)), .atom (.load (.n 24) (.n 35) 0),
    .atom (.const (.n 36) (word 8 0)), .atom (.mul (.n 37) (.n 9) (.n 36)),
    .atom (.load (.n 37) (.n 8) 4), .atom (.load (.n 34) (.n 8) 5),
    .atom (.mul (.n 38) (.n 5) (.n 0)), .atom (.load (.n 39) (.n 38) 0), .atom (.mul (.n 40) (.n 39) (.n 24)),
    .atom (.mul (.n 41) (.n 5) (.n 0)), .atom (.load (.n 40) (.n 41) 1),
    .atom (.const (.n 42) (word 2 0)), .atom (.mul (.n 43) (.n 0) (.n 42)), .atom (.add (.n 44) (.n 43) (.n 1)),
    .atom (.const (.n 45) (word 2 0)), .atom (.mul (.n 46) (.n 0) (.n 45))]

/-- `verify_tables_loop0`'s body: its atoms, the next iteration, the return. -/
def l10Body : List Stmt :=
  l10Atoms ⧺ [.callIf (.n 44) fn_idx% «verify_tables_loop0» [.n 46, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []]

theorem l10_atomsB : l10Atoms.all (fun s ↦ match s with | .atom _ => true | _ => false) = true := by
  decide +kernel

theorem l10_atoms : AllAtoms l10Atoms := fun s hs ↦ by
  have := List.all_eq_true.mp l10_atomsB s hs
  cases s <;> simp_all

noncomputable def l10Check : Bool :=
  fnIs coreProgram (fn_idx% «verify_tables_loop0») ((List.range 6).map V.n)
    l10Body

theorem l10Check_eq : l10Check = true := by decide +kernel

theorem l10Found : ∃ fn : Fn, coreProgram.find? fn_idx% «verify_tables_loop0» = some fn ∧
    fn.params = (List.range 6).map V.n ∧ fn.body = l10Body := by
  exact fnIs_sound l10Check_eq

/-- What an iteration at `x` gives: the round on the record `rounds·x^3`, the next record's token,
cursor and claim, the challenge at `rk·x`, the running product. -/
def L10B (rd : Reader) (rounds tabs rkb cprod x : E) : Prop :=
  ∃ cur claim ncur nclaim rk : E, LoadHolds rd (rounds * x ^ 3) 1 cur ∧
    LoadHolds rd (rounds * x ^ 3) 2 claim ∧
    MeaningSumcheckRound4 rd [rounds * x ^ 3, cur, claim, tabs] [ncur, nclaim, rk] ∧
    LoadHolds rd (rounds * x ^ 3) 4 ncur ∧ LoadHolds rd (rounds * x ^ 3) 5 nclaim ∧
    LoadHolds rd (rkb * x) 0 rk ∧
    ∃ cp, LoadHolds rd (cprod * x) 0 cp ∧ LoadHolds rd (cprod * x) 1 (cp * rk)

/-- **An iteration of `verify_tables_loop0`.** -/
theorem l10_step {rd : Reader} {N rounds tabs rkb cprod : E} (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «verify_tables_loop0» (x :: [N, rounds, tabs, rkb,
        cprod]) []) :
    L10B rd rounds tabs rkb cprod x ∧
      (x * gen + N ≠ 0 →
        coreProgram.relN rd d fn_idx% «verify_tables_loop0» (x * gen :: [N, rounds, tabs, rkb,
            cprod]) []) := by
  revert h
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl)]
  vc [B1.word_gen, word_zero, word_one, word_eight]
  simp only [show x * x * x = x ^ 3 by ring]
  rintro ⟨x9, l9, x10, l10, x11, l11, x12, l12, x15, l15, x18, l18, -, x24, x25, x26, hk, l26, lrk,
    lnc, lncl, x39, lcp, lcp1, -, hn, -⟩
  have hp : PermR rd x11 (obsMsgs [x12, x15, x18] dsObserve) x24 x25 x26 := by
    rw [show obsMsgs [x12, x15, x18] dsObserve =
      [x12, word 0 1, x15, word 0 1, x18, word 0 1, 0, 0, 0] by simp [obsMsgs, word_dsObserve]]
    exact (permV_iff (by rfl) _ _ _ _).mp hk
  refine ⟨⟨x9, x10, _, _, x24, l9, l10, ⟨x11, x12, x15, x18, l11, fun k hk ↦ ?_, x24, x25, x26, hp,
    l26, by rw [round4_eval]⟩, lnc, lncl, lrk, x39, lcp, lcp1⟩, hn⟩
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · exact l12
  · exact l15
  · exact l18

end
end LeanVM.Guest.B1.Tables
