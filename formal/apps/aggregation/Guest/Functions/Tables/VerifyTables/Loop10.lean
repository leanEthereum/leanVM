/-
  Guest.Functions.Tables.VerifyTables.Loop10

  `verify_tables`' table sumcheck loop `verify_tables_loop0`: one inlined `sumcheck_round4` a record, its
  challenge stored in round order, and the running product of the challenges.
-/

module

public import Guest.Data.NameStrings
public import Guest.Functions.Common.Atoms
import Guest.ValRef
import Guest.Functions.Common.Vc
import Guest.Functions.Common.Find
import Guest.Data.ValNames.verify_tables_loop0
public import Guest.StmtsAppend
import Guest.Functions.Common.Run
public import Guest.Functions.Sumcheck.MeaningP
public import Guest.Functions.FiatShamir.Templates
public import Guest.CoreData
import Guest.Vc
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The table sumcheck's rounds (`verify_tables_loop0`)

`verify_tables_loop0(x, g^n, rounds, tabs, rk, cprod)` at `x = g^j`: the record `rounds·x^3`
(sponge pointer `0`, cursor `1`, claim `2`) runs the inlined `sumcheck_round4`
(`MeaningSumcheckRound4`), whose pointer, cursor and claim go to the next record; its challenge `r_j` is stored at `rk[x]`, and
`cprod[x·g] = cprod[x]·r_j`. `l10_step`: an iteration's facts (`L10B`) and the next iteration's
call.
-/

/-!
# `sumcheck_round4`

`sumcheck_round4` is inlined into its caller: the record's pointer, cursor and claim loaded, the
three stream words read and packed, the pointer's five state cells loaded, the permutation
(`fs_grind_squeeze` at zero bits), its address stored as the next record's pointer, the challenge
(cell `0`) and the fold, in the guest's Horner form (`round4_eval`). The window table is not read.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop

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
end LeanVM.Guest.Functions

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile

@[expose] public section

/-- `verify_tables_loop0`'s atoms, `sumcheck_round4` inlined on the record `rounds·x^3` (value `8`):
the record's pointer (`11`), the three words read, the pointer's five state cells (`stLoadT`), the
padding run, the permutation, its address stored as the next record's pointer. -/
def l10Atoms : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 6) (.n 0)), .atom (.mul (.n 8) (.n 2) (.n 7)),
    .atom (.load (.n 9) (.n 8) 1), .atom (.load (.n 10) (.n 8) 2), .atom (.load (.n 11) (.n 8) 0),
    .atom (.load (.n 12) (.n 9) 0), .atom (.copy (.n 13) (.n 12)), .atom (.const (.n 14) (word 0 1)),
    .atom (.load (.n 15) (.n 9) 1), .atom (.copy (.n 16) (.n 15)), .atom (.const (.n 17) (word 0 1)),
    .atom (.load (.n 18) (.n 9) 2), .atom (.copy (.n 19) (.n 18)), .atom (.const (.n 20) (word 0 1))] ⧺
  stLoadT (.n 11) 21 ⧺ tail3T (.n 19) (.n 20) 26 ⧺ padRunT 30 ⧺
  [permA (rateIns 3 [.n 13, .n 14, .n 16, .n 17, .n 19, .n 20] 26 ++ vRun 21 5) (vRun 35 13) 31,
    addrT 48 (vRun 35 13), .atom (.load (.n 48) (.n 8) 3),
    .atom (.const (.n 49) (word 1 0)), .atom (.add (.n 50) (.n 49) (.n 35)), .atom (.mul (.n 51) (.n 50) (.n 18)),
    .atom (.add (.n 52) (.n 15) (.n 51)), .atom (.mul (.n 53) (.n 50) (.n 52)), .atom (.add (.n 54) (.n 10) (.n 53)),
    .atom (.mul (.n 55) (.n 35) (.n 54)), .atom (.add (.n 56) (.n 12) (.n 55)),
    .atom (.mul (.n 57) (.n 4) (.n 0)), .atom (.load (.n 35) (.n 57) 0),
    .atom (.const (.n 58) (word 8 0)), .atom (.mul (.n 59) (.n 9) (.n 58)),
    .atom (.load (.n 59) (.n 8) 4), .atom (.load (.n 56) (.n 8) 5),
    .atom (.mul (.n 60) (.n 5) (.n 0)), .atom (.load (.n 61) (.n 60) 0), .atom (.mul (.n 62) (.n 61) (.n 35)),
    .atom (.mul (.n 63) (.n 5) (.n 0)), .atom (.load (.n 62) (.n 63) 1),
    .atom (.const (.n 64) (word 2 0)), .atom (.mul (.n 65) (.n 0) (.n 64)), .atom (.add (.n 66) (.n 65) (.n 1)),
    .atom (.const (.n 67) (word 2 0)), .atom (.mul (.n 68) (.n 0) (.n 67))]

/-- `verify_tables_loop0`'s body: its atoms, the next iteration, the return. -/
def l10Body : List Stmt :=
  l10Atoms ⧺ [.callIf (.n 66) fn_idx% «verify_tables_loop0» [.n 68, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []]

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

/-- What an iteration at `x` gives: the round on the record `rounds·x^3`, the next record's
pointer, cursor and claim, the challenge at `rk·x`, the running product. -/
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
  rw [Functions.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl)]
  vc [Functions.word_gen, word_zero, word_one, word_eight]
  simp only [show x * x * x = x ^ 3 by ring]
  rintro ⟨x9, l9, x10, l10, x11, l11, x12, l12, x15, l15, x18, l18, x21, l21, x22, l22, x23, l23,
    x24, l24, x25, l25, x44, hK, hst, l44, lrk, lnc, lncl, x57, lcp, lcp1, -, hn, -⟩
  rw [round4_eval] at lncl
  refine ⟨⟨x9, x10, _, _, _, l9, l10, ?_, lnc, lncl, lrk, x57, lcp, lcp1⟩, hn⟩
  simp (disch := simp) only [MeaningSumcheckRound4, ofWords_absorbAll_squeeze]
  refine ⟨x11, x12, x15, x18, l11, fun k hk ↦ ?_, [x21, x22, x23, x24, x25],
    capAt_iff.mpr ⟨_, _, _, _, _, rfl, l21, l22, l23, l24, l25⟩, x44, stateAt_iff.mpr ⟨hK, hst⟩, l44, rfl⟩
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · exact l12
  · exact l15
  · exact l18

end
end LeanVM.Guest.Functions.Tables
