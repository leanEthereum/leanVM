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

`verify_tables_loop0(x, g^n, rounds, rk, cprod)` at `x = g^j`: the record `rounds·x^3`
(sponge pointer `0`, cursor `1`, claim `2`) runs the inlined `sumcheck_round4`
(`MeaningSumcheckRound4`), whose pointer, cursor and claim go to the next record; its challenge `r_j` is stored at `rk[x]`, and
`cprod[x·g] = cprod[x]·r_j`. `l10_step`: an iteration's facts (`L10B`) and the next iteration's
call.
-/

/-!
# `sumcheck_round4`

`sumcheck_round4` is inlined into its caller: the record's pointer, cursor and claim loaded, the
three stream words read and packed, the pointer's five state cells loaded, the permutation, its
challenge (`challenge_from_state`), its address stored as the next record's pointer, and the fold,
in the guest's Horner form (`round4_eval`).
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

/-- `verify_tables_loop0`'s atoms, `sumcheck_round4` inlined on the record `rounds·x^3` (value `7`):
the record's cursor (`8`), claim (`9`) and pointer (`10`), the three words read and packed (`fsNextT`),
the pointer's five state cells (`stLoadT`), the third word's tail run, the padding run, the
permutation, its challenge (`challengeT`), its address stored as the next record's pointer. -/
def l10Atoms : List Stmt :=
  [.atom (.mul (.n 5) (.n 0) (.n 0)), .atom (.mul (.n 6) (.n 5) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .atom (.load (.n 8) (.n 7) 1), .atom (.load (.n 9) (.n 7) 2), .atom (.load (.n 10) (.n 7) 0)] ⧺
  fsNextT (.n 8) 0 11 ⧺ fsNextT (.n 8) 1 20 ⧺ fsNextT (.n 8) 2 29 ⧺
  stLoadT (.n 10) 38 ⧺ tail3T (.n 35) (.n 37) 43 ⧺ padRunT 47 ⧺
  [permA (rateIns 3 [.n 17, .n 19, .n 26, .n 28, .n 35, .n 37] 43 ++ vRun 38 5) (vRun 52 13) 48] ⧺
  challengeT (.n 52) (.n 53) 65 ⧺
  [addrT 68 (vRun 52 13), .atom (.load (.n 68) (.n 7) 3),
    .atom (.const (.n 69) (word 1 0)), .atom (.add (.n 70) (.n 69) (.n 67)), .atom (.mul (.n 71) (.n 70) (.n 29)),
    .atom (.add (.n 72) (.n 20) (.n 71)), .atom (.mul (.n 73) (.n 70) (.n 72)), .atom (.add (.n 74) (.n 9) (.n 73)),
    .atom (.mul (.n 75) (.n 67) (.n 74)), .atom (.add (.n 76) (.n 11) (.n 75)),
    .atom (.mul (.n 77) (.n 3) (.n 0)), .atom (.load (.n 67) (.n 77) 0),
    .atom (.const (.n 78) (word 8 0)), .atom (.mul (.n 79) (.n 8) (.n 78)),
    .atom (.load (.n 79) (.n 7) 4), .atom (.load (.n 76) (.n 7) 5),
    .atom (.mul (.n 80) (.n 4) (.n 0)), .atom (.load (.n 81) (.n 80) 0), .atom (.mul (.n 82) (.n 81) (.n 67)),
    .atom (.mul (.n 83) (.n 4) (.n 0)), .atom (.load (.n 82) (.n 83) 1),
    .atom (.const (.n 84) (word 2 0)), .atom (.mul (.n 85) (.n 0) (.n 84)), .atom (.add (.n 86) (.n 85) (.n 1)),
    .atom (.const (.n 87) (word 2 0)), .atom (.mul (.n 88) (.n 0) (.n 87))]

/-- `verify_tables_loop0`'s body: its atoms, the next iteration, the return. -/
def l10Body : List Stmt :=
  l10Atoms ⧺ [.callIf (.n 86) fn_idx% «verify_tables_loop0» [.n 88, .n 1, .n 2, .n 3, .n 4], .ret []]

theorem l10_atomsB : l10Atoms.all (fun s ↦ match s with | .atom _ => true | _ => false) = true := by
  decide +kernel

theorem l10_atoms : AllAtoms l10Atoms := fun s hs ↦ by
  have := List.all_eq_true.mp l10_atomsB s hs
  cases s <;> simp_all

noncomputable def l10Check : Bool :=
  fnIs coreProgram (fn_idx% «verify_tables_loop0») ((List.range 5).map V.n)
    l10Body

theorem l10Check_eq : l10Check = true := by decide +kernel

theorem l10Found : ∃ fn : Fn, coreProgram.find? fn_idx% «verify_tables_loop0» = some fn ∧
    fn.params = (List.range 5).map V.n ∧ fn.body = l10Body := by
  exact fnIs_sound l10Check_eq

/-- What an iteration at `x` gives: the round on the record `rounds·x^3`, the next record's
pointer, cursor and claim, the challenge at `rk·x`, the running product. -/
def L10B (rd : Reader) (rounds rkb cprod x : E) : Prop :=
  ∃ cur claim ncur nclaim rk : E, LoadHolds rd (rounds * x ^ 3) 1 cur ∧
    LoadHolds rd (rounds * x ^ 3) 2 claim ∧
    MeaningSumcheckRound4 rd [rounds * x ^ 3, cur, claim] [ncur, nclaim, rk] ∧
    LoadHolds rd (rounds * x ^ 3) 4 ncur ∧ LoadHolds rd (rounds * x ^ 3) 5 nclaim ∧
    LoadHolds rd (rkb * x) 0 rk ∧
    ∃ cp, LoadHolds rd (cprod * x) 0 cp ∧ LoadHolds rd (cprod * x) 1 (cp * rk)

/-- **An iteration of `verify_tables_loop0`.** -/
theorem l10_step {rd : Reader} {N rounds rkb cprod : E} (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «verify_tables_loop0» (x :: [N, rounds, rkb,
        cprod]) []) :
    L10B rd rounds rkb cprod x ∧
      (x * gen + N ≠ 0 →
        coreProgram.relN rd d fn_idx% «verify_tables_loop0» (x * gen :: [N, rounds, rkb,
            cprod]) []) := by
  revert h
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl)]
  vc [B1.word_gen, word_zero, word_one, word_eight]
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
end LeanVM.Guest.B1.Tables
