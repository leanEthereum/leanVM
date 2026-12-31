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
public import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.Common.Run
public import LeanVM.Guest.B1.Sumcheck.MeaningP
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Tables.Perms
public import LeanVM.Guest.CoreData
import LeanVM.Core.Vc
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `verify_tables_loop0`'s atoms, `sumcheck_round4` inlined on the record `rounds·x^3` (value `7`):
the record's cursor (`8`), claim (`9`) and pointer (`10`), the three words read and packed (`fsNextT`),
the pointer's five state cells (`stLoadT`), the padding run, the permutation, its challenge
(`challengeT`), its address stored as the next record's pointer. -/
def l10Atoms : List Stmt :=
  [.atom (.mul (.n 5) (.n 0) (.n 0)), .atom (.mul (.n 6) (.n 5) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .atom (.load (.n 8) (.n 7) 1), .atom (.load (.n 9) (.n 7) 2), .atom (.load (.n 10) (.n 7) 0)] ⧺
  fsNextT (.n 8) 0 11 ⧺ fsNextT (.n 8) 1 20 ⧺ fsNextT (.n 8) 2 29 ⧺
  stLoadT (.n 10) 38 ⧺ padRunT 43 ⧺
  [permA (rateIns 3 [.n 17, .n 19, .n 26, .n 28, .n 35, .n 37] 44 ++ vRun 38 5) (vRun 48 13)] ⧺
  challengeT (.n 48) (.n 49) 61 ⧺
  [addrT 64 (vRun 48 13), .atom (.load (.n 64) (.n 7) 3),
    .atom (.const (.n 65) (word 1 0)), .atom (.add (.n 66) (.n 65) (.n 63)), .atom (.mul (.n 67) (.n 66) (.n 29)),
    .atom (.add (.n 68) (.n 20) (.n 67)), .atom (.mul (.n 69) (.n 66) (.n 68)), .atom (.add (.n 70) (.n 9) (.n 69)),
    .atom (.mul (.n 71) (.n 63) (.n 70)), .atom (.add (.n 72) (.n 11) (.n 71)),
    .atom (.mul (.n 73) (.n 3) (.n 0)), .atom (.load (.n 63) (.n 73) 0),
    .atom (.const (.n 74) (word 8 0)), .atom (.mul (.n 75) (.n 8) (.n 74)),
    .atom (.load (.n 75) (.n 7) 4), .atom (.load (.n 72) (.n 7) 5),
    .atom (.mul (.n 76) (.n 4) (.n 0)), .atom (.load (.n 77) (.n 76) 0), .atom (.mul (.n 78) (.n 77) (.n 63)),
    .atom (.mul (.n 79) (.n 4) (.n 0)), .atom (.load (.n 78) (.n 79) 1),
    .atom (.const (.n 80) (word 2 0)), .atom (.mul (.n 81) (.n 0) (.n 80)), .atom (.add (.n 82) (.n 81) (.n 1)),
    .atom (.const (.n 83) (word 2 0)), .atom (.mul (.n 84) (.n 0) (.n 83))]

/-- `verify_tables_loop0`'s body: its atoms, the next iteration, the return. -/
def l10Body : List Stmt :=
  l10Atoms ⧺ [.callIf (.n 82) fn_idx% «verify_tables_loop0» [.n 84, .n 1, .n 2, .n 3, .n 4], .ret []]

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

/-- **An iteration of `verify_tables_loop0`**, from its body's templates. -/
theorem l10_step {rd : Reader} {N rounds rkb cprod : E} (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «verify_tables_loop0» (x :: [N, rounds, rkb,
        cprod]) []) :
    L10B rd rounds rkb cprod x ∧
      (x * gen + N ≠ 0 →
        coreProgram.relN rd d fn_idx% «verify_tables_loop0» (x * gen :: [N, rounds, rkb,
            cprod]) []) := by
  obtain ⟨fn, hf, hp, hb⟩ := l10Found
  obtain ⟨σ, hpar, hbody⟩ := (B1.relN_succ_iff hf d _ _).mp h
  rw [hp, show ((List.range 5).map V.n).map σ =
    [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] from rfl] at hpar
  simp only [List.cons.injEq, and_true] at hpar
  obtain ⟨e0, e1, e2, e3, e4⟩ := hpar
  rw [hb, l10Body, l10Atoms] at hbody
  simp only [holdsList_append, holds_fsNextT, holds_stLoadT, holds_padRunT,
    holds_challengeT, Stmt.HoldsList, Stmt.Holds, permA, addrT] at hbody
  obtain ⟨m5, m6, m7, l8, l9, l10, ⟨f0, p0⟩, ⟨f1, p1⟩, ⟨f2, p2⟩, hst, hpad, hk, hc, ha, hrec,
    c65, a66, m67, a68, m69, a70, m71, a72, m73, lrk, c74, m75, lnc, lncl, m76, lcp, m78, m79, lcp1,
    c80, m81, a82, c83, m84, -, hcall, -⟩ := hbody
  simp only [Atom.Holds] at m5 m6 m7 l8 l9 l10 hrec c65 a66 m67 a68 m69 a70 m71 a72 m73 lrk c74 m75
  simp only [Atom.Holds] at lnc lncl m76 lcp m78 m79 lcp1 c80 m81 a82 c83 m84
  -- the permutation: its words are `KECCAK` cells, its output the next state
  rw [holds_keccak_fs (by simp [rateIns]) (by simp)] at hk
  obtain ⟨⟨hlimb, h8⟩, hout⟩ := hk
  have hl : ∀ i (hi : i < 13), (σ ((rateIns 3 [.n 17, .n 19, .n 26, .n 28, .n 35, .n 37] 44 ++
      vRun 38 5)[i]'(by simp [rateIns]; omega))).limb 2 = 0 := fun i hi ↦ hlimb ⟨i, hi⟩
  have z17 := hl 0 (by omega)
  have z26 := hl 2 (by omega)
  have z35 := hl 4 (by omega)
  simp only [rateIns, List.cons_append, List.nil_append, List.take, vRun, List.getElem_cons_zero,
    List.getElem_cons_succ] at z17 z26 z35
  have c0 := fsPackT_cells p0 z17
  have c1 := fsPackT_cells p1 z26
  have c2 := fsPackT_cells p2 z35
  set ws : List E := [σ (.n 38), σ (.n 39), σ (.n 40), σ (.n 41), σ (.n 42)] with hws
  have hrate : (rateIns 3 [.n 17, .n 19, .n 26, .n 28, .n 35, .n 37] 44 ++ vRun 38 5).map σ =
      rateOf [(σ (.n 11), dsObserve), (σ (.n 20), dsObserve), (σ (.n 29), dsObserve)] ++ ws := by
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) (rateIns_words (ps := [(σ (.n 11), dsObserve), (σ (.n 20), dsObserve),
      (σ (.n 29), dsObserve)]) (by simp) hpad.2.1 ?_) rfl
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      ← c0, ← c1, ← c2]
    rfl
  have hrun := permA_loaded (by simp) hrate (fun c ↦ hout c)
  have hcap : CapAt rd (σ (.n 10)) ws := by
    have hw : ∀ j < 5, (σ (.n (38 + j))).limb 2 = 0 := fun j hj ↦ by
      interval_cases j
      · exact hl 8 (by omega)
      · exact hl 9 (by omega)
      · exact hl 10 (by omega)
      · exact hl 11 (by omega)
      · exact hl 12 (by omega)
    refine capAt_iff.mpr ⟨_, _, _, _, _, rfl, hst 0 (by omega), hst 1 (by omega), hst 2 (by omega),
      hst 3 (by omega), hst 4 (by omega), hw 0 (by omega), hw 1 (by omega), hw 2 (by omega),
      hw 3 (by omega), hw 4 (by omega), h8⟩
  have hsq : ((Fs.ofWords ws).absorbAll [σ (.n 11), σ (.n 20), σ (.n 29)] dsObserve).squeeze =
      (challengeOf (⟨ofCap ws, [(σ (.n 11), dsObserve), (σ (.n 20), dsObserve),
        (σ (.n 29), dsObserve)]⟩ : Fs).perm, ⟨(⟨ofCap ws, [(σ (.n 11), dsObserve),
        (σ (.n 20), dsObserve), (σ (.n 29), dsObserve)]⟩ : Fs).perm, []⟩) := by
    rw [Fs.ofWords, absorbAll_short _ _ _ (by simp)]
    rfl
  have hch := runOf_challenge hrun hc
  have hch63 : σ (.n 63) = challengeOf (⟨ofCap ws, [(σ (.n 11), dsObserve), (σ (.n 20), dsObserve),
      (σ (.n 29), dsObserve)]⟩ : Fs).perm := hch
  have hstate := addrT_stateAt (by simp) ha hrun
  rw [e0] at m5 m6
  rw [e2] at m7
  rw [m6, m5, show x * x * x = x ^ 3 by ring] at m7
  rw [m7] at l8 l9 l10 hrec lncl lnc
  refine ⟨⟨σ (.n 8), σ (.n 9), σ (.n 75), σ (.n 72), σ (.n 63), l8, l9, ?_, ?_, lncl, ?_,
    σ (.n 77), ?_, ?_⟩, fun hne ↦ ?_⟩
  · simp only [MeaningSumcheckRound4]
    refine ⟨σ (.n 10), σ (.n 11), σ (.n 20), σ (.n 29), l10, fun k hk ↦ ?_, ws, hcap, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact f0
      · exact f1
      · exact f2
    · rw [hsq]
      refine ⟨σ (.n 64), hstate, hrec, ?_⟩
      have h72 : σ (.n 72) = σ (.n 11) + σ (.n 63) * (σ (.n 9) + (1 + σ (.n 63)) *
          (σ (.n 20) + (1 + σ (.n 63)) * σ (.n 29))) := by
        rw [a72, m71, a70, m69, a68, m67, a66, c65, word_one]
      rw [m75, c74, word_eight, h72, round4_eval, hch63]
  · exact lnc
  · rw [m73, e3, e0] at lrk; exact lrk
  · rw [m76, e4, e0] at lcp; exact lcp
  · rw [m79, e4, e0, m78] at lcp1; exact lcp1
  · have e82 : σ (.n 82) = x * gen + N := by rw [a82, m81, c80, e0, e1, B1.word_gen]
    have e84 : σ (.n 84) = x * gen := by rw [m84, c83, e0, B1.word_gen]
    have := hcall (by rw [e82]; exact hne)
    simpa only [List.map_cons, List.map_nil, e84, e1, e2, e3, e4] using this

end
end LeanVM.Guest.B1.Tables
