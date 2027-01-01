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
(`MeaningSumcheckRound4`), whose pointer, cursor and claim go to the next record; its challenge `r_j` is stored at
`rk[x]`, and `cprod[x·g] = cprod[x]·r_j`. `l10_step`: an iteration's facts (`L10B`) and the next iteration's call.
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

set_option guest.valFn "verify_tables_loop0"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `verify_tables_loop0`'s atoms, `sumcheck_round4` inlined on the record `rounds·x^3` (value `7`):
the record's cursor (`8`), claim (`9`) and pointer (`10`), the three words read and packed (`fsNextT`),
the pointer's five state cells (`stLoadT`), the padding run, the permutation, its challenge
(`challengeT`), its address stored as the next record's pointer. -/
def l10Atoms : List Stmt :=
  [.atom (.mul (.n v% "x3~0") (.n v% "xk") (.n v% "xk")), .atom (.mul (.n v% "x3") (.n v% "x3~0") (.n v% "xk")),
    .atom (.mul (.n v% "rec") (.n v% "zc_rounds") (.n v% "x3")),
    .atom (.load (.n v% "cursor") (.n v% "rec") 1), .atom (.load (.n v% "claim") (.n v% "rec") 2),
    .atom (.load (.n v% "fs0") (.n v% "rec") 0)] ⧺
  fsNextT (.n v% "cursor") 0 v% "c0" ⧺ fsNextT (.n v% "cursor") 1 v% "c2" ⧺ fsNextT (.n v% "cursor") 2 v% "c3" ⧺
  stLoadT (.n v% "fs0") v% "cap" ⧺ padRunT v% "pad[0]" ⧺
  [permA (rateIns 3 [.n v% "c0_cell[0]", .n v% "c0_cell[1]", .n v% "c2_cell[0]", .n v% "c2_cell[1]",
      .n v% "c3_cell[0]", .n v% "c3_cell[1]"] 44 ++ vRun v% "cap" 4) (vRun v% "run" 12)] ⧺
  challengeT (.n v% "run") (.n v% "run[1]") v% "r~0" ⧺
  [addrT v% "run_addr" (vRun v% "run" 12), .atom (.load (.n v% "run_addr") (.n v% "rec") 3),
    .atom (.const (.n v% "r_neg~0") (word 1 0)), .atom (.add (.n v% "r_neg") (.n v% "r_neg~0") (.n v% "r")),
    .atom (.mul (.n v% "next~0") (.n v% "r_neg") (.n v% "c3")),
    .atom (.add (.n v% "next~1") (.n v% "c2") (.n v% "next~0")),
    .atom (.mul (.n v% "next~2") (.n v% "r_neg") (.n v% "next~1")),
    .atom (.add (.n v% "next~3") (.n v% "claim") (.n v% "next~2")),
    .atom (.mul (.n v% "next~4") (.n v% "r") (.n v% "next~3")),
    .atom (.add (.n v% "next") (.n v% "c0") (.n v% "next~4")),
    .atom (.mul (.n v% "rk_at") (.n v% "zc_rk") (.n v% "xk")), .atom (.load (.n v% "r") (.n v% "rk_at") 0),
    .atom (.const (.n v% "next_cursor~0") (word 8 0)), .atom (.mul (.n v% "next_cursor") (.n v% "cursor")
        (.n v% "next_cursor~0")),
    .atom (.load (.n v% "next_cursor") (.n v% "rec") 4), .atom (.load (.n v% "next") (.n v% "rec") 5),
    .atom (.mul (.n v% "cprod_at") (.n v% "zc_cprod") (.n v% "xk")),
    .atom (.load (.n v% "cprod") (.n v% "cprod_at") 0), .atom (.mul (.n v% "next_cprod") (.n v% "cprod") (.n v% "r")),
    .atom (.mul (.n v% "cprod_at@2") (.n v% "zc_cprod") (.n v% "xk")),
    .atom (.load (.n v% "next_cprod") (.n v% "cprod_at@2") 1),
    .atom (.const (.n v% "more~0") (word 2 0)), .atom (.mul (.n v% "more~1") (.n v% "xk") (.n v% "more~0")),
    .atom (.add (.n v% "more") (.n v% "more~1") (.n v% "bound")),
    .atom (.const (.n v% "next_x~0") (word 2 0)), .atom (.mul (.n v% "next_x") (.n v% "xk") (.n v% "next_x~0"))]

/-- `verify_tables_loop0`'s body: its atoms, the next iteration, the return. -/
def l10Body : List Stmt :=
  l10Atoms ⧺ [.callIf (.n v% "more") fn_idx% «verify_tables_loop0»
      [.n v% "next_x", .n v% "bound", .n v% "zc_rounds", .n v% "zc_rk", .n v% "zc_cprod"], .ret []]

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
    [σ (.n v% "xk"), σ (.n v% "bound"), σ (.n v% "zc_rounds"), σ (.n v% "zc_rk"),
      σ (.n v% "zc_cprod")] from rfl] at hpar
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
  have hl : ∀ i (hi : i < 13), (σ ((rateIns 3 [.n v% "c0_cell[0]", .n v% "c0_cell[1]", .n v% "c2_cell[0]",
      .n v% "c2_cell[1]", .n v% "c3_cell[0]", .n v% "c3_cell[1]"] 44 ++
      vRun v% "cap" 4)[i]'(by simp [rateIns]; omega))).limb 2 = 0 := fun i hi ↦ hlimb ⟨i, hi⟩
  have z17 := hl 0 (by omega)
  have z26 := hl 2 (by omega)
  have z35 := hl 4 (by omega)
  simp only [rateIns, List.cons_append, List.nil_append, List.take, vRun, List.getElem_cons_zero,
    List.getElem_cons_succ] at z17 z26 z35
  have c0 := fsPackT_cells p0 z17
  have c1 := fsPackT_cells p1 z26
  have c2 := fsPackT_cells p2 z35
  set ws : List E := [σ (.n v% "cap"), σ (.n 39), σ (.n 40), σ (.n 41), σ (.n 42)] with hws
  have hrate : (rateIns 3 [.n v% "c0_cell[0]", .n v% "c0_cell[1]", .n v% "c2_cell[0]", .n v% "c2_cell[1]",
      .n v% "c3_cell[0]", .n v% "c3_cell[1]"] 44 ++ vRun v% "cap" 4).map σ =
      rateOf [(σ (.n v% "c0"), dsObserve), (σ (.n v% "c2"), dsObserve), (σ (.n v% "c3"), dsObserve)] ++ ws := by
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) (rateIns_words (ps := [(σ (.n v% "c0"), dsObserve), (σ (.n v% "c2"), dsObserve),
      (σ (.n v% "c3"), dsObserve)]) (by simp) hpad.2.1 ?_) rfl
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      ← c0, ← c1, ← c2]
    rfl
  have hrun := permA_loaded (by simp) hrate (fun c ↦ hout c)
  have hcap : CapAt rd (σ (.n v% "fs0")) ws := by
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
  have hsq : ((Fs.ofWords ws).absorbAll [σ (.n v% "c0"), σ (.n v% "c2"), σ (.n v% "c3")] dsObserve).squeeze =
      (challengeOf (⟨ofCap ws, [(σ (.n v% "c0"), dsObserve), (σ (.n v% "c2"), dsObserve),
        (σ (.n v% "c3"), dsObserve)]⟩ : Fs).perm, ⟨(⟨ofCap ws, [(σ (.n v% "c0"), dsObserve),
        (σ (.n v% "c2"), dsObserve), (σ (.n v% "c3"), dsObserve)]⟩ : Fs).perm, []⟩) := by
    rw [Fs.ofWords, absorbAll_short _ _ _ (by simp)]
    rfl
  have hch := runOf_challenge hrun hc
  have hch63 : σ (.n v% "r") = challengeOf (⟨ofCap ws, [(σ (.n v% "c0"), dsObserve), (σ (.n v% "c2"), dsObserve),
      (σ (.n v% "c3"), dsObserve)]⟩ : Fs).perm := hch
  have hstate := addrT_stateAt (by simp) ha hrun
  rw [e0] at m5 m6
  rw [e2] at m7
  rw [m6, m5, show x * x * x = x ^ 3 by ring] at m7
  rw [m7] at l8 l9 l10 hrec lncl lnc
  refine ⟨⟨σ (.n v% "cursor"), σ (.n v% "claim"), σ (.n v% "next_cursor"), σ (.n v% "next"), σ (.n v% "r"), l8, l9, ?_,
      ?_, lncl, ?_,
    σ (.n v% "cprod"), ?_, ?_⟩, fun hne ↦ ?_⟩
  · simp only [MeaningSumcheckRound4]
    refine ⟨σ (.n v% "fs0"), σ (.n v% "c0"), σ (.n v% "c2"), σ (.n v% "c3"), l10, fun k hk ↦ ?_, ws, hcap, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact f0
      · exact f1
      · exact f2
    · rw [hsq]
      refine ⟨σ (.n v% "run_addr"), hstate, hrec, ?_⟩
      have h72 : σ (.n v% "next") = σ (.n v% "c0") + σ (.n v% "r") * (σ (.n v% "claim") + (1 + σ (.n v% "r")) *
          (σ (.n v% "c2") + (1 + σ (.n v% "r")) * σ (.n v% "c3"))) := by
        rw [a72, m71, a70, m69, a68, m67, a66, c65, word_one]
      rw [m75, c74, word_eight, h72, round4_eval, hch63]
  · exact lnc
  · rw [m73, e3, e0] at lrk; exact lrk
  · rw [m76, e4, e0] at lcp; exact lcp
  · rw [m79, e4, e0, m78] at lcp1; exact lcp1
  · have e82 : σ (.n v% "more") = x * gen + N := by rw [a82, m81, c80, e0, e1, B1.word_gen]
    have e84 : σ (.n v% "next_x") = x * gen := by rw [m84, c83, e0, B1.word_gen]
    have := hcall (by rw [e82]; exact hne)
    simpa only [List.map_cons, List.map_nil, e84, e1, e2, e3, e4] using this

end
end LeanVM.Guest.B1.Tables
