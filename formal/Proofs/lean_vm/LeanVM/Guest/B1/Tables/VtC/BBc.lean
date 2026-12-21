/-
  LeanVM.Guest.B1.Tables.VtC.BBc

  `verify_tables`' bytecode share on the honest valuation: the slot sumcheck's permutations, the
  `frameAddr` of the second one's run, its three `plain_round` calls and their challenges'
  stores into `bc_point`, the value read through the returned cursor, the weights' fold and the
  closing check.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.BGlueGen
public import LeanVM.Guest.B1.Fs.PlainRoundP
import LeanVM.Guest.B1.Fs.PlainRound
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Protocol.EndToEnd.Complete.BusShare

/-!
# The bytecode share, honestly

Statements `1660 ..< 1792` (`vtB_glue_1660`, `vtB_glue_1694`): the share's words read and their top
limbs checked, the second permutation and its challenge, the `frameAddr` of its run, three
`plain_round` calls on it, each challenge stored into `bc_point`, the value read through the last
returned cursor, then the fold of the sixteen weights at `fp_w` at the slot point `vtBcPt` and the
check against the last claim.

`vtB_bcFold`: the fold is `dot (eqKernel point) weights` times the value
(`multilinearEval_eq_dot`). `vtB_bc`: the slice holds when the memory holds the capacity cells, the
run, the slot point and the weights, the calls' returns are their meaning, and the last claim is the
accepted one.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Complete (multilinearEval_eq_dot)

@[expose] public section

/-- The slot point: the first challenge, then the three tail rounds'. -/
def vtBcPt (σ : Val) : List E :=
  [σ (.n (val% «verify_tables» "challenge@1")), σ (.n (val% «verify_tables» "bc_r@1")),
  σ (.n (val% «verify_tables» "bc_r@2")), σ (.n (val% «verify_tables» "bc_r@3"))]

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}

local notation "σv" => vtσ rd wo args

/-- A list of length `16` is its sixteen entries. -/
theorem vtB_list16 (w : List E) (hw : w.length = 16) :
    w = (List.range 16).map fun i ↦ w.getD i 0 := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem vt_addAt (hl : args.length = 17) (n : ℕ) {d x y : V}
    (heq : stmtsEqb [.atom (.add d x y)] ((vtAt n).take 1) = true) : σv d = σv x + σv y :=
  vt_goodAt (rd := rd) (w := wo) hl n _ heq

/-- **A Fiat-Shamir permutation's outputs are `KECCAK` cells** on the honest valuation once its
inputs are and its value slots are zero: the evaluator computes them from the state. -/
theorem vtB_keccakOut (hl : args.length = 17) {ins outs : List V} {z : ℕ} (n : ℕ)
    (heq : stmtsEqb [.atom (.keccak (ins ++ zeroSlots z) outs fsFlags)] ((vtAt n).take 1) = true)
    (hi : ins.length = 13) (hz : σv (.n z) = 0 ∧ σv (.n (z + 1)) = 0)
    (htop : ∀ v ∈ ins, (σv v).limb 2 = 0) : ∀ v ∈ outs, (σv v).limb 2 = 0 := by
  have hg : Good rd vtSL wo σv (.keccak (ins ++ zeroSlots z) outs fsFlags) :=
    vt_goodAt (rd := rd) (w := wo) hl n _ heq
  have hn : ((ins ++ zeroSlots z).map σv).length = 17 := by simp [hi, zeroSlots]
  have hz' : ∀ k : Fin 4, ((ins ++ zeroSlots z).map σv).getD (13 + k.val) 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_right (by omega)]
    match k with
    | 0 => simpa [hi, zeroSlots] using hz.1
    | 1 => simpa [hi, zeroSlots] using hz.2
    | 2 => simpa [hi, zeroSlots] using hz.1
    | 3 => simpa [hi, zeroSlots] using hz.2
  have ht : ∀ k : Fin 13, (((ins ++ zeroSlots z).map σv).getD k.val 0).limb 2 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_left (by omega)]
    exact htop _ (List.getElem_mem _)
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots z).map σv)
    (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots z).map σv)) false))).mpr
    ⟨ht, hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  obtain ⟨-, -, hj⟩ := hg
  intro v hv
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hv
  rw [hj j hj']
  simp only [kecOut, hin, Option.elim]
  split
  · simp [cellsOfState]
  · rfl

set_option maxRecDepth 10000 in
/-- **The weights' fold** at the slot point, times the value: `dot (eqKernel point) weights · x`. -/
theorem vtB_bcFold (hl : args.length = 17) (hpt : ReadsAt rd (σv (.n (val% «verify_tables» "bc_point"))) (vtBcPt σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n (val% «verify_tables» "fp_w"))) weights) :
    σv (.n (val% «verify_tables» "s43#0")) = dot (eqKernel (vtBcPt σv)) weights * σv (.n
    (val% «verify_tables» "x@9")) := by
  have hw : ∀ i (hi : i < 16),
      LoadHolds rd (σv (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have e1647 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "r0") (d := .n (val% «verify_tables» "r0")) (p := .n
      (val% «verify_tables» "bc_point")) (off := 0)
    (by decide +kernel) (by decide +kernel) (hpt 0 (by simp [vtBcPt]))).1
  have e1648 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@1") (d := .n (val% «verify_tables» "w_lo@1")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 0)
    (by decide +kernel) (by decide +kernel) (hw 0 (by norm_num))).1
  have e1649 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u0.s1#0") (d := .n (val% «verify_tables» "s41.u0.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 1)
    (by decide +kernel) (by decide +kernel) (hw 1 (by norm_num))).1
  have e1650 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u0.s1#1") (d := .n (val% «verify_tables» "s41.u0.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@1")) (y := .n (val% «verify_tables» "s41.u0.s1#0")) (by decide +kernel)
  have e1651 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u0.s1#2") (d := (val% «verify_tables» "s41.u0.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u0.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1652 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[0]") (d := .n (val% «verify_tables» "w_fold[0]")) (x := .n
      (val% «verify_tables» "w_lo@1")) (y := .n (val% «verify_tables» "s41.u0.s1#2")) (by decide +kernel)
  have e1653 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@2") (d := .n (val% «verify_tables» "w_lo@2")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 2)
    (by decide +kernel) (by decide +kernel) (hw 2 (by norm_num))).1
  have e1654 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u1.s1#0") (d := .n (val% «verify_tables» "s41.u1.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 3)
    (by decide +kernel) (by decide +kernel) (hw 3 (by norm_num))).1
  have e1655 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u1.s1#1") (d := .n (val% «verify_tables» "s41.u1.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@2")) (y := .n (val% «verify_tables» "s41.u1.s1#0")) (by decide +kernel)
  have e1656 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u1.s1#2") (d := (val% «verify_tables» "s41.u1.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u1.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1657 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[1]") (d := .n (val% «verify_tables» "w_fold[1]")) (x := .n
      (val% «verify_tables» "w_lo@2")) (y := .n (val% «verify_tables» "s41.u1.s1#2")) (by decide +kernel)
  have e1658 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@3") (d := .n (val% «verify_tables» "w_lo@3")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 4)
    (by decide +kernel) (by decide +kernel) (hw 4 (by norm_num))).1
  have e1659 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u2.s1#0") (d := .n (val% «verify_tables» "s41.u2.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 5)
    (by decide +kernel) (by decide +kernel) (hw 5 (by norm_num))).1
  have e1660 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u2.s1#1") (d := .n (val% «verify_tables» "s41.u2.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@3")) (y := .n (val% «verify_tables» "s41.u2.s1#0")) (by decide +kernel)
  have e1661 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u2.s1#2") (d := (val% «verify_tables» "s41.u2.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u2.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1662 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[2]") (d := .n (val% «verify_tables» "w_fold[2]")) (x := .n
      (val% «verify_tables» "w_lo@3")) (y := .n (val% «verify_tables» "s41.u2.s1#2")) (by decide +kernel)
  have e1663 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@4") (d := .n (val% «verify_tables» "w_lo@4")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 6)
    (by decide +kernel) (by decide +kernel) (hw 6 (by norm_num))).1
  have e1664 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u3.s1#0") (d := .n (val% «verify_tables» "s41.u3.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 7)
    (by decide +kernel) (by decide +kernel) (hw 7 (by norm_num))).1
  have e1665 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u3.s1#1") (d := .n (val% «verify_tables» "s41.u3.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@4")) (y := .n (val% «verify_tables» "s41.u3.s1#0")) (by decide +kernel)
  have e1666 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u3.s1#2") (d := (val% «verify_tables» "s41.u3.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u3.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1667 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[3]") (d := .n (val% «verify_tables» "w_fold[3]")) (x := .n
      (val% «verify_tables» "w_lo@4")) (y := .n (val% «verify_tables» "s41.u3.s1#2")) (by decide +kernel)
  have e1668 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@5") (d := .n (val% «verify_tables» "w_lo@5")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 8)
    (by decide +kernel) (by decide +kernel) (hw 8 (by norm_num))).1
  have e1669 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u4.s1#0") (d := .n (val% «verify_tables» "s41.u4.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 9)
    (by decide +kernel) (by decide +kernel) (hw 9 (by norm_num))).1
  have e1670 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u4.s1#1") (d := .n (val% «verify_tables» "s41.u4.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@5")) (y := .n (val% «verify_tables» "s41.u4.s1#0")) (by decide +kernel)
  have e1671 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u4.s1#2") (d := (val% «verify_tables» "s41.u4.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u4.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1672 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[4]") (d := .n (val% «verify_tables» "w_fold[4]")) (x := .n
      (val% «verify_tables» "w_lo@5")) (y := .n (val% «verify_tables» "s41.u4.s1#2")) (by decide +kernel)
  have e1673 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@6") (d := .n (val% «verify_tables» "w_lo@6")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 10)
    (by decide +kernel) (by decide +kernel) (hw 10 (by norm_num))).1
  have e1674 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u5.s1#0") (d := .n (val% «verify_tables» "s41.u5.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 11)
    (by decide +kernel) (by decide +kernel) (hw 11 (by norm_num))).1
  have e1675 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u5.s1#1") (d := .n (val% «verify_tables» "s41.u5.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@6")) (y := .n (val% «verify_tables» "s41.u5.s1#0")) (by decide +kernel)
  have e1676 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u5.s1#2") (d := (val% «verify_tables» "s41.u5.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u5.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1677 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[5]") (d := .n (val% «verify_tables» "w_fold[5]")) (x := .n
      (val% «verify_tables» "w_lo@6")) (y := .n (val% «verify_tables» "s41.u5.s1#2")) (by decide +kernel)
  have e1678 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@7") (d := .n (val% «verify_tables» "w_lo@7")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 12)
    (by decide +kernel) (by decide +kernel) (hw 12 (by norm_num))).1
  have e1679 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u6.s1#0") (d := .n (val% «verify_tables» "s41.u6.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 13)
    (by decide +kernel) (by decide +kernel) (hw 13 (by norm_num))).1
  have e1680 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u6.s1#1") (d := .n (val% «verify_tables» "s41.u6.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@7")) (y := .n (val% «verify_tables» "s41.u6.s1#0")) (by decide +kernel)
  have e1681 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u6.s1#2") (d := (val% «verify_tables» "s41.u6.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u6.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1682 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[6]") (d := .n (val% «verify_tables» "w_fold[6]")) (x := .n
      (val% «verify_tables» "w_lo@7")) (y := .n (val% «verify_tables» "s41.u6.s1#2")) (by decide +kernel)
  have e1683 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "w_lo@8") (d := .n (val% «verify_tables» "w_lo@8")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 14)
    (by decide +kernel) (by decide +kernel) (hw 14 (by norm_num))).1
  have e1684 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u7.s1#0") (d := .n (val% «verify_tables» "s41.u7.s1#0")) (p := .n
      (val% «verify_tables» "fp_w")) (off := 15)
    (by decide +kernel) (by decide +kernel) (hw 15 (by norm_num))).1
  have e1685 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s41.u7.s1#1") (d := .n (val% «verify_tables» "s41.u7.s1#1")) (x := .n
      (val% «verify_tables» "w_lo@8")) (y := .n (val% «verify_tables» "s41.u7.s1#0")) (by decide +kernel)
  have e1686 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s41.u7.s1#2") (d := (val% «verify_tables» "s41.u7.s1#2")) (x := (val% «verify_tables» "r0")) (y := (val% «verify_tables» "s41.u7.s1#1")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1687 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[7]") (d := .n (val% «verify_tables» "w_fold[7]")) (x := .n
      (val% «verify_tables» "w_lo@8")) (y := .n (val% «verify_tables» "s41.u7.s1#2")) (by decide +kernel)
  have e1688 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "rj@1") (d := .n (val% «verify_tables» "rj@1")) (p := .n
      (val% «verify_tables» "bc_point")) (off := 1)
    (by decide +kernel) (by decide +kernel) (hpt 1 (by simp [vtBcPt]))).1
  have e1689 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u1.s1.u0.s2#0") (d := .n (val% «verify_tables» "s42.u1.s1.u0.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[0]")) (y := .n (val% «verify_tables» "w_fold[1]")) (by decide +kernel)
  have e1690 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u1.s1.u0.s2#1") (d := (val% «verify_tables» "s42.u1.s1.u0.s2#1")) (x := (val% «verify_tables» "rj@1")) (y := (val% «verify_tables» "s42.u1.s1.u0.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1691 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[8]") (d := .n (val% «verify_tables» "w_fold[8]")) (x := .n
      (val% «verify_tables» "w_fold[0]")) (y := .n (val% «verify_tables» "s42.u1.s1.u0.s2#1")) (by decide +kernel)
  have e1692 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u1.s1.u1.s2#0") (d := .n (val% «verify_tables» "s42.u1.s1.u1.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[2]")) (y := .n (val% «verify_tables» "w_fold[3]")) (by decide +kernel)
  have e1693 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u1.s1.u1.s2#1") (d := (val% «verify_tables» "s42.u1.s1.u1.s2#1")) (x := (val% «verify_tables» "rj@1")) (y := (val% «verify_tables» "s42.u1.s1.u1.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1694 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[9]") (d := .n (val% «verify_tables» "w_fold[9]")) (x := .n
      (val% «verify_tables» "w_fold[2]")) (y := .n (val% «verify_tables» "s42.u1.s1.u1.s2#1")) (by decide +kernel)
  have e1695 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u1.s1.u2.s2#0") (d := .n (val% «verify_tables» "s42.u1.s1.u2.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[4]")) (y := .n (val% «verify_tables» "w_fold[5]")) (by decide +kernel)
  have e1696 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u1.s1.u2.s2#1") (d := (val% «verify_tables» "s42.u1.s1.u2.s2#1")) (x := (val% «verify_tables» "rj@1")) (y := (val% «verify_tables» "s42.u1.s1.u2.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1697 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[10]") (d := .n (val% «verify_tables» "w_fold[10]")) (x := .n
      (val% «verify_tables» "w_fold[4]")) (y := .n (val% «verify_tables» "s42.u1.s1.u2.s2#1")) (by decide +kernel)
  have e1698 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u1.s1.u3.s2#0") (d := .n (val% «verify_tables» "s42.u1.s1.u3.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[6]")) (y := .n (val% «verify_tables» "w_fold[7]")) (by decide +kernel)
  have e1699 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u1.s1.u3.s2#1") (d := (val% «verify_tables» "s42.u1.s1.u3.s2#1")) (x := (val% «verify_tables» "rj@1")) (y := (val% «verify_tables» "s42.u1.s1.u3.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1700 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[11]") (d := .n (val% «verify_tables» "w_fold[11]")) (x := .n
      (val% «verify_tables» "w_fold[6]")) (y := .n (val% «verify_tables» "s42.u1.s1.u3.s2#1")) (by decide +kernel)
  have e1701 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "rj@2") (d := .n (val% «verify_tables» "rj@2")) (p := .n
      (val% «verify_tables» "bc_point")) (off := 2)
    (by decide +kernel) (by decide +kernel) (hpt 2 (by simp [vtBcPt]))).1
  have e1702 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u2.s1.u0.s2#0") (d := .n (val% «verify_tables» "s42.u2.s1.u0.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[8]")) (y := .n (val% «verify_tables» "w_fold[9]")) (by decide +kernel)
  have e1703 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u2.s1.u0.s2#1") (d := (val% «verify_tables» "s42.u2.s1.u0.s2#1")) (x := (val% «verify_tables» "rj@2")) (y := (val% «verify_tables» "s42.u2.s1.u0.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1704 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[12]") (d := .n (val% «verify_tables» "w_fold[12]")) (x := .n
      (val% «verify_tables» "w_fold[8]")) (y := .n (val% «verify_tables» "s42.u2.s1.u0.s2#1")) (by decide +kernel)
  have e1705 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u2.s1.u1.s2#0") (d := .n (val% «verify_tables» "s42.u2.s1.u1.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[10]")) (y := .n (val% «verify_tables» "w_fold[11]")) (by decide +kernel)
  have e1706 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u2.s1.u1.s2#1") (d := (val% «verify_tables» "s42.u2.s1.u1.s2#1")) (x := (val% «verify_tables» "rj@2")) (y := (val% «verify_tables» "s42.u2.s1.u1.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1707 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[13]") (d := .n (val% «verify_tables» "w_fold[13]")) (x := .n
      (val% «verify_tables» "w_fold[10]")) (y := .n (val% «verify_tables» "s42.u2.s1.u1.s2#1")) (by decide +kernel)
  have e1708 := (vt_readAt (rd := rd) (w := wo) hl (pos% «verify_tables» "rj@3") (d := .n (val% «verify_tables» "rj@3")) (p := .n
      (val% «verify_tables» "bc_point")) (off := 3)
    (by decide +kernel) (by decide +kernel) (hpt 3 (by simp [vtBcPt]))).1
  have e1709 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "s42.u3.s1.u0.s2#0") (d := .n (val% «verify_tables» "s42.u3.s1.u0.s2#0")) (x := .n
      (val% «verify_tables» "w_fold[12]")) (y := .n (val% «verify_tables» "w_fold[13]")) (by decide +kernel)
  have e1710 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s42.u3.s1.u0.s2#1") (d := (val% «verify_tables» "s42.u3.s1.u0.s2#1")) (x := (val% «verify_tables» "rj@3")) (y := (val% «verify_tables» "s42.u3.s1.u0.s2#0")) (by norm_num) (by norm_num) (by decide +kernel)
  have e1711 := vt_addAt (rd := rd) (wo := wo) hl (pos% «verify_tables» "w_fold[14]") (d := .n (val% «verify_tables» "w_fold[14]")) (x := .n
      (val% «verify_tables» "w_fold[12]")) (y := .n (val% «verify_tables» "s42.u3.s1.u0.s2#1")) (by decide +kernel)
  have e1712 := vt_mulAt (rd := rd) (w := wo) hl (pos% «verify_tables» "s43#0") (d := (val% «verify_tables» "s43#0")) (x := (val% «verify_tables» "w_fold[14]")) (y := (val% «verify_tables» "x@9")) (by norm_num) (by norm_num) (by decide +kernel)
  have ef : σv (.n (val% «verify_tables» "w_fold[14]")) = multilinearEval ((List.range 16).map fun i ↦ weights.getD i 0)
      (vtBcPt σv) := by
    simp only [e1647, e1648, e1649, e1650, e1651, e1652, e1653, e1654, e1655, e1656, e1657, e1658, e1659, e1660, e1661, e1662, e1663, e1664, e1665, e1666, e1667, e1668, e1669, e1670, e1671, e1672, e1673, e1674, e1675, e1676, e1677, e1678, e1679, e1680, e1681, e1682, e1683, e1684, e1685, e1686, e1687, e1688, e1689, e1690, e1691, e1692, e1693, e1694, e1695, e1696, e1697, e1698, e1699, e1700, e1701, e1702, e1703, e1704, e1705, e1706, e1707, e1708, e1709, e1710, e1711]
    simp only [vtBcPt, multilinearEval, List.range_succ, List.range_zero,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.foldl_cons,
      List.foldl_nil, foldPairs, List.headD_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    ring
  rw [e1712, ef, ← vtB_list16 weights hwl, multilinearEval_eq_dot weights _ hwl rfl]

set_option maxRecDepth 10000 in
/-- **The bytecode share, honestly**: with the memory holding the cursor's eight words, the first
permutation's run at the `frameAddr` pointer, the slot point at `bc_point`, the sixteen weights at
`fp_w` and a word at the last returned cursor, the second permutation's state cells `KECCAK` cells,
the three `plain_round` calls' returns their meaning, and the last claim the accepted one,
statements `1651 ..< 1783` hold. -/
theorem vtB_bc (hl : args.length = 17) {C : ℕ → E} (hcur : ∀ i < 8,
    LoadHolds rd (σv (.n (val% «verify_tables» "cursor@1"))) i (C i))
    (hst : ∀ k < 5, (σv (.n ((val% «verify_tables» "nxt[8]@1") + k))).limb 2 = 0)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n (val% «verify_tables» "bfs0@1~4"))) k (σv (.n
    ((val% «verify_tables» "nxt[0]@2") + k))))
    (hpt : ReadsAt rd (σv (.n (val% «verify_tables» "bc_point"))) (vtBcPt σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n (val% «verify_tables» "fp_w"))) weights)
    (hT1 : MeaningPlainRound rd [σv (.n (val% «verify_tables» "bfs0@1~4")), σv (.n (val% «verify_tables» "bfs0@1~6")),
    σv (.n (val% «verify_tables» "bc_claim@1"))]
      [σv (.n (val% «verify_tables» "bfs0@1")), σv (.n (val% «verify_tables» "cursor@2")),
      σv (.n (val% «verify_tables» "bc_claim@2")), σv (.n (val% «verify_tables» "bc_r@1"))])
    (hT2 : MeaningPlainRound rd [σv (.n (val% «verify_tables» "bfs0@1")), σv (.n (val% «verify_tables» "cursor@2")),
    σv (.n (val% «verify_tables» "bc_claim@2"))]
      [σv (.n (val% «verify_tables» "bfs0@2")), σv (.n (val% «verify_tables» "cursor@3")),
      σv (.n (val% «verify_tables» "bc_claim@3")), σv (.n (val% «verify_tables» "bc_r@2"))])
    (hT3 : MeaningPlainRound rd [σv (.n (val% «verify_tables» "bfs0@2")), σv (.n (val% «verify_tables» "cursor@3")),
    σv (.n (val% «verify_tables» "bc_claim@3"))]
      [σv (.n (val% «verify_tables» "bfs0@3")), σv (.n (val% «verify_tables» "cursor@4")),
      σv (.n (val% «verify_tables» "bc_claim@4")), σv (.n (val% «verify_tables» "bc_r@3"))])
    (h8 : ∃ v, LoadHolds rd (σv (.n (val% «verify_tables» "cursor@4"))) 0 v)
    (hacc : σv (.n (val% «verify_tables» "bc_claim@4")) = dot (eqKernel (vtBcPt σv)) weights * σv (.n
    (val% «verify_tables» "x@9"))) :
    ∀ s ∈ (vtPre.drop (pos% «verify_tables» "selector_sums[2]")).take
    (span% «verify_tables» "selector_sums[2]" "beta_1~0"),
    VSH (coreProgram.Rel rd) rd σv s := by
  have hW16 : ∀ i < 16, LoadHolds rd (σv (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have hpt4 : ∀ i < 4, LoadHolds rd (σv (.n
      (val% «verify_tables» "bc_point"))) i ((vtBcPt σv).getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [vtBcPt]; omega)]; exact hpt i (by simp [vtBcPt]; omega)
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n (val% «verify_tables» "bfs0@1~4")) [.n
      (val% «verify_tables» "nxt[0]@2"), .n (val% «verify_tables» "nxt[1]@2"), .n (val% «verify_tables» "nxt[2]@2"),
      .n (val% «verify_tables» "nxt[3]@2"), .n (val% «verify_tables» "nxt[4]@2"), .n (val% «verify_tables» "nxt[5]@2"),
      .n (val% «verify_tables» "nxt[6]@2"), .n (val% «verify_tables» "nxt[7]@2"), .n (val% «verify_tables» "nxt[8]@2"),
      .n (val% «verify_tables» "nxt[9]@2"), .n (val% «verify_tables» "nxt[10]@2"),
      .n (val% «verify_tables» "nxt[11]@2"), .n (val% «verify_tables» "nxt[12]@2")])) := by
    rw [show ([.n (val% «verify_tables» "nxt[0]@2"), .n (val% «verify_tables» "nxt[1]@2"),
        .n (val% «verify_tables» "nxt[2]@2"), .n (val% «verify_tables» "nxt[3]@2"),
        .n (val% «verify_tables» "nxt[4]@2"), .n (val% «verify_tables» "nxt[5]@2"),
        .n (val% «verify_tables» "nxt[6]@2"), .n (val% «verify_tables» "nxt[7]@2"),
        .n (val% «verify_tables» "nxt[8]@2"), .n (val% «verify_tables» "nxt[9]@2"),
        .n (val% «verify_tables» "nxt[10]@2"), .n (val% «verify_tables» "nxt[11]@2"),
        .n (val% «verify_tables» "nxt[12]@2")] : List V) = (List.range 13).map fun k ↦ .n
            ((val% «verify_tables» "nxt[0]@2") + k) from rfl]
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [← hv]
  have hp : ∀ i (hi : i < 4),
      LoadHolds rd (σv (.n (val% «verify_tables» "bc_point"))) i ((vtBcPt σv)[i]'(by simp [vtBcPt]; omega)) :=
    fun i hi ↦ hpt i (by simp [vtBcPt]; omega)
  obtain ⟨v8, h8⟩ := h8
  have hfold := vtB_bcFold hl hpt hwl hW
  -- the share's words and the bytecode value: `fs_next` reads, their top limbs checked
  have f6 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 5) (b := (val% «verify_tables» "x@6")) (pos := (pos% «verify_tables» "x@6"))
    (by decide +kernel) (by decide +kernel) (hcur 5 (by norm_num))
  have f7 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 6) (b := (val% «verify_tables» "x@7")) (pos := (pos% «verify_tables» "x@7"))
    (by decide +kernel) (by decide +kernel) (hcur 6 (by norm_num))
  have f8 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 7) (b := (val% «verify_tables» "x@8")) (pos := (pos% «verify_tables» "x@8"))
    (by decide +kernel) (by decide +kernel) (hcur 7 (by norm_num))
  have f9 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@4")) (off := 0) (b := (val% «verify_tables» "x@9")) (pos := (pos% «verify_tables» "x@9"))
    (by decide +kernel) (by decide +kernel) h8
  -- the second permutation's cells
  have hpk : ∀ b ∈ [(val% «verify_tables» "x@5"), (val% «verify_tables» "x@6"), (val% «verify_tables» "x@7"), (val% «verify_tables» "x@8")], (σv (.n (b + 6))).limb 2 = 0 ∧ (σv (.n (b + 8))).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl)
    · exact vtc_packTop hl (x := .n
    (val% «verify_tables» "x@5")) (b := (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@5") + 1) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n
    (val% «verify_tables» "x@6")) (b := (val% «verify_tables» "s29.u0.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@6") + 1) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n
    (val% «verify_tables» "x@7")) (b := (val% «verify_tables» "s29.u1.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@7") + 1) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n
    (val% «verify_tables» "x@8")) (b := (val% «verify_tables» "s29.u2.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@8") + 1) (by simp) (by decide +kernel)
  have hk : ∀ v ∈ [.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"),
      .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"),
      .n (val% «verify_tables» "rate[4]@2"), .n (val% «verify_tables» "rate[5]@2"),
      .n (val% «verify_tables» "rate[6]@2"), .n (val% «verify_tables» "rate[7]@2"),
      .n (val% «verify_tables» "nxt[8]@1"), .n (val% «verify_tables» "nxt[9]@1"),
      .n (val% «verify_tables» "nxt[10]@1"), .n (val% «verify_tables» "nxt[11]@1"),
          .n (val% «verify_tables» "nxt[12]@1")], (σv v).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (hpk (val% «verify_tables» "x@5") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@5") (by simp)).2
    · exact (hpk (val% «verify_tables» "x@6") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@6") (by simp)).2
    · exact (hpk (val% «verify_tables» "x@7") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@7") (by simp)).2
    · exact (hpk (val% «verify_tables» "x@8") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@8") (by simp)).2
    · exact hst 0 (by norm_num)
    · exact hst 1 (by norm_num)
    · exact hst 2 (by norm_num)
    · exact hst 3 (by norm_num)
    · exact hst 4 (by norm_num)
  refine forall_slice_join (a := pos% «verify_tables» "selector_sums[2]") (l1 := 34) (l2 := 98)
    (vtB_glue_1660 hl hcur (f6.1 _ (by simp [fsNextT, fsPackT])) (f7.1 _ (by simp [fsNextT, fsPackT]))
      (f8.1 _ (by simp [fsNextT, fsPackT])))
    (vtB_glue_1694 hl hW16 hpt4 (vsh_store (d := .n (val% «verify_tables» "challenge@1")) (hp 0 (by norm_num))
    (by simp [vtBcPt])) hfa'
      ((plain_round_holds rd _ _).mpr hT1) (vsh_store (d := .n (val% «verify_tables» "bc_r@1")) (hp 1 (by norm_num))
      (by simp [vtBcPt]))
      ((plain_round_holds rd _ _).mpr hT2) (vsh_store (d := .n (val% «verify_tables» "bc_r@2")) (hp 2 (by norm_num))
      (by simp [vtBcPt]))
      ((plain_round_holds rd _ _).mpr hT3) (vsh_store (d := .n (val% «verify_tables» "bc_r@3")) (hp 3 (by norm_num))
      (by simp [vtBcPt]))
      (f9.1 _ (by simp [fsNextT])) (f9.1 _ (by simp [fsNextT, fsPackT])) ?_ hk)
  show σv _ + σv _ = 0
  rw [hacc, hfold]; exact e_add_self _

end

end
end LeanVM.Guest.B1.Tables
