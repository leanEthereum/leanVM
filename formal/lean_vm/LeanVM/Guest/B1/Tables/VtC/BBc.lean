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

Statements `1651 ..< 1783` (`vtB_glue_1651`, `vtB_glue_1685`): the share's words read and their top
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
  [σ (.n (val% «verify_tables» "challenge@1")), σ (.n 1653), σ (.n 1657), σ (.n 1661)]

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
theorem vtB_bcFold (hl : args.length = 17) (hpt : ReadsAt rd (σv (.n 15)) (vtBcPt σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n 9)) weights) :
    σv (.n 1736) = dot (eqKernel (vtBcPt σv)) weights * σv (.n 1662) := by
  have hw : ∀ i (hi : i < 16), LoadHolds rd (σv (.n 9)) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have e1647 := (vt_readAt (rd := rd) (w := wo) hl 1716 (d := .n 1671) (p := .n 15) (off := 0)
    (by decide +kernel) (by decide +kernel) (hpt 0 (by simp [vtBcPt]))).1
  have e1648 := (vt_readAt (rd := rd) (w := wo) hl 1717 (d := .n 1672) (p := .n 9) (off := 0)
    (by decide +kernel) (by decide +kernel) (hw 0 (by norm_num))).1
  have e1649 := (vt_readAt (rd := rd) (w := wo) hl 1718 (d := .n 1673) (p := .n 9) (off := 1)
    (by decide +kernel) (by decide +kernel) (hw 1 (by norm_num))).1
  have e1650 := vt_addAt (rd := rd) (wo := wo) hl 1719 (d := .n 1674) (x := .n 1672) (y := .n 1673) (by decide +kernel)
  have e1651 := vt_mulAt (rd := rd) (w := wo) hl 1720 (d := 1675) (x := 1671) (y := 1674) (by norm_num) (by norm_num) (by decide +kernel)
  have e1652 := vt_addAt (rd := rd) (wo := wo) hl 1721 (d := .n 1676) (x := .n 1672) (y := .n 1675) (by decide +kernel)
  have e1653 := (vt_readAt (rd := rd) (w := wo) hl 1722 (d := .n 1677) (p := .n 9) (off := 2)
    (by decide +kernel) (by decide +kernel) (hw 2 (by norm_num))).1
  have e1654 := (vt_readAt (rd := rd) (w := wo) hl 1723 (d := .n 1678) (p := .n 9) (off := 3)
    (by decide +kernel) (by decide +kernel) (hw 3 (by norm_num))).1
  have e1655 := vt_addAt (rd := rd) (wo := wo) hl 1724 (d := .n 1679) (x := .n 1677) (y := .n 1678) (by decide +kernel)
  have e1656 := vt_mulAt (rd := rd) (w := wo) hl 1725 (d := 1680) (x := 1671) (y := 1679) (by norm_num) (by norm_num) (by decide +kernel)
  have e1657 := vt_addAt (rd := rd) (wo := wo) hl 1726 (d := .n 1681) (x := .n 1677) (y := .n 1680) (by decide +kernel)
  have e1658 := (vt_readAt (rd := rd) (w := wo) hl 1727 (d := .n 1682) (p := .n 9) (off := 4)
    (by decide +kernel) (by decide +kernel) (hw 4 (by norm_num))).1
  have e1659 := (vt_readAt (rd := rd) (w := wo) hl 1728 (d := .n 1683) (p := .n 9) (off := 5)
    (by decide +kernel) (by decide +kernel) (hw 5 (by norm_num))).1
  have e1660 := vt_addAt (rd := rd) (wo := wo) hl 1729 (d := .n 1684) (x := .n 1682) (y := .n 1683) (by decide +kernel)
  have e1661 := vt_mulAt (rd := rd) (w := wo) hl 1730 (d := 1685) (x := 1671) (y := 1684) (by norm_num) (by norm_num) (by decide +kernel)
  have e1662 := vt_addAt (rd := rd) (wo := wo) hl 1731 (d := .n 1686) (x := .n 1682) (y := .n 1685) (by decide +kernel)
  have e1663 := (vt_readAt (rd := rd) (w := wo) hl 1732 (d := .n 1687) (p := .n 9) (off := 6)
    (by decide +kernel) (by decide +kernel) (hw 6 (by norm_num))).1
  have e1664 := (vt_readAt (rd := rd) (w := wo) hl 1733 (d := .n 1688) (p := .n 9) (off := 7)
    (by decide +kernel) (by decide +kernel) (hw 7 (by norm_num))).1
  have e1665 := vt_addAt (rd := rd) (wo := wo) hl 1734 (d := .n 1689) (x := .n 1687) (y := .n 1688) (by decide +kernel)
  have e1666 := vt_mulAt (rd := rd) (w := wo) hl 1735 (d := 1690) (x := 1671) (y := 1689) (by norm_num) (by norm_num) (by decide +kernel)
  have e1667 := vt_addAt (rd := rd) (wo := wo) hl 1736 (d := .n 1691) (x := .n 1687) (y := .n 1690) (by decide +kernel)
  have e1668 := (vt_readAt (rd := rd) (w := wo) hl 1737 (d := .n 1692) (p := .n 9) (off := 8)
    (by decide +kernel) (by decide +kernel) (hw 8 (by norm_num))).1
  have e1669 := (vt_readAt (rd := rd) (w := wo) hl 1738 (d := .n 1693) (p := .n 9) (off := 9)
    (by decide +kernel) (by decide +kernel) (hw 9 (by norm_num))).1
  have e1670 := vt_addAt (rd := rd) (wo := wo) hl 1739 (d := .n 1694) (x := .n 1692) (y := .n 1693) (by decide +kernel)
  have e1671 := vt_mulAt (rd := rd) (w := wo) hl 1740 (d := 1695) (x := 1671) (y := 1694) (by norm_num) (by norm_num) (by decide +kernel)
  have e1672 := vt_addAt (rd := rd) (wo := wo) hl 1741 (d := .n 1696) (x := .n 1692) (y := .n 1695) (by decide +kernel)
  have e1673 := (vt_readAt (rd := rd) (w := wo) hl 1742 (d := .n 1697) (p := .n 9) (off := 10)
    (by decide +kernel) (by decide +kernel) (hw 10 (by norm_num))).1
  have e1674 := (vt_readAt (rd := rd) (w := wo) hl 1743 (d := .n 1698) (p := .n 9) (off := 11)
    (by decide +kernel) (by decide +kernel) (hw 11 (by norm_num))).1
  have e1675 := vt_addAt (rd := rd) (wo := wo) hl 1744 (d := .n 1699) (x := .n 1697) (y := .n 1698) (by decide +kernel)
  have e1676 := vt_mulAt (rd := rd) (w := wo) hl 1745 (d := 1700) (x := 1671) (y := 1699) (by norm_num) (by norm_num) (by decide +kernel)
  have e1677 := vt_addAt (rd := rd) (wo := wo) hl 1746 (d := .n 1701) (x := .n 1697) (y := .n 1700) (by decide +kernel)
  have e1678 := (vt_readAt (rd := rd) (w := wo) hl 1747 (d := .n 1702) (p := .n 9) (off := 12)
    (by decide +kernel) (by decide +kernel) (hw 12 (by norm_num))).1
  have e1679 := (vt_readAt (rd := rd) (w := wo) hl 1748 (d := .n 1703) (p := .n 9) (off := 13)
    (by decide +kernel) (by decide +kernel) (hw 13 (by norm_num))).1
  have e1680 := vt_addAt (rd := rd) (wo := wo) hl 1749 (d := .n 1704) (x := .n 1702) (y := .n 1703) (by decide +kernel)
  have e1681 := vt_mulAt (rd := rd) (w := wo) hl 1750 (d := 1705) (x := 1671) (y := 1704) (by norm_num) (by norm_num) (by decide +kernel)
  have e1682 := vt_addAt (rd := rd) (wo := wo) hl 1751 (d := .n 1706) (x := .n 1702) (y := .n 1705) (by decide +kernel)
  have e1683 := (vt_readAt (rd := rd) (w := wo) hl 1752 (d := .n 1707) (p := .n 9) (off := 14)
    (by decide +kernel) (by decide +kernel) (hw 14 (by norm_num))).1
  have e1684 := (vt_readAt (rd := rd) (w := wo) hl 1753 (d := .n 1708) (p := .n 9) (off := 15)
    (by decide +kernel) (by decide +kernel) (hw 15 (by norm_num))).1
  have e1685 := vt_addAt (rd := rd) (wo := wo) hl 1754 (d := .n 1709) (x := .n 1707) (y := .n 1708) (by decide +kernel)
  have e1686 := vt_mulAt (rd := rd) (w := wo) hl 1755 (d := 1710) (x := 1671) (y := 1709) (by norm_num) (by norm_num) (by decide +kernel)
  have e1687 := vt_addAt (rd := rd) (wo := wo) hl 1756 (d := .n 1711) (x := .n 1707) (y := .n 1710) (by decide +kernel)
  have e1688 := (vt_readAt (rd := rd) (w := wo) hl 1757 (d := .n 1712) (p := .n 15) (off := 1)
    (by decide +kernel) (by decide +kernel) (hpt 1 (by simp [vtBcPt]))).1
  have e1689 := vt_addAt (rd := rd) (wo := wo) hl 1758 (d := .n 1713) (x := .n 1676) (y := .n 1681) (by decide +kernel)
  have e1690 := vt_mulAt (rd := rd) (w := wo) hl 1759 (d := 1714) (x := 1712) (y := 1713) (by norm_num) (by norm_num) (by decide +kernel)
  have e1691 := vt_addAt (rd := rd) (wo := wo) hl 1760 (d := .n 1715) (x := .n 1676) (y := .n 1714) (by decide +kernel)
  have e1692 := vt_addAt (rd := rd) (wo := wo) hl 1761 (d := .n 1716) (x := .n 1686) (y := .n 1691) (by decide +kernel)
  have e1693 := vt_mulAt (rd := rd) (w := wo) hl 1762 (d := 1717) (x := 1712) (y := 1716) (by norm_num) (by norm_num) (by decide +kernel)
  have e1694 := vt_addAt (rd := rd) (wo := wo) hl 1763 (d := .n 1718) (x := .n 1686) (y := .n 1717) (by decide +kernel)
  have e1695 := vt_addAt (rd := rd) (wo := wo) hl 1764 (d := .n 1719) (x := .n 1696) (y := .n 1701) (by decide +kernel)
  have e1696 := vt_mulAt (rd := rd) (w := wo) hl 1765 (d := 1720) (x := 1712) (y := 1719) (by norm_num) (by norm_num) (by decide +kernel)
  have e1697 := vt_addAt (rd := rd) (wo := wo) hl 1766 (d := .n 1721) (x := .n 1696) (y := .n 1720) (by decide +kernel)
  have e1698 := vt_addAt (rd := rd) (wo := wo) hl 1767 (d := .n 1722) (x := .n 1706) (y := .n 1711) (by decide +kernel)
  have e1699 := vt_mulAt (rd := rd) (w := wo) hl 1768 (d := 1723) (x := 1712) (y := 1722) (by norm_num) (by norm_num) (by decide +kernel)
  have e1700 := vt_addAt (rd := rd) (wo := wo) hl 1769 (d := .n 1724) (x := .n 1706) (y := .n 1723) (by decide +kernel)
  have e1701 := (vt_readAt (rd := rd) (w := wo) hl 1770 (d := .n 1725) (p := .n 15) (off := 2)
    (by decide +kernel) (by decide +kernel) (hpt 2 (by simp [vtBcPt]))).1
  have e1702 := vt_addAt (rd := rd) (wo := wo) hl 1771 (d := .n 1726) (x := .n 1715) (y := .n 1718) (by decide +kernel)
  have e1703 := vt_mulAt (rd := rd) (w := wo) hl 1772 (d := 1727) (x := 1725) (y := 1726) (by norm_num) (by norm_num) (by decide +kernel)
  have e1704 := vt_addAt (rd := rd) (wo := wo) hl 1773 (d := .n 1728) (x := .n 1715) (y := .n 1727) (by decide +kernel)
  have e1705 := vt_addAt (rd := rd) (wo := wo) hl 1774 (d := .n 1729) (x := .n 1721) (y := .n 1724) (by decide +kernel)
  have e1706 := vt_mulAt (rd := rd) (w := wo) hl 1775 (d := 1730) (x := 1725) (y := 1729) (by norm_num) (by norm_num) (by decide +kernel)
  have e1707 := vt_addAt (rd := rd) (wo := wo) hl 1776 (d := .n 1731) (x := .n 1721) (y := .n 1730) (by decide +kernel)
  have e1708 := (vt_readAt (rd := rd) (w := wo) hl 1777 (d := .n 1732) (p := .n 15) (off := 3)
    (by decide +kernel) (by decide +kernel) (hpt 3 (by simp [vtBcPt]))).1
  have e1709 := vt_addAt (rd := rd) (wo := wo) hl 1778 (d := .n 1733) (x := .n 1728) (y := .n 1731) (by decide +kernel)
  have e1710 := vt_mulAt (rd := rd) (w := wo) hl 1779 (d := 1734) (x := 1732) (y := 1733) (by norm_num) (by norm_num) (by decide +kernel)
  have e1711 := vt_addAt (rd := rd) (wo := wo) hl 1780 (d := .n 1735) (x := .n 1728) (y := .n 1734) (by decide +kernel)
  have e1712 := vt_mulAt (rd := rd) (w := wo) hl 1781 (d := 1736) (x := 1735) (y := 1662) (by norm_num) (by norm_num) (by decide +kernel)
  have ef : σv (.n 1735) = multilinearEval ((List.range 16).map fun i ↦ weights.getD i 0)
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
theorem vtB_bc (hl : args.length = 17) {C : ℕ → E} (hcur : ∀ i < 8, LoadHolds rd (σv (.n 1)) i (C i))
    (hst : ∀ k < 5, (σv (.n (1209 + k))).limb 2 = 0)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n 1647)) k (σv (.n (1625 + k))))
    (hpt : ReadsAt rd (σv (.n 15)) (vtBcPt σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n 9)) weights)
    (hT1 : MeaningPlainRound rd [σv (.n 1647), σv (.n 1649), σv (.n 1646)]
      [σv (.n 1650), σv (.n 1651), σv (.n 1652), σv (.n 1653)])
    (hT2 : MeaningPlainRound rd [σv (.n 1650), σv (.n 1651), σv (.n 1652)]
      [σv (.n 1654), σv (.n 1655), σv (.n 1656), σv (.n 1657)])
    (hT3 : MeaningPlainRound rd [σv (.n 1654), σv (.n 1655), σv (.n 1656)]
      [σv (.n 1658), σv (.n 1659), σv (.n 1660), σv (.n 1661)])
    (h8 : ∃ v, LoadHolds rd (σv (.n 1659)) 0 v)
    (hacc : σv (.n 1660) = dot (eqKernel (vtBcPt σv)) weights * σv (.n 1662)) :
    ∀ s ∈ (vtPre.drop 1651).take 132, VSH (coreProgram.Rel rd) rd σv s := by
  have hW16 : ∀ i < 16, LoadHolds rd (σv (.n 9)) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have hpt4 : ∀ i < 4, LoadHolds rd (σv (.n 15)) i ((vtBcPt σv).getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [vtBcPt]; omega)]; exact hpt i (by simp [vtBcPt]; omega)
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n 1647) [.n 1625, .n 1626, .n 1627, .n 1628, .n 1629, .n 1630, .n 1631, .n 1632, .n 1633, .n 1634, .n 1635, .n 1636, .n 1637])) := by
    rw [show ([.n 1625, .n 1626, .n 1627, .n 1628, .n 1629, .n 1630, .n 1631, .n 1632, .n 1633, .n 1634, .n 1635, .n 1636, .n 1637] : List V) = (List.range 13).map fun k ↦ .n (1625 + k) from rfl]
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [← hv]
  have hp : ∀ i (hi : i < 4), LoadHolds rd (σv (.n 15)) i ((vtBcPt σv)[i]'(by simp [vtBcPt]; omega)) :=
    fun i hi ↦ hpt i (by simp [vtBcPt]; omega)
  obtain ⟨v8, h8⟩ := h8
  have hfold := vtB_bcFold hl hpt hwl hW
  -- the share's words and the bytecode value: `fs_next` reads, their top limbs checked
  have f6 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n 1) (off := 5) (b := 1595) (pos := 1653)
    (by decide +kernel) (by decide +kernel) (hcur 5 (by norm_num))
  have f7 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n 1) (off := 6) (b := 1605) (pos := 1664)
    (by decide +kernel) (by decide +kernel) (hcur 6 (by norm_num))
  have f8 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n 1) (off := 7) (b := 1615) (pos := 1675)
    (by decide +kernel) (by decide +kernel) (hcur 7 (by norm_num))
  have f9 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n 1659) (off := 0) (b := 1662) (pos := 1706)
    (by decide +kernel) (by decide +kernel) h8
  -- the second permutation's cells
  have hpk : ∀ b ∈ [1214, 1595, 1605, 1615], (σv (.n (b + 6))).limb 2 = 0 ∧ (σv (.n (b + 8))).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl)
    · exact vtc_packTop hl (x := .n 1214) (b := 1215) (t := dsObserve) (pos := 1222) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n 1595) (b := 1596) (t := dsObserve) (pos := 1654) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n 1605) (b := 1606) (t := dsObserve) (pos := 1665) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n 1615) (b := 1616) (t := dsObserve) (pos := 1676) (by simp) (by decide +kernel)
  have hk : ∀ v ∈ [.n 1220, .n 1222, .n 1601, .n 1603, .n 1611, .n 1613, .n 1621, .n 1623, .n 1209, .n 1210,
      .n 1211, .n 1212, .n 1213], (σv v).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (hpk 1214 (by simp)).1
    · exact (hpk 1214 (by simp)).2
    · exact (hpk 1595 (by simp)).1
    · exact (hpk 1595 (by simp)).2
    · exact (hpk 1605 (by simp)).1
    · exact (hpk 1605 (by simp)).2
    · exact (hpk 1615 (by simp)).1
    · exact (hpk 1615 (by simp)).2
    · exact hst 0 (by norm_num)
    · exact hst 1 (by norm_num)
    · exact hst 2 (by norm_num)
    · exact hst 3 (by norm_num)
    · exact hst 4 (by norm_num)
  refine forall_slice_join (a := 1651) (l1 := 34) (l2 := 98)
    (vtB_glue_1651 hl hcur (f6.1 _ (by simp [fsNextT, fsPackT])) (f7.1 _ (by simp [fsNextT, fsPackT]))
      (f8.1 _ (by simp [fsNextT, fsPackT])))
    (vtB_glue_1685 hl hW16 hpt4 (vsh_store (d := .n (val% «verify_tables» "challenge@1")) (hp 0 (by norm_num)) (by simp [vtBcPt])) hfa'
      ((plain_round_holds rd _ _).mpr hT1) (vsh_store (d := .n 1653) (hp 1 (by norm_num)) (by simp [vtBcPt]))
      ((plain_round_holds rd _ _).mpr hT2) (vsh_store (d := .n 1657) (hp 2 (by norm_num)) (by simp [vtBcPt]))
      ((plain_round_holds rd _ _).mpr hT3) (vsh_store (d := .n 1661) (hp 3 (by norm_num)) (by simp [vtBcPt]))
      (f9.1 _ (by simp [fsNextT])) (f9.1 _ (by simp [fsNextT, fsPackT])) ?_ hk)
  show σv _ + σv _ = 0
  rw [hacc, hfold]; exact e_add_self _

end

end
end LeanVM.Guest.B1.Tables
