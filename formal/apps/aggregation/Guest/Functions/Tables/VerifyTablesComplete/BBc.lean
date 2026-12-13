/-
  Guest.Functions.Tables.VerifyTablesComplete.BBc

  `verify_tables`' bytecode share on the honest valuation: the slot sumcheck's permutations, the
  `frameAddr` of the first one's run, its three `opening_tail_round` calls and their challenges'
  stores into `bc_point`, the value read through the returned cursor, the weights' fold and the
  closing check.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.BGlueGen
public import Guest.Functions.FiatShamir.TailRoundP
import Guest.Functions.FiatShamir.TailRound
import Guest.Value.Bits
public import Zkvm.EndToEnd.Complete.BusShare

/-!
# The bytecode share, honestly

Statements `1598 ..< 1714` (`vtB_glue_1598`, `vtB_glue_1622`): the share's words and the slot
sumcheck's first round absorbed onto the sponge `fs0` names (its capacity cells read through it),
the first challenge, the `frameAddr` of its run, three `opening_tail_round` calls on it, each
challenge stored into `bc_point`, the value read through the last returned cursor, then the fold of
the sixteen weights at `fp_w` at the slot point `vtBcPt` and the check against the last claim.

`vtB_bcFold`: the fold is `dot (eqKernel point) weights` times the value
(`multilinearEval_eq_dot`). `vtB_bc`: the slice holds when the memory holds the capacity cells, the
run, the slot point and the weights, the calls' returns are their meaning, and the last claim is the
accepted one.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile
  Common.Transcript
open LeanVM.Protocol.Verifier Iop Common.Parameters
open LeanVM.Protocol.EndToEnd.Complete (multilinearEval_eq_dot)

@[expose] public section

/-- The slot point: the first challenge, then the three tail rounds'. -/
def vtBcPt (σ : Val) : List E := [σ (.n 1576), σ (.n 1601), σ (.n 1605), σ (.n 1609)]

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}

local notation "σv" => vtσ rd wo args

/-- A list of length `16` is its sixteen entries. -/
theorem vtB_list16 (w : List E) (hw : w.length = 16) :
    w = (List.range 16).map fun i ↦ w.getD i 0 := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem vt_addAt (hl : args.length = 18) (n : ℕ) {d x y : V}
    (heq : stmtsEqb [.atom (.add d x y)] ((vtAt n).take 1) = true) : σv d = σv x + σv y :=
  vt_goodAt (rd := rd) (w := wo) hl n _ heq

set_option maxRecDepth 10000 in
/-- **The weights' fold** at the slot point, times the value: `dot (eqKernel point) weights · x`. -/
theorem vtB_bcFold (hl : args.length = 18) (hpt : ReadsAt rd (σv (.n 16)) (vtBcPt σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n 9)) weights) :
    σv (.n 1678) = dot (eqKernel (vtBcPt σv)) weights * σv (.n 1610) := by
  have hw : ∀ i (hi : i < 16), LoadHolds rd (σv (.n 9)) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have e1647 := (vt_readAt (rd := rd) (w := wo) hl 1647 (d := .n 1613) (p := .n 16) (off := 0)
    (by decide +kernel) (by decide +kernel) (hpt 0 (by simp [vtBcPt]))).1
  have e1648 := (vt_readAt (rd := rd) (w := wo) hl 1648 (d := .n 1614) (p := .n 9) (off := 0)
    (by decide +kernel) (by decide +kernel) (hw 0 (by norm_num))).1
  have e1649 := (vt_readAt (rd := rd) (w := wo) hl 1649 (d := .n 1615) (p := .n 9) (off := 1)
    (by decide +kernel) (by decide +kernel) (hw 1 (by norm_num))).1
  have e1650 := vt_addAt (rd := rd) (wo := wo) hl 1650 (d := .n 1616) (x := .n 1614) (y := .n 1615) (by decide +kernel)
  have e1651 := vt_mulAt (rd := rd) (w := wo) hl 1651 (d := 1617) (x := 1613) (y := 1616) (by norm_num) (by norm_num) (by decide +kernel)
  have e1652 := vt_addAt (rd := rd) (wo := wo) hl 1652 (d := .n 1618) (x := .n 1614) (y := .n 1617) (by decide +kernel)
  have e1653 := (vt_readAt (rd := rd) (w := wo) hl 1653 (d := .n 1619) (p := .n 9) (off := 2)
    (by decide +kernel) (by decide +kernel) (hw 2 (by norm_num))).1
  have e1654 := (vt_readAt (rd := rd) (w := wo) hl 1654 (d := .n 1620) (p := .n 9) (off := 3)
    (by decide +kernel) (by decide +kernel) (hw 3 (by norm_num))).1
  have e1655 := vt_addAt (rd := rd) (wo := wo) hl 1655 (d := .n 1621) (x := .n 1619) (y := .n 1620) (by decide +kernel)
  have e1656 := vt_mulAt (rd := rd) (w := wo) hl 1656 (d := 1622) (x := 1613) (y := 1621) (by norm_num) (by norm_num) (by decide +kernel)
  have e1657 := vt_addAt (rd := rd) (wo := wo) hl 1657 (d := .n 1623) (x := .n 1619) (y := .n 1622) (by decide +kernel)
  have e1658 := (vt_readAt (rd := rd) (w := wo) hl 1658 (d := .n 1624) (p := .n 9) (off := 4)
    (by decide +kernel) (by decide +kernel) (hw 4 (by norm_num))).1
  have e1659 := (vt_readAt (rd := rd) (w := wo) hl 1659 (d := .n 1625) (p := .n 9) (off := 5)
    (by decide +kernel) (by decide +kernel) (hw 5 (by norm_num))).1
  have e1660 := vt_addAt (rd := rd) (wo := wo) hl 1660 (d := .n 1626) (x := .n 1624) (y := .n 1625) (by decide +kernel)
  have e1661 := vt_mulAt (rd := rd) (w := wo) hl 1661 (d := 1627) (x := 1613) (y := 1626) (by norm_num) (by norm_num) (by decide +kernel)
  have e1662 := vt_addAt (rd := rd) (wo := wo) hl 1662 (d := .n 1628) (x := .n 1624) (y := .n 1627) (by decide +kernel)
  have e1663 := (vt_readAt (rd := rd) (w := wo) hl 1663 (d := .n 1629) (p := .n 9) (off := 6)
    (by decide +kernel) (by decide +kernel) (hw 6 (by norm_num))).1
  have e1664 := (vt_readAt (rd := rd) (w := wo) hl 1664 (d := .n 1630) (p := .n 9) (off := 7)
    (by decide +kernel) (by decide +kernel) (hw 7 (by norm_num))).1
  have e1665 := vt_addAt (rd := rd) (wo := wo) hl 1665 (d := .n 1631) (x := .n 1629) (y := .n 1630) (by decide +kernel)
  have e1666 := vt_mulAt (rd := rd) (w := wo) hl 1666 (d := 1632) (x := 1613) (y := 1631) (by norm_num) (by norm_num) (by decide +kernel)
  have e1667 := vt_addAt (rd := rd) (wo := wo) hl 1667 (d := .n 1633) (x := .n 1629) (y := .n 1632) (by decide +kernel)
  have e1668 := (vt_readAt (rd := rd) (w := wo) hl 1668 (d := .n 1634) (p := .n 9) (off := 8)
    (by decide +kernel) (by decide +kernel) (hw 8 (by norm_num))).1
  have e1669 := (vt_readAt (rd := rd) (w := wo) hl 1669 (d := .n 1635) (p := .n 9) (off := 9)
    (by decide +kernel) (by decide +kernel) (hw 9 (by norm_num))).1
  have e1670 := vt_addAt (rd := rd) (wo := wo) hl 1670 (d := .n 1636) (x := .n 1634) (y := .n 1635) (by decide +kernel)
  have e1671 := vt_mulAt (rd := rd) (w := wo) hl 1671 (d := 1637) (x := 1613) (y := 1636) (by norm_num) (by norm_num) (by decide +kernel)
  have e1672 := vt_addAt (rd := rd) (wo := wo) hl 1672 (d := .n 1638) (x := .n 1634) (y := .n 1637) (by decide +kernel)
  have e1673 := (vt_readAt (rd := rd) (w := wo) hl 1673 (d := .n 1639) (p := .n 9) (off := 10)
    (by decide +kernel) (by decide +kernel) (hw 10 (by norm_num))).1
  have e1674 := (vt_readAt (rd := rd) (w := wo) hl 1674 (d := .n 1640) (p := .n 9) (off := 11)
    (by decide +kernel) (by decide +kernel) (hw 11 (by norm_num))).1
  have e1675 := vt_addAt (rd := rd) (wo := wo) hl 1675 (d := .n 1641) (x := .n 1639) (y := .n 1640) (by decide +kernel)
  have e1676 := vt_mulAt (rd := rd) (w := wo) hl 1676 (d := 1642) (x := 1613) (y := 1641) (by norm_num) (by norm_num) (by decide +kernel)
  have e1677 := vt_addAt (rd := rd) (wo := wo) hl 1677 (d := .n 1643) (x := .n 1639) (y := .n 1642) (by decide +kernel)
  have e1678 := (vt_readAt (rd := rd) (w := wo) hl 1678 (d := .n 1644) (p := .n 9) (off := 12)
    (by decide +kernel) (by decide +kernel) (hw 12 (by norm_num))).1
  have e1679 := (vt_readAt (rd := rd) (w := wo) hl 1679 (d := .n 1645) (p := .n 9) (off := 13)
    (by decide +kernel) (by decide +kernel) (hw 13 (by norm_num))).1
  have e1680 := vt_addAt (rd := rd) (wo := wo) hl 1680 (d := .n 1646) (x := .n 1644) (y := .n 1645) (by decide +kernel)
  have e1681 := vt_mulAt (rd := rd) (w := wo) hl 1681 (d := 1647) (x := 1613) (y := 1646) (by norm_num) (by norm_num) (by decide +kernel)
  have e1682 := vt_addAt (rd := rd) (wo := wo) hl 1682 (d := .n 1648) (x := .n 1644) (y := .n 1647) (by decide +kernel)
  have e1683 := (vt_readAt (rd := rd) (w := wo) hl 1683 (d := .n 1649) (p := .n 9) (off := 14)
    (by decide +kernel) (by decide +kernel) (hw 14 (by norm_num))).1
  have e1684 := (vt_readAt (rd := rd) (w := wo) hl 1684 (d := .n 1650) (p := .n 9) (off := 15)
    (by decide +kernel) (by decide +kernel) (hw 15 (by norm_num))).1
  have e1685 := vt_addAt (rd := rd) (wo := wo) hl 1685 (d := .n 1651) (x := .n 1649) (y := .n 1650) (by decide +kernel)
  have e1686 := vt_mulAt (rd := rd) (w := wo) hl 1686 (d := 1652) (x := 1613) (y := 1651) (by norm_num) (by norm_num) (by decide +kernel)
  have e1687 := vt_addAt (rd := rd) (wo := wo) hl 1687 (d := .n 1653) (x := .n 1649) (y := .n 1652) (by decide +kernel)
  have e1688 := (vt_readAt (rd := rd) (w := wo) hl 1688 (d := .n 1654) (p := .n 16) (off := 1)
    (by decide +kernel) (by decide +kernel) (hpt 1 (by simp [vtBcPt]))).1
  have e1689 := vt_addAt (rd := rd) (wo := wo) hl 1689 (d := .n 1655) (x := .n 1618) (y := .n 1623) (by decide +kernel)
  have e1690 := vt_mulAt (rd := rd) (w := wo) hl 1690 (d := 1656) (x := 1654) (y := 1655) (by norm_num) (by norm_num) (by decide +kernel)
  have e1691 := vt_addAt (rd := rd) (wo := wo) hl 1691 (d := .n 1657) (x := .n 1618) (y := .n 1656) (by decide +kernel)
  have e1692 := vt_addAt (rd := rd) (wo := wo) hl 1692 (d := .n 1658) (x := .n 1628) (y := .n 1633) (by decide +kernel)
  have e1693 := vt_mulAt (rd := rd) (w := wo) hl 1693 (d := 1659) (x := 1654) (y := 1658) (by norm_num) (by norm_num) (by decide +kernel)
  have e1694 := vt_addAt (rd := rd) (wo := wo) hl 1694 (d := .n 1660) (x := .n 1628) (y := .n 1659) (by decide +kernel)
  have e1695 := vt_addAt (rd := rd) (wo := wo) hl 1695 (d := .n 1661) (x := .n 1638) (y := .n 1643) (by decide +kernel)
  have e1696 := vt_mulAt (rd := rd) (w := wo) hl 1696 (d := 1662) (x := 1654) (y := 1661) (by norm_num) (by norm_num) (by decide +kernel)
  have e1697 := vt_addAt (rd := rd) (wo := wo) hl 1697 (d := .n 1663) (x := .n 1638) (y := .n 1662) (by decide +kernel)
  have e1698 := vt_addAt (rd := rd) (wo := wo) hl 1698 (d := .n 1664) (x := .n 1648) (y := .n 1653) (by decide +kernel)
  have e1699 := vt_mulAt (rd := rd) (w := wo) hl 1699 (d := 1665) (x := 1654) (y := 1664) (by norm_num) (by norm_num) (by decide +kernel)
  have e1700 := vt_addAt (rd := rd) (wo := wo) hl 1700 (d := .n 1666) (x := .n 1648) (y := .n 1665) (by decide +kernel)
  have e1701 := (vt_readAt (rd := rd) (w := wo) hl 1701 (d := .n 1667) (p := .n 16) (off := 2)
    (by decide +kernel) (by decide +kernel) (hpt 2 (by simp [vtBcPt]))).1
  have e1702 := vt_addAt (rd := rd) (wo := wo) hl 1702 (d := .n 1668) (x := .n 1657) (y := .n 1660) (by decide +kernel)
  have e1703 := vt_mulAt (rd := rd) (w := wo) hl 1703 (d := 1669) (x := 1667) (y := 1668) (by norm_num) (by norm_num) (by decide +kernel)
  have e1704 := vt_addAt (rd := rd) (wo := wo) hl 1704 (d := .n 1670) (x := .n 1657) (y := .n 1669) (by decide +kernel)
  have e1705 := vt_addAt (rd := rd) (wo := wo) hl 1705 (d := .n 1671) (x := .n 1663) (y := .n 1666) (by decide +kernel)
  have e1706 := vt_mulAt (rd := rd) (w := wo) hl 1706 (d := 1672) (x := 1667) (y := 1671) (by norm_num) (by norm_num) (by decide +kernel)
  have e1707 := vt_addAt (rd := rd) (wo := wo) hl 1707 (d := .n 1673) (x := .n 1663) (y := .n 1672) (by decide +kernel)
  have e1708 := (vt_readAt (rd := rd) (w := wo) hl 1708 (d := .n 1674) (p := .n 16) (off := 3)
    (by decide +kernel) (by decide +kernel) (hpt 3 (by simp [vtBcPt]))).1
  have e1709 := vt_addAt (rd := rd) (wo := wo) hl 1709 (d := .n 1675) (x := .n 1670) (y := .n 1673) (by decide +kernel)
  have e1710 := vt_mulAt (rd := rd) (w := wo) hl 1710 (d := 1676) (x := 1674) (y := 1675) (by norm_num) (by norm_num) (by decide +kernel)
  have e1711 := vt_addAt (rd := rd) (wo := wo) hl 1711 (d := .n 1677) (x := .n 1670) (y := .n 1676) (by decide +kernel)
  have e1712 := vt_mulAt (rd := rd) (w := wo) hl 1712 (d := 1678) (x := 1677) (y := 1610) (by norm_num) (by norm_num) (by decide +kernel)
  have ef : σv (.n 1677) = multilinearEval ((List.range 16).map fun i ↦ weights.getD i 0)
      (vtBcPt σv) := by
    simp only [e1647, e1648, e1649, e1650, e1651, e1652, e1653, e1654, e1655, e1656, e1657, e1658, e1659, e1660, e1661, e1662, e1663, e1664, e1665, e1666, e1667, e1668, e1669, e1670, e1671, e1672, e1673, e1674, e1675, e1676, e1677, e1678, e1679, e1680, e1681, e1682, e1683, e1684, e1685, e1686, e1687, e1688, e1689, e1690, e1691, e1692, e1693, e1694, e1695, e1696, e1697, e1698, e1699, e1700, e1701, e1702, e1703, e1704, e1705, e1706, e1707, e1708, e1709, e1710, e1711]
    simp only [vtBcPt, multilinearEval, List.range_succ, List.range_zero,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.foldl_cons,
      List.foldl_nil, foldPairs, List.headD_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    ring
  rw [e1712, ef, ← vtB_list16 weights hwl, multilinearEval_eq_dot weights _ hwl rfl]

set_option maxRecDepth 10000 in
/-- **The bytecode share, honestly**: with the memory holding `fs0`'s capacity cells, the cursor's
seven words, the first permutation's run at the `frameAddr` pointer, the slot point at `bc_point`,
the sixteen weights at `fp_w` and a word at the last returned cursor, the three
`opening_tail_round` calls' returns their meaning, and the last claim the accepted one, statements
`1598 ..< 1714` hold. -/
theorem vtB_bc (hl : args.length = 18) {C : ℕ → E} (hcur : ∀ i < 7, LoadHolds rd (σv (.n 1)) i (C i))
    (hcap : ∀ i < 5, ∃ v, LoadHolds rd (σv (.n 0)) (8 + i) v)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n 1595)) k (σv (.n (1576 + k))))
    (hpt : ReadsAt rd (σv (.n 16)) (vtBcPt σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n 9)) weights)
    (hT1 : MeaningOpeningTailRound rd [σv (.n 1595), σv (.n 1597), σv (.n 1594), σv (.n 15)]
      [σv (.n 1598), σv (.n 1599), σv (.n 1600), σv (.n 1601)])
    (hT2 : MeaningOpeningTailRound rd [σv (.n 1598), σv (.n 1599), σv (.n 1600), σv (.n 15)]
      [σv (.n 1602), σv (.n 1603), σv (.n 1604), σv (.n 1605)])
    (hT3 : MeaningOpeningTailRound rd [σv (.n 1602), σv (.n 1603), σv (.n 1604), σv (.n 15)]
      [σv (.n 1606), σv (.n 1607), σv (.n 1608), σv (.n 1609)])
    (h8 : ∃ v, LoadHolds rd (σv (.n 1607)) 0 v)
    (hacc : σv (.n 1608) = dot (eqKernel (vtBcPt σv)) weights * σv (.n 1610)) :
    ∀ s ∈ (vtPre.drop 1598).take 116, VSH (coreProgram.Rel rd) rd σv s := by
  have hW16 : ∀ i < 16, LoadHolds rd (σv (.n 9)) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have hpt4 : ∀ i < 4, LoadHolds rd (σv (.n 16)) i ((vtBcPt σv).getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [vtBcPt]; omega)]; exact hpt i (by simp [vtBcPt]; omega)
  have rd0 : ∀ i < 5, VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n (1537 + i)) (.n 0) (8 + i))) := by
    intro i hi
    obtain ⟨v, hv⟩ := hcap i hi
    interval_cases i
    · exact (vt_readAt hl 1600 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 1601 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 1602 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 1603 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 1604 (by decide +kernel) (by decide +kernel) hv).2
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n 1595) [.n 1576, .n 1577, .n 1578, .n 1579, .n 1580, .n 1581, .n 1582, .n 1583, .n 1584, .n 1585, .n 1586, .n 1587, .n 1588])) := by
    rw [show ([.n 1576, .n 1577, .n 1578, .n 1579, .n 1580, .n 1581, .n 1582, .n 1583, .n 1584, .n 1585, .n 1586, .n 1587, .n 1588] : List V) = (List.range 13).map fun k ↦ .n (1576 + k) from rfl]
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [← hv]
  have hp : ∀ i (hi : i < 4), LoadHolds rd (σv (.n 16)) i ((vtBcPt σv)[i]'(by simp [vtBcPt]; omega)) :=
    fun i hi ↦ hpt i (by simp [vtBcPt]; omega)
  obtain ⟨v8, h8⟩ := h8
  have hfold := vtB_bcFold hl hpt hwl hW
  refine forall_slice_join (a := 1598) (l1 := 24) (l2 := 92)
    (vtB_glue_1598 hl hcur (rd0 0 (by norm_num)) (rd0 1 (by norm_num)) (rd0 2 (by norm_num))
      (rd0 3 (by norm_num)) (rd0 4 (by norm_num)))
    (vtB_glue_1622 hl hW16 hpt4 (vsh_store (d := .n 1576) (hp 0 (by norm_num)) (by simp [vtBcPt])) hfa'
      ((opening_tail_round_holds rd _ _).mpr hT1) (vsh_store (d := .n 1601) (hp 1 (by norm_num)) (by simp [vtBcPt]))
      ((opening_tail_round_holds rd _ _).mpr hT2) (vsh_store (d := .n 1605) (hp 2 (by norm_num)) (by simp [vtBcPt]))
      ((opening_tail_round_holds rd _ _).mpr hT3) (vsh_store (d := .n 1609) (hp 3 (by norm_num)) (by simp [vtBcPt]))
      (vt_readAt hl 1644 (by decide +kernel) (by decide +kernel) h8).2 ?_)
  show σv _ + σv _ = 0
  rw [hacc, hfold]; exact e_add_self _

end

end
end LeanVM.Guest.Functions.Tables
