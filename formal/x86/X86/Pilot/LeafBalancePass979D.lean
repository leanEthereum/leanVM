module

public import X86.Pilot.LeafBalancePass979C

/-!
# `prove_balance`: the setup's words (979 to 1095)

The walks' values at 979 as the model's numbers (`x3vals`); the words the setup's walks write before the partials
(`wkWs`: the tasks, the blocks, the fold's environment, `Layer::pass`'s closure; with the views `viewWs`) from a walk's
end (`walkWs`); the words after the partials (`pWs`); what a cut of the setup keeps from 979 (`SrcF`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The words the setup's walks write before the partials, but the views. -/
def wkWs (m : MachineData) (L : LSt) : List (Nat × BitVec 64) :=
  [(656, BitVec.ofNat 64 (mxN L)), (664, BitVec.ofNat 64 (blkN L)), (1088, fa m 1568), (1096, fa m 1688),
    (1688, fa m 400), (1696, fa m 648), (1704, fa m 640), (1712, fa m 1408), (1720, fa m 632)]

/-- The words written with the partials `p`: the pointer (8, 704), the capacity (40), `dispatch`'s closure. -/
def pWs (m : MachineData) (L : LSt) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, p), (40, BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L)), (672, fa m 79), (680, fa m 656),
    (688, fa m 664), (696, fa m 1088), (704, p)]

section
variable [XHost] [AllocModel] (k K : Nat)

/-- **What a cut of the setup keeps from 979**: `P979`'s words, `r`'s tag and splat, `eq`, the spare buffers. -/
structure SrcF (m : MachineData) (point : List V) (j : Nat) (r : Option V) (L : LSt) (st : MachineState) : Prop where
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j ++ [(648, BitVec.ofNat 64 (chunkN (grps L 3)))])
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  spl : ∀ x, r = some x → ∀ e < 8, word st.data.dmem (fa m (1440 + 16 * e)) = FieldPowers.lo x ∧
    word st.data.dmem (fa m (1448 + 16 * e)) = FieldPowers.hi x
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t'

variable {k K} {C : LeafBalanceModel.Callees} {I : In} {m : MachineData}

theorem P979.src {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st) :
    SrcF m point j r L st :=
  ⟨h.ws, h.tag, h.spl, h.eq, h.sp⟩

theorem lw979 (hK : 32 ≤ K) (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {o : Nat}
    (h2 : o + 40 ≤ 2400) : (E979 k m st).load 0 (o + 32) 8 = word st.data.dmem (fa m o) := by
  obtain ⟨fM, -⟩ := frame_ok hpre hK hbd
  have e := b0_off m (Nat.le_add_left 32 o)
  rw [Nat.add_sub_cancel] at e
  unfold E979
  rw [load_eq (r := 0) rfl fM (by omega), e]

/-- **The walks' values at 979** as the model's numbers. -/
theorem x3vals (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st) :
    wdS.eval (E979 k m st) = BitVec.ofNat 64 (widN L) ∧
      (∀ t < 3, (lnS t).eval (E979 k m st) = BitVec.ofNat 64 (spLen L t) ∧
        (cS t).eval (E979 k m st) = BitVec.ofNat 64 (cntN L t)) ∧
      mxS.eval (E979 k m st) = BitVec.ofNat 64 (mxN L) ∧ bkS.eval (E979 k m st) = BitVec.ofNat 64 (blkN L) ∧
      b192S.eval (E979 k m st) = BitVec.ofNat 64 (192 * blkN L) ∧ mxN L < 2 ^ 59 := by
  have hrc := h.rc
  have hax : (E979 k m st).regs .rax = BitVec.ofNat 64 (chunkN (grps L 3)) := h.rax
  obtain ⟨hc1, hc2⟩ := chunkN_le (grps L 3)
  have hl : ∀ t < 3, (lnS t).eval (E979 k m st) = BitVec.ofNat 64 (spLen L t) := fun t ht => by
    have hs := spLen_lt hrc ht
    simp only [lnS, Sym.eval]
    rw [show 592 + 24 * t = (560 + 24 * t) + 32 by omega, lw979 hK hpre hrc.bd (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [lt64 (by omega)]
    have e := (h.sp t ht).2
    unfold lenAt at e
    rwa [fa_add, show 544 + 24 * t + 16 = 560 + 24 * t by omega] at e
  have hcn : ∀ t < 3, (cS t).eval (E979 k m st) = BitVec.ofNat 64 (cntN L t) ∧ cntN L t < 2 ^ 59 := fun t ht => by
    have hs := spLen_lt hrc ht
    have e := hl t ht
    simp only [lnS, Sym.eval] at e
    refine ⟨cS_eval t hax hc1 hc2 e (by omega), ?_⟩
    have := Nat.div_le_self (spLen L t + widN L - 1) (widN L)
    unfold cntN
    unfold widN at this ⊢
    omega
  obtain ⟨c0, b0'⟩ := hcn 0 (by decide)
  obtain ⟨c1, b1⟩ := hcn 1 (by decide)
  obtain ⟨c2, b2⟩ := hcn 2 (by decide)
  have hm01 : m01.eval (E979 k m st) = BitVec.ofNat 64 (max (cntN L 0) (cntN L 1)) :=
    mxA_eval c0 c1 (by omega) (by omega)
  have hmx : mxS.eval (E979 k m st) = BitVec.ofNat 64 (mxN L) := mxA_eval hm01 c2 (by omega) (by omega)
  have hmb : mxN L < 2 ^ 59 := by unfold mxN; omega
  have hbk : bkS.eval (E979 k m st) = BitVec.ofNat 64 (blkN L) := bkS_eval hmx (by omega)
  exact ⟨wdS_eval hax, fun t ht => ⟨hl t ht, (hcn t ht).1⟩, hmx, hbk,
    b192S_eval hbk (by unfold blkN; omega), hmb⟩

/-- **The words a setup walk writes**, from its end. -/
theorem walkWs (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st) {S : SState}
    (hwf : (E979 k m st).WF) (hm1 : Match (E979 k m st) S st1.data) (hrg : S.regions = [2400])
    (hv : views S = true) (hpC : passC S = true) (heC : envC S = true) (l688 : loadSym S.mem 0 688 8 = mxS)
    (l696 : loadSym S.mem 0 696 8 = bkS) :
    WordsAt st1.data.dmem (B m) (wkWs m L ++ viewWs st.data.dmem m L) := by
  obtain ⟨vW, vT, vM, vB, -, -⟩ := x3vals hK hpre h
  have hreg0 : (E979 k m st).regions[0]? = some (b0 m, 2400) := rfl
  have wR : ∀ o, o + 40 ≤ 2400 → word st1.data.dmem (fa m o) = (loadSym S.mem 0 (o + 32) 8).eval (E979 k m st) :=
    fun o h2 => by
      have e := b0_off m (Nat.le_add_left 32 o)
      rw [Nat.add_sub_cancel] at e
      rw [← e]
      exact hm1.word hwf (r := 0) (sz := 2400) (by rw [hrg]; rfl) rfl (by omega)
  have pv : ∀ o, (Sym.ptr 0 ((o + 32 : Nat) : Int)).eval (E979 k m st) = fa m o := fun o => by
    have e := b0_off m (Nat.le_add_left 32 o)
    rw [Nat.add_sub_cancel] at e
    rw [eval_ptr hreg0 (o + 32), e]
  simp only [passC, Bool.and_eq_true, beq_iff_eq] at hpC
  obtain ⟨⟨⟨⟨p1720, p1728⟩, p1736⟩, p1744⟩, p1752⟩ := hpC
  simp only [envC, Bool.and_eq_true, beq_iff_eq] at heC
  obtain ⟨p1120, p1128⟩ := heC
  simp only [views, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hv
  intro p hp
  show word _ (fa m p.1) = p.2
  simp only [wkWs, viewWs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hp
  rcases hp with hp | ⟨t, ht, hp⟩
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (wR 656 (by decide)).trans (by rw [show 656 + 32 = 688 from rfl, l688]; exact vM)
    · exact (wR 664 (by decide)).trans (by rw [show 664 + 32 = 696 from rfl, l696]; exact vB)
    · exact (wR 1088 (by decide)).trans (by rw [show 1088 + 32 = 1120 from rfl, p1120]; exact pv 1568)
    · exact (wR 1096 (by decide)).trans (by rw [show 1096 + 32 = 1128 from rfl, p1128]; exact pv 1688)
    · exact (wR 1688 (by decide)).trans (by rw [show 1688 + 32 = 1720 from rfl, p1720]; exact pv 400)
    · exact (wR 1696 (by decide)).trans (by rw [show 1696 + 32 = 1728 from rfl, p1728]; exact pv 648)
    · exact (wR 1704 (by decide)).trans (by rw [show 1704 + 32 = 1736 from rfl, p1736]; exact pv 640)
    · exact (wR 1712 (by decide)).trans (by rw [show 1712 + 32 = 1744 from rfl, p1744]; exact pv 1408)
    · exact (wR 1720 (by decide)).trans (by rw [show 1720 + 32 = 1752 from rfl, p1752]; exact pv 632)
  · obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hv t ht
    rcases hp with rfl | rfl | rfl | rfl
    · refine (wR (1568 + 32 * t) (by omega)).trans ?_
      rw [show 1568 + 32 * t + 32 = 1600 + 32 * t by omega, w1]
      simp only [Sym.eval]
      rw [show 584 + 24 * t = (552 + 24 * t) + 32 by omega, lw979 hK hpre h.rc.bd (by omega)]
      unfold ptrAt
      rw [fa_add, show 544 + 24 * t + 8 = 552 + 24 * t by omega]
    · refine (wR (1576 + 32 * t) (by omega)).trans ?_
      rw [show 1576 + 32 * t + 32 = 1608 + 32 * t by omega, w2]
      exact vW
    · refine (wR (1584 + 32 * t) (by omega)).trans ?_
      rw [show 1584 + 32 * t + 32 = 1616 + 32 * t by omega, w3]
      exact (vT t ht).1
    · refine (wR (1592 + 32 * t) (by omega)).trans ?_
      rw [show 1592 + 32 * t + 32 = 1624 + 32 * t by omega, w4]
      exact (vT t ht).2

end

end

end X86.Pilot.LeafBalanceRound
