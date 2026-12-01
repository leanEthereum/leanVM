module

public import X86.Pilot.EqSumsFam3

/-!
# `multilinear::eq_sums`' dispatch: the join

`agree39`: the inputs a task reads at its entry agree with `insE` of `eq_sums`' entry (`EqSums.Agree`), so its sums
are `(insE m0).slotV`. `slotRun`: slot `b` from the run of its range, over the join's memory. `slotsE`: every slot
(`Slots`), the vectors' blocks apart from each other (`AJoined.pair`), from `lo`, `hi` and the slots' block.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.EqTableSerial (El TblAt toV)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m0 d m1 : MachineData} {lo hi a : BitVec 64} {s e : Nat}

/-- The columns the task reads. -/
theorem col39 (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hti : TaskInA (famE m0 lo hi a) d s e m1)
    (hS : Same39 m0 lo hi a s e m1) {t : Nat} (ht : t < cN m0) :
    NC39Model.cpt m1 t = colP m0 t ∧ NC39Model.clt m1 t = colL m0 t := by
  have hag : ∀ o, o + 8 ≤ 16 * cN m0 →
      word m1.dmem (cP m0 + BitVec.ofNat 64 o) = word m0.dmem (cP m0 + BitVec.ofNat 64 o) := fun o ho =>
    (word_of_agree hpre.hN ho fun p hp => hti.toIn.shared p (.inl (.inr (.inl hp)))).trans (atd_hword hpre hA ho)
  unfold NC39Model.cpt NC39Model.clt
  rw [hS.qcolP]
  exact ⟨hag (16 * t) (by omega), by rw [hag (16 * t + 8) (by omega)]; rfl⟩

/-- **The task's inputs agree with `eq_sums`'.** -/
theorem agree39 (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hti : TaskInA (famE m0 lo hi a) d s e m1)
    (hs : s < e) (he : e ≤ bk m0) : Agree (ins39 m1) (insE m0) := by
  have hS := same39 hpre hA hti hs he
  have hn58 := hpre.n58
  have hcolL : NC39Model.colL m1 = cN m0 := by unfold NC39Model.colL; rw [hS.qcolLW]; rfl
  have hnA : NC39Model.nA m1 = cN m0 := by unfold NC39Model.nA; rw [hS.qnW]; rfl
  have hnz : (ins39 m1).nz = cN m0 := by
    show min (NC39Model.colL m1) (NC39Model.nA m1) = _
    rw [hcolL, hnA, Nat.min_self]
  have ht := hA.tabs
  have tw : ∀ o, o + 8 ≤ 16 → word m1.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
      word m0.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho =>
    (word_of_agree hpre.tm.nw ho fun p hp => hti.toIn.shared p (.inl (.inr (.inr (.inr (.inr (.inr hp))))))).trans
      (atd_tword hpre hA ho)
  have lw : ∀ o, o + 8 ≤ 16 * 2 ^ lb m0 →
      word m1.dmem (lo + BitVec.ofNat 64 o) = word d.dmem (lo + BitVec.ofNat 64 o) :=
    fun o ho => word_of_agree ht.lB.fresh.1 ho fun p hp => hti.toIn.shared p (.inl (.inr (.inr (.inr (.inl hp)))))
  have hw : ∀ o, o + 8 ≤ 16 * 2 ^ nh m0 →
      word m1.dmem (hi + BitVec.ofNat 64 o) = word d.dmem (hi + BitVec.ofNat 64 o) :=
    fun o ho => word_of_agree ht.hB.fresh.1 ho fun p hp =>
      hti.toIn.shared p (.inl (.inr (.inr (.inr (.inr (.inl hp))))))
  refine ⟨hS.qntW, hS.qbkW, hS.qrowsW, hS.qhiLW, hS.qlbS, hcolL, hnA, hS.qloL, ?_, fun t h => ?_,
    fun t j h hj => ?_, fun j e' hj he' => ?_, fun h hh => ?_⟩
  · show word128 m1.dmem FieldMul.tableAddr = gT
    unfold word128 gT
    have e0 := tw 0 (by decide)
    rw [add0] at e0
    rw [tw 8 (by decide), e0, hpre.tm.w0, hpre.tm.w1]
  · rw [hnz] at h
    exact (col39 hpre hA hti hS h).2
  · rw [hnz] at h
    obtain ⟨h1, h2⟩ := col39 hpre hA hti hS h
    show word m1.dmem (NC39Model.cpt m1 t + BitVec.ofNat 64 (8 * j)) = colW m0 t j
    have hj' : j < colL m0 t := by rw [← h2]; exact hj
    rw [h1]
    exact (word_of_agree (hpre.cNw t h) (by omega) fun p hp =>
      hti.toIn.shared p (.inl (.inr (.inr (.inl ⟨t, h, hp⟩))))).trans (atd_cword hpre hA h (by omega))
  · show word m1.dmem (NC39Model.loP m1 + BitVec.ofNat 64 (16 * j + 8 * e')) = _
    rw [hS.qloP]
    rw [show (ins39 m1).loL = NC39Model.loL m1 from rfl, hS.qloL] at hj
    obtain ⟨t0, t8⟩ := ht.lT j hj
    show _ = if e' = 0 then (loT m0 j).1 else (loT m0 j).2
    rcases (show e' = 0 ∨ e' = 1 by omega) with rfl | rfl
    · rw [lw _ (by omega)]
      simpa using t0
    · rw [lw _ (by omega)]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at t8
      simpa using t8
  · show word128 m1.dmem (NC39Model.hiP m1 + BitVec.ofNat 64 (16 * h)) = toV (hiT m0 h)
    have hh' : h < 2 ^ nh m0 := by
      rw [show (ins39 m1).hiL = NC39Model.hiLW m1 from rfl, hS.qhiLW, n64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega))] at hh
      exact hh
    obtain ⟨t0, t8⟩ := ht.hT h hh'
    rw [hS.qhiP]
    unfold word128 toV
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hw _ (by omega), hw _ (by omega), ← t0]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at t8
    rw [← t8]

end

end

end X86.Pilot.EqSums
