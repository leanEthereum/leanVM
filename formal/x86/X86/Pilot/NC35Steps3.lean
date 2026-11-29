module

public import X86.Pilot.NC35Steps2

/-!
# `Terms::project`'s pool task (`New_call_35`): the store's invariant

`inv_store`: past task `task`'s body (`At852`, relative to the head's memory `d0`) and the store of its vector at
output slot `task`, the slots `s..task + 1` done and every byte outside `XT m (task + 1)` as at the entry.
-/

namespace X86.Pilot.NC35Steps3

open X86.Sym X86.Cfg X86.Pilot.NC35Model X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Alloc X86.AllocModel

@[expose] public section

theorem toNat_eq0 {x : BitVec 64} (h : x = 0) : x.toNat = 0 := by
  subst h
  rfl

theorem pos16 {x : BitVec 64} (h : x ≠ 0) : 0 < 16 * x.toNat := by
  have : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (h'.trans (toNat_eq0 rfl).symm))
  omega

variable [AllocModel]

/-- A word of a slot's block, kept by what the body and the store write. -/
theorem blk_word {m : MachineData} (hpre : Pre m) {d0 d2 : DataMem} {task : Nat} (h3 : sOf m ≤ task)
    (h4 : task < eOf m) {p : BitVec 64} {n : Nat} (hB : Blk m d0 p n) (hY : SameOutside d0 d2 (Y m d0 task)) {o : Nat}
    (ho : o + 8 ≤ n) : word d2 (p + BitVec.ofNat 64 o) = word d0 (p + BitVec.ofNat 64 o) :=
  hY.word fun j hj => by
    rw [add_off]
    exact nY_blk hpre h3 h4 hB (by omega_only [ho, hj])

/-- **The store's invariant**. -/
theorem inv_store {m : MachineData} (hpre : Pre m) {V : MachineData → Nat → Nat → BitVec 64} {task : Nat}
    {d0 d1 d2 : DataMem} (hlo : sOf m ≤ task) (hhi : task < eOf m) (hD0 : Done m V d0 task)
    (hF0 : SameOutside m.dmem d0 (XT m task)) (hK0 : Kept m.dmem d0)
    (fr : SameOutside d0 d1 (fun q => InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d0.get? q = none))
    (kp : Kept d0 d1) (lv : ∀ q, (d0.get? q).isSome → live d1 q = live d0 q) (res : Res m V task d0 d1)
    (hf2 : SameOutside d1 d2 (InRange (outE m task) 24)) (hk2 : Kept d1 d2)
    (h0 : word d2 (outE m task) = fwd m d1 1696) (h8 : word d2 (outE m task + BitVec.ofNat 64 8) = fwd m d1 1704)
    (h16 : word d2 (outE m task + BitVec.ofNat 64 16) = fwd m d1 1712) :
    Done m V d2 (task + 1) ∧ SameOutside m.dmem d2 (XT m (task + 1)) := by
  obtain ⟨o0, k0, b0, oK, oG, kG⟩ := nums hpre
  have eT := out_nat hpre hlo hhi
  have hY : SameOutside d0 d2 (Y m d0 task) := (fr.trans hf2).mono fun q h => by
    rcases h with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hlv2 : ∀ q, live d2 q = live d1 q := MallocKit.live_eq hf2 fun i hi h => by
    rw [inRange_iff (by omega_only [o0, eT, hlo, hhi]), toNat_add_ofNat _ _ (by omega_only [b0, hi]), eT] at h
    omega_only [h, oG, hlo, hhi, hi]
  have hk : Kept d0 d2 := kp.trans hk2
  have wOld : ∀ b', sOf m ≤ b' → b' < task → ∀ o, o + 8 ≤ 24 →
      word d2 (outE m b' + BitVec.ofNat 64 o) = word d0 (outE m b' + BitVec.ofNat 64 o) :=
    fun b' h1 h2 o ho => hY.word fun j hj => by
      rw [add_off]
      exact nY_out hpre hK0 h1 (by omega_only [h2, hhi]) hlo hhi (by omega_only [h2]) (by omega_only [ho, hj])
  have hcap : ∀ b', sOf m ≤ b' → b' < task → capS m d2 b' = capS m d0 b' := fun b' h1 h2 => by
    have := wOld b' h1 h2 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hptr : ∀ b', sOf m ≤ b' → b' < task → slotP m d2 b' = slotP m d0 b' := fun b' h1 h2 =>
    wOld b' h1 h2 8 (by decide)
  have hc2 : capS m d2 task = fwd m d1 1696 := h0
  have hp2 : slotP m d2 task = fwd m d1 1704 := h8
  have nbM : fwd m d1 1696 ≠ 0 → ∀ i < 16 * (fwd m d1 1696).toNat,
      m.dmem.get? (fwd m d1 1704 + BitVec.ofNat 64 i) = none := fun hc i hi => by
    have hf := (res.blk hc).fresh i hi
    cases hq : m.dmem.get? (fwd m d1 1704 + BitVec.ofNat 64 i) with
    | none => rfl
    | some v => exact (some_none (hK0 _ (by rw [hq]; rfl)) hf).elim
  have hS : Slot m V d2 task := by
    refine ⟨h16.trans res.len, by rw [hc2]; exact res.cap, by rw [hc2]; exact res.c63, fun hc => ?_, fun i hi => ?_⟩
    · rw [hc2] at hc
      have hN := res.blk hc
      rw [hc2, hp2]
      exact ⟨hN.ne, hN.nw, hN.map.of_kept hk2, hN.rg, nbM hc, (hlv2 _).trans hN.lv⟩
    · have hc : fwd m d1 1696 ≠ 0 := by
        intro h
        have := res.cap
        rw [toNat_eq0 h] at this
        omega_only [this, hi]
      rw [hp2, hf2.word fun j hj hin => ?_]
      · exact res.val i hi
      rw [add_off] at hin
      exact (none_not hpre (nbM hc _ (by omega_only [hi, res.cap, hj]))).2 (slot_in hpre hlo hhi hin)
  refine ⟨⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hc1 hc2' => ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge b' task with h | h
    · have hS0 := hD0.slot b' h1 h
      refine ⟨?_, by rw [hcap b' h1 h]; exact hS0.cap, by rw [hcap b' h1 h]; exact hS0.c63, fun hc => ?_,
        fun i hi => ?_⟩
      · rw [wOld b' h1 h 16 (by decide)]
        exact hS0.len
      · rw [hcap b' h1 h] at hc ⊢
        rw [hptr b' h1 h]
        have hB := hS0.blk hc
        have hp0 : (d0.get? (slotP m d0 b')).isSome := by
          have := hB.map 0 (pos16 hc)
          rwa [BitVec.add_zero] at this
        exact ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, (hlv2 _).trans ((lv _ hp0).trans hB.lv)⟩
      · have hc : capS m d0 b' ≠ 0 := by
          intro h'
          have := hS0.cap
          rw [toNat_eq0 h'] at this
          omega_only [this, hi]
        rw [hptr b' h1 h, blk_word hpre hlo hhi (hS0.blk hc) hY (by omega_only [hi, hS0.cap])]
        exact hS0.val i hi
    · obtain rfl : b' = task := by omega_only [h, h2]
      exact hS
  · rcases Nat.lt_or_ge b2 task with h | h
    · have e1 := hcap b1 h1 (by omega_only [h2, h])
      have e2 := hcap b2 (by omega_only [h1, h2]) h
      rw [e1] at hc1 ⊢
      rw [e2] at hc2' ⊢
      rw [hptr b1 h1 (by omega_only [h2, h]), hptr b2 (by omega_only [h1, h2]) h]
      exact hD0.ap b1 b2 h1 h2 h hc1 hc2'
    · obtain rfl : b2 = task := by omega_only [h, h3]
      have e1 := hcap b1 h1 h2
      rw [e1] at hc1 ⊢
      rw [hc2] at hc2' ⊢
      rw [hptr b1 h1 h2, hp2]
      have hB := (hD0.slot b1 h1 h2).blk hc1
      have hN := res.blk hc2'
      exact apart_fresh hB.map hB.nw (pos16 hc1) hN.fresh hN.nw (pos16 hc2')
  · refine (hF0.trans hY).mono fun q hq => ?_
    rcases hq with hq | hq | hq | hq | hq
    · exact xt_mono hpre hhi hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inl hq)
    · by_cases hm : m.dmem.get? q = none
      · exact .inr (.inr (.inr hm))
      · by_cases hx : XT m task q
        · exact xt_mono hpre hhi hx
        · have := hF0 q hx
          rw [hq] at this
          exact absurd this.symm hm
    · refine .inl ?_
      rw [inRange_iff (by omega_only [o0, eT, hlo, hhi]), eT] at hq
      rw [inRange_iff (by omega_only [o0, hhi])]
      omega_only [hq, hlo]

end

end X86.Pilot.NC35Steps3
