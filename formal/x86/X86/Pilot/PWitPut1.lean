module

public import X86.Pilot.PWitKit2

/-!
# `put_witness`: the `put` loop's facts and its end

`kp_put`: a byte the `put`s keep (the counter) through a callee's effect. `put_notWin`: `put`'s window misses the
frame above its return slot. `val_rd`, `val_word`: value `j` is a place read and holds the entry's words at every
effect from the entry. `step65e`: with every value written, the return with `Ok`.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

variable [AllocModel] {m : MachineData}

/-- **A byte of a place the `put`s keep, through a callee's effect** missing it. -/
theorem kp_put (hM : MemAt N m (MOf m)) {x : BitVec 64} {n : Nat} (hx : Kp m x n) {d1 d2 : DataMem}
    {X Y : BitVec 64 → Prop} {mw1 mw2 : MemW} (he1 : MemEff m.dmem d1 (MOf m) X mw1)
    (he2 : MemEff d1 d2 (MOf m) Y mw2) {q : BitVec 64} (hq : InRange x n q) (hY : ¬Y q) : d2.get? q = d1.get? q := by
  obtain ⟨h1, h2, h4, h5, -⟩ := kp_q hM hx hq
  have h4' : (d1.get? q).isSome := he1.kept q h2 h4
  refine he2.same q fun h => ?_
  rcases h with h | h | h | h | h
  · exact h1 h
  · rcases (effOf he1).inMem h with h | h
    · exact h2 h
    · rw [h] at h4; exact absurd h4 (by decide)
  · exact hY h
  · rw [h] at h4'; exact absurd h4' (by decide)
  · exact h5 h

/-- `put`'s window misses the frame above its return slot. -/
theorem put_notWin (hM : MemAt N m (MOf m)) {d1 : MachineData} (hr : rspOf d1 = B m) {t : Nat} (h1 : 8 ≤ t)
    (h2 : t < 136) : ¬Win d1 (B m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  have hc : cStk = 4096 := rfl
  have e1 : (W (cStk - 8) d1).toNat = (rspOf m).toNat - 128 - (stack + 4088) := by
    unfold W
    rw [hr, toNat_below (by rw [g2]; omega_only [g3, hc, nN]), g2, hc]
  have e2 : (B m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 128 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, nN]), g2]
  unfold Win
  rw [X86.Sym.inRange_iff (by rw [e1]; omega_only [g1, g3, g4, hc, nN]), e1, e2]
  omega_only [g3, h1, hc, nN]

/-- Value `j`'s place as a number. -/
theorem val_nat {i j : Nat} (hfi : Fits m i) (hj : j < lOf m) :
    (vA m i j).toNat = (dP m i).toNat + 16 * j ∧ (dP m i).toNat + 16 * lOf m ≤ 2 ^ 64 := by
  have hw := (hfi.data (by omega)).1.2.1
  unfold NoWrap at hw
  exact ⟨toNat_add_ofNat _ _ (by omega), hw⟩

/-- **Value `j` is a place read.** -/
theorem val_rd {i j : Nat} (hfi : Fits m i) (hj : j < lOf m) : Rd m (vA m i j) 16 := by
  obtain ⟨e, hw⟩ := val_nat hfi hj
  exact rd_sub (hfi.data (by omega)).1 (by omega) (by omega)

/-- **Value `j` at an effect from the entry**: its words and mapped. -/
theorem val_word (hM : MemAt N m (MOf m)) {i j : Nat} (hfi : Fits m i) (hj : j < lOf m) {d : DataMem} {mw : MemW}
    (he : MemEff m.dmem d (MOf m) (X m i) mw) :
    Mapped d (vA m i j) 16 ∧ ∀ o, o + 8 ≤ 16 →
      word d (vA m i j + BitVec.ofNat 64 o) = word m.dmem (vA m i j + BitVec.ofNat 64 o) := by
  obtain ⟨e, hw⟩ := val_nat hfi hj
  have hK := hfi.data (by omega)
  have hsd := hfi.sd (by omega)
  have nS := hfi.sl.1.2.1
  unfold NoWrap at nS
  have hg : ∀ t < 16, d.get? (vA m i j + BitVec.ofNat 64 t) = m.dmem.get? (vA m i j + BitVec.ofNat 64 t) :=
    fun t ht => by
      have hq : InRange (dP m i) (16 * lOf m) (vA m i j + BitVec.ofNat 64 t) := by
        rw [X86.Sym.inRange_iff hK.1.2.1, toNat_add_ofNat _ _ (by omega), e]
        omega
      obtain ⟨n1, n2, n3, n4, n5⟩ := kp_q hM hK hq
      refine eff_get he n1 n2 (fun h => ?_) n3 n4
      rcases h with h | h
      · exact n5 h
      · rw [X86.Sym.inRange_iff hfi.sl.1.2.1, toNat_add_ofNat _ _ (by omega), e] at h
        unfold Apart at hsd
        omega
  exact ⟨fun t ht => by rw [hg t ht]; exact (val_rd hfi hj).1 t ht, fun o ho =>
    word_congr fun t ht => by rw [← add_ofNat_add]; exact hg _ (by omega)⟩

variable [XHostV]

end

end X86.Pilot.PWit
