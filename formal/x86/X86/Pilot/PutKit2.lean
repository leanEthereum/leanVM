module

public import X86.Pilot.PutKit

/-!
# `Mem::put`: after a `store` call

`storeAfter`: `store`'s contract from the frame, in the loop's terms: the tag 1 only on the model's conflict; else the
model's `store` gives the decoded `Mem` after, the linked byte, the invariant, the effect from the entry; window bytes
other than the result's and `store`'s stack kept, live blocks off the `Mem` kept, data memory kept off the entry's
`Mem`, the callee-saved registers and DF.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel] {m : MachineData}

/-- A frame byte outside the result is not `store`'s. -/
theorem notSY (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) {o : Nat} (ho : o = 16 ∨ o = 48)
    (hdi : reg s .rdi = F m + BitVec.ofNat 64 o) {t : Nat} (ht : t < o ∨ o + 16 ≤ t) (ht' : t < 120) :
    ¬SY s (F m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hcs : cStk = 4096 := rfl
  have hW424 : (W 424 s).toNat = (rspOf m).toNat - (stack + 536) := by
    unfold W; rw [hsp, toNat_below (by omega_only [g2, g3]), g2]; omega_only [g3]
  have hT : (F m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 112 + t := by
    rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht']), g2]
  have hO : (F m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 112 + o := by
    rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ho]), g2]
  unfold SY Store.outOf
  rw [hdi]
  rintro (h | h)
  · rw [X86.Sym.inRange_iff (by rw [hO]; omega_only [g3, g4, g1, hcs, ho]), hO, hT] at h
    omega_only [h, ht, g3]
  · rw [X86.Sym.inRange_iff (by rw [hW424]; omega_only [g3, g4, g1, hcs]), hW424, hT] at h
    omega_only [h, g3]

/-- `store`'s writes beyond the `Mem` lie in the window. -/
theorem syWin (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) {o : Nat} (ho : o = 16 ∨ o = 48)
    (hdi : reg s .rdi = F m + BitVec.ofNat 64 o) {q : BitVec 64} (h : SY s q) : Win m q := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hcs : cStk = 4096 := rfl
  have hW424 : (W 424 s).toNat = (rspOf m).toNat - (stack + 536) := by
    unfold W; rw [hsp, toNat_below (by omega_only [g2, g3]), g2]; omega_only [g3]
  have hO : (F m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 112 + o := by
    rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ho]), g2]
  unfold SY Store.outOf at h
  rw [hdi] at h
  rcases h with h | h
  · rw [X86.Sym.inRange_iff (by rw [hO]; omega_only [g3, g4, g1, hcs, ho]), hO] at h
    exact win_of hpre (by omega_only [h, g3]) (by omega_only [h, g3, ho])
  · rw [X86.Sym.inRange_iff (by rw [hW424]; omega_only [g3, g4, g1, hcs]), hW424] at h
    exact win_of hpre (by omega_only [h, g3]) (by omega_only [h, g3])

/-- **After a `store` call from the frame**: see the module doc. -/
theorem storeAfter (hpre : Pre m) {s s' : MachineData} (hsp : rspOf s = F m) {o : Nat} (ho : o = 16 ∨ o = 48)
    (hdi : reg s .rdi = F m + BitVec.ofNat 64 o) (hsi : reg s .rsi = MOf m) (hi : MemInv s.dmem (MOf m))
    (hhd : HdrApart s.dmem (MOf m)) (he : Eff m.dmem s.dmem (MOf m) (X0 m))
    (hk : KeptOut m.dmem s.dmem (InMem m.dmem (MOf m))) (hdf : s.df = m.df) (hq : Store.PostX s s') :
    (wordN s'.dmem (F m + BitVec.ofNat 64 o) 1 = 1#64 →
      ∃ f, MemW.store (memOf s.dmem (MOf m)) (Store.cOf s) (sv s) = .error f) ∧
    (wordN s'.dmem (F m + BitVec.ofNat 64 o) 1 ≠ 1#64 → ∃ lk : Bool,
      MemW.store (memOf s.dmem (MOf m)) (Store.cOf s) (sv s) = .ok (lk, memOf s'.dmem (MOf m)) ∧
      wordN s'.dmem (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 1) 1 = (if lk then 1#64 else 0#64) ∧
      MemInv s'.dmem (MOf m) ∧ HdrApart s'.dmem (MOf m) ∧ Eff m.dmem s'.dmem (MOf m) (X0 m) ∧
      NewB s.dmem s'.dmem (MOf m)) ∧
    (∀ q, Win m q → ¬SY s q → (s.dmem.get? q).isSome → s'.dmem.get? q = s.dmem.get? q) ∧
    (∀ q, ¬Near s.dmem (MOf m) q → ¬SY s q → (s.dmem.get? q).isSome → s'.dmem.get? q = s.dmem.get? q) ∧
    (∀ q n, 0 < n → live s.dmem q = some n → Mapped s.dmem q n →
      (∀ i < n, ¬InMem s.dmem (MOf m) (q + BitVec.ofNat 64 i)) → live s'.dmem q = some n) ∧
    KeptOut m.dmem s'.dmem (InMem m.dmem (MOf m)) ∧
    (∀ r, calleeSaved r = true → reg s' r = reg s r) ∧ s'.df = m.df := by
  have hM : Store.MOf s = MOf m := hsi
  have hOut : Store.outOf s = F m + BitVec.ofNat 64 o := hdi
  have hP := storePre hpre hsp ho hdi hsi hi he hk hdf
  have hY : ∀ q, SY s q → ¬Near s.dmem (Store.MOf s) q := fun q h => by
    rw [hM]; exact win_near hpre he (syWin hpre hsp ho hdi h)
  rw [hM] at hY
  obtain ⟨hE, hO, hK, hL, hsv⟩ := store_step hP hq (by rw [hM]; exact hi) (by rw [hM]; exact hhd)
    (by rw [hM]; exact hY)
  rw [hM, hOut] at hE hO
  rw [hM] at hK hL hsv
  refine ⟨hE, fun h => ?_, fun q hw hs hq' => hK q (win_near hpre he hw) hs hq', hK, hL, fun q hq hs => ?_,
    hsv.1, hsv.2.2.trans hdf⟩
  · obtain ⟨lk, h1, -, h3, h4, h5, h6⟩ := hO h
    exact ⟨lk, h1, h3, h4, h5, he.trans (h6.monoX fun q h => .inl (syWin hpre hsp ho hdi h)), h6.new⟩
  · have hs1 := hk q hq hs
    by_cases ha : InArr s.dmem (MOf m) q
    · rcases he.inMem ⟨_, mem_arr, ha⟩ with h | h
      · exact absurd h hq
      · rw [h] at hs; exact absurd hs (by decide)
    · exact hsv.2.1 q ha hs1

end

end X86.Pilot.Put
