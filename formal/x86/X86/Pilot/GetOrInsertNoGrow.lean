module

public import X86.Pilot.GetOrInsertEntry

/-!
# `cpu::hints::WordMap::get_or_insert` without a rehash

`wA`'s first leaf, at the final `slot` call with the old table: `AtFin` (`noGrow`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- The header's words kept by the entry walk. -/
theorem hdrKeep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun q => (G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 168)) {o : Nat}
    (ho : o + 8 ≤ 32) : word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun b hb hx => (frG hpre hx).1 ((inRange_iff hpre.hNw).mpr (by
    have hnw := hpre.hNw
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega))

omit [XHostV] in
/-- The old table's bytes miss the entry walk's frame. -/
theorem tblMiss {m : MachineData} (hpre : Pre m) (hn : nOf m ≠ 0) {i b : Nat} (hi : i < nOf m) (hb : b < 24) :
    ¬((G m).toNat + 8 ≤ (ptrW m + BitVec.ofNat 64 (24 * i + b)).toNat ∧
      (ptrW m + BitVec.ofNat 64 (24 * i + b)).toNat < (G m).toNat + 168) := by
  have T := hpre.tbl hn
  have tw := T.tW
  have tnw := T.nw
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  unfold Apart at tw
  unfold NoWrap at tnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **No rehash**: `wA`'s call leaf is at `AtFin` with the old table. -/
theorem noGrow {k : Nat} {m : MachineData} (hpre : Pre m) {st1 : MachineState} (hm1 : Match (EA k m) wA.S0 st1.data)
    (hng : ¬grOf m) : AtFin m (ptrW m) st1.data := by
  have hwf := EA_wf (k := k) hpre
  ok_split wA_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  have hf := EA_frame hpre hm1 a12 (by decide)
  have hk := hm1.kept hwf
  have hn : nOf m ≠ 0 := by unfold grOf grows at hng; omega
  have T := hpre.tbl hn
  have hnn : nnOf m = nOf m := by unfold nnOf n1; simp only [show ¬grows (nOf m) (lenOf m) from hng, ↓reduceIte]
  have hnW : nW m = BitVec.ofNat 64 (nnOf m) := by
    rw [hnn]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, nOf, Nat.mod_eq_of_lt (nW m).isLt]
  have hsl : ∀ i < nOf m, ∀ b < 24, ¬((G m).toNat + 8 ≤ (ptrW m + BitVec.ofNat 64 (24 * i + b)).toNat ∧
      (ptrW m + BitVec.ofNat 64 (24 * i + b)).toNat < (G m).toNat + 168) := fun i hi b hb => tblMiss hpre hn hi hb
  have h0 := hdrKeep hpre hf (o := 0) (by decide)
  rw [add_ofNat_zero] at h0
  refine ⟨(reg_of hm1 a4).trans (EA_load hpre (by decide)), (reg_of hm1 a3).trans ((EA_load hpre (by decide)).trans
    hnW), reg_of hm1 a2, reg_of hm1 a5, (reg_of hm1 a7).trans (EA_load hpre (by decide)),
    (reg_of hm1 a8).trans ((EA_load hpre (by decide)).trans hnW), reg_of hm1 a1, (reg_of hm1 a9).trans (ptr0 rfl),
    (reg_of hm1 a10).trans (EA_load hpre (by decide)), (reg_of hm1 a6).trans (eval_ptr rfl 8),
    EA_words hpre hm1 a11 a13, hm1.df, fun q _ hs => hk q hs, h0.trans (hpre.cap.trans hnW),
    hdrKeep hpre hf (by decide), (hdrKeep hpre hf (by decide)).trans hnW, hdrKeep hpre hf (by decide),
    fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun hg => absurd hg hng, fun _ => ⟨rfl, ?_⟩⟩,
    hf.mono fun q hq => .inr (.inr (.inr (.inr (frG hpre hq).2.2.2)))⟩
  · rw [hnn] at hi
    rw [tag_congr hf (hsl i hi)]
    exact T.tags i hi
  · rw [hnn] at hi
    rw [view_congr hf (hsl i hi)]
    unfold tbl1
    simp only [show ¬grows (nOf m) (lenOf m) from hng, ↓reduceIte]
    rfl
  · rw [hnn]; exact T.map.of_kept hk
  · rw [hnn]; exact T.nw
  · rw [hnn]; exact T.tW
  · rw [hnn]; exact T.th
  · rw [hnn]; exact T.tG
  · exact live_eq hf fun i hi hx => (frG hpre hx).2.1 ((inRange_iff base_nw).mpr (by
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      rw [toNat_add_ofNat _ _ (by omega)]
      omega))

end

end

end X86.Pilot.GetOrInsert
