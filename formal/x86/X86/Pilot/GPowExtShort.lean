module

public import X86.Pilot.GPowExtInv
public import X86.Cfg.Tac2

/-!
# `GPow::extend` without growth

`upto < len`: the entry walk at most writes `len = upto + 1` and the frame; `Inv.short` gives the loop's invariant
past `upto` there, so the postcondition follows by `post_of_inv`.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

/-- The old powers below the old length. -/
theorem powM_lt {p : Nat → BitVec 64} {a : Nat} : ∀ {j}, j < a → powM p a j = p j
  | 0, _ => rfl
  | j + 1, h => by simp only [powM, h, ↓reduceIte]

section
variable [AllocModel]

/-- What the short walk may write: the window and `len`. -/
def XS (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (WE m) (stack + 280) q ∨ InRange (selfOf m + BitVec.ofNat 64 16) 8 q

/-- A range apart from the window and the headers misses `XS`. -/
theorem notXS {m : MachineData} (hpre : Pre m) {b : BitVec 64} {k : Nat} (hb : NoWrap b k)
    (h1 : Apart b k (WE m) (stack + 288)) (h2 : Apart b k (selfOf m) 88) : ∀ i < k, ¬XS m (b + BitVec.ofNat 64 i) := by
  have sn := hpre.gp.sNw
  intro i hi hx
  rcases hx with hx | hx
  · exact not_inRange_of_apart (h1.mono (Nat.le_refl _) (by omega)) hb (hpre.wNw.mono (by omega)) hi hx
  · exact not_inRange_of_apart (apart_part h2.symm sn (o := 16) (k := 8) (by omega) (by omega)).symm hb
      (sn.shift (by omega) (by omega)) hi hx

/-- **The loop's invariant past `upto`** when the walk only set `len = upto + 1 ≤ len`. -/
theorem Inv.short {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (XS m))
    (hk : Kept m.dmem d) (hlen : lenW d (selfOf m) = upOf m + 1) (hu : upOf m < a0 m) :
    Inv m (upOf m + 1) (upOf m + 1) d := by
  have gp := hpre.gp
  have aw := hpre.aw
  have sn := gp.sNw
  have wn := hpre.wNw
  have sW := aw.hs
  have hsp := hpre.sp
  unfold NoWrap at sn wn
  unfold Apart at sW
  have hWE : (WE m).toNat = (rspOf m).toNat - (stack + 280) := toNat_below hpre.sp
  have s16 : (selfOf m + BitVec.ofNat 64 16).toNat = (selfOf m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hh : ∀ i < 16, ¬XS m (selfOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    have e : (selfOf m + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx
    · rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)), e] at hx
      omega_only [hx, sW, hi]
    · rw [inRange_iff (gp.sNw.shift (by omega) (by omega)), e, s16] at hx
      omega_only [hx, hi]
  have h0 : word d (selfOf m) = word m.dmem (selfOf m) := hf.word fun i hi => hh i (by omega)
  have h8 : ptrW d (selfOf m) = ptrW m.dmem (selfOf m) := hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hh _ (by omega)
  have hc : capW d (selfOf m) = capW m.dmem (selfOf m) := by unfold capW; rw [h0]
  have hsG := gp.sG
  have wG := hpre.wG
  unfold Apart at hsG wG
  have bn := base_nw (self := inferInstance)
  unfold NoWrap at bn
  have hlv : ∀ q, live d q = live m.dmem q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx
    · rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)), e] at hx
      omega_only [hx, wG, hi]
    · rw [inRange_iff (gp.sNw.shift (by omega) (by omega)), e, s16] at hx
      omega_only [hx, hsG, hi]
  have h56 : ∀ i < 32, ¬XS m (selfOf m + BitVec.ofNat 64 56 + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e : (selfOf m + BitVec.ofNat 64 (56 + i)).toNat = (selfOf m).toNat + (56 + i) :=
      toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx
    · rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)), e] at hx
      omega_only [hx, sW, hi]
    · rw [inRange_iff (gp.sNw.shift (by omega) (by omega)), e, s16] at hx
      omega_only [hx, hi]
  have hP0 := notXS hpre gp.pNw aw.hp gp.pS
  have hle := gp.lenle
  have hpw : ∀ j < a0 m, pw d (selfOf m) j = pw m.dmem (selfOf m) j := fun j hj => by
    unfold pw
    rw [h8]
    refine hf.word fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hP0 _ (by unfold a0 at hj; omega)
  obtain ⟨hcrs, hcIs, hcP⟩ := gp.crs.keep hf (fun q hq => ⟨fun h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact h56 _ hlt hq, fun hn h => by
      obtain ⟨-, t2, -⟩ := gp.crs.tbl hn
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact notXS hpre t2 (aw.hc hn) (gp.cS hn) _ hlt hq⟩) fun _ => hlv _
  have hN := hcIs.1
  have hL := hcIs.2.1
  refine ⟨⟨hf.mono fun q hq => ?_, fun q _ h => hk q h, fun q _ _ => hlv q⟩, hlen,
    by rw [hc]; unfold a0 at hu; omega, by rw [hc]; exact gp.capOk, by rw [h8]; exact gp.pNz,
    by rw [h8, hc, hlv]; exact gp.pLive, by rw [h8, hc]; exact gp.pMap.of_kept hk, by rw [h8, hc]; exact gp.pNw,
    by rw [h8, hc]; exact gp.pG, by rw [h8, hc]; intro i hi; exact .inl (.inl (inRange_add gp.pNw hi)),
    fun j hj => by rw [hpw j (by omega), powM_lt (by omega)]; rfl, hcrs, ?_, ?_, ?_, fun hn => ?_⟩
  · rcases hq with hq | hq
    · exact .inr (.inr (.inr (.inr (.inl hq))))
    · exact .inl (hq.widen (by omega) (gp.sNw.mono (by omega)) (by omega))
  · have e : upOf m + 1 - a0 m = 0 := by omega
    rw [e]
    exact hcIs
  · rw [hcP, hN]
    intro i hi
    have hn : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 := by
      intro h0
      simp only [stOf, h0] at hi
      omega
    exact .inl (.inr (inRange_add (gp.crs.tbl hn).2.1 hi))
  · rw [hL]
    exact Nat.le_add_right _ _
  · rw [hcP, hN, h8, hc]
    rw [hN] at hn
    exact (gp.pC hn).symm

end

end

end X86.Pilot.GPowX
