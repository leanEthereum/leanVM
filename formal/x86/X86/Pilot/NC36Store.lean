module

public import X86.Pilot.NC36Turn

/-!
# The claim blocks task: the store of slot `i`

`stored`: a change confined to output slot `i` that writes `ClaimBlocks { gamma: Vec { cap: c, ptr: p, len }, range:
first..last }` there takes `Cur` (claim `i`'s `gamma` in the frame) to the slots `s..i + 1` done.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.BasisEq (fresh_out inR_mono)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Slot `i` stored**: the slots `s..i + 1` done. -/
theorem stored {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat} {d d1 : MachineData}
    (hC : Cur m i p c d) (hfr : SameOutside d.dmem d1.dmem (InRange (outE m i) 40)) (hk : Kept d.dmem d1.dmem)
    (hdf : d1.df = d.df) (w0 : word d1.dmem (outE m i) = BitVec.ofNat 64 c)
    (w8 : word d1.dmem (outE m i + BitVec.ofNat 64 8) = p)
    (w16 : word d1.dmem (outE m i + BitVec.ofNat 64 16) = BitVec.ofNat 64 (G m))
    (w24 : word d1.dmem (outE m i + BitVec.ofNat 64 24) = BitVec.ofNat 64 (firstNZ (gam m i) (G m)))
    (w32 : word d1.dmem (outE m i + BitVec.ofNat 64 32) = BitVec.ofNat 64 (lastE (gam m i) (G m))) :
    Bs m (i + 1) d1 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hi1 := hC.si
  have hi2 := hC.ie
  have hkm := hC.bs.cf.kept
  have eOi : (outE m i).toNat = (outE m (sOf m)).toNat + 40 * (i - sOf m) := outE_nat hpre hi1 hi2
  have hon := hpre.oNw
  unfold NoWrap at hon
  have hie : 40 * (i - sOf m) + 40 ≤ 40 * (eOf m - sOf m) := by
    have := Nat.mul_le_mul_left 40 (show i - sOf m + 1 ≤ eOf m - sOf m by omega)
    omega
  have aOW := hpre.oW
  have aOG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at aOW aOG
  unfold NoWrap at b0
  rw [g1] at aOW
  have oiM : Mapped m.dmem (outE m i) 40 := by
    rw [outE_s hi1]
    exact hpre.oMap.shift hie
  have hlv : ∀ q, live d1.dmem q = live d.dmem q := MallocKit.live_eq hfr fun j hj h => by
    rw [inRange_iff (by omega_only [eOi, hon, hie]), eOi, toNat_add_ofNat _ _ (by omega_only [b0, hj])] at h
    omega_only [h, aOG, hj, hie]
  have hY : ∀ a, InRange (outE m i) 40 a → InRange base size a ∨ InRange (W 488 m) (stack + 496) a ∨
      d.dmem.get? a = none ∨ InRange (outE m i) (40 * (eOf m - i)) a := fun a h =>
    .inr (.inr (.inr (inR_mono h (by
      have := Nat.mul_le_mul_left 40 (show 1 ≤ eOf m - i by omega)
      omega))))
  have hd := Done.keep hpre hkm hC.bs.done hi1 (Nat.le_of_lt hi2) hfr hY hk fun q _ => hlv q
  have hcap : capS m d1.dmem i = c := by
    unfold capS
    rw [w0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hC.c63; omega)]
  have hptr : ptrS m d1.dmem i = p := w8
  have hB := hC.blk
  have hS : Slot m d1.dmem i := by
    refine ⟨by rw [hcap]; exact hC.cl, by rw [hcap]; exact hC.c63, ?_, w16, ?_, w24, w32⟩
    · rw [hcap, hptr]
      exact ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, by rw [hlv]; exact hB.lv⟩
    · rw [hptr]
      intro t ht
      have hcl := hC.cl
      have hbw : ∀ o, o + 8 ≤ c * 16 →
          word d1.dmem (p + BitVec.ofNat 64 o) = word d.dmem (p + BitVec.ofNat 64 o) :=
        fun o ho => hfr.word fun j hj h => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          exact fresh_out hB.fr oiM (by omega) h
      obtain ⟨t0, t1⟩ := hC.tbl t ht
      refine ⟨(hbw _ (by omega)).trans t0, ?_⟩
      rw [← add_ofNat_add, hbw _ (by omega), add_ofNat_add]
      exact t1
  refine ⟨CallFrame.keep hC.bs.cf hfr (fun w hw j hj hx => ?_) hdf hk,
    ⟨fun i' h1 h2 => ?_, fun i1 i2 h1 h2 h3 => ?_⟩, (hC.bs.fr.trans hfr).mono fun a h => ?_,
    fun a ha => by rw [hlv]; exact hC.bs.lv a ha⟩
  · have ho : 32 ≤ w.1 ∧ w.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [eOi, hon, hie]), eOi,
      toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, ho, hj]), g2] at hx
    omega_only [hx, aOW, g0, ho, hj, hie]
  · rcases Nat.lt_or_ge i' i with h | h
    · exact hd.slot i' h1 h
    · rw [show i' = i by omega]
      exact hS
  · rcases Nat.lt_or_ge i2 i with h | h
    · exact hd.ap i1 i2 h1 h2 h
    · have hi : i2 = i := by omega
      subst hi
      obtain ⟨ec, ep⟩ := pc_keep hpre hkm hi1 hfr hY h1 h2 (Nat.le_of_lt hi2)
      rw [ec, ep, hcap, hptr]
      exact hC.ap i1 h1 h2
  · rcases h with (h | h | h | h) | h
    · exact .inl (inR_mono h (Nat.mul_le_mul_left _ (by omega)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · refine .inl ?_
      rw [inRange_iff (by omega_only [eOi, hon, hie]), eOi] at h
      rw [inRange_iff (by
        have := Nat.mul_le_mul_left 40 (show i + 1 - sOf m ≤ eOf m - sOf m by omega)
        omega)]
      have : 40 * (i + 1 - sOf m) = 40 * (i - sOf m) + 40 := by omega
      omega

end

end

end X86.Pilot.NC36Model
