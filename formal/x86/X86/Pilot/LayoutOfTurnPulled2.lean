module

public import X86.Pilot.LayoutOfTurnPulled
public import X86.Pilot.LayoutOfTurnS107c

/-!
# `cpu::layout::layout_of`: the pulled side's slice in the frame

At the pulled side's `from_iter`, the frame's 16 slots at 504 holding the bytes of the `C`s at `srcP`: the slice's
first `len` elements decode to the flush's pulled `C`s, of depth at most 8 (`pulled_slots`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- A static `C`'s byte misses what the function writes. -/
theorem zr_notWr {m : MachineData} (hpre : Pre m) {x : BitVec 64} (hz : Zr m x) (hs : (m.dmem.get? x).isSome) :
    ¬Wr m x := fun hx => by
  rcases hx with hx | hx | hx | hx
  · exact hz.2.2.1 hx
  · exact zr_notW hz hpre.wNw hx
  · exact hz.2.1 hx
  · rw [hx] at hs; exact absurd hs (by decide)

/-- **The pulled side's slice** at the frame's 504 in `d1`: the flush's first `len` pulled `C`s. -/
theorem pulled_slots {m : MachineData} (hpre : Pre m) {t i : Nat} (ht : t < 6) (hi : i < nFl t) {d1 : DataMem}
    (hfr1 : SameOutside m.dmem d1 (Wr m))
    (hsl : ∀ s < 16, ∀ b < 24, d1.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
      m.dmem.get? (srcP m t i 2 s + BitVec.ofNat 64 b)) :
    ((flOf m t i).pulled.take (flOf m t i).len).length = (flOf m t i).len ∧
    C.depthL ((flOf m t i).pulled.take (flOf m t i).len) ≤ 8 ∧
    ∀ j (h : j < ((flOf m t i).pulled.take (flOf m t i).len).length),
      CAt d1 (fun a => Zr m a ∨ InRange (F m + 504#64) 384 a) (F m + 504#64 + BitVec.ofNat 64 (24 * j))
        ((flOf m t i).pulled.take (flOf m t i).len)[j] := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨-, -, -, hl16, hl2, -⟩ := hpre.fl t ht i hi
  obtain ⟨hlen16, hcat⟩ := pulled_at hpre ht hi 2 (Nat.le_refl _)
  rw [pulled_eq _ hl2]
  have hlt : ((pulledJ (flOf m t i) 2).take (flOf m t i).len).length = (flOf m t i).len := by
    rw [List.length_take, hlen16]; omega
  refine ⟨hlt, depthL_le_of _ 8 fun j hj => ?_, fun j hj => ?_⟩
  · rw [List.getElem_take]
    exact (hcat j (by rw [hlen16]; rw [hlt] at hj; omega)).2
  · rw [List.getElem_take]
    have hj16 : j < 16 := by rw [hlt] at hj; omega
    obtain ⟨hc, -⟩ := hcat j (by rw [hlen16]; exact hj16)
    have hc1 := hc.keep hfr1 fun a hz hs => zr_notWr hpre hz hs
    have hmv := hc1.moveR (p' := F m + 504#64 + BitVec.ofNat 64 (24 * j)) fun b hb => by
      rw [off2, show (504#64 : BitVec 64) = BitVec.ofNat 64 504 from rfl, off2, ← Nat.add_assoc, hsl j hj16 b hb]
      exact (hfr1 _ (zr_notWr hpre (hc.inZ b hb) (hc.mapped b hb))).symm
    have hnw : NoWrap (F m + 504#64) 384 := by
      unfold NoWrap; rw [show (504#64 : BitVec 64) = BitVec.ofNat 64 504 from rfl, toNat_add_ofNat _ _ (by omega)]
      omega
    refine hmv.mono fun a ha => ha.elim .inl fun ⟨b, hb, e⟩ => .inr ?_
    rw [e, off2]
    exact inRange_add hnw (by omega)

end

end X86.Pilot.LayoutOf
