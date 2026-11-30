module

public import X86.Pilot.EqSumsAdPre
public import X86.Pilot.SweepEQProgram

/-!
# `eq_sums`' adapter: the postcondition and the program theorem

`post_of`: `EqSums.Post D` is the callers' `PostW (D + 944)`: the header `{cols, ptr, cols}` a `VecAt` (the block fresh,
so apart from the header, which was data memory), its elements `eqSumsV` (`eqSumsV_eq`), the frame as `EqSums.Post`
states it. `eqSumsW`: `eq_sums`' contract in the callers' terms at its address in the program.
-/

namespace X86.Pilot.EqSumsAd

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.LeafBalanceModel
open X86.Pilot.StackOpenDefs (esAt eAt vecE)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN colsOf)

@[expose] public section

theorem add_sub_q' (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [XHost] [AllocModel]

/-- **`EqSums.Post` is the callers' postcondition.** -/
theorem post_of {D : Nat} {m m' : MachineData} (h : PreW (D + 944) m) (hq : EqSums.Post D m m') :
    PostW (D + 944) m m' := by
  obtain ⟨hcap, hlen, hbk, hlv, hsum, hfr, hsv⟩ := hq
  have c16 : 16 * EqSums.cN m ≤ 9223372036854775800 := h.c16
  have c16' : 16 * cN m ≤ 9223372036854775800 := h.c16
  have hk : EqSums.nOf m ≤ 40 := h.pre.k40
  have oM := h.pre.out.1
  have hcN : capAt m'.dmem (outOf m) = cN m := by
    show (word m'.dmem (EqSums.outOf m)).toNat = _
    rw [hcap]; exact tn (by omega)
  have hlN : lenAt m'.dmem (outOf m) = cN m := by
    show (word m'.dmem (EqSums.outOf m + BitVec.ofNat 64 16)).toNat = _
    rw [hlen]; exact tn (by omega)
  have hb0 : ∀ hn : cN m ≠ 0, blkAt m'.dmem (outOf m) 16 = 16 * cN m := fun hn => by
    unfold blkAt; rw [hcN, ite_eq_right_iff.mpr fun h0 => absurd h0 hn, Nat.mul_comm]
  have hbk' : ∀ hn : cN m ≠ 0, EqSums.Bk m m'.dmem (ptrAt m'.dmem (outOf m)) (16 * cN m) := fun hn =>
    hbk (Nat.pos_of_ne_zero hn)
  have hap : ∀ hn : cN m ≠ 0, Apart (ptrAt m'.dmem (outOf m)) (16 * cN m) (outOf m) 24 := fun hn => by
    have b := hbk' hn
    refine apart_of_out b.fresh.1 (by omega) (by decide) fun i hi hin => ?_
    have e := b.fresh.2.1 _ hin
    rw [add_sub_q'] at e
    have := oM i hi
    rw [e] at this
    exact absurd this (by decide)
  refine ⟨⟨by rw [hlN, hcN]; exact Nat.le_refl _, by rw [hcN]; omega, fun hc => ?_⟩, ?_,
    ⟨fun hb => ?_, fun q hq hs => hlv q hq hs⟩, hfr.mono fun q hx => ?_, hsv⟩
  · rw [hcN] at hc ⊢
    have b := hbk' hc
    rw [Nat.mul_comm] at b
    have ha := hap hc
    rw [Nat.mul_comm] at ha
    exact ⟨b.ne, b.lv, b.fresh.2.2.1, b.fresh.1, b.fresh.2.2.2, ha⟩
  · unfold vecE
    rw [hlN, show esAt m.dmem (pOf m) (kOf m) = esAt m.dmem (EqSums.pP m) (EqSums.nOf m) from rfl, eqSumsV_eq m hk]
    unfold esAt
    refine List.map_congr_left fun t ht => ?_
    rw [← hsum t (List.mem_range.mp ht)]
    simp only [eAt, word128, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  · have hn : cN m ≠ 0 := fun h0 => hb (by unfold blkAt; rw [hcN, h0]; rfl)
    rw [hb0 hn]
    have b := hbk' hn
    exact ⟨b.fresh, b.lv⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr (.inl hx)))
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inr hx)))

end

/-- **`stable_primitives::multilinear::eq_sums(point, columns)` in its callers' terms**: its contract at its address in
the program for `D + 944` bytes of stack, `eq_table`'s, libc's, `memset`'s and its pool task's discharged, given
`dispatch`'s contracts and the binary's layout (`Consts`). -/
theorem eqSumsW [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hda : DispatchAlloc.ADispatchSpec D) (hc : Consts) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (PreW (D + 944)) (PostW (D + 944)) :=
  ((eqSums h hlibc hd hda).pre fun _ hm => pre_of hc hm).post fun _ _ hm hq => post_of hm hq

end

end X86.Pilot.EqSumsAd
