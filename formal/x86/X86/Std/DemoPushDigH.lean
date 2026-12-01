module

public import X86.Pilot.DigHStep
public import X86.Std.VecPush

/-!
# Std demo: `digit_hints`' push through `pushStore`

`DigH.DigM.store`'s statement, proved from the library: the header words, the registry, the vector and its items
after the store come from `pushStore`; what remains is the function's own frame.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- `DigM.store` again, by `pushStore`. -/
theorem DigM.store_std {m : MachineData} (hpre : Pre m) {g : Nat} {d d' : DataMem} (h : DigM m g d)
    (hr : g < capAt d (hv m))
    (hf : SameOutside d d' fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m g) 16 q)
    (hk : Kept d d') (hlen : lenAt d' (hv m) = g + 1) (hel : elem d' (ptrAt d (hv m)) 2 g = el m g) :
    DigM m (g + 1) d' := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨-, -, -, -, hs, hpN⟩ := sl_ok hpre h hr
  have hvn := hv_nat hpre
  have hlen0 := h.len
  have wG' := wG hpre
  unfold Apart at wG'
  obtain ⟨-, hc, hp, hlv, hxs⟩ := RustStd.pushStore (D := RustStd.Dec.words 2) h.vr.vec (by decide) (by omega)
    (by unfold NoWrap; omega) (by unfold Apart; omega) (fun q hq => hf q fun h' => hq (by rw [hlen0]; exact h'.symm))
    (by rw [hlen, hlen0]) hk
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc]
  have hels : elems d (ptrAt d (hv m)) 2 g = pre m g := by have := h.els; rwa [hlen0] at this
  refine ⟨h.vr.keep hc hp (by omega) hlv hk, ?_, (h.fr.trans hf).mono fun q hq => ?_⟩
  · rw [← RustStd.itemsAt_words]
    change RustStd.items (RustStd.Dec.words 2) d' (hv m) = _
    rw [hxs]
    unfold RustStd.items
    rw [RustStd.itemsAt_words, hlen0, RustStd.words_get, hel, hels, pre_succ]
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (by rw [hp, hcap]; exact hq))
    · rcases hq with hq | hq
      · refine .inr (.inl ?_)
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
        rw [inRange_iff (by omega_only [w0])]
        omega_only [hq, hvn, hW, h0]
      · refine .inr (.inr ?_)
        rw [hp, hcap]
        rw [inRange_iff (by omega), hs] at hq
        rw [inRange_iff hpN]
        omega

end

end X86.Pilot.DigH
