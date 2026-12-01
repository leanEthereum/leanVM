module

public import X86.Pilot.LayoutOfKappaLoop2
public import X86.Pilot.LayoutOfFinDefs
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: past the kappas' map, `KappaOk`

The map's columns (`kloop`), past the map the length stored at 64 and the sources freed (`stepK352`, to `At56`), and
the part `KappaOk` from block 42 (`kappaOk`), and with block 56's base (`kappaOk'`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- The headers of the three `Vec<Block>`s through a frame that misses the body. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d0 d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d0 d X)
    (hX : Miss m d0 X) : ∀ v ∈ vH m, capAt d v = capAt d0 v ∧ ptrAt d v = ptrAt d0 v := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hFn : (F m + 272#64).toNat = (F m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  have hw : ∀ v ∈ vH m, ∀ o, o + 8 ≤ 24 → word d (v + BitVec.ofNat 64 o) = word d0 (v + BitVec.ofNat 64 o) := by
    intro v hv o ho
    obtain ⟨j, hj, rfl⟩ := vH_cases hv
    refine hf.word fun i hi hx => (hX _ hx).2.1 ?_
    rw [off2, off2, inRange_iff (by rw [hFn]; omega)]
    have ht := toNat_add_ofNat (F m + 272#64) (24 * j + (o + i)) (by rw [hFn]; omega)
    omega
  intro v hv
  refine ⟨?_, hw v hv 8 (by omega)⟩
  have := hw v hv 0 (by omega)
  rw [BitVec.add_zero] at this
  unfold capAt; rw [this]

end

end X86.Pilot.LayoutOf
