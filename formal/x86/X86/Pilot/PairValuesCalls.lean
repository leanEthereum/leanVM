module

public import X86.Pilot.PairValuesWit
public import X86.Pilot.LayerState

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a written block's `Layer::state` (53 to 60)

`e53`: the frame words the written path keeps (the result, the maps, `&Summand`), then `layer.state(segment, g)`;
its precondition from `WrPre` (the element, the block's bounds), its result the block (`blkP`).
-/

namespace X86.Pilot.PairValuesCalls

open X86.Sym X86.Code.F.Table_pair_values_4db91217 X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs
open X86.Pilot.PairValuesCongr (word_keepW)

@[expose] public section

/-- `Layer::state`'s label. -/
def lsL : Label := "_RNvMNtCs115nMNGgPDe_17stable_keccak_gkr5layerNtB2_5Layer5state"

theorem elem_eq (P : BitVec 64) (g : Nat) :
    P + (BitVec.ofNat 64 g + BitVec.ofNat 64 g * 2) * 8#64 = P + BitVec.ofNat 64 (24 * g) := by
  congr 1
  rw [show (BitVec.ofNat 64 g + BitVec.ofNat 64 g * 2) * 8#64 =
    (BitVec.ofNat 64 g + BitVec.ofNat 64 g * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

section
variable [XHostV]

/-- A byte of a read-only object through the steps. -/
theorem byte_keepW {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n : Nat} (h : RO m P n) {d : DataMem}
    (hfr : SameOutside m.dmem d (Wr m)) {a : Nat} (ha : a < n) :
    d.get? (P + BitVec.ofNat 64 a) = m.dmem.get? (P + BitVec.ofNat 64 a) := by
  refine hfr _ fun hw => ?_
  have on := hpre.oNw
  have kn := hpre.kNw
  have rn := hpre.rNw
  have hnw := h.nw
  have ho := h.o
  have hk := h.k
  have hr := h.r
  unfold NoWrap at hnw on kn rn
  unfold Apart at ho hk hr
  have hP : (P + BitVec.ofNat 64 a).toNat = P.toNat + a := toNat_add_ofNat _ _ (by omega)
  rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub, hP] at hw
  · omega
  · by_cases hz : 16 * rowsN m = 0
    · omega
    · omega
  · omega

end

end

end X86.Pilot.PairValuesCalls
