module

public import X86.Pilot.NC3Item

/-!
# `product::polynomial`'s pool task (`New_call_3`): the sums zeroed

Back from `posix_memalign` (43): the traps on failure or null refuted, `memset` of the sums (to 52).
-/

namespace X86.Pilot.NC3Zero

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The callees' red zone, 40 bytes below their return address at frame offset 24. -/
theorem zoneP {m : MachineData} (hpre : Pre m) :
    (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40).toNat = (F m).toNat - 16 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  rw [BitVec.toNat_sub, f_add hpre (by decide), BitVec.toNat_ofNat]; omega

/-- A byte of the stack region is data memory in a memory keeping the entry's. -/
theorem stk_some {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {p : BitVec 64}
    (hp : Lo m p) : d.get? p ≠ none := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  exact (stk_out hpre hk ⟨hp.1, by unfold Lo at hp; omega⟩).2

end

end X86.Pilot.NC3Zero
