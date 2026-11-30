module

public import X86.Pilot.LayoutOfEntPre
public import X86.Pilot.LayoutOfEntWalks
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfEntWalks

/-!
# `cpu::layout::layout_of`: `boundary_blocks(true)`

Back from `boundary_blocks(false)` (34): `log_bytecode` and `log_mem` saved, `boundary_blocks(true)` into frame 296
(`stepE34`, to `B41`). A read-only object's words as at the entry (`ob_word`); the final pc `boundary_blocks`
computes is `fpcOf` (`fpc_eq`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- A read-only object's word after writes the function may do. -/
theorem ob_word {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {o : Ob}
    (hok : o.ok) {off : Nat} (ho : off + 8 ≤ (oAt o).2) :
    word d ((oAt o).1 + BitVec.ofNat 64 off) = word m.dmem ((oAt o).1 + BitVec.ofNat 64 off) := by
  have hg := ob_get hpre hf (hpre.obMap o hok) (hpre.obNw o hok) (hpre.obW o hok) (hpre.obG o hok)
    (hpre.obO o hok)
  have hb : ∀ i < 8, d.get? ((oAt o).1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((m.dmem.get? ((oAt o).1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    rw [off2, hg _ (by omega)]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hpre.obMap o hok (off + i) (by omega))
    rw [hy]; rfl
  have hb' : ∀ i < 8, m.dmem.get? ((oAt o).1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((m.dmem.get? ((oAt o).1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hpre.obMap o hok (off + i) (by omega))
    rw [off2, hy]; rfl
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hb, loadInt_of_get? _ _ 8 _ hb']

/-- **The final pc**: `g_pow` over the tables at a later point, of `log_bytecode`'s exponent, is `fpcOf`. -/
theorem fpc_eq {m : MachineData} (hpre : Pre m) {d : MachineData} (hf : SameOutside m.dmem d.dmem (Wr m))
    (hdx : reg d .rdx = lbOf m) : GPowersTask.gpowE d (Boundary.eFin d) = fpcOf m := by
  unfold fpcOf Boundary.eFin
  rw [hdx]
  exact GPowersTask.gpowE_congr (fun i hi => ob_word hpre hf (o := .gLo) trivial (by show 8 * i + 8 ≤ 524288; omega))
    (fun i hi => ob_word hpre hf (o := .gHi) trivial (by show 8 * i + 8 ≤ 524288; omega)) (Nat.mod_lt _ (by decide))

end

end X86.Pilot.LayoutOf
