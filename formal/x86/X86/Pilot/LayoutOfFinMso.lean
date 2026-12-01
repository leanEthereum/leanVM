module

public import X86.Pilot.LayoutOfFinKit2
public import X86.Pilot.LayoutOfKappaLoop2
public import X86.Pilot.GrowNNOne
public import X86.Pilot.LayoutOfFinMsoDefs
public import X86.Pilot.MsoDefs
import all X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: `stack_offsets` on the committed kappas

Past the scan (400): `placed` saved at 16, `stack_offsets(&committed)` into frame 504 (`stepSX`, to `M407`). The
committed kappas are 94 (`cmt_len`), their sizes as memory holds them the model's (`sizes_eq`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks X86.Pilot.ZeroedKit
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- `stack_offsets`' label. -/
def msoL : Label := "_RNvNtCsfS5akGJsFWA_8verifier11multilinear13stack_offsets"

theorem cks_some : (ColKappa.colKappaSources.filterMap id).length = 94 := by decide +kernel

theorem fm_len {α β : Type} (g : α → β) : ∀ l : List (Option α),
    ((l.map fun e => e.map g).filterMap id).length = (l.filterMap id).length
  | [] => rfl
  | none :: l => by simp only [List.map_cons, Option.map_none, List.filterMap_cons, id]; exact fm_len g l
  | some a :: l => by
    simp only [List.map_cons, Option.map_some, List.filterMap_cons, id, List.length_cons]
    exact congrArg (· + 1) (fm_len g l)

theorem cmt_len (m : MachineData) : (committed (ksOf m)).length = 94 := by
  unfold committed ksOf kappas
  rw [fm_len, cks_some]

theorem offsets_eq {cs : List (BitVec 64)} {s : Nat → BitVec 64} (h : ∀ j (hj : j < cs.length), s j = cs[j]) :
    Mso.stackOffsets s cs.length = offsets cs := by
  unfold offsets
  exact stackOffsets_congr fun j hj => by rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

variable [XHostV] [AllocModel]

end

end X86.Pilot.LayoutOf
