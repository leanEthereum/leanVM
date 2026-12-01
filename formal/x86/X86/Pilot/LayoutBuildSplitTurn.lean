module

public import X86.Pilot.LayoutBuildSplitKit

/-!
# `cpu::layout::build`: one column of the split

`w130` from `AtI d c`: column `c` of size `d` gets its window (the carving check passes, `carveB`), else nothing;
then the next column, the next size (`AtO (d - 1)`), or past the last one the call to `from_elem` (`AtFE`, whose
contract `FeOk` takes to `At159`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`from_elem`'s call** to `virt` allocated. -/
def FeOk (D : Nat) (TP : MachineData → Prop) (k : Nat) : Prop :=
  ∀ m G Q Wp st, Pre D TP m → AtFE D k m G Q Wp st →
    Eventually stepX (fun st' => ∃ P cap, At159 D k m G Q Wp P cap st') st
