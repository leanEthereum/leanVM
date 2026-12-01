module

public import X86.Pilot.AHxAlS41b

/-!
# `cpu::execute::alloc`

`spec`: the entry (`entry`: the boxes past `MAX_CELLS`), `grow_to` (`step28`), `note` (`step37`), `ensure` and the
tail jump to `put` (`step41`, `step49`, `step53`).
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Execute_alloc_be46df7b X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`cpu::execute::alloc`**, placed anywhere: its contract, given its callees'. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hext : Spec (Labels.label GPowN.extL) GPowX.Pre GPowX.Post)
    (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post)
    (hgrow : Spec (Labels.label ExecAt.growL) ExecGrow.Pre ExecGrow.Post) (hput : PutSpec) :
    Spec (Host.addrOf k) Pre Post := fun _ hpre =>
  entry hp hfault hpre fun _ h28 => step28 hp hext hpre h28 fun _ _ hL h37 =>
    step37 hp hnote hpre hL h37 fun _ _ hL' h41 => step41 hp hput hgrow hpre hL' h41

end

end X86.Pilot.AHxAl
