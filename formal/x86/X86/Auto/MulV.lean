module

public import X86.Auto.ViewContract
public import X86.Pilot.FieldMul

/-!
# `lanes::x86::mul`: its view contract

`FieldMul.Pre` is a conjunction, so `view_contract` does not apply: `PreV` is written (the return slot owned, the
constant table read-only, one `Sep`), `pre_c` derives the classic `Pre` from it, and the classic `specX` carries over.
`PostV`: the product, no cell written, `Saved`.
-/

namespace X86.Auto.MulV

open X86 X86.Pilot X86.Pilot.FieldMul X86.Auto X86.Auto.V

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The precondition as views**: the return slot, `G_SPILL` aligned and read-only. -/
structure PreV (m : MachineData) : Prop where
  sep : V.Sep m.dmem [(rspOf m, 8)] [(tableAddr, 16)]
  al : tableAddr.toNat % 2 ^ 4 = 0

/-- **The postcondition as views**: the product, nothing written, `Saved`. -/
structure PostV (m m' : MachineData) : Prop where
  lo : reg m' .rax = (prod m).extractLsb' 0 64
  hi : reg m' .rdx = (prod m).extractLsb' 64 64
  post : PostN m m' []

theorem PreV.pre {m : MachineData} (h : PreV m) : Pre m := by
  have := h.sep
  unfold Pre
  pre_c this
  exact h.al

omit [AllocModel] in
theorem PostV.of {m m' : MachineData} (h : Post m m') : PostV m m' :=
  ⟨h.1, h.2.1, ⟨sameOutside_eq h.2.2.1 [], h.2.2.2⟩⟩

theorem specV {e : Int64} (h : Spec e Pre Post) : Spec e PreV PostV :=
  Spec.view h (fun _ hp => hp.pre) (fun _ _ hq => PostV.of hq)

end

end

end X86.Auto.MulV
