module

public import X86.Pilot.FvPHB4
public import X86.Pilot.FvPHErr

/-!
# `leanvm_fv_prove`'s guest: a hint record's steps proved so far

`hFill`, `hErr`, the push's exit (`hPush` from `HStore`) and the store into the last group (`storeA`, `storeB`) proved;
`HLeft`: the steps left (the dispatch, a size, the store into a new group); `hLeft` gives `HSteps`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Pilot.FvPModel

@[expose] public section

/-- A hint record's steps not yet proved. -/
structure HLeft [XHost] [AllocModel] (M : Ms) (k K Kn Kc : Nat) : Prop where
  disp : HDisp M k K Kn Kc
  sz : HSz M k K Kn Kc
  storeC : StoreC M k K Kn Kc

theorem hLeft [XHost] [AllocModel] {M : Ms} {k K Kn Kc : Nat} (h : HLeft M k K Kn Kc) : HSteps M k K Kn Kc :=
  ⟨hFill, h.disp, h.sz, hPush (hStore storeA storeB h.storeC), hErr⟩

end

end X86.Pilot.FvPH
