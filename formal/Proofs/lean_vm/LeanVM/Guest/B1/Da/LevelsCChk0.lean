module

public import LeanVM.Guest.B1.Da.LevelsCDefs

namespace LeanVM.Guest.B1.Da

open LeanVM.Core

@[expose] public section

theorem dlc_ok5 : dlCEntryOk 5 = true := by decide +kernel

end
end LeanVM.Guest.B1.Da
