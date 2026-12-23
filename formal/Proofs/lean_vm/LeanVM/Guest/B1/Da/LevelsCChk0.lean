module

public import LeanVM.Guest.B1.Da.LevelsCDefs

namespace LeanVM.Guest.B1.Da

@[expose] public section

theorem dlc_ok5 : dlCEntryOk 5 = true := by native_decide

end
end LeanVM.Guest.B1.Da
