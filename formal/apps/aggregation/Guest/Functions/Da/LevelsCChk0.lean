module

public import Guest.Functions.Da.LevelsCDefs

namespace LeanVM.Guest.Functions.Da

@[expose] public section

theorem dlc_ok5 : dlCEntryOk 5 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Da
