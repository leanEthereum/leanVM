module

public import Guest.Functions.Da.LevelsCDefs

namespace LeanVM.Guest.Functions.Da

@[expose] public section

theorem dlc_ok7 : dlCEntryOk 7 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Da
