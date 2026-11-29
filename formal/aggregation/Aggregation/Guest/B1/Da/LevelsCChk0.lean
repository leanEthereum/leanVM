module

public import Aggregation.Guest.B1.Da.LevelsCDefs

namespace LeanVM.Guest.B1.Da

@[expose] public section

set_option maxRecDepth 100000 in
theorem dlc_ok5 : dlCEntryOk 5 = true := by decide +kernel

end
end LeanVM.Guest.B1.Da
