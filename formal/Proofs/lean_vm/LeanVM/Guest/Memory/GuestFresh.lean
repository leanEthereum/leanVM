/-
  LeanVM.Guest.Memory.GuestFresh

  The guest's core IR has fresh range-check temporaries (`Program.Fresh`), from its memory check
  (`memAll`).
-/

module

import LeanVM.Guest.Memory.GuestMem
public import LeanVM.Guest.CoreData
public import LeanVM.Core.Memory.Fresh

namespace LeanVM.Guest

open LeanVM.Core Core Memory

@[expose] public section

/-- **The guest's range-check temporaries are fresh.** -/
theorem coreProgram_fresh : coreProgram.Fresh := memAll_fresh memAll

end
end LeanVM.Guest
