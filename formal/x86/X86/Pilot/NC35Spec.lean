module

public import X86.Pilot.NC35Steps4

/-!
# `Terms::project`'s pool task (`New_call_35`): the contract

The task loop over `s..e`, joined by the entry and the exit (`NC35Steps1`) and the store (`NC35Steps4`), given the
task's body (`NC35Model.TaskOk`, from directive 32 to 852) for an extra precondition `P` and the values `V`.
-/

namespace X86.Pilot.NC35Spec

open X86.Sym X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps4

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC35Spec
