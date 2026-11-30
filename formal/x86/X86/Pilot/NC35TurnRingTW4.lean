module

public import X86.Pilot.NC35TurnRingTW
public meta import X86.Pilot.NC35TurnRingTW

/-! # `Terms::project`'s pool task (`New_call_35`): the rings' turn's walk from the `e_hi` test (484) -/

namespace X86.Pilot.NC35TurnRingTW4

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTW

@[expose] public section

sym_walk w484 := run code jumps rcuts 484 S484

/-- R13 the run, its mass gaining RAX and RCX, nothing else written. -/
theorem w484_ok : (w484.S0.reg .r13 == some (.bin .add .W64 (.reg .rdi) (mulR .rbx 3136)) &&
    w484.S0.reg .rsp == some (.ptr 0 32) &&
    kps w484.S0 [.rax, .rcx, .rbx, .rbp, .r8, .r9, .r11, .r12, .r14, .r15, .rdi, .rsi] && vkp w484.S0 &&
    loadSym w484.S0.mem 1 3104 8 == .bin .xor .W64 (.load 1 3104 8) (.reg .rax) &&
    loadSym w484.S0.mem 1 3112 8 == .bin .xor .W64 (.load 1 3112 8) (.reg .rcx) &&
    writesWithin w484.S0 [(1, 3104, 3120)] && w484.S0.regions == [5920, 3136]) = true := by
  decide +kernel

end

end X86.Pilot.NC35TurnRingTW4
