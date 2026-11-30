module

public import X86.Pilot.NC3BodyS218Defs
public meta import X86.Pilot.NC3BodyS218Defs
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `New_call_3`'s pack turn: the walks, decided

`pA` (218 to 241): `chi`'s lanes in YMM0 and YMM1, R10 and YMM2 to YMM7 changed, nothing written. `pB` (241 on): five
leaves (the next pack, run, step, row, `map_sums`) and five more where the inner loop's first test fails, which its
flag refutes (`flagC`); the store's 48 bytes, decided once on the first leaf's memory, are every leaf's.
-/

namespace X86.Pilot.NC3BodyS218W

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3BodyS218Defs

@[expose] public section

sym_walk pA := run code jumps [241] 218 SA0

theorem pA_ok : (pA.S0.vreg .mm0 == some (chiT 0) && pA.S0.vreg .mm1 == some (chiT 1) && kp pA.S0 keptA &&
    vkept pA.S0 [.mm8, .mm9, .mm10, .mm11, .mm12] && writesWithin pA.S0 [] &&
    pA.S0.regions == [64, 64, 64]) = true := by
  decide +kernel

sym_walk pB := run code jumps cutsB 241 SB0

theorem pB_0 : (comB pB.S0 && pB.S0.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    pB.S0.reg .r9 == some (.bin .add .W64 (.lit 48) (.reg .r9)) && kp pB.S0 [.rax, .rcx, .rdx, .rsi, .rdi]) = true := by
  decide +kernel

theorem pB_1 : (comB pB.S1 && pB.S1.reg .rdx == some (.reg .rax) && kp pB.S1 [.rax, .rcx] &&
    pB.S1.mem == pB.S0.mem) = true := by
  decide +kernel

theorem pB_2 : (comB pB.S2 && pB.S2.reg .rax == some (.bin .add .W64 (.lit 8) (.load 0 208 8)) &&
    pB.S2.reg .r12 == some (.ptr 0 736) && kp pB.S2 [.rcx] && pB.S2.mem == pB.S0.mem) = true := by
  decide +kernel

theorem pB_3 : (comB pB.S3 && pB.S3.reg .rax == some (.bin .add .W64 (.lit 320) (.load 0 200 8)) &&
    pB.S3.reg .rcx == some (.load 0 192 8) && pB.S3.reg .r12 == some (.ptr 0 736) &&
    pB.S3.mem == pB.S0.mem) = true := by
  decide +kernel

theorem pB_4 : (comB pB.S4 && pB.S4.reg .rdx == some (.load 0 56 8) && pB.S4.reg .rcx == some (.load 0 168 8) &&
    pB.S4.reg .r12 == some (.lit 0) && pB.S4.mem == pB.S0.mem) = true := by
  decide +kernel

/-- **The store's bytes**. -/
theorem pB_bits : okB pB.S0 0 48 = true := by decide +kernel

end

end X86.Pilot.NC3BodyS218W
