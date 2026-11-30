module

public import X86.Pilot.GkrMsgVal
public import X86.Code.F.Gkr_add_message_d8ca4e3e
public meta import X86.Code.F.Gkr_add_message_d8ca4e3e
public meta import X86.Pilot.GkrMsgVal
public meta import X86.Sym

/-!
# `gkr::add_message`: the walks from `X26 * X37`

Each walk from a call to the next from the product of `g2 + g6` and `g3 + g7` on, and the last walk (the
accumulators, the pops and the return), each with its decided check.
-/

namespace X86.Pilot.GkrMsgWalks2

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal

@[expose] public section

sym_walk w229 := run code jumps [] 229 (SW (RP 12))
theorem w229_ok : mulOk (LP 12) w229.S0 544 0 1952 1312 X26 X37 (LP 13) (RP 13) = true := by decide +kernel

sym_walk w261 := run code jumps [] 261 (SW (RP 13))
theorem w261_ok : redOk (LP 13) w261.S0 4256 544 X26 X37 (LP 14) (RP 14) = true := by decide +kernel

sym_walk w265 := run code jumps [] 265 (SW (RP 14))
theorem w265_ok : mulOk (LP 14) w265.S0 544 0 3232 3360 (.g 6) (.g 7) (LP 15) (RP 15) = true := by decide +kernel

sym_walk w270 := run code jumps [] 270 (SW (RP 15))
theorem w270_ok : redOk (LP 15) w270.S0 1312 544 (.g 6) (.g 7) (LP 16) (RP 16) = true := by decide +kernel

sym_walk w274 := run code jumps [] 274 (SW (RP 16))
theorem w274_ok : mulOk (LP 16) w274.S0 4384 0 1824 2336 L0 R0 (LP 17) (RP 17) = true := by decide +kernel

sym_walk w320 := run code jumps [] 320 (SW (RP 17))
theorem w320_ok : mulOk (LP 17) w320.S0 3488 0 1568 4256 L2 R2 (LP 18) (RP 18) = true := by decide +kernel

sym_walk w324 := run code jumps [] 324 (SW (RP 18))
theorem w324_ok : mulOk (LP 18) w324.S0 3744 0 1312 544 L1 R1 (LP 19) (RP 19) = true := by decide +kernel

sym_walk w347 := run code jumps [] 347 (SW (RP 19))
theorem w347_ok : mulOk (LP 19) w347.S0 1952 0 1312 544 T U (LP 20) (RP 20) = true := by decide +kernel

sym_walk w370 := run code jumps [] 370 (SW (RP 20))
theorem w370_ok : mulOk (LP 20) w370.S0 1312 0 2208 544 LL RR (LP 21) (RP 21) = true := by decide +kernel

sym_walk w397 := run code jumps [] 397 (SW (RP 21))
theorem w397_ok : mulOk (LP 21) w397.S0 544 0 4000 2208 L12 UR (LP 22) (RP 22) = true := by decide +kernel
sym_walk w424 := run code jumps [] 424 (SW (RP 22))
theorem w424_ok : finOk (LP 22) w424.S0 fin = true := by decide +kernel

end

end X86.Pilot.GkrMsgWalks2
