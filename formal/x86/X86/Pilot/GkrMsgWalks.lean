module

public import X86.Pilot.GkrMsgVal
public import X86.Code.F.Gkr_add_message_d8ca4e3e
public meta import X86.Code.F.Gkr_add_message_d8ca4e3e
public meta import X86.Pilot.GkrMsgVal
public meta import X86.Sym

/-!
# `gkr::add_message`: the walks up to `R0`

The entry (the pushes, cut where the frame is known), the prologue to the first call, and each walk from a
call to the next up to the reduction of `g2 * g3`, each with its decided check (`mulOk`, `redOk`).
-/

namespace X86.Pilot.GkrMsgWalks

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal

@[expose] public section

/-- RSP after the pushes, the alignment and the first `sub`: 4064 below the aligned pushes' base. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 4064)

sym_walk wE := run code jumps [10] 0 SE

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    [Reg64.rdi, .rsi, .rdx, .r12, .r13, .r14, .r15, .rbx].all (fun q => wE.S0.reg q == some (.reg q)) &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

sym_walk wP := run code jumps [] 10 SP
theorem wP_ok : mulOk [] wP.S0 544 1 0 1312 .eq (.g 0) (LP 1) (RP 1) = true := by decide +kernel

sym_walk w86 := run code jumps [] 86 (SW (RP 1))
theorem w86_ok : redOk (LP 1) w86.S0 1696 544 .eq (.g 0) (LP 2) (RP 2) = true := by decide +kernel

sym_walk w89 := run code jumps [] 89 (SW (RP 2))
theorem w89_ok : mulOk (LP 2) w89.S0 544 1 0 1312 .eq X04 (LP 3) (RP 3) = true := by decide +kernel

sym_walk w104 := run code jumps [] 104 (SW (RP 3))
theorem w104_ok : redOk (LP 3) w104.S0 4128 544 .eq X04 (LP 4) (RP 4) = true := by decide +kernel

sym_walk w108 := run code jumps [] 108 (SW (RP 4))
theorem w108_ok : mulOk (LP 4) w108.S0 544 0 1696 1312 A0 (.g 1) (LP 5) (RP 5) = true := by decide +kernel

sym_walk w123 := run code jumps [] 123 (SW (RP 5))
theorem w123_ok : redOk (LP 5) w123.S0 1824 544 A0 (.g 1) (LP 6) (RP 6) = true := by decide +kernel

sym_walk w126 := run code jumps [] 126 (SW (RP 6))
theorem w126_ok : mulOk (LP 6) w126.S0 544 0 4128 1312 D0 X15 (LP 7) (RP 7) = true := by decide +kernel

sym_walk w145 := run code jumps [] 145 (SW (RP 7))
theorem w145_ok : redOk (LP 7) w145.S0 1568 544 D0 X15 (LP 8) (RP 8) = true := by decide +kernel

sym_walk w148 := run code jumps [] 148 (SW (RP 8))
theorem w148_ok : mulOk (LP 8) w148.S0 544 0 1312 3104 AD (.g 5) (LP 9) (RP 9) = true := by decide +kernel

sym_walk w168 := run code jumps [] 168 (SW (RP 9))
theorem w168_ok : redOk (LP 9) w168.S0 1952 544 AD (.g 5) (LP 10) (RP 10) = true := by decide +kernel

sym_walk w172 := run code jumps [] 172 (SW (RP 10))
theorem w172_ok : mulOk (LP 10) w172.S0 544 0 1952 1312 (.g 2) (.g 3) (LP 11) (RP 11) = true := by decide +kernel

sym_walk w226 := run code jumps [] 226 (SW (RP 11))
theorem w226_ok : redOk (LP 11) w226.S0 2336 544 (.g 2) (.g 3) (LP 12) (RP 12) = true := by decide +kernel
end

end X86.Pilot.GkrMsgWalks
