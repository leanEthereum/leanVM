module

public import X86.Pilot.PairWalks
public meta import X86.Code.F.Pair_5591b055
public meta import X86.Pilot.PairWalks
public meta import X86.Sym

/-!
# `keccak_gkr::table::Summand::pair`: walks run again with more facts

`PairWalks`' `wK`, `wT0`, `wT1` and `wS0` again, each check with the facts the proof needs besides: `wK` keeps RDX
(`mul_unreduced`'s right operand), the walk back from the second product starts where R8 is unknown (a call's result)
and sets it, `wS0` keeps RAX and its regions.
-/

namespace X86.Pilot.PairWalksB

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks

@[expose] public section

sym_walk wKb := run code jumps [] 154 SK

theorem wKb_ok : (wKb.S0.reg .rdi == some (.ptr 0 1760) && wKb.S0.reg .rsi == some (.ptr 0 224) &&
    wKb.S0.reg .rbx == some (.ptr 0 1760) && wKb.S0.reg .r15 == some (.ptr 0 224) &&
    wKb.S0.reg .rsp == some (.ptr 0 56) &&
    [Reg64.rbp, .r12, .r13, .r14, .rdx].all (fun q => wKb.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym wKb.S0.mem 0 (224 + 8 * w) 8 == .load 1 (8 * w) 8) &&
    loadSym wKb.S0.mem 0 79 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.reg .rax)) &&
    writesWithin wKb.S0 [(0, 56, 64), (0, 79, 80), (0, 224, 352)] && wKb.S0.regions == [2304, 128]) = true := by
  decide +kernel

/-- After the second product, accumulator `k` at R13; R8 unknown. -/
def SQb (k : Nat) : SState := (init [2304] [(.rsp, .ptr 0 64), (.r13, .ptr 0 (992 + 256 * k))]).withAlign 0 5

sym_walk wTb0 := run code jumps [154, 60, 41] 191 (SQb 0)
sym_walk wTb1 := run code jumps [154, 60, 41] 191 (SQb 1)

theorem wTb0_ok : (tOk wTb0.S0 wTb0.S1 wTb0.S2 wTb0.S3 0 &&
    [wTb0.S0, wTb0.S1].all (fun S => S.reg .r8 == some (.ptr 0 1632))) = true := by decide +kernel
theorem wTb1_ok : (tOk wTb1.S0 wTb1.S1 wTb1.S2 wTb1.S3 1 &&
    [wTb1.S0, wTb1.S1].all (fun S => S.reg .r8 == some (.ptr 0 1632))) = true := by decide +kernel

sym_walk wSb0 := run code jumps [242, 302] 242 (SS 0)

theorem wSb0_ok : (sOk wSb0.S0 0 && wSb0.S0.reg .rax == some (.ptr 0 208) && writesWithin wSb0.S0 [(0, 192, 208)] &&
    wSb0.S0.regions == [2304, 32]) = true := by decide +kernel

end

end X86.Pilot.PairWalksB
