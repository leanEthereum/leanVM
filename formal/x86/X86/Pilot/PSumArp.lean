module

public import X86.Pilot.PSumFoldKit
public import X86.Pilot.PSumSpec
public import X86.Pilot.RoundTr
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the round's polynomial (154 to 167)

`w154` writes `[c0, 0, c2]` at 104 and calls `add_round_poly(ps, &coeffs, 3, false)` (`RoundPoly`'s contract): with
`fixed = 1` it sends `c0` and `c2` (`doneL`), so the transcript after is the one before with both sent (`arp_ps`);
the stream's block may move (`afterNew` with `ol = [stream]`, `H` the prover state's last 232 bytes).
-/

namespace X86.Pilot.PSumArp

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR ImgByte)

@[expose] public section

theorem lo_toV (x : P) : FieldPowers.lo (toV x) = x.1 := EqTableSerial.toV_lo x
theorem hi_toV (x : P) : FieldPowers.hi (toV x) = x.2 := EqTableSerial.toV_hi x

/-- `add_round_poly` with `eq` false sends the first and the last of three. -/
theorem doneL3 {m : MachineData} (h : RoundPoly.eqOf m = 0) :
    RoundPoly.doneL m 3 = [RoundPoly.elemAt m 0, RoundPoly.elemAt m 2] := by
  simp [RoundPoly.doneL, RoundPoly.fixOf, h, List.range_succ]

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.PSumArp
