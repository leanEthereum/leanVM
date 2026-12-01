module

public import X86.Auto.ViewContract
public import X86.Auto.LMADefs

/-! # Test: `pre_c` (positional facts from a `Sep`, by root and offset) -/

namespace X86.Auto.Tests.PreC

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Auto.V
open X86.Pilot.LayerMulAdd (AOf nAOf BOf nBOf COf nCOf)

section
variable [XHostV] [AllocModel]

/-- Callee side: `mul_add`'s classic precondition from its own cells. -/
example (m : MachineData) (hS : Sep m.dmem [(COf m, 16 * nCOf m), (LMA.F m, 104), (AOf m, 16 * nAOf m),
    (BOf m, 16 * nBOf m)] [(LMA.T, 16)]) (a1 : 1 ≤ nAOf m) (b1 : 1 ≤ nBOf m) (ac : nAOf m ≤ nCOf m)
    (aLt : nAOf m < 2 ^ 59) (bLt : nBOf m < 2 ^ 59) (cLt : nCOf m < 2 ^ 59) (sp : 96 ≤ (rspOf m).toNat)
    (tAl : LMA.T.toNat % 2 ^ 4 = 0) (tV : word128 m.dmem LMA.T = X86.Pilot.EqTableSerial.gSpill) : LMA.Pre m := by
  pre_c hS
  all_goals assumption

/-- Caller side: three pieces of one frame cell at literal offsets, the table read-only. -/
example (W : BitVec 64) (d : MachineData) (hS : Sep d.dmem [(W, 376)] [(LMA.T, 16)])
    (hsp : rspOf d = W + BitVec.ofNat 64 96) (hA : AOf d = W + BitVec.ofNat 64 168) (hnA : nAOf d = 1)
    (hB : BOf d = W + BitVec.ofNat 64 104) (hnB : nBOf d = 2) (hC : COf d = W + BitVec.ofNat 64 200)
    (hnC : nCOf d = 3) : Mapped d.dmem (LMA.F d) 104 ∧ Apart (AOf d) (16 * nAOf d) (BOf d) (16 * nBOf d) ∧
      Apart (COf d) (16 * nCOf d) (LMA.F d) 104 ∧ Apart LMA.T 16 (COf d) (16 * nCOf d) ∧
      NoWrap (BOf d) (16 * nBOf d) ∧ Apart (AOf d) (16 * nAOf d) base size := by
  pre_c hS [LMA.F, hsp, hA, hnA, hB, hnB, hC, hnC]

end

end X86.Auto.Tests.PreC
