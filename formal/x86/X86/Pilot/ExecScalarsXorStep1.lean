module

public import X86.Pilot.ExecScalarsXorDefs
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Pilot.ExecScalarsXorKit
public import X86.Pilot.ExecScalarsSetStep1
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm to the first read's return

`wX1` from the arm: the three cells' bound checks refuted by the model's success, the tag's test (`MUL`'s back-solve)
by the tag 0, then `Mem::read(fp + a)` by `ReadSpec`; `Body` after it by `keep_scr` and `ret_body`.
-/

namespace X86.Pilot.ExecScalarsXorStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsSetStep1
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem low8_trunc32 (x : BitVec 64) : low .W8 (UnOp.apply .trunc .W32 x) = low .W8 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem at_at (F : BitVec 64) (a b : Nat) : at' (at' F a) b = at' F (a + b) := by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `UFit` through a change keeping the reads vector's capacity and length words. -/
theorem ufit_congr {d d' : DataMem} {F : BitVec 64} (h0 : Agree d d' (at' F 376) 8) (h1 : Agree d d' (at' F 392) 8)
    (h : UFit d F) : UFit d' F := by
  have e1 : at' (at' F 272) 104 = at' F 376 := at_at F 272 104
  have e2 : at' F 376 + BitVec.ofNat 64 16 = at' F 392 := at_at F 376 16
  have hc : capAt d' (at' (at' F 272) 104) = capAt d (at' (at' F 272) 104) := by
    unfold capAt
    rw [e1, h0.wd (by decide)]
  have hl : lenAt d' (at' (at' F 272) 104) = lenAt d (at' (at' F 272) 104) := by
    unfold lenAt
    rw [e1, e2, h1.wd (by decide)]
  unfold UFit
  rw [hc, hl]
  exact h

variable [AllocModel] [XHostV]

end

end X86.Pilot.ExecScalarsXorStep1
