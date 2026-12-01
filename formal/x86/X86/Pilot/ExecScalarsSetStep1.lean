module

public import X86.Pilot.ExecScalarsSetDefs
public import X86.Pilot.ExecScalarsSetWalks
public import X86.Pilot.ExecScalarsHead
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `SET` arm to `put`'s return

`wS1` from the arm: the cell's bound check (`OutOfMemory`) refuted by the model's success, then `Mem::put(fp + o, k)`
by `PutSpec`; `Body` after it by `keep_scr` (the walk's writes) and `ret_body` (the callee's).
-/

namespace X86.Pilot.ExecScalarsSetStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsSetDefs X86.Pilot.ExecScalarsSet X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsPutLink X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (b + a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, Nat.add_comm]

variable [AllocModel] [XHostV]

end

end X86.Pilot.ExecScalarsSetStep1
