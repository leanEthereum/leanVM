module

public import X86.Pilot.ExecScalarsFetchTr
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the fetch, from 301 to the arm

`post_wA`: from the arm's leaf of `wA t` (`aLeaf`), the arm's cut `ArmAt`: `Body` through the walk's writes (the
scratch and the count of `pc`, `keep_vec`), the trace counted (`tr_bump`), the record's fields in registers.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLiveKit
open X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsHeadStep

@[expose] public section

theorem zext_merge2 {x y : BitVec 64} (hy : y.toNat < 256) :
    UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 y)) = y := by
  simp only [UnOp.apply, BinOp.apply]
  rw [X86.Sym.Gf2.low8_replaceLow]
  apply BitVec.eq_of_toNat_eq
  simp [ext, low]
  omega

theorem shr32 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 32) = x >>> 32 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
  rfl

theorem add32 {a : Nat} (ha : a + 1 < 2 ^ 32) :
    (BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1)).toNat = a + 1 := by
  simp [BinOp.apply, ext, low]
  omega

theorem armDir_op {d : DataMem} {a : BitVec 64} {t : Nat} (htag : (wordN d a 1).toNat = t) (ht : t < 6) :
    armDir (opOf d a) = armD t := by
  unfold opOf
  simp only [htag]
  match t, ht with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

end

end X86.Pilot.ExecScalarsFetch
