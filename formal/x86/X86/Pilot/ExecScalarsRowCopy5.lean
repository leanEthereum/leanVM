module

public import X86.Pilot.ExecScalarsRowCopy4

/-!
# `cpu::execute::execute_scalars`: the back edge

`r4_leaf`: a leaf of `wR4 t` (the length `len + 3 + n` written, the next head's registers): the vector's change kept by
`keep_vec`, the trace `tr_app`'s; to the head of `afterRow` (`fp'` nonzero or `pc'` not `B - 1`) or the end.
-/

namespace X86.Pilot.ExecScalarsRowCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsMvKeep X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsRowStep1 X86.Pilot.ExecScalarsHeadStep

@[expose] public section

theorem eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : a = b
  · subst h; simp
  · have hne : (BitVec.ofNat 64 a).setWidth 32 ≠ (BitVec.ofNat 64 b).setWidth 32 := fun e => h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega)
    rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr hne

theorem c0_eval [Labels] {E : Env} {fp : Nat} (h : E.regs .rbp = BitVec.ofNat 64 fp) (hf : fp < 2 ^ 32) :
    c0.eval E = decide (fp ≠ 0) := by
  have ha : BinOp.apply .and .W32 (BitVec.ofNat 64 fp) (BitVec.ofNat 64 fp) = BitVec.ofNat 64 fp := by
    simp only [BinOp.apply, BitVec.and_self]
    exact trunc_ofNat hf
  unfold c0
  simp only [SBool.eval, Sym.eval, h, trunc_ofNat hf, ha]
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, eq32 hf (by decide)]
  by_cases h0 : fp = 0 <;> simp [h0]

theorem c1_eval [Labels] {E : Env} {a b : Nat} (ha : E.load 0 48 4 = BitVec.ofNat 64 a)
    (hb : E.load 0 68 4 = BitVec.ofNat 64 b) (ha' : a < 2 ^ 32) (hb' : b < 2 ^ 32) : c1.eval E = decide (a ≠ b) := by
  unfold c1
  simp only [SBool.eval, Sym.eval, ha, hb, eq32 ha' hb']
  by_cases h : a = b <;> simp [h]

end

end X86.Pilot.ExecScalarsRowCopy
