module

public import X86.Pilot.LayoutOfEntWalks
public import X86.Pilot.LayoutOfTau
public import X86.Cfg.TacKit
import all X86.Pilot.LayoutOfEntWalks

/-!
# `cpu::layout::layout_of`: `table_logs`' turn as the walk computes it

The walk's value of `taus[t]` is `tauBin` of `rows[t]` and the floor (`tauS_eval`), so `tau` (`tauBin_eq`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Pilot.LayoutOfFinWalks

@[expose] public section

theorem add_allOnes (r : BitVec 64) : r + BitVec.ofNat 64 18446744073709551615 = r - 1#64 := by
  rw [BitVec.sub_eq_add_neg]
  congr 1

theorem tauS_eval [Labels] {E : Env} {t : Nat} {r fl : BitVec 64} (hr : E.load 1 (8 * t) 8 = r)
    (hf : E.load 2 (8 * t) 8 = fl) : (tauS t).eval E = tauBin r fl := by
  show (if CmpOp.apply .ult .W64 (E.load 1 (8 * t) 8) (BitVec.ofNat 64 2) = true then E.load 2 (8 * t) 8 else
    if (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64
      (BinOp.apply .add .W64 (E.load 1 (8 * t) 8) (BitVec.ofNat 64 18446744073709551615)))) (E.load 2 (8 * t) 8) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64
      (BinOp.apply .add .W64 (E.load 1 (8 * t) 8) (BitVec.ofNat 64 18446744073709551615)))) (E.load 2 (8 * t) 8)) =
      true then E.load 2 (8 * t) 8 else BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64
      (BinOp.apply .add .W64 (E.load 1 (8 * t) 8) (BitVec.ofNat 64 18446744073709551615)))) = _
  rw [hr, hf]
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, add_allOnes]
  unfold tauBin
  rw [ultN, ultN, eqN, show (BitVec.ofNat 64 2).toNat = 2 from rfl, show (BitVec.ofNat 64 64) = 64#64 from rfl]
  by_cases h1 : r.toNat < 2
  · simp only [h1, decide_true, ite_true]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    by_cases h2 : (64#64 - (r - 1#64).clz).toNat ≤ fl.toNat
    · have : (decide ((64#64 - (r - 1#64).clz).toNat < fl.toNat) || decide ((64#64 - (r - 1#64).clz).toNat =
          fl.toNat)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp only [this, h2, ite_true]
    · have : (decide ((64#64 - (r - 1#64).clz).toNat < fl.toNat) || decide ((64#64 - (r - 1#64).clz).toNat =
          fl.toNat)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [this, h2, Bool.false_eq_true, ite_false]

end

end X86.Pilot.LayoutOf
