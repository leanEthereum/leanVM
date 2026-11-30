module

public import X86.Pilot.FvPOutErr
public import X86.Pilot.Memcpy

/-!
# `leanvm_fv_prove`: the output's checks

The conditions of `wA` evaluated (`tot_eval`, `gt_eval`, `le3_eval`, `u32_eval`): the sum `4 + claims + proof`, an
address, above the capacity (`OutputTooSmall`), never at most 3 (the `ud2`), the claims' length a `u32`.
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Pilot.FvPOutWalks

@[expose] public section

variable [Labels]

theorem tot_eval {env : Sym.Env} {cl pl : Nat} (h1 : env.load 0 6416 8 = BitVec.ofNat 64 cl)
    (h2 : env.load 0 488 8 = BitVec.ofNat 64 pl) (h : 4 + cl + pl < 2 ^ 64) : (totS.eval env).toNat = 4 + cl + pl := by
  show (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BinOp.apply .add .W64 (env.load 0 6416 8) (env.load 0 488 8))).toNat
    = _
  simp only [BinOp.apply, low_W64, ext_W64, h1, h2, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem gt_eval {env : Sym.Env} {cl pl : Nat} (h1 : env.load 0 6416 8 = BitVec.ofNat 64 cl)
    (h2 : env.load 0 488 8 = BitVec.ofNat 64 pl) (h : 4 + cl + pl < 2 ^ 64) :
    gtS.eval env = decide ((env.load 0 280 8).toNat < 4 + cl + pl) := by
  have ht := tot_eval h1 h2 h
  show (!(CmpOp.apply .ult .W64 (totS.eval env) (env.load 0 280 8)) &&
    !(CmpOp.apply .eq .W64 (totS.eval env) (env.load 0 280 8))) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, decide_eq_true_eq,
    ne_eq, ← BitVec.toNat_inj, ht]
  omega

theorem le3_eval {env : Sym.Env} {cl pl : Nat} (h1 : env.load 0 6416 8 = BitVec.ofNat 64 cl)
    (h2 : env.load 0 488 8 = BitVec.ofNat 64 pl) (h : 4 + cl + pl < 2 ^ 64) : le3S.eval env = false := by
  have ht := tot_eval h1 h2 h
  show (CmpOp.apply .ult .W64 (totS.eval env) (BitVec.ofNat 64 3) ||
    CmpOp.apply .eq .W64 (totS.eval env) (BitVec.ofNat 64 3)) = false
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  rw [Bool.eq_false_iff]
  simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, ht, BitVec.toNat_ofNat,
    Width.bits]
  omega

theorem u32_eval {env : Sym.Env} {cl : Nat} (h1 : env.load 0 6416 8 = BitVec.ofNat 64 cl) (h : cl < 2 ^ 64) :
    u32S.eval env = decide (cl < 2 ^ 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have e : ∀ (x : BitVec 64) (s : Nat), (x.ushiftRight s).toNat = x.toNat >>> s := fun _ _ => rfl
  have hz : (BitVec.ofNat 64 cl).ushiftRight 32 = 0#64 ↔ cl < 2 ^ 32 := by
    rw [← BitVec.toNat_inj, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]
    show cl / 2 ^ 32 = 0 ↔ _
    omega
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (u32X.eval env) (u32X.eval env)) (BitVec.ofNat 64 0) = _
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8
    (if CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 0) then
      BinOp.apply .shl .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32) else BitVec.ofNat 64 769)
    (if CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 0) then
      BinOp.apply .shl .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32) else BitVec.ofNat 64 769)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, h1, hs, BitVec.and_self]
  by_cases hc : cl < 2 ^ 32
  · have hb : ((BitVec.ofNat 64 cl).ushiftRight 32 == 0#64) = true := beq_iff_eq.mpr (hz.mpr hc)
    simp only [hb, ↓reduceIte, hc, decide_true]
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  · have hb : ((BitVec.ofNat 64 cl).ushiftRight 32 == 0#64) = false :=
      beq_eq_false_iff_ne.mpr fun h' => hc (hz.mp h')
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hc, decide_false]
    decide

theorem u32X_eval {env : Sym.Env} {cl : Nat} (h1 : env.load 0 6416 8 = BitVec.ofNat 64 cl) (hc : cl < 2 ^ 32) :
    u32X.eval env = BitVec.ofNat 64 cl <<< 32 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have e : ∀ (x : BitVec 64) (s : Nat), (x.ushiftRight s).toNat = x.toNat >>> s := fun _ _ => rfl
  have hz : (BitVec.ofNat 64 cl).ushiftRight 32 = 0#64 := by
    rw [← BitVec.toNat_inj, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    show cl / 2 ^ 32 = 0
    omega
  show (if CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (env.load 0 6416 8)
      (BitVec.ofNat 64 32)) (BinOp.apply .shr .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 0) then
      BinOp.apply .shl .W64 (env.load 0 6416 8) (BitVec.ofNat 64 32) else BitVec.ofNat 64 769) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, h1, hs, BitVec.and_self, hz, beq_self_eq_true, ↓reduceIte]

end

end X86.Pilot.FvPOut
