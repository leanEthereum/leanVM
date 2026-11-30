module

public import X86.Pilot.LeafBalancePass952

/-!
# `prove_balance`: the pass's setup's values (979 to 1095)

The walks' symbols as numbers: the width `wdS` (`64 chunk`), tree `t`'s count `cS t` (`cntN`, a ceiling division),
the counts' max (`mxA`), the blocks `bkS` (`min mx 128`), the partials' bytes `b64S`, `b192S`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Cfg X86.Pilot.LeafBalancePW

@[expose] public section

theorem ult64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem shl6N (c : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem subM1 (q : Nat) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (q + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

/-- The binary's ceiling division: the quotient, plus one, less one when nothing remains. -/
theorem ceil_eq {n w : Nat} (hw : 0 < w) :
    n / w + 1 - (if n % w < 1 then 1 else 0) = (n + w - 1) / w := by
  have h := Nat.div_add_mod n w
  have hr := Nat.mod_lt n hw
  have e : (n + w - 1) / w = n / w + (n % w + w - 1) / w := by
    rw [show n + w - 1 = (n % w + w - 1) + w * (n / w) by omega, Nat.add_mul_div_left _ _ hw, Nat.add_comm]
  rw [e]
  by_cases r0 : n % w = 0
  · have e0 : (n % w + w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
    rw [e0, r0]
    simp
  · have e1 : (n % w + w - 1) / w = 1 := by
      rw [show n % w + w - 1 = (n % w - 1) + w * 1 by omega, Nat.add_mul_div_left _ _ hw,
        Nat.div_eq_of_lt (show n % w - 1 < w by omega)]
    have hc : ¬(n % w < 1) := by omega
    rw [e1]
    simp [hc]

variable [Labels]

theorem wdS_eval {E : Env} {c : Nat} (h : E.regs .rax = BitVec.ofNat 64 c) :
    wdS.eval E = BitVec.ofNat 64 (64 * c) := by
  simp only [wdS, Sym.eval, h]
  exact shl6N c

theorem cS_eval {E : Env} {c n : Nat} (t : Nat) (h : E.regs .rax = BitVec.ofNat 64 c) (hc1 : 1 ≤ c)
    (hc : c ≤ 1023) (hl : E.load 0 (592 + 24 * t) 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    (cS t).eval E = BitVec.ofNat 64 ((n + 64 * c - 1) / (64 * c)) := by
  have hw := wdS_eval h
  have hm : n % (64 * c) < 2 ^ 64 := by have := Nat.mod_lt n (show 0 < 64 * c by omega); omega
  have hwn : (BitVec.ofNat 64 (64 * c)).toNat = 64 * c := lt64 (by omega)
  simp only [cS, lnS, Sym.eval, SBool.eval, hw, hl, udivN (show n < 2 ^ 64 by omega),
    umodN (show n < 2 ^ 64 by omega), hwn, subM1, ult64 hm (show 1 < 2 ^ 64 by decide)]
  rw [← ceil_eq (show 0 < 64 * c by omega)]
  by_cases r0 : n % (64 * c) < 1
  · simp only [r0, decide_true, ↓reduceIte]
    exact subN (Nat.le_add_left 1 _)
  · simp only [r0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact subN (Nat.zero_le _)

theorem mxA_eval {E : Env} {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x)
    (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (mxA a b).eval E = BitVec.ofNat 64 (max x y) := by
  simp only [mxA, Sym.eval, SBool.eval, ha, hb, ult64 hx hy, eqN, lt64 hx, lt64 hy]
  rcases Nat.lt_trichotomy x y with h | h | h
  · simp [h, Nat.max_eq_right (Nat.le_of_lt h)]
  · subst h; simp
  · simp [Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h, Nat.max_eq_left (Nat.le_of_lt h)]

theorem bkS_eval {E : Env} {x : Nat} (h : mxS.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    bkS.eval E = BitVec.ofNat 64 (min x 128) := by
  simp only [bkS, Sym.eval, SBool.eval, h, ult64 hx (show 128 < 2 ^ 64 by decide)]
  by_cases h1 : x < 128
  · simp [h1, Nat.min_eq_left (Nat.le_of_lt h1)]
  · simp [h1, Nat.min_eq_right (Nat.le_of_not_lt h1)]

theorem b64S_eval {E : Env} {b : Nat} (h : bkS.eval E = BitVec.ofNat 64 b) (hb : b ≤ 128) :
    b64S.eval E = BitVec.ofNat 64 (64 * b) := by
  simp only [b64S, Sym.eval, h, UnOp.apply, BinOp.apply]
  rw [show shiftCount Width.W32 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  omega

theorem b192S_eval {E : Env} {b : Nat} (h : bkS.eval E = BitVec.ofNat 64 b) (hb : b ≤ 128) :
    b192S.eval E = BitVec.ofNat 64 (192 * b) := by
  simp only [b192S, Sym.eval, b64S_eval h hb, mulN, addN]
  congr 1
  omega

end

end X86.Pilot.LeafBalanceRound
