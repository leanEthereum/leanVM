module

public import X86.Pilot.TWPModel
public import X86.Pilot.TWPWalks

/-!
# `write_pairs`: the arithmetic

The XOR over a range split at a point (`xsR_split`), the blocks' starts (`blk_mono`, `blk_top`, `cover`), the slots
combined in order (`accJ_succ`, `accJ_top`), and the binary's counts: `n` by the magic multiply (`nS_eval`), `blocks`
(`tS_eval`), `64 blocks` (`szS_eval`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Pilot.TWPWalks

@[expose] public section

/-! ## XOR over ranges -/

theorem xsR_self (f : Nat → BitVec 64) (a : Nat) : xsR f a a = 0 := by
  unfold xsR
  rw [Nat.sub_self]
  rfl

theorem xsR_succ (f : Nat → BitVec 64) {a b : Nat} (h : a ≤ b) : xsR f a (b + 1) = xsR f a b ^^^ f b := by
  unfold xsR
  rw [show b + 1 - a = (b - a) + 1 by omega, xsN, show a + (b - a) = b by omega]

theorem xsR_split (f : Nat → BitVec 64) {a b : Nat} (h : a ≤ b) :
    ∀ c, b ≤ c → xsR f a b ^^^ xsR f b c = xsR f a c
  | 0, hc => by
    have h1 : b = 0 := by omega
    have h2 : a = 0 := by omega
    subst h1 h2
    rw [xsR_self]
    exact BitVec.xor_zero
  | c + 1, hc => by
    by_cases e : b = c + 1
    · subst e
      rw [xsR_self]
      exact BitVec.xor_zero
    · rw [xsR_succ f (by omega), xsR_succ f (by omega), ← BitVec.xor_assoc, xsR_split f h c (by omega)]

/-! ## The blocks -/

theorem blk_mono (m : MachineData) {b b' : Nat} (h : b ≤ b') : blk m b ≤ blk m b' :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem blk_zero (m : MachineData) : blk m 0 = 0 := by
  unfold blk
  rw [Nat.zero_mul, Nat.zero_div]

theorem blk_top {m : MachineData} (h : 0 < nT m) : blk m (nT m) = nC m := by
  unfold blk
  exact Nat.mul_div_cancel_left _ h

/-- An index below `f t` lies in some block `b < t`. -/
theorem cover (f : Nat → Nat) (h0 : f 0 = 0) : ∀ t i, i < f t → ∃ b < t, f b ≤ i ∧ i < f (b + 1)
  | 0, i, hi => absurd hi (by omega)
  | t + 1, i, hi => by
    by_cases h : i < f t
    · obtain ⟨b, hb, h1, h2⟩ := cover f h0 t i h
      exact ⟨b, by omega, h1, h2⟩
    · exact ⟨t, by omega, by omega, hi⟩

/-- The slots below `j` combined: the indices below `blk j`. -/
def accJ (X : Ix) (m : MachineData) (w j : Nat) : BitVec 64 := xsR (fun i => X.val m i w) 0 (blk m j)

theorem accJ_zero (X : Ix) (m : MachineData) (w : Nat) : accJ X m w 0 = 0 := by
  unfold accJ
  rw [blk_zero, xsR_self]

theorem accJ_succ (X : Ix) (m : MachineData) (w j : Nat) : accJ X m w (j + 1) = accJ X m w j ^^^ slotV X m j w :=
  (xsR_split _ (Nat.zero_le _) _ (blk_mono m (Nat.le_succ j))).symm

theorem accJ_top (X : Ix) {m : MachineData} (h : 0 < nT m) (w : Nat) : accJ X m w (nT m) = accV X m w := by
  unfold accJ accV
  rw [blk_top h]

/-! ## The counts -/

/-- The magic division: `mulhi` by `⌈2^64 / 25⌉` is a division by 25. -/
theorem div25 (d : Nat) (h : d < 2 ^ 57) : d * 737869762948382065 / 2 ^ 64 = d / 25 := by
  omega

theorem mulhi_eval [Labels] (E : Env) (s : Sym) :
    ((Sym.bin .mulhi .W64 (.lit 737869762948382065) s).eval E).toNat =
      (s.eval E).toNat * 737869762948382065 / 2 ^ 64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.unsigned, Width.bits, Int.shiftRight_eq_div_pow]
  have hx := (s.eval E).isLt
  rw [show (737869762948382065#64).toNat = 737869762948382065 from rfl, ← Int.natCast_mul,
    ← Int.natCast_ediv, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have hlt : 737869762948382065 * (s.eval E).toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm]

theorem dS_eval [Labels] (E : Env) (h : (E.regs .r8).toNat ≤ 2 ^ 60) :
    (dS.eval E).toNat = ((E.regs .r8).toNat + 3199) / 128 := by
  simp only [dS, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  rw [show ∀ y : BitVec 64, y.ushiftRight 7 = y >>> 7 from fun _ => rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]
  have e : (E.regs .r8).toNat + 3199 % 2 ^ 64 = (E.regs .r8).toNat + 3199 := by omega
  rw [e, Nat.mod_eq_of_lt (by omega)]

/-- `n = ceil(len / 3200)`. -/
theorem nS_eval [Labels] (E : Env) (h : (E.regs .r8).toNat ≤ 2 ^ 60) :
    nS.eval E = BitVec.ofNat 64 (((E.regs .r8).toNat + 3199) / 3200) := by
  have hd := dS_eval E h
  apply BitVec.eq_of_toNat_eq
  rw [show nS = Sym.bin .mulhi .W64 (.lit 737869762948382065) dS from rfl, mulhi_eval, hd,
    div25 _ (by omega), BitVec.toNat_ofNat]
  omega

theorem ofNatT (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- `blocks = min(n, 128)`, as `cmovb` computes it. -/
theorem tS_eval [Labels] (E : Env) {n : Nat} (hn : nS.eval E = BitVec.ofNat 64 n) (h : n < 2 ^ 64) :
    tS.eval E = BitVec.ofNat 64 (min n 128) := by
  have e : tS.eval E = if (nS.eval E).ult (BitVec.ofNat 64 128) = true then nS.eval E else BitVec.ofNat 64 128 := by
    simp only [tS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  have hc : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 128) = decide (n < 128) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [e, hn, hc]
  by_cases h1 : n < 128
  · simp only [h1, decide_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    try rw [Nat.min_eq_right (by omega)]

theorem sz_tab : ∀ v : Fin 129, BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 v.val))
    (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * v.val) := by decide +kernel

/-- `64 blocks`, in 32 bits. -/
theorem szS_eval [Labels] (E : Env) {t : Nat} (ht : tS.eval E = BitVec.ofNat 64 t) (h : t ≤ 128) :
    szS.eval E = BitVec.ofNat 64 (64 * t) := by
  have e : szS.eval E = BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (tS.eval E)) (BitVec.ofNat 64 6) := by
    simp only [szS, Sym.eval]
  rw [e, ht]
  exact sz_tab ⟨t, by omega⟩

/-- The XOR of a register with a slot's word. -/
theorem xS_eval [Labels] (E : Env) (q : Reg64) (w : Nat) : (xS q w).eval E = E.regs q ^^^ E.load 0 (8 * w) 8 := by
  simp only [xS, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

end X86.Pilot.TWP
