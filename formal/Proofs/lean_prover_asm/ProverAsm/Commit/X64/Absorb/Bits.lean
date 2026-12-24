module

public import ProverAsm.Commit.X64.Absorb.Div

/-!
# `MerkleBuilder::absorb`: the claim's arithmetic

The claim's checks on the block of `n` rows at `first`: `n` a power of two (`popcnt n == 1`, then `tzcnt n`
is `log2 n`: `toNat_eq_two_pow_ctz`, `popcnt_one`), `first` aligned to it (`(n - 1) & first == 0`:
`aligned_apply`), the block inside the tree (`first + n ≤ N`, unsigned: `le_apply`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

@[expose] public section

/-- The set bits below `n + 1`: those below `n` and bit `n`. -/
theorem cpopNatRec_succ0 {w : Nat} (x : BitVec w) (n : Nat) :
    x.cpopNatRec (n + 1) 0 = x.cpopNatRec n 0 + (x.getLsbD n).toNat := by
  rw [BitVec.cpopNatRec_succ, Nat.zero_add, BitVec.cpopNatRec_eq]

theorem cpopNatRec_mono {w : Nat} (x : BitVec w) {n m : Nat} (h : n ≤ m) :
    x.cpopNatRec n 0 ≤ x.cpopNatRec m 0 := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp h; exact Nat.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · rw [cpopNatRec_succ0]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · obtain rfl := Nat.le_antisymm h h'; exact Nat.le_refl _

/-- Two set bits below `w` count twice. -/
theorem two_le_cpop {w : Nat} {x : BitVec w} {i j : Nat} (hij : i < j) (hj : j < w)
    (hi1 : x.getLsbD i = true) (hj1 : x.getLsbD j = true) : 2 ≤ x.cpopNatRec w 0 := by
  have h1 := cpopNatRec_succ0 x i
  have h2 := cpopNatRec_succ0 x j
  have m1 := cpopNatRec_mono x (show i + 1 ≤ j by omega)
  have m2 := cpopNatRec_mono x (show j + 1 ≤ w by omega)
  rw [hi1] at h1
  rw [hj1] at h2
  simp only [Bool.toNat_true] at h1 h2
  omega

/-- **A bit vector with one set bit is the power of two of its trailing zeros.** -/
theorem toNat_eq_two_pow_ctz {w : Nat} {x : BitVec w} (h : x.cpop.toNat = 1) :
    x.toNat = 2 ^ x.ctz.toNat ∧ x.ctz.toNat < w := by
  rw [BitVec.toNat_cpop] at h
  have hx : x ≠ 0#w := fun h0 => by rw [h0, BitVec.cpopNatRec_zero] at h; cases h
  have hk := BitVec.getLsbD_true_ctz_of_ne_zero hx
  have hkw : x.ctz.toNat < w := BitVec.lt_of_getLsbD hk
  have hbits : ∀ j, j < w → x.getLsbD j = (BitVec.twoPow w x.ctz.toNat).getLsbD j := by
    intro j _
    rw [BitVec.getLsbD_twoPow]
    by_cases hj : x.ctz.toNat = j
    · subst hj; simp [hk, hkw]
    · simp only [hj, decide_false, Bool.and_false]
      cases hj1 : x.getLsbD j
      · rfl
      · have hjw := BitVec.lt_of_getLsbD hj1
        rcases Nat.lt_or_gt_of_ne hj with hlt | hlt
        · have := two_le_cpop hlt hjw hk hj1; omega
        · have := two_le_cpop hlt hkw hj1 hk; omega
  refine ⟨?_, hkw⟩
  rw [show x.toNat = (BitVec.twoPow w x.ctz.toNat).toNat from
      congrArg BitVec.toNat (BitVec.eq_of_getLsbD_eq hbits), BitVec.toNat_twoPow,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]

/-- `popcnt x == 1` (32-bit compare): `x` is `2 ^ tzcnt x`. -/
theorem popcnt_one {x : BitVec 64}
    (h : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 x) (BitVec.ofNat 64 1) = true) :
    x.toNat = 2 ^ (UnOp.apply .ctz .W64 x).toNat ∧ (UnOp.apply .ctz .W64 x).toNat < 64 := by
  have hc : x.cpop.toNat = 1 := by
    have hle := BitVec.toNat_cpop_le x
    simp only [CmpOp.apply, UnOp.apply, low_W64, ext_W64, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
    omega
  have hct : (UnOp.apply .ctz .W64 x).toNat = x.ctz.toNat := by
    simp [UnOp.apply, low, ext, Width.bits]
  rw [hct]
  exact toNat_eq_two_pow_ctz hc

/-- `(n - 1) & f == 0`, `n` a power of two: `f` a multiple of `n`. -/
theorem aligned_apply {n f : BitVec 64} {k : Nat} (hn : n.toNat = 2 ^ k)
    (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 n
      (BitVec.ofNat 64 18446744073709551615)) f) (BitVec.ofNat 64 0) = true) : f.toNat % n.toNat = 0 := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt : 2 ^ k < 2 ^ 64 := by rw [← hn]; exact n.isLt
  have hm : (n + BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_add, hn, BitVec.toNat_ofNat]; omega
  rw [eq_apply, decide_eq_true_iff] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, hm, BitVec.toNat_ofNat, Nat.zero_mod] at h
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod] at h
  rw [hn]; exact h

/-! ## The checks pass on a block that fits -/

/-- The set bits below `n` of `2^k`: one once `n` passes `k`. -/
theorem cpopNatRec_twoPow {w k : Nat} (hk : k < w) :
    ∀ n, (BitVec.twoPow w k).cpopNatRec n 0 = if k < n then 1 else 0
  | 0 => by simp [BitVec.cpopNatRec]
  | n + 1 => by
    rw [cpopNatRec_succ0, cpopNatRec_twoPow hk n, BitVec.getLsbD_twoPow]
    by_cases h : k = n
    · subst h; simp [hk]
    · by_cases h' : k < n
      · simp [h, h', show k < n + 1 by omega]
      · simp [h, h', show ¬ k < n + 1 by omega]

/-- `popcnt (2^k) == 1`. -/
theorem popcnt_pow {x : BitVec 64} {k : Nat} (hx : x.toNat = 2 ^ k) :
    CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 x) (BitVec.ofNat 64 1) = true := by
  have hk : k < 64 := (Nat.pow_lt_pow_iff_right (by decide)).mp (hx ▸ x.isLt)
  have e : x = BitVec.twoPow 64 k := BitVec.eq_of_toNat_eq (by
    rw [hx, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)])
  have hc : x.cpop.toNat = 1 := by
    rw [BitVec.toNat_cpop, e, cpopNatRec_twoPow hk, ite_eq_left hk]
  simp only [CmpOp.apply, UnOp.apply, low_W64, ext_W64, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  have hle := BitVec.toNat_cpop_le x
  omega

/-- `(n - 1) & f == 0` for `f` a multiple of `n = 2^k`. -/
theorem aligned_of {n f : BitVec 64} {k : Nat} (hn : n.toNat = 2 ^ k) (hf : f.toNat % n.toNat = 0) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 n
      (BitVec.ofNat 64 18446744073709551615)) f) (BitVec.ofNat 64 0) = true := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt : 2 ^ k < 2 ^ 64 := by rw [← hn]; exact n.isLt
  have hm : (n + BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_add, hn, BitVec.toNat_ofNat]; omega
  rw [eq_apply, decide_eq_true_iff]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, hm, BitVec.toNat_ofNat, Nat.zero_mod]
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, ← hn]
  exact hf

/-- `a ≤ N`, unsigned, passes the check `a < N` or `a == N`. -/
theorem le_of {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    (!CmpOp.apply .ult .W64 a b && !CmpOp.apply .eq .W64 a b) = false := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · have : CmpOp.apply .ult .W64 a b = true := by
      simp only [CmpOp.apply, low_W64]; exact BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr h)
    simp [this]
  · have : CmpOp.apply .eq .W64 a b = true := by rw [eq_apply, decide_eq_true_iff]; exact h
    simp [this]

/-- `a ≤ N`, unsigned (`a < N` or `a == N`). -/
theorem le_apply {a b : BitVec 64}
    (h : (!CmpOp.apply .ult .W64 a b && !CmpOp.apply .eq .W64 a b) = false) : a.toNat ≤ b.toNat := by
  have h' : CmpOp.apply .ult .W64 a b = true ∨ CmpOp.apply .eq .W64 a b = true := by
    cases h1 : CmpOp.apply .ult .W64 a b <;> cases h2 : CmpOp.apply .eq .W64 a b <;> simp_all
  rcases h' with h' | h'
  · simp only [CmpOp.apply, low_W64] at h'
    exact Nat.le_of_lt (BitVec.lt_def.mp (BitVec.ult_iff_lt.mp h'))
  · rw [eq_apply, decide_eq_true_iff] at h'
    exact Nat.le_of_eq h'

end

end ProverAsm.Commit.X64.Absorb
