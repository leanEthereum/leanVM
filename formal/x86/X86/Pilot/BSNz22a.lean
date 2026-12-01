module

public import X86.Pilot.BSNzDefs
public import X86.Pilot.BSZero1
public import X86.Pilot.EqTabModel

/-!
# `deferred::bytecode_sums`: facts for the nonzero branch's first call

A frame word misses a callee's frame ending anywhere below it (`word_miss2`); a point word through writes in the frame
(`pwF`); the `bytecode_rows` assert's test (`tst8`); the rows per slot from the table's length (`shr14`, `shl4`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- A frame word misses a callee's frame: data memory, apart from the registry, above a range ending below it. -/
theorem word_miss2 {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem) {o j : Nat}
    (h2 : o + j < 240) {lo : BitVec 64} {n : Nat} (hlo : lo.toNat + n ≤ (B m).toNat + o) :
    ¬(d.dmem.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange lo n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have e := fa hpre h2
  rintro (hq | hq | hq)
  · have := (hBm.of_kept hk) (o + j) h2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    rw [hq] at this
    exact absurd this (by decide)
  · have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at hBg
    rw [inRange_iff b0, e] at hq
    rw [hB] at hBg
    omega_only [hq, hBg, h2, h0, hk0]
  · rw [hB] at hlo
    rw [inRange_iff (by omega_only [hlo, h0, h1, hk0, h2]), e] at hq
    omega_only [hq, hlo, h2, h0, hk0]

/-- A point word through writes in the frame. -/
theorem pwF {D : Nat} {m : MachineData} {d : DataMem} (hpre : Pre D m) (hf : SameOutside m.dmem d (InRange (B m) 232))
    {i j : Nat} (hi : i < pN m) (hj : j < 2) :
    word d (pP m + BitVec.ofNat 64 (16 * i + 8 * j)) = pw m i j := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hp16 := p16 hpre
  have pn := hpre.pNw
  have pa := hpre.pW
  unfold NoWrap at pn
  unfold Apart at pa
  have ha : (pP m + BitVec.ofNat 64 (16 * i + 8 * j)).toNat = (pP m).toNat + (16 * i + 8 * j) :=
    toNat_add_ofNat _ _ (by omega_only [pn, hi, hj, hp16])
  refine keepW hf (by omega_only [ha, pn, hi, hj]) fun p hp => ?_
  rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB] at hp
  rw [ha]
  omega_only [hp, pa, hW, h0, h1, hk0, hi, hj]

omit [XHostV] [AllocModel] in
theorem land_lo (a : Nat) (h : a < 16384) : a &&& 114688 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 14
  · have : ∀ i < 14, Nat.testBit 114688 i = false := by decide
    rw [this i hi, Bool.and_false]
  · have : a < 2 ^ i := Nat.lt_of_lt_of_le (show a < 2 ^ 14 from h) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow this, Bool.false_and]

omit [XHostV] [AllocModel] in
/-- **The `bytecode_rows` assert's test**: bits 14 to 16 of the length are clear. -/
theorem tst8 {n : Nat} (hn : n < 2 ^ 64) (hs : n / 2 ^ 14 % 8 = 0) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 114688)) (BitVec.ofNat 64 0) =
      true := by
  have h1 : n % 2 ^ 32 &&& 114688 = n % 2 ^ 14 &&& 114688 := by
    have e1 : n % 2 ^ 32 &&& 114688 < 2 ^ 17 := Nat.and_lt_two_pow _ (by decide)
    have e2 : n % 2 ^ 14 &&& 114688 < 2 ^ 17 := Nat.and_lt_two_pow _ (by decide)
    rw [← Nat.mod_eq_of_lt e1, ← Nat.mod_eq_of_lt e2, Nat.and_mod_two_pow, Nat.and_mod_two_pow]
    congr 1
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    omega
  have h2 : n % 2 ^ 32 &&& 114688 = 0 := by rw [h1]; exact land_lo _ (Nat.mod_lt _ (by decide))
  simp only [CmpOp.apply, BinOp.apply, low, ext, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  rw [show (114688 % 2 ^ 64 % 2 ^ 32) = 114688 from rfl, Nat.mod_eq_of_lt hn, h2]

omit [XHostV] [AllocModel] in
theorem shr14 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 14) = BitVec.ofNat 64 (x.toNat / 2 ^ 14) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 14) = 14 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight 14 = x >>> 14 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have := x.isLt
  simp only [Width.bits]
  omega

omit [XHostV] [AllocModel] in
theorem sub10 {n : Nat} (hn : n < 2 ^ 64) (h : 10 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551606) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n - 10) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits, Nat.reducePow]
  omega

end

end X86.Pilot.BS
