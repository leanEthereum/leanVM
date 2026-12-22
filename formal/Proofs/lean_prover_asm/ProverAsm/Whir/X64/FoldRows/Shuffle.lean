module

public import ProverAsm.Whir.X64.FoldRows.Field
public import ProverAsm.Whir.X64.FoldRows.Cuts
public import ProverAsm.Heavy
public import Elf.X64.Sym.Lanes
public meta import Kraken.X64.SIMD
public meta import ProverAsm.Whir.X64.FoldRows.Field
public meta import ProverAsm.Whir.X64.FoldRows.Cuts

/-!
# The table lookup `vpshufb` as `spill`

`fold_rows` reduces a high word's top nibble by one byte shuffle of the table `.LCPI693_0` by the
nibble (`vpshufb`). The executor's lane of that shuffle (`shufLaneSym`, the shuffle by a symbolic
mask) is `spill` of the nibble (`shuf_spill`): the mask's lane is the nibble, below `16`, so its low
byte picks the table's byte `spill`, its other bytes pick the table's byte `0`, which is `0`.
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The table `.LCPI693_0` as a vector: its words `tab0`, `tab1`. -/
def tabVec : BitVec 128 := BitVec.ofNat 128 (tab0 + tab1 * 2 ^ 64)

/-- The table's bytes: byte `a` is `spill a`, below `2^8`. -/
theorem spill_bits : ∀ a : Fin 16, ∀ i : Fin 64,
    (spill (BitVec.ofNat 64 a.val)).getLsbD i.val = (decide (i.val < 8) && (tabVec.lane 8 a.val).getLsbD i.val) := by
  heavy_decide

theorem tabVec_lane0 : tabVec.lane 8 0 = 0#8 := by decide

theorem tabV_ok [Kraken.Labels] (env : Env) : VecOk env tabV tabVec := by
  intro j hj
  match j, hj with
  | 0, _ => show lane64 tabVec 0 = BitVec.ofNat 64 tab0; decide
  | 1, _ => show lane64 tabVec 1 = BitVec.ofNat 64 tab1; decide
  | n + 2, h => exact absurd h (by omega)

/-- Byte `p` of a 128-bit vector's 64-bit lane `j`'s bits. -/
theorem lane8_bit {m : BitVec 128} {j q b : Nat} (hb : b < 8) :
    (m.lane 8 (8 * j + q)).getLsbD b = m.getLsbD (64 * j + (8 * q + b)) := by
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  congr 1; omega

/-- **The table looked up by a nibble** (`vpshufb`): the executor's lane is `spill` of the
nibble. -/
theorem shuf_spill [Kraken.Labels] {env : Env} {lm : List Sym} {m : BitVec 128} (hm : VecOk env lm m)
    {j : Nat} (hj : j < 2) {v : BitVec 64} (hv : lane64 m j = v) (h16 : v.toNat < 16) :
    (shufLaneSym tabV lm j).eval env = spill v := by
  have h := vecOk_shuffleBytesSym (w := .W128) (tabV_ok env) hm j (by simp only [AvxWidth.bits]; omega)
  have hlj : vlaneAt (mkLanes (vlanes .W128) (shufLaneSym tabV lm)) j = shufLaneSym tabV lm j := by
    simp [vlaneAt, mkLanes, vlanes, hj]
  rw [hlj] at h
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and]
  have hbyte : (tabVec.shuffleBytes m).getLsbD (64 * j + i) =
      ((tabVec.shuffleBytes m).lane 8 (8 * j + i / 8)).getLsbD (i % 8) := by
    rw [lane8_bit (by omega)]; congr 1; omega
  have hl : (tabVec.shuffleBytes m).lane 8 (8 * j + i / 8) =
      if (m.lane 8 (8 * j + i / 8)).msb then 0#8
      else tabVec.lane 8 (16 * ((8 * j + i / 8) / 16) + (m.lane 8 (8 * j + i / 8)).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes .W128 .W8 _ _ _ (by simp only [LaneWidth.bits, AvxWidth.bits]; omega)]
  have hmb : m.lane 8 (8 * j + i / 8) = (v >>> (8 * (i / 8))).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [lane8_bit hb, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hb,
      Bool.true_and, ← hv, getLsbD_lane64]
    by_cases h64 : 8 * (i / 8) + b < 64
    · simp [h64]
    · simp only [h64, decide_false, Bool.false_and]
      exact BitVec.getLsbD_of_ge m _ (by omega)
  have hv' : v = BitVec.ofNat 64 v.toNat := by simp
  have hp16 : (8 * j + i / 8) / 16 = 0 := by omega
  rw [hbyte, hl, hmb, hp16, Nat.mul_zero, Nat.zero_add]
  have hsb := spill_bits ⟨v.toNat, h16⟩ ⟨i, hi⟩
  simp only at hsb
  rw [← hv'] at hsb
  rw [hsb]
  by_cases hq : i / 8 = 0
  · have hi8 : i < 8 := by omega
    have hmsb : ((v >>> (8 * (i / 8))).setWidth 8).msb = false := by
      have h7 : v.getLsbD 7 = false := by
        rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
      rw [hq, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      simpa using h7
    have htn : ((v >>> (8 * (i / 8))).setWidth 8).toNat % 16 = v.toNat := by
      rw [hq, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]; omega
    rw [hmsb, htn, Nat.mod_eq_of_lt hi8]
    simp [hi8]
  · have hz : v >>> (8 * (i / 8)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_zero]
      apply Nat.div_eq_of_lt
      calc v.toNat < 2 ^ 4 := h16
        _ ≤ 2 ^ (8 * (i / 8)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hz]
    simp [show ¬i < 8 by omega, tabVec_lane0]

end

end ProverAsm.Whir.X64.FoldRows
