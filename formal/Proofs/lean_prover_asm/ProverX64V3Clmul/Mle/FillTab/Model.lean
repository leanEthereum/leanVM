module

public import ProverX64V3Clmul.Mle.FillTab.Rows
public import ProverX64V3Clmul.Runtime.Join
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Runtime.Sites.FillEqTableModel

/-!
# `fill_eq_table`'s output against `eq(r, ·)`

The claims of the dispatch, run in index order (`RanInOrder`, from `drain` or the inline path),
write entry `j` of the output as `fieldMul high[j / L] low[j % L]` of the memory the dispatch
started from (`ran_entry`). With `low` holding `eq(r[..10], ·)` and `high` `eq(r[10..], ·)`, that is
`eq(r, j)` (`fillEntry_eq`, by `eqWeight_append`). An element of `E` stored as its three limbs
(`EAt`) is its 192-bit word `encE` (`eAt_iff`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Pool.GPowers (wordOf_add wordOf_lt)

public section

/-- A stored element's word: its limbs, little-endian. -/
theorem encE_toNat (e : E) : (encE e).toNat = (ProverAsm.Mle.F192.ofE e).c0.toNat +
    2 ^ 64 * ((ProverAsm.Mle.F192.ofE e).c1.toNat + 2 ^ 64 * (ProverAsm.Mle.F192.ofE e).c2.toNat) := by
  unfold encE F192.toBV
  generalize ProverAsm.Mle.F192.ofE e = x
  obtain ⟨c0, c1, c2⟩ := x
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt c1.isLt, ← Nat.shiftLeft_add_eq_or_of_lt c0.isLt]
  simp only [Nat.shiftLeft_eq]
  ring

/-- **An element's three limbs are its 24-byte word.** -/
theorem eAt_iff {d : DataMem} {a : BitVec 64} {e : E} : EAt d a e ↔ WordAt d a 24 (encE e).toNat := by
  have h24 : wordOf d a 24 = wordOf d a 8 + 2 ^ 64 * (wordOf d (a + 8#64) 8 +
      2 ^ 64 * wordOf d (a + 16#64) 8) := by
    rw [show 24 = 8 + 16 from rfl, wordOf_add, show 16 = 8 + 8 from rfl, wordOf_add,
      show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hl := fun a' ↦ wordOf_lt d a' 8
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num] at hl
  have m24 : ∀ {b : BitVec 64} {o : Nat}, o + 8 ≤ 24 → (Mapped d a 24 → Mapped d (a + BitVec.ofNat 64 o) 8) :=
    fun {b o} ho hm i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  have c0 := (ProverAsm.Mle.F192.ofE e).c0.isLt
  have c1 := (ProverAsm.Mle.F192.ofE e).c1.isLt
  have c2 := (ProverAsm.Mle.F192.ofE e).c2.isLt
  constructor
  · rintro ⟨h0, h8, h16⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · by_cases i8 : i < 8
      · exact h0.1 i i8
      by_cases i16 : i < 16
      · have := h8.1 (i - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 + (i - 8) = i by omega] at this
      · have := h16.1 (i - 16) (by omega)
        rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 16 + (i - 16) = i by omega] at this
    · rw [h24, h0.2, h8.2, h16.2, encE_toNat]
  · rintro ⟨hm, hw⟩
    rw [h24, encE_toNat] at hw
    have h8 := hl (a + 8#64)
    have h16 := hl (a + 16#64)
    have h0 := hl a
    have e0 : wordOf d a 8 = (ProverAsm.Mle.F192.ofE e).c0.toNat := by omega
    have e1 : wordOf d (a + 8#64) 8 = (ProverAsm.Mle.F192.ofE e).c1.toNat := by omega
    have e2 : wordOf d (a + 16#64) 8 = (ProverAsm.Mle.F192.ofE e).c2.toNat := by omega
    refine ⟨⟨fun i hi ↦ ?_, e0⟩, ⟨fun i hi ↦ ?_, e1⟩, ⟨fun i hi ↦ ?_, e2⟩⟩
    · exact hm i (by omega)
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (by omega)

/-- A stored element, read as a 192-bit word. -/
theorem word192_of_eAt {d : DataMem} {a : BitVec 64} {e : E} (h : EAt d a e) : word192 d a = encE e := by
  unfold word192
  rw [(eAt_iff.mp h).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The output's entry from the two tables**: `high[j / 1024] · low[j % 1024]` is `eq(r, j)`. -/
theorem fillEntry_eq {y : FillLayout} {d : DataMem} {r : List E} (hn : 10 ≤ r.length)
    (hL : y.L = 1024)
    (hlow : ∀ x < 2 ^ (r.take 10).length,
      EAt d (y.lp + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight (r.take 10) x))
    (hhigh : ∀ x < 2 ^ (r.drop 10).length,
      EAt d (y.hp + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight (r.drop 10) x))
    {j : Nat} (hj : j < 2 ^ r.length) :
    fillEntry fieldMul y d j = encE (ProverAsm.Mle.eqWeight r j) := by
  have hlen : (r.take 10).length = 10 := by simp; omega
  have hsplit : 2 ^ r.length = 2 ^ (r.drop 10).length * 1024 := by
    simp only [List.length_drop]
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← pow_add]; congr 1; omega
  unfold fillEntry
  rw [hL, word192_of_eAt (hhigh _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hsplit]; exact hj))),
    word192_of_eAt (hlow _ (by rw [hlen]; exact Nat.mod_lt _ (by decide))), fieldMul_encE]
  conv_rhs => rw [← List.take_append_drop 10 r, ProverAsm.Mle.eqWeight_append, hlen]
  rw [mul_comm]
  rfl

/-- **The claims run in index order write the output**: an entry's bytes outside `X` are its
`fillEntry` of the memory the dispatch started from. -/
theorem ran_entry {y : FillLayout} (hok : FillOk y) {T : Nat} {d0 d : DataMem}
    {X : BitVec 64 → Prop} (h : RanInOrder T y.tasks (fillEff fieldMul y) Eq d0 X d) {j : Nat}
    (hj : j < y.n) (hX : ∀ i < 24, ¬ X (y.base + BitVec.ofNat 64 (24 * j + i))) :
    WordAt d (y.base + BitVec.ofNat 64 (24 * j)) 24 (fillEntry fieldMul y d0 j).toNat := by
  obtain ⟨cs, d', ht, rfl, hso⟩ := h
  have hb := hok.base_lt
  refine wordAt_of_digits (BitVec.isLt (fillEntry fieldMul y d0 j)) fun i hi ↦ ?_
  have ha : y.base + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i =
      y.base + BitVec.ofNat 64 (24 * j + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk : (y.base + BitVec.ofNat 64 (24 * j + i) - y.base).toNat = 24 * j + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ha, hso _ (hX i hi), fillEff, ht.runClaims_loop, Nat.sub_zero, get?_fillTasks fieldMul hok,
    ite_eq_left (by simp only [FInTasks, Nat.zero_add]; rw [fLo_tasks hok, hk]; simp [fLo]; omega),
    fillByte, hk, show (24 * j + i) / 24 = j by omega, show (24 * j + i) % 24 = i by omega]
  rfl

end

end ProverX64V3Clmul.Mle.FillTab
