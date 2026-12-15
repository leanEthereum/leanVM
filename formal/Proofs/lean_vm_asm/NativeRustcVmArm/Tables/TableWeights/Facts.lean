module

public import NativeRustcVmArm.Tables.TableWeights.Glue
public import NativeVm.Math.Tables.Rows

/-! Model values and the input ranges read by the loop. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables
open NativeRustcVm (EWAt)

public section

variable {m0 d : MachineData}

theorem six_tables : nTables = 6 := NativeVm.Math.Tables.tablesW_size

theorem size_H : (H m0).size = 6 := by simp [heightsOf, six_tables]
theorem size_P : (P m0).size = n m0 := by simp [slice]
theorem size_W (c : Nat) : (W m0 c).size = 6 := by rw [size_twPrefix, size_H]

theorem H_getD {j : Nat} (hj : j < 6) : (H m0).getD j 0 = (hword m0 j).toNat := by
  simp [heightsOf, six_tables, Array.getD, hj, NativeRustcVm.wordsOf, UInt64.toNat_toBitVec]

theorem getD_of_lt {α : Type} {a : Array α} {j : Nat} {d : α} (h : j < a.size) :
    a.getD j d = a[j] := by simp [Array.getD, h]

theorem W_zero (j : Fin 6) : (W m0 0).getD j 0 = 1 := by
  unfold W
  rw [twPrefix_zero]
  simp [Array.getD, size_H, j.isLt]

theorem W_succ {c : Nat} (hc : c < n m0) (j : Fin 6) :
    (W m0 (c + 1)).getD j 0 =
      (W m0 c).getD j 0 * (if c < (H m0).getD j 0 then fac m0 c else ch m0 c) := by
  have hcP : c < (P m0).size := by rwa [size_P]
  have hs : (twStep (H m0) (E m0) (W m0 c) ((P m0)[c], c)).size = 6 := by
    rw [size_twStep _ _ _ _ (size_twPrefix ..), size_H]
  unfold W fac ch
  have hw : j.val < (twPrefix (H m0) (E m0) (P m0) c).size := by
    rw [size_twPrefix, size_H]; exact j.isLt
  have hh : j.val < (H m0).size := by rw [size_H]; exact j.isLt
  rw [twPrefix_succ _ _ _ hcP, getD_of_lt (by rw [hs]; exact j.isLt), getElem_twStep,
    getD_of_lt hw, getD_of_lt hh, getD_of_lt hcP]

theorem wordIndex {c : Nat} (hc : c < 2 ^ 64) (w : BitVec 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 c) w = decide (c < w.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem read_coord {a len : UInt64} {c : Nat} (h : SliceOk m0 a len tableWeightsStack)
    (hc : c < len.toNat) : Readable m0 (off a.toBitVec (24 * c)) 24 ∧
      OffStack m0 (off a.toBitVec (24 * c)) 24 tableWeightsStack := by
  obtain ⟨⟨hm, hn⟩, ha⟩ := h
  have hb : 24 * c + 24 ≤ 24 * len.toNat := by omega
  refine ⟨⟨mapped_off hm hb, NativeRustcVm.NoWrap.sub hn hb⟩, ?_⟩
  unfold OffStack
  have hval : (off a.toBitVec (24 * c)).toNat = a.toNat + 24 * c := toNat_off (by
    rw [UInt64.toNat_toBitVec]
    change a.toNat + 24 * len.toNat ≤ 2 ^ 64 at hn; omega)
  unfold OffStack Apart at ha
  unfold Apart
  change a.toNat + 24 * len.toNat ≤ _ ∨ _ ≤ a.toNat at ha
  rw [hval]
  omega

theorem pointIn (h : StackOk m0 tableWeightsStack) (f : Live m0 d)
    {p : BitVec 64} {len : Nat} (hr : Readable m0 p len) (ha : OffStack m0 p len tableWeightsStack) :
    Readable d p len ∧ ∀ i < len, d.dmem.get? (off p i) = m0.dmem.get? (off p i) := by
  refine ⟨⟨fun i hi ↦ f.frame.kept _ (hr.1 i hi), hr.2⟩, fun i hi ↦ f.same _ ?_⟩
  have hs := toNat_stackBelow h.2.1
  have he := m0.regs.SP.toNat_lt
  have hle := h.2.1
  exact NativeRustcVm.Apart.not_inRange_add ha hr.2
    (by change (stackBelow m0 tableWeightsStack).toNat + tableWeightsStack ≤ 2 ^ 64; rw [hs]; omega) hi

theorem slice_getD {a len : UInt64} {c : Nat} (hc : c < len.toNat) :
    (slice m0 a len).getD c 0 = NativeRustcVm.ewOf m0.dmem (off a.toBitVec (24 * c)) := by
  simp [slice, Array.getD, hc]

theorem coordAt (h : StackOk m0 tableWeightsStack) (f : Live m0 d)
    {a len : UInt64} (hs : SliceOk m0 a len tableWeightsStack) {c : Nat} (hc : c < len.toNat) :
    EWAt d.dmem (off a.toBitVec (24 * c)) ((slice m0 a len).getD c 0) := by
  obtain ⟨hr, ha⟩ := read_coord hs hc
  rw [slice_getD hc]
  have hx := NativeRustcVm.ewAt_of_mapped hr.1
  exact bytesAt_congr hx fun i hi ↦ (pointIn h f hr ha).2 i (by
    rwa [NativeRustcVm.length_ewBytes] at hi)

theorem E_none {c : Nat} (hc : ¬ c < m0.regs.X3.toNat) : (E m0).getD c 0 = 0 := by
  simp [slice, Array.getD, hc]

theorem adj_c0 (c : Nat) : (adj m0 c).c0.toBitVec = 1#64 ^^^ ((E m0).getD c 0).c0.toBitVec := rfl

theorem fac_c0 (c : Nat) : (fac m0 c).c0.toBitVec =
    (adj m0 c).c0.toBitVec ^^^ (ch m0 c).c0.toBitVec := rfl

theorem fac_c1 (c : Nat) : (fac m0 c).c1.toBitVec =
    ((E m0).getD c 0).c1.toBitVec ^^^ (ch m0 c).c1.toBitVec := by
  change ((0 ^^^ ((E m0).getD c 0).c1) ^^^ (ch m0 c).c1).toBitVec = _
  rw [UInt64.zero_xor]; rfl

theorem fac_c2 (c : Nat) : (fac m0 c).c2.toBitVec =
    ((E m0).getD c 0).c2.toBitVec ^^^ (ch m0 c).c2.toBitVec := by
  change ((0 ^^^ ((E m0).getD c 0).c2) ^^^ (ch m0 c).c2).toBitVec = _
  rw [UInt64.zero_xor]; rfl

end
end NativeRustcVmArm.Tables.TableWeights
