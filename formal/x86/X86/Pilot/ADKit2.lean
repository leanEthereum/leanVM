module

public import X86.Pilot.ADKit
public import X86.Pilot.HashManyModel

/-!
# `aggregate_deferred_claims`: the callees' values on the entry's memory

`hash_from_state(label, iv)` and `g_pow(n)` depend only on their arguments and the read-only bytes they read
(`labH_of`, `gpowAt_of`), so a call's value is the one `inOf` states on the entry's memory.
-/

namespace X86.Pilot.ADKit2

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit

@[expose] public section

theorem finalAt_congr {d d' : DataMem} {s a : BitVec 64} {len : Nat} (hl : len < 136)
    (hs : ∀ i < 200, d'.get? (s + BitVec.ofNat 64 i) = d.get? (s + BitVec.ofNat 64 i))
    (ha : ∀ i < len, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    HashMany.finalAt d' s a len = HashMany.finalAt d s a len := by
  unfold HashMany.finalAt
  have h0 : len / 136 = 0 := Nat.div_eq_of_lt hl
  have hA : HashMany.absorbAt d' s a 0 = HashMany.absorbAt d s a 0 :=
    SampleVecModel.lanesAt_congr fun j hj => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs _ (by omega)
  have hP : ∀ i, HashMany.padAt d' a len i = HashMany.padAt d a len i := fun i => by
    unfold HashMany.padAt
    by_cases hi : i < len % 136
    · rw [ite_eq_left hi, ite_eq_left hi]
      unfold HashMany.msgAt
      rw [h0, Nat.mul_zero, Nat.zero_add, ha i (by omega)]
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hT : HashMany.tailAt d' a len = HashMany.tailAt d a len := by
    funext j
    unfold HashMany.tailAt
    simp only [hP]
  rw [h0, hA, hT]

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

omit [AllocModel] in
/-- **`hash_from_state(label, 31, iv)`'s lanes** at a machine reading the entry's label and state. -/
theorem labH_of {d : MachineData} (hsi : reg d .rsi = labA) (hdx : reg d .rdx = 31#64) (hcx : reg d .rcx = ivA)
    (hl : ∀ i < 31, d.dmem.get? (labA + BitVec.ofNat 64 i) = m.dmem.get? (labA + BitVec.ofNat 64 i))
    (hv : ∀ i < 200, d.dmem.get? (ivA + BitVec.ofNat 64 i) = m.dmem.get? (ivA + BitVec.ofNat 64 i)) (j : Nat) :
    (Keccak.lane (HashFromState.final d) j).toBitVec = labH m j := by
  unfold labH
  rw [HashMany.final_eq, HashMany.final_eq]
  show (Keccak.lane (HashMany.finalAt d.dmem (reg d .rcx) (reg d .rsi) (reg d .rdx).toNat) j).toBitVec =
    (Keccak.lane (HashMany.finalAt m.dmem ivA labA (31#64 : BitVec 64).toNat) j).toBitVec
  rw [hsi, hdx, hcx, show (31#64 : BitVec 64).toNat = 31 from rfl, finalAt_congr (by decide) hv hl]

omit [AllocModel] in
/-- **`g_pow(n)`** at a machine reading the entry's tables. -/
theorem gpowAt_of {d : MachineData} {n : Nat} (hdi : reg d .rdi = BitVec.ofNat 64 n)
    (hlo : ∀ i < 524288, d.dmem.get? (GPow.loT + BitVec.ofNat 64 i) = m.dmem.get? (GPow.loT + BitVec.ofNat 64 i))
    (hhi : ∀ i < 524288, d.dmem.get? (GPow.hiT + BitVec.ofNat 64 i) = m.dmem.get? (GPow.hiT + BitVec.ofNat 64 i)) :
    GPow.gpowM d = gpowAt m n := by
  unfold gpowAt
  have he : GPow.eOf d = GPow.eOf { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) } := by
    unfold GPow.eOf
    rw [show d.regs.get64 .rdi = BitVec.ofNat 64 n from hdi]
    rfl
  have hlt : GPow.eOf d < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hL : ∀ i < 65536, GPow.gLo d i = GPow.gLo { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) } i :=
    fun i hi => word_congr fun t ht => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hlo _ (by omega)
  have hH : ∀ i < 65536, GPow.gHi d i = GPow.gHi { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) } i :=
    fun i hi => word_congr fun t ht => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hhi _ (by omega)
  unfold GPow.gpowM GPow.aOf GPow.bOf
  rw [← he]
  by_cases h0 : GPow.eOf d / 65536 = 0
  · rw [ite_eq_left h0, ite_eq_left h0, hL _ (by omega)]
  · rw [ite_eq_right h0, ite_eq_right h0, hL _ (Nat.mod_lt _ (by decide)), hH _ (by omega)]

end

end

end X86.Pilot.ADKit2
