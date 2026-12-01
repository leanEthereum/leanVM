module

public import X86.Pilot.NC5Model

/-!
# `keccak_gkr::open::slices`' pool task: places

The stack, a slot's words and output as numbers; reads of what the task never writes.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64

@[expose] public section

section
variable [XHostV]

/-- The places of the frame and the stack, as numbers. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (Fb m).toNat + 1248 = (rspOf m).toNat ∧ (T m).toNat + 1344 = (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
      (rspOf m).toNat % 16 = 8 := by
  obtain ⟨h1, h2, h3⟩ := geo hpre
  have := hpre.kLo
  exact ⟨by omega, by omega, h3, hpre.al⟩

/-- The frame: mapped (through `Kept`), not wrapping. -/
theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (Fb m) 1256 ∧ NoWrap (Fb m) 1256 := by
  obtain ⟨g1, g2, g3, -⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

/-- Byte `o` of slot `j`'s output, from the task's first slot's. -/
theorem oS_nat {m : MachineData} (hpre : Pre m) {j : Nat} (h1 : sOf m ≤ j) (h2 : j < eOf m) {o : Nat}
    (ho : o < 16384) : (oS m j + BitVec.ofNat 64 o).toNat = (oS m (sOf m)).toNat + (16384 * (j - sOf m) + o) := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e : oS m j + BitVec.ofNat 64 o = oS m (sOf m) + BitVec.ofNat 64 (16384 * (j - sOf m) + o) := by
    unfold oS
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    have : 16384 * j = 16384 * sOf m + 16384 * (j - sOf m) := by rw [← Nat.mul_add]; congr 1; omega
    omega
  have : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  rw [e, toNat_add_ofNat _ _ (by omega)]

/-- Byte `o` of slot `j`'s words, from the task's first slot's. -/
theorem wP_nat {m : MachineData} (hpre : Pre m) {j : Nat} (h1 : sOf m ≤ j) (h2 : j < eOf m) {o : Nat}
    (ho : o < 8 * nN m) : (wP m j + BitVec.ofNat 64 o).toNat = (wP m (sOf m)).toNat + (8 * nN m * (j - sOf m) + o) := by
  have hn := hpre.wNw
  unfold NoWrap at hn
  have hm : 8 * nN m * (j - sOf m) + 8 * nN m ≤ 8 * nN m * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have e : wP m j + BitVec.ofNat 64 o = wP m (sOf m) + BitVec.ofNat 64 (8 * nN m * (j - sOf m) + o) := by
    unfold wP
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    have : j * nN m = sOf m * nN m + (j - sOf m) * nN m := by rw [← Nat.add_mul]; congr 1; omega
    rw [this, Nat.mul_add, Nat.mul_comm (j - sOf m), Nat.mul_assoc]
    omega
  rw [e, toNat_add_ofNat _ _ (by omega)]

/-- A word the task never writes: as the caller had it. -/
theorem keepRd {m : MachineData} (hpre : Pre m) {d : DataMem} {j : Nat} (hj : j ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m j)) {a : BitVec 64} (hnw : NoWrap a 8)
    (hO : Apart a 8 (oS m (sOf m)) (16384 * (eOf m - sOf m))) (hK : Apart a 8 (T m) 1352) :
    word d a = word m.dmem a := by
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  unfold NoWrap at hnw o0 k0
  unfold Apart at hO hK
  have hm : 16384 * (j - sOf m) ≤ 16384 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  refine hf.word fun i hi h => ?_
  rcases h with h | h <;> revert h <;> range_omega

/-- Bytes apart from the output and the stack are not written. -/
theorem notWr {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j ≤ eOf m) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n) (hO : Apart a n (oS m (sOf m)) (16384 * (eOf m - sOf m))) (hK : Apart a n (T m) 1352)
    {b : Nat} (hb : b < n) : ¬Wr m j (a + BitVec.ofNat 64 b) := by
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  unfold NoWrap at hnw o0 k0
  unfold Apart at hO hK
  have hm : 16384 * (j - sOf m) ≤ 16384 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  unfold Wr
  rintro (h | h) <;> revert h <;> range_omega

/-- Slots before `j` stay done through a frame missing their output. -/
theorem DoneS.keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {j : Nat} (hj : j ≤ eOf m)
    (hD : DoneS m d j) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (oS m (sOf m)).toNat ∨ (oS m (sOf m)).toNat + 16384 * (j - sOf m) ≤ p.toNat) :
    DoneS m d' j := by
  intro j' h1 h2 i hi z hz h hh
  have ha := oS_nat hpre h1 (by omega) (o := 1024 * i + 16 * z + 8 * h) (by omega)
  have hm : 16384 * (j' - sOf m) + 16384 ≤ 16384 * (j - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  rw [hf.word fun b hb hx => by
    have := hX _ hx
    rw [toNat_add_ofNat _ _ (by have := hpre.oNw; unfold NoWrap at this; omega), ha] at this
    omega]
  exact hD j' h1 h2 i hi z hz h hh

/-- Slot `j`'s progress through a frame missing its output. -/
theorem Cur.keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {j c i r : Nat} (h1 : sOf m ≤ j)
    (h2 : j < eOf m) (hC : Cur m d j c i r) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (oS m j).toNat ∨ (oS m j).toNat + 16384 ≤ p.toNat) : Cur m d' j c i r := by
  intro i' hi z hz h hh
  have ha := oS_nat hpre h1 h2 (o := 1024 * i' + 16 * z + 8 * h) (by omega)
  have h0 := oS_nat hpre h1 h2 (o := 0) (by omega)
  rw [BitVec.add_zero] at h0
  rw [hf.word fun b hb hx => by
    have := hX _ hx
    rw [toNat_add_ofNat _ _ (by have := hpre.oNw; unfold NoWrap at this; omega), ha] at this
    omega]
  exact hC i' hi z hz h hh

end

end

end X86.Pilot.NC5Model
