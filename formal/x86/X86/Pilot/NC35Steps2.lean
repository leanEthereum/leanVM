module

public import X86.Pilot.NC35Steps1
public import X86.Pilot.MallocKit
public import X86.Cfg.Tac2

/-!
# `Terms::project`'s pool task (`New_call_35`): the slots past a task

What the store of task `task`'s vector keeps (`inv_store`): from the slots before it at the head's memory `d0`, the
body's guarantee (`At852`) and the store's 24 bytes, the slots up to `task` done and the frame `XT m (task + 1)`.
-/

namespace X86.Pilot.NC35Steps2

open X86.Sym X86.Cfg X86.Pilot.NC35Model X86.Pilot.NC35Steps1 X86.Alloc X86.AllocModel

@[expose] public section

/-- A byte of a mapped range is data memory. -/
theorem mapped_some {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact e ▸ h _ hq

theorem some_none {α : Type} {o : Option α} (h1 : o.isSome = true) (h2 : o = none) : False := by
  subst h2
  exact absurd h1 (by simp)

theorem add_off (a : BitVec 64) (o j : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A mapped range and one of no data memory are apart. -/
theorem apart_fresh {d : DataMem} {a p : BitVec 64} {n n' : Nat} (hm : Mapped d a n) (ha : NoWrap a n) (hn : 0 < n)
    (hf : ∀ i < n', d.get? (p + BitVec.ofNat 64 i) = none) (hp : NoWrap p n') (hn' : 0 < n') :
    Apart a n p n' := by
  have ha : a.toNat + n ≤ 2 ^ 64 := ha
  have hp : p.toNat + n' ≤ 2 ^ 64 := hp
  unfold Apart
  by_cases c1 : a.toNat + n ≤ p.toNat
  · exact .inl c1
  by_cases c2 : p.toNat + n' ≤ a.toNat
  · exact .inr c2
  exfalso
  rcases Nat.lt_or_ge p.toNat a.toNat with h | h
  · have h1 := hm 0 hn
    have h2 := hf (a.toNat - p.toNat) (by omega_only [h, c2])
    have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega_only [h, ha, hp, c2]), toNat_add_ofNat _ _ (by omega_only [ha, hn])]
      omega_only [h]
    rw [e] at h2
    exact some_none h1 h2
  · have h1 := hm (p.toNat - a.toNat) (by omega_only [h, c1])
    have h2 := hf 0 hn'
    have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega_only [h, ha, hp, c1]), toNat_add_ofNat _ _ (by omega_only [hp, hn'])]
      omega_only [h]
    rw [e] at h1
    exact some_none h1 h2

variable [AllocModel]

theorem out_nat {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    (outE m b).toNat = (outE m (sOf m)).toNat + 24 * (b - sOf m) := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e : outE m b = outE m (sOf m) + BitVec.ofNat 64 (24 * (b - sOf m)) := by
    unfold outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by omega)]

/-- What the task's body and the store may write, from the head's memory `d0`. -/
def Y (m : MachineData) (d0 : DataMem) (task : Nat) (q : BitVec 64) : Prop :=
  InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d0.get? q = none ∨ InRange (outE m task) 24 q

/-- The arithmetic facts of the outputs, the stack and the registry. -/
theorem nums {m : MachineData} (hpre : Pre m) :
    (outE m (sOf m)).toNat + 24 * (eOf m - sOf m) ≤ 2 ^ 64 ∧ (Z m).toNat + stack + 8200 ≤ 2 ^ 64 ∧
      base.toNat + size ≤ 2 ^ 64 ∧
      ((outE m (sOf m)).toNat + 24 * (eOf m - sOf m) ≤ (Z m).toNat ∨
        (Z m).toNat + stack + 8200 ≤ (outE m (sOf m)).toNat) ∧
      ((outE m (sOf m)).toNat + 24 * (eOf m - sOf m) ≤ base.toNat ∨
        base.toNat + size ≤ (outE m (sOf m)).toNat) ∧
      ((Z m).toNat + stack + 8200 ≤ base.toNat ∨ base.toNat + size ≤ (Z m).toNat) := by
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  have oK := hpre.oK
  have oG := hpre.oG
  have kG := hpre.kG
  unfold NoWrap at o0 k0 b0
  unfold Apart at oK oG kG
  simp only [← Nat.add_assoc] at oK k0 kG
  exact ⟨o0, k0, b0, oK, oG, kG⟩

/-- A byte no data memory at the entry is neither the stack's nor an output's. -/
theorem none_not {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : m.dmem.get? q = none) :
    ¬ InRange (Z m) (stack + 8200) q ∧ ¬ InRange (outE m (sOf m)) (24 * (eOf m - sOf m)) q :=
  ⟨fun hz => some_none (mapped_some hpre.kMap hz) h, fun ho => some_none (mapped_some hpre.oMap ho) h⟩

theorem slot_in {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {q : BitVec 64}
    (h : InRange (outE m b) 24 q) : InRange (outE m (sOf m)) (24 * (eOf m - sOf m)) q := by
  obtain ⟨o0, -⟩ := nums hpre
  have e := out_nat hpre h1 h2
  rw [inRange_iff (x := outE m b) (n := 24) (by omega_only [o0, e, h1, h2])] at h
  rw [inRange_iff o0]
  omega_only [h, e, h1, h2]

/-- An output's byte outside slot `b` is not written. -/
theorem nY_out {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hK0 : Kept m.dmem d0) {b b' : Nat}
    (h1 : sOf m ≤ b') (h2 : b' < eOf m) (h3 : sOf m ≤ b) (h4 : b < eOf m) (hne : b' ≠ b) {o : Nat} (ho : o < 24) :
    ¬ Y m d0 b (outE m b' + BitVec.ofNat 64 o) := by
  obtain ⟨o0, k0, b0, oK, oG, -⟩ := nums hpre
  have e1 := out_nat hpre h1 h2
  have e2 := out_nat hpre h3 h4
  have eq : (outE m b' + BitVec.ofNat 64 o).toNat = (outE m (sOf m)).toNat + 24 * (b' - sOf m) + o := by
    rw [toNat_add_ofNat _ _ (by omega_only [o0, e1, h1, h2, ho]), e1]
  rintro (h | h | h | h)
  · rw [inRange_iff (by omega_only [k0]), eq] at h
    omega_only [h, oK, h1, h2, ho]
  · rw [inRange_iff b0, eq] at h
    omega_only [h, oG, h1, h2, ho]
  · exact some_none (hK0 _ (mapped_some hpre.oMap (q := outE m b' + BitVec.ofNat 64 o)
      (by rw [inRange_iff o0, eq]; omega_only [h1, h2, ho]))) h
  · rw [inRange_iff (by omega_only [o0, e2, h3, h4]), eq, e2] at h
    omega_only [h, hne, h1, h3, ho]

/-- A byte of a slot's block is not written. -/
theorem nY_blk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {task : Nat} (h3 : sOf m ≤ task)
    (h4 : task < eOf m) {p : BitVec 64} {n : Nat} (hB : Blk m d0 p n) {i : Nat} (hi : i < n) :
    ¬ Y m d0 task (p + BitVec.ofNat 64 i) := by
  obtain ⟨o0, k0, b0, -, -, -⟩ := nums hpre
  have hn := hB.nw
  have rg := hB.rg
  unfold NoWrap at hn
  unfold Apart at rg
  have hf := hB.fresh i hi
  rintro (h | h | h | h)
  · exact (none_not hpre hf).1 h
  · rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega_only [hn, hi])] at h
    omega_only [h, rg, hi]
  · exact some_none (hB.map i hi) h
  · exact (none_not hpre hf).2 (slot_in hpre h3 h4 h)

theorem xt_mono {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b < eOf m) {q : BitVec 64} (h : XT m b q) :
    XT m (b + 1) q := by
  obtain ⟨o0, -⟩ := nums hpre
  rcases h with h | h
  · refine .inl ?_
    rw [inRange_iff (x := outE m (sOf m)) (n := 24 * (b - sOf m)) (by omega_only [o0, hb])] at h
    rw [inRange_iff (by omega_only [o0, hb])]
    omega_only [h]
  · exact .inr h

end

end X86.Pilot.NC35Steps2
