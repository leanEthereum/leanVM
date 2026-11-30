module

public import X86.Pilot.NewCall0Steps1
public import X86.Pilot.WdcKit
public import X86.Pilot.MallocKit

/-!
# `__aggregate_with`'s witness task (`New_call`): the store's invariant

`inv_store`: past turn `i` (`AtJ`, relative to the head's memory `d0`) and the store of its words at output slot `i`,
the slots `s..i + 1` done and every byte outside `XT m (i + 1)` as at the entry.
-/

namespace X86.Pilot.NewCall0Steps2

open X86.Sym X86.Cfg X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Alloc X86.AllocModel
open X86.Pilot.WdcKit (apart_fresh apart_symm)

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

variable [AllocModel]

theorem out_nat {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    (outE m b).toNat = (outE m (sOf m)).toNat + 48 * (b - sOf m) := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e : outE m b = outE m (sOf m) + BitVec.ofNat 64 (48 * (b - sOf m)) := by
    unfold outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by omega)]

/-- What the turn and the store may write, from the head's memory `d0`. -/
def Y (m : MachineData) (d0 : DataMem) (i : Nat) (q : BitVec 64) : Prop :=
  InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none ∨ InRange (outE m i) 48 q

/-- The arithmetic facts of the outputs, the stack and the registry. -/
theorem nums {m : MachineData} (hpre : Pre m) :
    (outE m (sOf m)).toNat + 48 * (eOf m - sOf m) ≤ 2 ^ 64 ∧ (Z m).toNat + (stack + KS + 8) ≤ 2 ^ 64 ∧
      base.toNat + size ≤ 2 ^ 64 ∧
      ((outE m (sOf m)).toNat + 48 * (eOf m - sOf m) ≤ (Z m).toNat ∨
        (Z m).toNat + (stack + KS + 8) ≤ (outE m (sOf m)).toNat) ∧
      ((outE m (sOf m)).toNat + 48 * (eOf m - sOf m) ≤ base.toNat ∨
        base.toNat + size ≤ (outE m (sOf m)).toNat) := by
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  have oK := hpre.oK
  have oG := hpre.oG
  unfold NoWrap at o0 k0 b0
  unfold Apart at oK oG
  exact ⟨o0, k0, b0, oK, oG⟩

/-- A byte of slot `b` is an output's. -/
theorem slot_in {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {q : BitVec 64}
    (h : InRange (outE m b) 48 q) : InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) q := by
  obtain ⟨o0, -, -, -, -⟩ := nums hpre
  have eT := out_nat hpre h1 h2
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- A byte of slot `b` is not one of slot `i`'s, `b ≠ i`. -/
theorem slot_ne {m : MachineData} (hpre : Pre m) {b i : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) (h3 : sOf m ≤ i)
    (h4 : i < eOf m) (hne : b ≠ i) {q : BitVec 64} (h : InRange (outE m b) 48 q) : ¬InRange (outE m i) 48 q := by
  obtain ⟨o0, -, -, -, -⟩ := nums hpre
  have eb := out_nat hpre h1 h2
  have ei := out_nat hpre h3 h4
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- A byte of a slot is not `Y`'s, for another slot `i`. -/
theorem notY_out {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hK0 : Kept m.dmem d0) {b i : Nat}
    (h1 : sOf m ≤ b) (h2 : b < eOf m) (h3 : sOf m ≤ i) (h4 : i < eOf m) (hne : b ≠ i) {q : BitVec 64}
    (h : InRange (outE m b) 48 q) : ¬Y m d0 i q := by
  obtain ⟨o0, k0, b0, oK, oG⟩ := nums hpre
  have hq := slot_in hpre h1 h2 h
  rw [inRange_iff (by omega)] at hq
  rintro (hz | hg | hn | hs)
  · rw [inRange_iff (by omega)] at hz
    omega
  · rw [inRange_iff (by omega)] at hg
    omega
  · exact some_none (hK0 _ (mapped_some hpre.oMap (slot_in hpre h1 h2 h))) hn
  · exact slot_ne hpre h1 h2 h3 h4 hne h hs

/-- A byte not data memory at the entry is neither the stack's nor an output's. -/
theorem none_not {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : m.dmem.get? q = none) :
    ¬InRange (Z m) (stack + KS + 8) q ∧ ¬InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) q :=
  ⟨fun hz => some_none (mapped_some hpre.kMap hz) h, fun ho => some_none (mapped_some hpre.oMap ho) h⟩

/-- A block's byte is not `Y`'s, for a block allocated since the entry and data memory at `d0`. -/
theorem notY_blk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {i : Nat} (h3 : sOf m ≤ i) (h4 : i < eOf m)
    {p : BitVec 64} {n : Nat} (hB : FB m.dmem d0 p n) {j : Nat} (hj : j < n) : ¬Y m d0 i (p + BitVec.ofNat 64 j) := by
  have hf := hB.fresh j hj
  rintro (hz | hg | hn | hs)
  · exact (none_not hpre hf).1 hz
  · exact (apart_symm hB.rg).notIn0 base_nw hB.nw (Nat.le_refl _) hj hg
  · exact some_none (hB.map j hj) hn
  · exact (none_not hpre hf).2 (slot_in hpre h3 h4 hs)

theorem xt_mono {m : MachineData} (hpre : Pre m) {i : Nat} (hhi : i < eOf m) {q : BitVec 64} (h : XT m i q) :
    XT m (i + 1) q := by
  obtain ⟨o0, -, -, -, -⟩ := nums hpre
  rcases h with h | h | h | h
  · refine .inl ?_
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The store's invariant**. -/
theorem inv_store {m : MachineData} (hpre : Pre m) {RV : SlotV} {BL : SlotB} {i : Nat} {d0 d1 d2 : DataMem}
    (hlo : sOf m ≤ i) (hhi : i < eOf m) (hD0 : Done m RV BL d0 i) (hF0 : SameOutside m.dmem d0 (XT m i))
    (hK0 : Kept m.dmem d0)
    (fr : SameOutside d0 d1 (fun q => InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none))
    (kp : Kept d0 d1) (lv : ∀ q, (d0.get? q).isSome → live d1 q = live d0 q) {ws : List (BitVec 64)}
    (val : RV m i d1 ws) (blk : ∀ x ∈ BL m i d1 ws, FB d0 d1 x.1 x.2)
    (hf2 : SameOutside d1 d2 (InRange (outE m i) 48)) (hk2 : Kept d1 d2) (hws : slotWs m d2 i = ws) :
    Done m RV BL d2 (i + 1) ∧ SameOutside m.dmem d2 (XT m (i + 1)) := by
  obtain ⟨o0, k0, b0, oK, oG⟩ := nums hpre
  have eT := out_nat hpre hlo hhi
  obtain ⟨D, hS, hA⟩ := hD0
  have hY : SameOutside d0 d2 (Y m d0 i) := (fr.trans hf2).mono fun q h => by
    rcases h with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hlv2 : ∀ q, live d2 q = live d1 q := MallocKit.live_eq hf2 fun j hj h => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), eT] at h
    omega
  have hk : Kept d0 d2 := kp.trans hk2
  -- Earlier slots' words.
  have wOld : ∀ b', sOf m ≤ b' → b' < i → slotWs m d2 b' = slotWs m d0 b' := fun b' h1 h2 => by
    unfold slotWs
    refine List.map_congr_left fun j hj => hY.word fun t ht => notY_out hpre hK0 h1 (by omega) hlo hhi
      (by omega) ?_
    have hj6 : j < 6 := List.mem_range.mp hj
    have e1 := out_nat hpre h1 (by omega)
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  -- Slot `i`'s blocks: fresh at the entry.
  have fr0 : ∀ x ∈ BL m i d1 ws, ∀ j < x.2, m.dmem.get? (x.1 + BitVec.ofNat 64 j) = none := fun x hx j hj => by
    have hf := (blk x hx).fresh j hj
    cases hq : m.dmem.get? (x.1 + BitVec.ofNat 64 j) with
    | none => rfl
    | some v => exact (some_none (hK0 _ (by rw [hq]; rfl)) hf).elim
  have sNew : ∀ x ∈ BL m i d1 ws, ∀ j < x.2,
      d2.get? (x.1 + BitVec.ofNat 64 j) = d1.get? (x.1 + BitVec.ofNat 64 j) :=
    fun x hx j hj => hf2 _ fun hs => (none_not hpre (fr0 x hx j hj)).2 (slot_in hpre hlo hhi hs)
  let D' : Nat → DataMem := fun b => if b = i then d1 else D b
  have hD'i : D' i = d1 := by simp [D']
  have hD'b : ∀ b, b < i → D' b = D b := fun b hb => by simp [D', show b ≠ i by omega]
  refine ⟨⟨D', fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 => ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge b' i with h | h
    · have hS0 := hS b' h1 h
      refine ⟨?_, fun x hx => ?_, fun x hx j hj => ?_⟩
      · rw [hD'b b' h, wOld b' h1 h]
        exact hS0.val
      · rw [hD'b b' h, wOld b' h1 h] at hx
        have hB := hS0.blk x hx
        have hp0 : (d0.get? x.1).isSome := by
          have := hB.map 0 hB.pos
          rwa [BitVec.add_zero] at this
        exact ⟨hB.pos, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, (hlv2 _).trans ((lv _ hp0).trans hB.lv)⟩
      · rw [hD'b b' h, wOld b' h1 h] at hx
        rw [hD'b b' h, hY _ (notY_blk hpre hlo hhi (hS0.blk x hx) hj)]
        exact hS0.same x hx j hj
    · obtain rfl : b' = i := by omega
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [hD'i, hws]
        exact val
      · rw [hD'i, hws] at hx
        have hB := blk x hx
        exact ⟨hB.pos, hB.nw, hB.map.of_kept hk2, hB.rg, fr0 x hx, (hlv2 _).trans hB.lv⟩
      · rw [hD'i, hws] at hx
        rw [hD'i]
        exact sNew x hx
  · rcases Nat.lt_or_ge b2 i with h | h
    · rw [hD'b b1 (by omega), hD'b b2 h, wOld b1 h1 (by omega), wOld b2 (by omega) h]
      exact hA b1 b2 h1 h2 h
    · obtain rfl : b2 = i := by omega
      rw [hD'b b1 h2, hD'i, wOld b1 h1 h2, hws]
      intro x1 hx1 x2 hx2
      have hB := (hS b1 h1 h2).blk x1 hx1
      have hN := blk x2 hx2
      exact apart_fresh hB.map hB.nw hB.pos hN.pos hN.fresh
  · refine (hF0.trans hY).mono fun q hq => ?_
    rcases hq with hx | hy
    · exact xt_mono hpre hhi hx
    · rcases hy with hq | hq | hq | hq
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inl hq)
      · by_cases hm : m.dmem.get? q = none
        · exact .inr (.inr (.inr hm))
        · by_cases hx : XT m i q
          · exact xt_mono hpre hhi hx
          · have := hF0 q hx
            rw [hq] at this
            exact absurd this.symm hm
      · refine .inl ?_
        rw [inRange_iff (by omega), eT] at hq
        rw [inRange_iff (by omega)]
        omega

end

end X86.Pilot.NewCall0Steps2
