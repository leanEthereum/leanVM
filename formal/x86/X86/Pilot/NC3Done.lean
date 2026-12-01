module

public import X86.Pilot.NC3Block

/-!
# `product::polynomial`'s pool task (`New_call_3`): an item done

The slots' places (`slot_nat`), the blocks of an item's output missing what later items write (`blk_out`), and the
items to `i` done after `out[i]` is written (`dn_next`), from the fold's end (`A385`) and the output's words.
-/

namespace X86.Pilot.NC3Done

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero

@[expose] public section

variable [AllocModel] [XHostV]

/-- Slot `i`'s place in the range's slots. -/
theorem slot_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (slotA m i).toNat = (outS m).toNat + 48 * (i - sOf m) ∧ 48 * (i - sOf m) + 48 ≤ oN m ∧
      (outS m).toNat + oN m ≤ 2 ^ 64 := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have hle : 48 * (i - sOf m) + 48 ≤ oN m := by
    unfold oN; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, hle, o0⟩
  have e : slotA m i = outS m + BitVec.ofNat 64 (48 * (i - sOf m)) := by
    unfold outS slotA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 48 * sOf m + 48 * (i - sOf m) = 48 * i by omega]
  rw [e, toNat_add_ofNat _ _ (by omega)]

theorem slot_nw {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    NoWrap (slotA m i) 48 := by
  obtain ⟨a, b, c⟩ := slot_nat hpre h1 h2
  unfold NoWrap; omega

theorem slot_map {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d : DataMem}
    (hk : Kept m.dmem d) : Mapped d (slotA m i) 48 := by
  obtain ⟨a, b, c⟩ := slot_nat hpre h1 h2
  exact (mapped_sub hpre.oMap hpre.oNw (by omega) (by omega)).of_kept hk

omit [XHostV] in
/-- A block fresh at the entry misses data memory of the entry, and the registry. -/
theorem blk_out {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (h : NB m.dmem d p n) {q : BitVec 64}
    (hq : m.dmem.get? q ≠ none ∨ InRange base size q) : ¬InRange p n q := by
  intro hin
  obtain ⟨j, hj, rfl⟩ := in_off hin
  rcases hq with hq | hq
  · exact hq (h.fresh j hj)
  · have hr := h.rg
    have hw := h.nw
    have bw := base_nw (self := ‹AllocModel›)
    unfold Apart at hr
    unfold NoWrap at hw bw
    rw [inRange_iff bw, toNat_add_ofNat _ _ (by omega)] at hq
    omega

omit [AllocModel] [XHostV] in
/-- A block mapped in `d` misses bytes not data memory in `d`. -/
theorem blk_none {d : DataMem} {p q : BitVec 64} {n : Nat} (hm : Mapped d p n) (hq : d.get? q = none) :
    ¬InRange p n q := by
  intro hin
  obtain ⟨j, hj, rfl⟩ := in_off hin
  have := hm j hj
  rw [hq] at this
  exact absurd this (by decide)

omit [XHostV] in
theorem nb_entry {m : MachineData} {d0 d : DataMem} {p : BitVec 64} {n : Nat} (h : NB d0 d p n)
    (hk : Kept m.dmem d0) : NB m.dmem d p n :=
  ⟨h.ne, h.nw, h.map, h.rg, fun b hb => by
    cases hq : m.dmem.get? (p + BitVec.ofNat 64 b) with
    | none => rfl
    | some v => have := hk _ (by rw [hq]; rfl); rw [h.fresh b hb] at this; exact absurd this (by decide)⟩

/-- **An item done**: from the fold's end, through a walk writing frame bytes `[72, 80)` and `out[i]`'s 48 bytes
(`bc`, `bp`, `bc`, 192, `sp`, 192), the items to `i` done. -/
theorem dn_next {c : Cf} {m : MachineData} (hpre : Pre m) {k i : Nat} {d0 : DataMem} {sp bc bp : BitVec 64}
    {st st' : MachineState} (hA : A385 k c m i d0 sp bc bp st) {W : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem W)
    (hW : ∀ q, W q → ((F m).toNat + 72 ≤ q.toNat ∧ q.toNat < (F m).toNat + 80) ∨
      ((slotA m i).toNat ≤ q.toNat ∧ q.toNat < (slotA m i).toNat + 48))
    (hk : Kept st.data.dmem st'.data.dmem)
    (w0 : word st'.data.dmem (slotA m i) = bc) (w8 : word st'.data.dmem (slotA m i + BitVec.ofNat 64 8) = bp)
    (w16 : word st'.data.dmem (slotA m i + BitVec.ofNat 64 16) = bc)
    (w24 : word st'.data.dmem (slotA m i + BitVec.ofNat 64 24) = 192)
    (w32 : word st'.data.dmem (slotA m i + BitVec.ofNat 64 32) = sp)
    (w40 : word st'.data.dmem (slotA m i + BitVec.ofNat 64 40) = 192) : Dn c m (i + 1) st'.data.dmem := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hge := hI.ge
  have hlt := hI.lt
  obtain ⟨si1, si2, si3⟩ := slot_nat hpre hge hlt
  have oK := hpre.oK
  have gO := hpre.gO
  have bw := base_nw (self := ‹AllocModel›)
  unfold Apart KN at oK
  unfold Apart at gO
  unfold NoWrap at bw
  -- What the item's step writes, as numbers: the stack region or the registry or fresh bytes, or slot `i`.
  have hT0m : ∀ q, (T0 m).toNat ≤ q.toNat → q.toNat < (T0 m).toNat + stack + 43864 → m.dmem.get? q ≠ none :=
    fun q a b => (stk_out hpre (Kept.refl _) ⟨a, b⟩).2
  have hslm : ∀ q, (slotA m i).toNat ≤ q.toNat → q.toNat < (slotA m i).toNat + 48 → m.dmem.get? q ≠ none := by
    intro q a b
    have e : slotA m i + BitVec.ofNat 64 (q.toNat - (slotA m i).toNat) = q := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have := slot_map hpre hge hlt (Kept.refl _) (q.toNat - (slotA m i).toNat) (by omega)
    rw [e] at this
    intro hn; rw [hn] at this; exact absurd this (by decide)
  have hX : ∀ q, (Y m d0 q ∨ W q) →
      ((T0 m).toNat ≤ q.toNat ∧ q.toNat < (T0 m).toNat + stack + 43856) ∨ InRange base size q ∨
        d0.get? q = none ∨ ((slotA m i).toNat ≤ q.toNat ∧ q.toNat < (slotA m i).toNat + 48) := by
    intro q h
    rcases h with (h | h | h) | h
    · have h6 : (T0 m).toNat + (stack + 43856) ≤ 2 ^ 64 := by
        rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) g5
      unfold KN at h
      obtain ⟨a, b⟩ := (inRange_iff h6).mp h
      exact .inl ⟨a, by rw [← Nat.add_assoc] at b; exact b⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases hW q h with h | h
      · exact .inl ⟨by omega_only [h, g1], by omega_only [h, g2, g3, g4]⟩
      · exact .inr (.inr (.inr h))
  have hf0 := hI.fr.trans hf
  have e48 : 48 * (i + 1 - sOf m) = 48 * (i - sOf m) + 48 := by rw [← Nat.mul_succ]; congr 1; omega
  have hFm : ∀ q, (F m).toNat + 72 ≤ q.toNat → q.toNat < (F m).toNat + 80 → m.dmem.get? q ≠ none :=
    fun q a b => hT0m q (by omega) (by omega)
  have hk0 : Kept d0 st'.data.dmem := hI.kd.trans hk
  refine ⟨fun i' h1 h2 => ?_, ?_⟩
  · rcases Nat.lt_or_ge i' i with hi' | hi'
    · -- An earlier item: its slot and blocks miss what this item wrote.
      have hO := hI.dn.done i' h1 hi'
      obtain ⟨s1, s2, -⟩ := slot_nat hpre h1 (by omega)
      have hs' : 48 * (i' - sOf m) + 48 ≤ 48 * (i - sOf m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      refine oo_keep hO (slot_nw hpre h1 (by omega)) hf0 hk0 fun q hq => ?_
      have hmd0 : ∀ {p : BitVec 64} {n : Nat}, NB m.dmem d0 p n → ¬InRange p n q := fun hb => by
        rcases hX q hq with h | h | h | h
        · exact blk_out hb (.inl (hT0m q h.1 (by omega_only [h])))
        · exact blk_out hb (.inr h)
        · exact blk_none hb.map h
        · exact blk_out hb (.inl (hslm q h.1 h.2))
      refine ⟨fun hin => ?_, fun h38 => ?_, hmd0 hO.sums⟩
      · rw [inRange_iff (by omega_only [s1, s2, si3]), s1] at hin
        rcases hX q hq with h | h | h | h
        · omega_only [h, hin, oK, s1, s2, si3, hs']
        · rw [inRange_iff bw] at h; omega_only [h, hin, gO, s2, si3, hs']
        · have e : slotA m i' + BitVec.ofNat 64 (q.toNat - (slotA m i').toNat) = q := by
            apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega_only [hin, s1, s2, si3])]
            omega_only [hin, s1]
          have hh := slot_map hpre h1 (by omega) hI.k0 (q.toNat - (slotA m i').toNat) (by omega_only [hin, s1])
          rw [e, h] at hh
          exact absurd hh (by decide)
        · omega_only [h, hin, si1, s1, hs']
      · rcases hO.bits with ⟨-, hb0, -⟩ | ⟨-, -, hb⟩
        · rw [hb0] at h38; exact absurd h38 (by decide)
        · exact hmd0 hb
    · -- This item: `out[i]` as written.
      have hii : i' = i := by omega
      subst hii
      have hS := hA.sums
      have hsv : ∀ w < 6144, word st'.data.dmem (sp + BitVec.ofNat 64 (8 * w)) = outV c m i' w := fun w hw =>
        (hf.word fun j hj h => by
          rcases hW _ h with h' | h'
          · exact blk_out (nb_entry hS.nb hI.k0) (.inl (hFm _ h'.1 h'.2)) (in_word hS.nb.nw (by omega) hj)
          · exact blk_out (nb_entry hS.nb hI.k0) (.inl (hslm _ h'.1 h'.2)) (in_word hS.nb.nw (by omega) hj)).trans
          (hS.acc w hw)
      refine ⟨w24, w40, by rw [w16, w0], ?_, by rw [w32]; exact nb_kept (nb_entry hS.nb hI.k0) hk,
        by rw [w32]; exact hS.al, fun w hw => by rw [w32]; exact hsv w hw⟩
      rw [w0, w8]
      rcases hA.bits with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩
      · exact .inl ⟨h1, h2, h3⟩
      · exact .inr ⟨h1, h2, nb_kept (nb_entry h3 hI.k0) hk⟩
  · refine (hI.dn.frame.trans hf0).mono fun q h => ?_
    rcases h with h | h
    · rcases h with h | h | h | h
      · refine .inl ?_
        rw [inRange_iff (n := 48 * (i - sOf m)) (by omega_only [si2, si3])] at h
        rw [inRange_iff (n := 48 * (i + 1 - sOf m)) (by omega_only [si2, si3, e48])]
        exact ⟨h.1, by omega_only [h, e48]⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · rcases hX q h with h | h | h | h
      · exact .inr (.inl (inT0 hpre h))
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        cases hq : m.dmem.get? q with
        | none => rfl
        | some v => have := hI.k0 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
      · refine .inl ?_
        rw [inRange_iff (by omega_only [si2, si3, e48]), e48]
        omega_only [h, si1]

end

end X86.Pilot.NC3Done
