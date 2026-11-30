module

public import X86.Pilot.ProjJoin
public import X86.Code.F.Project_97fe86b2
public import X86.Sym

/-!
# `Terms::project`: what keeps the parts

The parts' bytes (`PB`: the array and every part's buffer) are data memory, were not at the entry, lie outside the
registry (`pb_facts`); a run leaving them and their registry entries alone keeps `Parts` (`Parts.keep`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

section
variable [AllocModel]

/-- **The parts' bytes** in `d`: the array, every part's buffer. -/
def PB (m : MachineData) (d : DataMem) (p a : BitVec 64) : Prop :=
  (0 < tot m ∧ InRange p (24 * tot m) a) ∨
    ∃ b < tot m, pcap d p b ≠ 0 ∧ InRange (pptr d p b) (16 * (pcap d p b).toNat) a

omit [AllocModel] in
theorem pos16 {c : BitVec 64} (hc : c ≠ 0) : 0 < 16 * c.toNat := by
  have : c.toNat ≠ 0 := fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  omega

/-- A part's byte: data memory, not at the entry, outside the registry. -/
theorem pb_facts {X : PIx} {m : MachineData} {d : DataMem} {p a : BitVec 64} (hP : Parts X m d p)
    (ha : PB m d p a) : (d.get? a).isSome ∧ m.dmem.get? a = none ∧ ¬InRange base size a := by
  rcases ha with ⟨ht, ha⟩ | ⟨b, hb, hc, ha⟩
  · obtain ⟨-, hF, -⟩ := hP.arr ht
    exact ⟨mapped_in hF.2.2.1 ha, fresh_none hF ha, fun hg => nboth hF.2.2.2 hF.1 base_nw ha hg⟩
  · obtain ⟨-, hF, -⟩ := (hP.each b hb).blk hc
    exact ⟨mapped_in hF.2.2.1 ha, fresh_none hF ha, fun hg => nboth hF.2.2.2 hF.1 base_nw ha hg⟩

omit [AllocModel] in
/-- Array byte `24 b + o` is a part's byte. -/
theorem pb_arr {m : MachineData} {d : DataMem} {p : BitVec 64} (hnw : NoWrap p (24 * tot m)) {b o : Nat}
    (hb : b < tot m) (ho : o < 24) : PB m d p (p + BitVec.ofNat 64 (24 * b + o)) := by
  unfold NoWrap at hnw
  exact .inl ⟨by omega, (inRange_iff hnw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩

/-- The array's words, kept with its bytes. -/
theorem keep_words {X : PIx} {m : MachineData} {d d' : DataMem} {p : BitVec 64} (hP : Parts X m d p)
    (hk : ∀ a, PB m d p a → d'.get? a = d.get? a) :
    (∀ b < tot m, pcap d' p b = pcap d p b) ∧ ∀ b < tot m, pptr d' p b = pptr d p b := by
  have hw : ∀ b < tot m, ∀ o, o + 8 ≤ 24 →
      word d' (p + BitVec.ofNat 64 (24 * b + o)) = word d (p + BitVec.ofNat 64 (24 * b + o)) :=
    fun b hb o ho => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      exact hk _ (pb_arr (hP.arr (by omega)).2.1.1 hb (by omega))
  refine ⟨fun b hb => ?_, fun b hb => hw b hb 8 (by decide)⟩
  have := hw b hb 0 (by decide)
  rwa [Nat.add_zero] at this

omit [AllocModel] in
/-- The parts' bytes, the array's words alike. -/
theorem pb_eq {m : MachineData} {d d' : DataMem} {p a : BitVec 64} (hc : ∀ b < tot m, pcap d' p b = pcap d p b)
    (hpt : ∀ b < tot m, pptr d' p b = pptr d p b) : PB m d' p a ↔ PB m d p a := by
  unfold PB
  constructor
  · rintro (h | ⟨b, hb, h1, h2⟩)
    · exact .inl h
    · rw [hc b hb] at h1
      rw [hc b hb, hpt b hb] at h2
      exact .inr ⟨b, hb, h1, h2⟩
  · rintro (h | ⟨b, hb, h1, h2⟩)
    · exact .inl h
    · rw [← hc b hb] at h1
      rw [← hc b hb, ← hpt b hb] at h2
      exact .inr ⟨b, hb, h1, h2⟩

/-- **Keeping the parts**: their bytes and their registry entries as they were. -/
theorem Parts.keep {X : PIx} {m : MachineData} {d d' : DataMem} {p : BitVec 64} (hP : Parts X m d p)
    (hk : ∀ a, PB m d p a → d'.get? a = d.get? a) (hl : ∀ a, PB m d p a → live d' a = live d a) :
    Parts X m d' p := by
  have hnw : 0 < tot m → NoWrap p (24 * tot m) := fun ht => (hP.arr ht).2.1.1
  have hw : ∀ b < tot m, ∀ o, o + 8 ≤ 24 →
      word d' (p + BitVec.ofNat 64 (24 * b + o)) = word d (p + BitVec.ofNat 64 (24 * b + o)) :=
    fun b hb o ho => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      exact hk _ (pb_arr (hnw (by omega)) hb (by omega))
  have hc : ∀ b < tot m, pcap d' p b = pcap d p b := fun b hb => by
    have := hw b hb 0 (by decide)
    rwa [Nat.add_zero] at this
  have hpt : ∀ b < tot m, pptr d' p b = pptr d p b := fun b hb => hw b hb 8 (by decide)
  have hbuf : ∀ b < tot m, pcap d p b ≠ 0 → ∀ i < 16 * (pcap d p b).toNat,
      PB m d p (pptr d p b + BitVec.ofNat 64 i) := fun b hb hc0 i hi => by
    obtain ⟨-, hF, -⟩ := (hP.each b hb).blk hc0
    have := hF.1
    unfold NoWrap at this
    exact .inr ⟨b, hb, hc0, (inRange_iff hF.1).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩
  refine ⟨fun ht => ?_, fun b hb => ?_, fun b hb hc0 => ?_, fun b1 b2 h0 h12 hb2 hc1 hc2 => ?_⟩
  · obtain ⟨h0, hF, hlv⟩ := hP.arr ht
    refine ⟨h0, ⟨hF.1, hF.2.1, fun i hi => ?_, hF.2.2.2⟩, ?_⟩
    · have hin : PB m d p (p + BitVec.ofNat 64 i) := .inl ⟨ht, (inRange_iff hF.1).mpr (by
        have := hF.1
        unfold NoWrap at this
        rw [toNat_add_ofNat _ _ (by omega)]
        omega)⟩
      rw [hk _ hin]
      exact hF.2.2.1 i hi
    · have hin : PB m d p p := .inl ⟨ht, (inRange_iff hF.1).mpr (by omega)⟩
      rw [hl _ hin, hlv]
  · have ps := hP.each b hb
    refine ⟨(hw b hb 16 (by decide)).trans ps.len, by rw [hc b hb]; exact ps.cap, by rw [hc b hb]; exact ps.c63,
      fun hc0 => ?_, fun i hi => ?_⟩
    · rw [hc b hb] at hc0 ⊢
      rw [hpt b hb]
      obtain ⟨n0, hF, hlv⟩ := ps.blk hc0
      refine ⟨n0, ⟨hF.1, hF.2.1, fun i hi => ?_, hF.2.2.2⟩, ?_⟩
      · rw [hk _ (hbuf b hb hc0 i hi)]
        exact hF.2.2.1 i hi
      · have := hl _ (hbuf b hb hc0 0 (pos16 hc0))
        rw [BitVec.add_zero] at this
        rw [this, hlv]
    · rw [hpt b hb, ← ps.val i hi]
      have hcap := ps.cap
      have hc0 : pcap d p b ≠ 0 := by
        intro e
        have : (pcap d p b).toNat = 0 := by rw [e]; rfl
        omega
      refine word_congr fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk _ (hbuf b hb hc0 (8 * i + j) (by omega))
  · rw [hc b hb] at hc0
    rw [hc b hb, hpt b hb]
    exact hP.ap b hb hc0
  · rw [hc b1 (by omega)] at hc1
    rw [hc b2 hb2] at hc2
    rw [hc b1 (by omega), hpt b1 (by omega), hc b2 hb2, hpt b2 hb2]
    exact hP.pair b1 b2 h0 h12 hb2 hc1 hc2

end

end

end X86.Pilot.Proj
