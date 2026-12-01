module

public import X86.Pilot.ProjDisp

/-!
# `Terms::project`: the parts after `dispatch`

A range's run in the join gives its parts (`part_run`: the words read in the run's return, the part with its buffer
fresh since the entry, the buffer's bytes the run's new ones); the join gives `Parts` (`parts_of`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

section
variable [AllocModel] [XHostV]

theorem none_of_md {D : Nat} {X : PIx} {m md : MachineData} {p a : BitVec 64} (hD : DAt D X m p md)
    (h0 : md.dmem.get? a = none) : m.dmem.get? a = none := by
  rcases e : m.dmem.get? a with _ | v
  · rfl
  · have := hD.kept a (by rw [e]; rfl)
    rw [h0] at this
    exact absurd this (by decide)

/-- **Part `b` of a range's run** in the join `m'`. -/
theorem part_run {D : Nat} {X : PIx} {m md m' : MachineData} {p : BitVec 64} (hD : DAt D X m p md) {t : Nat × Nat}
    {r : MachineData × MachineData} (ht : TileRun (fam X m p) md m' t r) (hs : t.1 < t.2) (he : t.2 ≤ tot m)
    {b : Nat} (h1 : t.1 ≤ b) (h2 : b < t.2) :
    pcap m'.dmem p b = pcap r.2.dmem p b ∧ pptr m'.dmem p b = pptr r.2.dmem p b ∧ PSlot X m m.dmem m'.dmem p b ∧
      (pcap m'.dmem p b ≠ 0 → ∀ i < 16 * (pcap m'.dmem p b).toNat,
        NewIn r.1 r.2 (pptr m'.dmem p b + BitVec.ofNat 64 i) ∧
          md.dmem.get? (pptr m'.dmem p b + BitVec.ofNat 64 i) = none) := by
  have hq := partsQ hD (by omega)
  have hnw : NoWrap (p + BitVec.ofNat 64 (24 * t.1)) (24 * (t.2 - t.1)) := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hw : ∀ o, o + 8 ≤ 24 →
      word m'.dmem (p + BitVec.ofNat 64 (24 * b + o)) = word r.2.dmem (p + BitVec.ofNat 64 (24 * b + o)) :=
    fun o ho => word_part hnw h1 h2 ho fun a ha => ht.out a ha
  have hc : pcap m'.dmem p b = pcap r.2.dmem p b := by
    have := hw 0 (by decide)
    rwa [Nat.add_zero] at this
  have hpt : pptr m'.dmem p b = pptr r.2.dmem p b := hw 8 (by decide)
  have ps : PSlot X m r.1.dmem r.2.dmem p b := ht.ret.1.1 b h1 h2
  have hnew : pcap m'.dmem p b ≠ 0 → ∀ i < 16 * (pcap m'.dmem p b).toNat,
      NewIn r.1 r.2 (pptr m'.dmem p b + BitVec.ofNat 64 i) ∧
        md.dmem.get? (pptr m'.dmem p b + BitVec.ofNat 64 i) = none := fun hc0 i hi => by
    rw [hc] at hc0 hi
    rw [hpt]
    obtain ⟨-, hF, -⟩ := ps.blk hc0
    have hn := newIn_of_block hF.1 hF.2.2.2 hF.2.1 hF.2.2.1 i hi
    exact ⟨hn, ht.fresh _ hn⟩
  refine ⟨hc, hpt, ⟨(hw 16 (by decide)).trans ps.len, by rw [hc]; exact ps.cap, by rw [hc]; exact ps.c63,
    fun hc0 => ?_, fun i hi => ?_⟩, hnew⟩
  · have hn := hnew hc0
    rw [hc] at hc0 hn ⊢
    rw [hpt] at hn ⊢
    obtain ⟨n0, hF, hl⟩ := ps.blk hc0
    have hpos : 0 < 16 * (pcap r.2.dmem p b).toNat := by
      have : (pcap r.2.dmem p b).toNat ≠ 0 := fun e => hc0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    refine ⟨n0, ⟨hF.1, fun i hi => none_of_md hD (hn i hi).2, fun i hi => ?_, hF.2.2.2⟩, ?_⟩
    · rw [ht.new _ (hn i hi).1]
      exact hF.2.2.1 i hi
    · have := ht.reg _ (hn 0 hpos).1
      rw [BitVec.add_zero] at this
      rw [this, hl]
  · rw [← ps.val i hi]
    have hcap := ps.cap
    have hr : 0 < row m := by omega
    have hc0 : pcap m'.dmem p b ≠ 0 := by
      rw [hc]
      intro e
      have : (pcap r.2.dmem p b).toNat = 0 := by rw [e]; rfl
      omega
    have hn := hnew hc0
    rw [← hpt]
    refine word_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hc] at hn
    exact ht.new _ (hn (8 * i + j) (by omega)).1

/-- **The parts after the join.** -/
theorem parts_of {D : Nat} {X : PIx} {m md m' : MachineData} {p : BitVec 64} (hD : DAt D X m p md)
    (hq : APost D (fam X m p) md m') : Parts X m m'.dmem p := by
  obtain ⟨hj, -, hrk, hsv⟩ := hq
  have hn : nOf md = tot m := hD.n
  refine ⟨fun ht => ?_, fun b hb => ?_, fun b hb hc0 => ?_, fun b1 b2 _ h12 hb2 hc1 hc2 => ?_⟩
  · obtain ⟨h0, hF, hl⟩ := hD.parts ht
    have hm0 : (md.dmem.get? p).isSome := by
      have := hF.2.2.1 0 (by omega)
      rwa [BitVec.add_zero] at this
    exact ⟨h0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hsv.2.1, hF.2.2.2⟩, (hrk p hm0).trans hl⟩
  · exact AJoined.each hj (Res := fun b => PSlot X m m.dmem m'.dmem p b)
      (fun t r hs he ht b h1 h2 => (part_run hD ht hs (by rw [← hn]; exact he) h1 h2).2.2.1) b (by rw [hn]; exact hb)
  · refine AJoined.each hj (Res := fun b => pcap m'.dmem p b ≠ 0 →
      Apart (pptr m'.dmem p b) (16 * (pcap m'.dmem p b).toNat) p (24 * tot m))
      (fun t r hs he ht b h1 h2 hc0 => ?_) b (by rw [hn]; exact hb) hc0
    have hr := (part_run hD ht hs (by rw [← hn]; exact he) h1 h2).2.2.2 hc0
    have ht0 : 0 < tot m := by rw [← hn]; omega
    have hpos : 0 < 16 * (pcap m'.dmem p b).toNat := by
      have : (pcap m'.dmem p b).toNat ≠ 0 := fun e => hc0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    exact apart_ns hpos (by omega) (fun i hi => (hr i hi).2) (hD.parts ht0).2.1.2.2.1
  · obtain ⟨t, r, t', r', a1, a2, a3, hr, c1, c2, c3, hr', hor⟩ :=
      AJoined.pair hj (i := b1) (j := b2) (by rw [hn]; omega) (by rw [hn]; exact hb2)
    have q1 := part_run hD hr (by omega) (by rw [← hn]; exact a3) a1 a2
    have q2 := part_run hD hr' (by omega) (by rw [← hn]; exact c3) c1 c2
    have pos : ∀ {c : BitVec 64}, c ≠ 0 → 0 < 16 * c.toNat := fun {c} hc => by
      have : c.toNat ≠ 0 := fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    rcases hor with ⟨rfl, rfl⟩ | hd
    · rw [q1.1, q1.2.1, q2.1, q2.2.1]
      rw [q1.1] at hc1
      rw [q2.1] at hc2
      exact hr.ret.1.2 b1 b2 a1 h12 c2 hc1 hc2
    · exact apart_of_newIn hd (pos hc1) (pos hc2) (fun i hi => (q1.2.2.2 hc1 i hi).1) fun i hi => (q2.2.2.2 hc2 i hi).1

end

end

end X86.Pilot.Proj
