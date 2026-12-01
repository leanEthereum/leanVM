module

public import X86.Pilot.ProjLoopKit
public import X86.Code.F.Project_97fe86b2
public import X86.Sym
public import X86.Pilot.ProjRows

/-!
# `Terms::project`: what the frees keep

The parts freed before `b + 1` (`freed_succ`, `freed_succ0`); the array and the parts from `b` on are none of them
(`arr_nf`, `part_nf`); a part's byte not freed is as at `d0` (`fs_keep`), the array's words too (`fs_word`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

theorem freed_succ {d0 : DataMem} {p : BitVec 64} {b : Nat} (hc : pcap d0 p b ≠ 0) {a : BitVec 64} :
    Freed d0 p (b + 1) a ↔ Freed d0 p b a ∨ InRange (pptr d0 p b) (16 * (pcap d0 p b).toNat) a := by
  constructor
  · rintro ⟨b', hb', h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with h | rfl
    · exact .inl ⟨b', h, h1, h2⟩
    · exact .inr h2
  · rintro (⟨b', hb', h1, h2⟩ | h)
    · exact ⟨b', by omega, h1, h2⟩
    · exact ⟨b, by omega, hc, h⟩

theorem freed_succ0 {d0 : DataMem} {p : BitVec 64} {b : Nat} (hc : pcap d0 p b = 0) {a : BitVec 64} :
    Freed d0 p (b + 1) a ↔ Freed d0 p b a := by
  constructor
  · rintro ⟨b', hb', h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with h | rfl
    · exact ⟨b', h, h1, h2⟩
    · exact absurd hc h1
  · rintro ⟨b', hb', h1, h2⟩
    exact ⟨b', by omega, h1, h2⟩

section
variable [AllocModel]

theorem arr_nf {X : PIx} {m : MachineData} {d0 : DataMem} {p : BitVec 64} (hP : Parts X m d0 p) {b : Nat}
    (hb : b ≤ tot m) {a : BitVec 64} (ha : InRange p (24 * tot m) a) : ¬Freed d0 p b a := by
  rintro ⟨b', hb', h1, h2⟩
  obtain ⟨-, hF, -⟩ := (hP.each b' (by omega)).blk h1
  exact nboth (hP.ap b' (by omega) h1) hF.1 (hP.arr (by omega)).2.1.1 h2 ha

theorem part_nf {X : PIx} {m : MachineData} {d0 : DataMem} {p : BitVec 64} (hP : Parts X m d0 p) {b c : Nat}
    (hbc : b ≤ c) (hc : c < tot m) (hc0 : pcap d0 p c ≠ 0) {a : BitVec 64}
    (ha : InRange (pptr d0 p c) (16 * (pcap d0 p c).toNat) a) : ¬Freed d0 p b a := by
  rintro ⟨b', hb', h1, h2⟩
  obtain ⟨-, hF, -⟩ := (hP.each b' (by omega)).blk h1
  obtain ⟨-, hF', -⟩ := (hP.each c hc).blk hc0
  exact nboth (hP.pair b' c (Nat.zero_le _) (by omega) hc h1 hc0) hF.1 hF'.1 h2 ha

variable [XHostV]

/-- **A part's byte not freed**: as at `d0`. -/
theorem fs_keep {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {d0 : DataMem}
    (hP : Parts X m d0 p) (hR : RowsB m p c q d0) {b : Nat} {d : MachineData} (hfs : FS D X m p c q d0 b d)
    {a : BitVec 64} (hpb : PB m d0 p a) (hnf : ¬Freed d0 p b a) : d.dmem.get? a = d0.get? a := by
  obtain ⟨-, s2, s3⟩ := pb_facts hP hpb
  refine hfs.same a fun hx => ?_
  rcases hx with hx | hx | hx | hx | hx
  · exact rows_npb hR hpb hx
  · have := mapped_in h.rMap hx
    rw [s2] at this
    exact absurd this (by decide)
  · have := mapped_in h.wMap (InRange.mono hx (by omega))
    rw [s2] at this
    exact absurd this (by decide)
  · exact s3 hx
  · exact hnf hx

/-- The array's words, as at `d0`. -/
theorem fs_word {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {d0 : DataMem}
    (hP : Parts X m d0 p) (hR : RowsB m p c q d0) {b : Nat} {d : MachineData} (hfs : FS D X m p c q d0 b d)
    (hb : b ≤ tot m) {e o : Nat} (he : e < tot m) (ho : o + 8 ≤ 24) :
    word d.dmem (p + BitVec.ofNat 64 (24 * e + o)) = word d0 (p + BitVec.ofNat 64 (24 * e + o)) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have pnw := (hP.arr (by omega)).2.1.1
    unfold NoWrap at pnw
    have hin : InRange p (24 * tot m) (p + BitVec.ofNat 64 (24 * e + (o + j))) :=
      (inRange_iff pnw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    exact fs_keep h hP hR hfs (.inl ⟨by omega, hin⟩) (arr_nf hP hb hin)

end

end

end X86.Pilot.Proj
