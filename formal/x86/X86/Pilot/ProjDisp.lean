module

public import X86.Pilot.ProjCuts
public import X86.Pilot.ProjWalks
public import X86.Code.F.Project_97fe86b2
public import X86.Sym
public import X86.Pilot.ProjVal
public import X86.Pilot.ProjKit
public import X86.Pilot.ProjKit2
public import X86.Pilot.RustAllocKit
public import X86.Pilot.DispatchAlloc

/-!
# `Terms::project`: the dispatch's precondition and its join

At a dispatch entry `DAt`, the family `fam X m p`'s outputs as addresses (`parts_iff`), `dispatch`'s precondition
(`dapre`, the tasks' contract from `TaskSpec`), and what the join gives (`parts_of`): the parts' array and every part
(`Parts`), each part's buffer apart from the array and from every other part's.
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.End (stackWin)

@[expose] public section

/-- Parts `s..e` as addresses. -/
theorem parts_iff {p a : BitVec 64} {n s e : Nat} (hq : p.toNat + 24 * n ≤ 2 ^ 64) (hs : s ≤ e) (he : e ≤ n) :
    InRange (p + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) a ↔
      p.toNat + 24 * s ≤ a.toNat ∧ a.toNat < p.toNat + 24 * e := by
  rcases Nat.eq_or_lt_of_le hs with h | h
  · subst h
    rw [Nat.sub_self, Nat.mul_zero]
    unfold InRange
    omega
  · have e1 : (p + BitVec.ofNat 64 (24 * s)).toNat = p.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1]
    omega

/-- A byte in two apart ranges: none. -/
theorem nboth {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

/-- A block of bytes no data memory in `d` and a block of data memory in `d` are apart. -/
theorem apart_ns {d : DataMem} {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (h0 : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = none) (hm : Mapped d b k) : Apart a n b k :=
  apart_of_notIn hn hk fun q hq hq' => by
    have h1 := mapped_in hm hq'
    obtain ⟨i, hi, rfl⟩ := inRange_rep hq
    rw [h0 i hi] at h1
    exact absurd h1 (by decide)

/-- A word of parts `s..e` read in memories agreeing on them. -/
theorem word_part {d d' : DataMem} {p : BitVec 64} {s e b o : Nat} (hnw : NoWrap (p + BitVec.ofNat 64 (24 * s))
    (24 * (e - s))) (hs : s ≤ b) (hb : b < e) (ho : o + 8 ≤ 24)
    (h : ∀ a, InRange (p + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) a → d'.get? a = d.get? a) :
    word d' (p + BitVec.ofNat 64 (24 * b + o)) = word d (p + BitVec.ofNat 64 (24 * b + o)) := by
  have e1 : p + BitVec.ofNat 64 (24 * b + o) = p + BitVec.ofNat 64 (24 * s) + BitVec.ofNat 64 (24 * (b - s) + o) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * s + (24 * (b - s) + o) = 24 * b + o by omega]
  rw [e1]
  exact word_of_agree hnw (by omega) h

section
variable [AllocModel]

/-- **The parts after the join**: the array fresh and live (with tasks), every part with its buffer fresh since the
entry, each buffer apart from the array, distinct parts' buffers apart. -/
structure Parts (X : PIx) (m : MachineData) (d : DataMem) (p : BitVec 64) : Prop where
  arr : 0 < tot m → p ≠ 0 ∧ Fresh m.dmem d p (24 * tot m) ∧ live d p = some (24 * tot m)
  each : ∀ b < tot m, PSlot X m m.dmem d p b
  ap : ∀ b < tot m, pcap d p b ≠ 0 → Apart (pptr d p b) (16 * (pcap d p b).toNat) p (24 * tot m)
  pair : PAp d p 0 (tot m)

variable [XHostV]

/-- The window as numbers. -/
theorem winN {D : Nat} {X : PIx} {m md : MachineData} {p : BitVec 64} (h : Pre D X m) (hD : DAt D X m p md) :
    (rspOf md).toNat = (rspOf m).toNat - 160 ∧
      (stackWin (D + X.S) md).toNat = (rspOf m).toNat - 160 - (D + X.S) := by
  have hN := nums h
  have zR := hN.zR
  have bN := hN.bN
  have z456 := hN.z456
  have hrsp : (rspOf md).toNat = (rspOf m).toNat - 160 := by rw [hD.rsp, bN]
  refine ⟨hrsp, ?_⟩
  unfold stackWin
  rw [toNat_below (by rw [hrsp]; omega), hrsp]

/-- A byte between `K` and the return address's end: data memory, the stack's. -/
theorem inStk {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {a : BitVec 64}
    (h1 : (rspOf m).toNat - Z D X ≤ a.toNat) (h2 : a.toNat < (rspOf m).toNat + 8) :
    (m.dmem.get? a).isSome ∧ InRange (K D X m) (Z D X + 8) a := by
  have hN := nums h
  have zR := hN.zR
  have kN := hN.kN
  have hw := h.wNw
  unfold NoWrap at hw
  have hk : InRange (K D X m) (Z D X + 8) a := (inRange_iff hw).mpr (by omega)
  exact ⟨mapped_in h.wMap hk, hk⟩

/-- The parts' array from `DAt`: not wrapping. -/
theorem partsQ {D : Nat} {X : PIx} {m md : MachineData} {p : BitVec 64} (hD : DAt D X m p md) (ht : 0 < tot m) :
    p.toNat + 24 * tot m ≤ 2 ^ 64 := by
  have := (hD.parts ht).2.1.1
  unfold NoWrap at this
  exact this

/-- A part's byte was no data memory at the entry. -/
theorem part_none {D : Nat} {X : PIx} {m md : MachineData} {p a : BitVec 64} (hD : DAt D X m p md) {s e : Nat}
    (hs : s < e) (he : e ≤ tot m) (ha : InRange (p + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) a) :
    m.dmem.get? a = none := by
  have ht : 0 < tot m := by omega
  obtain ⟨-, hF, -⟩ := hD.parts ht
  have := (parts_iff (partsQ hD ht) (Nat.le_of_lt hs) he).mp ha
  exact fresh_none hF ((inRange_iff hF.1).mpr (by omega))

/-- An input's byte: data memory at the entry, outside the registry. -/
theorem ro_some {D : Nat} {X : PIx} {m md : MachineData} {p a : BitVec 64} (h : Pre D X m)
    (ha : (fam X m p).ro md a) : (m.dmem.get? a).isSome ∧ ¬InRange base size a := by
  rcases ha with ha | ha
  · obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
    have e24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := frame_nat b0n (by decide)
    have hn : NoWrap (B m + BitVec.ofNat 64 24) 88 := by
      unfold NoWrap at b0n ⊢
      omega
    have := inN hn ha
    have hin : InRange (B m) 168 a := (inRange_iff b0n).mpr (by omega)
    exact ⟨mapped_in b0m hin, fun hg => nboth b0g b0n base_nw hin hg⟩
  · obtain ⟨r1, -, -, r4⟩ := h.ro a ha
    exact ⟨r1, r4⟩

theorem dapart {D : Nat} {X : PIx} {m md : MachineData} {p : BitVec 64} (h : Pre D X m) (hD : DAt D X m p md)
    (a : BitVec 64) (ha : InRange (stackWin (D + X.S) md) (D + X.S + 8) a) :
    ¬((fam X m p).ro md a ∨ (fam X m p).out md 0 (nOf md) a) := by
  have hN := nums h
  have zR := hN.zR
  have z456 := hN.z456
  have bN := hN.bN
  have r8 := hN.r8
  obtain ⟨hrsp, hW⟩ := winN h hD
  have := inN (by omega) ha
  rw [hW] at this
  obtain ⟨s1, s2⟩ := inStk h (a := a) (by omega) (by omega)
  rintro ((hx | hx) | hx)
  · obtain ⟨-, b0n, -, -, -⟩ := reg0 h
    have e24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := frame_nat b0n (by decide)
    have := inN (by unfold NoWrap at b0n; omega) hx
    omega
  · exact (h.ro a hx).2.1 s2
  · rw [hD.n] at hx
    change InRange (p + BitVec.ofNat 64 (24 * 0)) (24 * (tot m - 0)) a at hx
    rcases Nat.eq_zero_or_pos (tot m) with h0 | h0
    · rw [h0] at hx
      unfold InRange at hx
      omega
    · rw [part_none hD h0 (Nat.le_refl _) hx] at s1
      exact absurd s1 (by decide)

theorem dsub {D : Nat} {X : PIx} {m md : MachineData} {p : BitVec 64} (h : Pre D X m) (hD : DAt D X m p md)
    (s e : Nat) (a : BitVec 64) (hs : s < e) (he : e ≤ nOf md) (ha : (fam X m p).out md s e a) :
    (fam X m p).out md 0 (nOf md) a ∧ ¬(fam X m p).ro md a := by
  rw [hD.n] at he ⊢
  have ht : 0 < tot m := by omega
  have hq := partsQ hD ht
  refine ⟨?_, fun hr => ?_⟩
  · have := (parts_iff hq (Nat.le_of_lt hs) he).mp ha
    exact (parts_iff hq (Nat.zero_le _) (Nat.le_refl _)).mpr (by omega)
  · have h1 := (ro_some h hr).1
    rw [part_none hD hs he ha] at h1
    exact absurd h1 (by decide)

theorem ddisj {D : Nat} {X : PIx} {m md : MachineData} {p : BitVec 64} (hD : DAt D X m p md)
    (s1 e1 s2 e2 : Nat) (a : BitVec 64) (h1 : s1 < e1) (hle : e1 ≤ s2) (h2 : s2 < e2) (he : e2 ≤ nOf md)
    (ha : (fam X m p).out md s1 e1 a) : ¬(fam X m p).out md s2 e2 a := by
  rw [hD.n] at he
  have ht : 0 < tot m := by omega
  have hq := partsQ hD ht
  intro hb
  have := (parts_iff hq (Nat.le_of_lt h1) (by omega)).mp ha
  have := (parts_iff hq (Nat.le_of_lt h2) he).mp hb
  omega

/-- **`dispatch`'s precondition** at a dispatch entry. -/
theorem dapre {D : Nat} {X : PIx} (hT : TaskSpec D X) {m md : MachineData} {p : BitVec 64} (h : Pre D X m)
    (hD : DAt D X m p md) : APre D (fam X m p) md := by
  have hN := nums h
  have zR := hN.zR
  have z456 := hN.z456
  have kN := hN.kN
  have r8 := hN.r8
  have hw := h.wNw
  unfold NoWrap at hw
  obtain ⟨hrsp, hW⟩ := winN h hD
  have hS : (fam X m p).S = X.S := rfl
  have wM : Mapped md.dmem (stackWin (D + X.S) md) (D + X.S + 8) :=
    (mapped_sub h.wMap h.wNw (b := stackWin (D + X.S) md) (n' := D + X.S + 8) (by rw [hW]; omega)
      (by rw [hW]; omega)).of_kept hD.kept
  have hal : (rspOf md).toNat % 16 = 8 := by
    have := h.al
    rw [hrsp]
    omega
  have wg := h.wG
  unfold Apart at wg
  refine ⟨⟨by rw [hS, hrsp]; omega, by rw [hrsp]; omega, by rw [hS]; exact wM⟩, hal, hD.df,
    fun a ha => dapart h hD a ha, dsub h hD, ddisj hD, by rw [hS]; unfold Apart; rw [hW]; omega,
    fun a hg hx => ?_, hT m p md h hD⟩
  rcases hx with hx | hx
  · exact (ro_some h hx).2 hg
  · rw [hD.n] at hx
    change InRange (p + BitVec.ofNat 64 (24 * 0)) (24 * (tot m - 0)) a at hx
    rcases Nat.eq_zero_or_pos (tot m) with h0 | h0
    · rw [h0] at hx
      unfold InRange at hx
      omega
    · obtain ⟨-, hF, -⟩ := hD.parts h0
      rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at hx
      exact nboth hF.2.2.2 hF.1 base_nw hx hg

end

end

end X86.Pilot.Proj
