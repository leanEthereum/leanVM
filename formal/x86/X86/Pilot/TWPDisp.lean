module

public import X86.Pilot.TWPCuts

/-!
# `write_pairs`: the dispatch's precondition and its join

At a dispatch entry `DAt`, the family `fam X m q`'s ranges as addresses (`slots_iff`, `rows_iff`), `dispatch`'s
precondition (`dpre`, the tasks' contract from `TaskSpec`), and what the join gives: every slot (`slots_of`) and every
chunk's rows (`rows_of`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.End (stackWin)

@[expose] public section

/-- Slots `s..e` as addresses. -/
theorem slots_iff {q p : BitVec 64} {n s e : Nat} (hq : q.toNat + 64 * n ≤ 2 ^ 64) (hs : s ≤ e) (he : e ≤ n) :
    InRange (q + BitVec.ofNat 64 (64 * s)) (64 * (e - s)) p ↔
      q.toNat + 64 * s ≤ p.toNat ∧ p.toNat < q.toNat + 64 * e := by
  rcases Nat.eq_or_lt_of_le hs with h | h
  · subst h
    rw [Nat.sub_self, Nat.mul_zero]
    unfold InRange
    omega
  · have e1 : (q + BitVec.ofNat 64 (64 * s)).toNat = q.toNat + 64 * s := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1]
    omega

/-- Chunks `i..j`'s rows as addresses. -/
theorem rows_iff {m : MachineData} (ho : (outP m).toNat + 16 * len m ≤ 2 ^ 64) {i j : Nat} {p : BitVec 64} :
    InRange (rowA m i) (rowN m i j) p ↔
      (outP m).toNat + 51200 * i ≤ p.toNat ∧ p.toNat < (outP m).toNat + 16 * min (len m) (3200 * j) := by
  unfold rowN rowA
  rcases Nat.lt_or_ge (3200 * i) (min (len m) (3200 * j)) with h | h
  · have e1 : (outP m + BitVec.ofNat 64 (51200 * i)).toNat = (outP m).toNat + 51200 * i :=
      toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1]
    omega
  · rw [show min (len m) (3200 * j) - 3200 * i = 0 by omega, Nat.mul_zero]
    unfold InRange
    omega

section
variable [AllocModel] [XHostV]

/-- The slots' block from `DAt`. -/
theorem slotsQ {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (hD : DAt D X m q md) (ht : 0 < nT m) :
    q.toNat + 64 * nT m ≤ 2 ^ 64 := by
  have := (hD.slots ht).2.1.1
  unfold NoWrap at this
  exact this

/-- A slot's byte was no data memory at the entry. -/
theorem slot_none {D : Nat} {X : Ix} {m md : MachineData} {q p : BitVec 64} (hD : DAt D X m q md) {s e : Nat}
    (hs : s < e) (he : e ≤ nT m) (hp : InRange (q + BitVec.ofNat 64 (64 * s)) (64 * (e - s)) p) :
    m.dmem.get? p = none := by
  have ht : 0 < nT m := by omega
  obtain ⟨-, hF, -⟩ := hD.slots ht
  have hq := slotsQ hD ht
  have := (slots_iff hq (Nat.le_of_lt hs) he).mp hp
  exact fresh_none hF ((inRange_iff hF.1).mpr (by omega))

omit [AllocModel] [XHostV] in
/-- A byte of chunks `i..j` is `out`'s. -/
theorem rows_out {m : MachineData} (ho : (outP m).toNat + 16 * len m ≤ 2 ^ 64) {i j : Nat} {p : BitVec 64}
    (hp : InRange (rowA m i) (rowN m i j) p) : InRange (outP m) (16 * len m) p := by
  have := (rows_iff ho).mp hp
  rw [inRange_iff ho]
  omega

/-- The window as numbers. -/
theorem winN {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md) :
    (rspOf md).toNat = (rspOf m).toNat - 336 ∧
      (stackWin (D + X.S) md).toNat = (rspOf m).toNat - 336 - (D + X.S) := by
  have hN := nums h
  have zR := hN.zR
  have bN := hN.bN
  have z336 := hN.z336
  have hrsp : (rspOf md).toNat = (rspOf m).toNat - 336 := by rw [hD.rsp, bN]
  refine ⟨hrsp, ?_⟩
  unfold stackWin
  rw [toNat_below (by rw [hrsp]; omega), hrsp]

theorem dstack {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md) :
    StackOk md (D + X.S) := by
  have hN := nums h
  have zR := hN.zR
  have r16 := hN.r16
  have kN := hN.kN
  have z336 := hN.z336
  obtain ⟨hrsp, hW⟩ := winN h hD
  exact ⟨by omega, by omega, (mapped_sub h.wMap h.wNw (b := stackWin (D + X.S) md) (n' := D + X.S + 8)
    (by omega) (by omega)).of_kept hD.kept⟩

/-- The task's inputs: the frame's words at `B0 + 120`, as numbers. -/
theorem b120 {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {p : BitVec 64}
    (hp : InRange (B0 m + BitVec.ofNat 64 120) 136 p) :
    (rspOf m).toNat - 216 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 80 := by
  have hN := nums h
  have zR := hN.zR
  have r16 := hN.r16
  have bN := hN.bN
  have z336 := hN.z336
  have e1 : (B0 m + BitVec.ofNat 64 120).toNat = (rspOf m).toNat - 216 := by
    rw [toNat_add_ofNat _ _ (by omega), bN]
    omega
  have := inN (by rw [e1]; omega) hp
  rw [e1] at this
  omega

/-- A byte between `K` and `RSP + 16` was data memory, outside `out`. -/
theorem inStk {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {p : BitVec 64}
    (h1 : (rspOf m).toNat - Z D X ≤ p.toNat) (h2 : p.toNat < (rspOf m).toNat + 16) :
    (m.dmem.get? p).isSome ∧ InRange (K D X m) (Z D X + 16) p ∧ ¬InRange (outP m) (16 * len m) p := by
  have hN := nums h
  have zR := hN.zR
  have r16 := hN.r16
  have kN := hN.kN
  have ho := hN.oN
  have hw := h.wNw
  have oK := h.oK
  unfold NoWrap at hw
  unfold Apart at oK
  have hk : InRange (K D X m) (Z D X + 16) p := (inRange_iff hw).mpr ⟨by omega, by omega⟩
  refine ⟨mapped_in h.wMap hk, hk, fun ho' => ?_⟩
  have := (inRange_iff ho).mp ho'
  omega

/-- The whole range's outputs: fresh slots or `out`. -/
theorem out0 {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md)
    {p : BitVec 64} (hp : (fam X m q).out md 0 (nOf md) p) :
    m.dmem.get? p = none ∨ InRange (outP m) (16 * len m) p := by
  rcases hp with hp | hp
  · rw [hD.n] at hp
    rcases Nat.eq_zero_or_pos (nT m) with h0 | h0
    · rw [h0] at hp
      unfold InRange at hp
      omega
    · exact .inl (slot_none hD h0 (Nat.le_refl _) hp)
  · exact .inr (rows_out (nums h).oN hp)

theorem dapart {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md)
    (p : BitVec 64) (hp : InRange (stackWin (D + X.S) md) (D + X.S + 8) p) :
    ¬((fam X m q).ro md p ∨ (fam X m q).out md 0 (nOf md) p) := by
  have hN := nums h
  have zR := hN.zR
  have z336 := hN.z336
  obtain ⟨hrsp, hW⟩ := winN h hD
  have := inN (by omega) hp
  rw [hW] at this
  obtain ⟨s1, s2, s3⟩ := inStk h (p := p) (by omega) (by omega)
  rintro ((hx | hx) | hx)
  · have := b120 h hx
    omega
  · exact (h.ro p hx).2.1 s2
  · rcases out0 h hD hx with hx | hx
    · rw [hx] at s1
      exact absurd s1 (by decide)
    · exact s3 hx

theorem dsub {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md)
    (s e : Nat) (p : BitVec 64) (hs : s < e) (he : e ≤ nOf md) (hp : (fam X m q).out md s e p) :
    (fam X m q).out md 0 (nOf md) p ∧ ¬(fam X m q).ro md p := by
  have ho := (nums h).oN
  rw [hD.n] at he ⊢
  refine ⟨?_, fun hr => ?_⟩
  · rcases hp with hp | hp
    · have ht : 0 < nT m := by omega
      have hq := slotsQ hD ht
      have := (slots_iff hq (Nat.le_of_lt hs) he).mp hp
      exact .inl ((slots_iff hq (Nat.zero_le _) (Nat.le_refl _)).mpr (by omega))
    · have := (rows_iff ho).mp hp
      have m1 := blk_mono m (Nat.zero_le s)
      have m2 := blk_mono m he
      refine .inr ((rows_iff ho).mpr ?_)
      rw [blk_zero] at m1 ⊢
      have : min (len m) (3200 * blk m e) ≤ min (len m) (3200 * blk m (nT m)) := by
        have := Nat.mul_le_mul_left 3200 m2
        omega
      omega
  · have hno : m.dmem.get? p = none ∨ InRange (outP m) (16 * len m) p := by
      rcases hp with hp | hp
      · exact .inl (slot_none hD hs he hp)
      · exact .inr (rows_out ho hp)
    rcases hr with hr | hr
    · have hN := nums h
      have := hN.zR
      have := hN.z336
      have := b120 h hr
      obtain ⟨s1, -, s3⟩ := inStk h (p := p) (by omega) (by omega)
      rcases hno with hno | hno
      · rw [hno] at s1
        exact absurd s1 (by decide)
      · exact s3 hno
    · obtain ⟨r1, -, r3⟩ := h.ro p hr
      rcases hno with hno | hno
      · rw [hno] at r1
        exact absurd r1 (by decide)
      · exact r3 hno

theorem ddisj {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md)
    (s1 e1 s2 e2 : Nat) (p : BitVec 64) (h1 : s1 < e1) (hle : e1 ≤ s2) (h2 : s2 < e2) (he : e2 ≤ nOf md)
    (hp : (fam X m q).out md s1 e1 p) : ¬(fam X m q).out md s2 e2 p := by
  have ho := (nums h).oN
  rw [hD.n] at he
  intro hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have ht : 0 < nT m := by omega
    have hq' := slotsQ hD ht
    have := (slots_iff hq' (Nat.le_of_lt h1) (by omega)).mp hp
    have := (slots_iff hq' (Nat.le_of_lt h2) he).mp hq
    omega
  · have := mapped_in h.oMap (rows_out ho hq)
    rw [slot_none hD h1 (by omega) hp] at this
    exact absurd this (by decide)
  · have := mapped_in h.oMap (rows_out ho hp)
    rw [slot_none hD h2 he hq] at this
    exact absurd this (by decide)
  · have := (rows_iff ho).mp hp
    have := (rows_iff ho).mp hq
    have := blk_mono m hle
    have : min (len m) (3200 * blk m e1) ≤ 3200 * blk m s2 := by
      have := Nat.mul_le_mul_left 3200 this
      omega
    omega

/-- **`dispatch`'s precondition** at a dispatch entry. -/
theorem dpre {D : Nat} {X : Ix} (hT : TaskSpec D X) {m md : MachineData} {q : BitVec 64} (h : Pre D X m)
    (hD : DAt D X m q md) : DispatchKit.Pre D (fam X m q) md := by
  have hal : (rspOf md).toNat % 16 = 8 := by
    have := h.al
    have hN := nums h
    have := hN.zR
    have := hN.z336
    rw [(winN h hD).1]
    omega
  exact ⟨dstack h hD, hal, hD.df, dapart h hD, dsub h hD, ddisj h hD, hT m q md h hD⟩

/-- **Every slot** after the join. -/
theorem slots_of {D : Nat} {X : Ix} {m md m' : MachineData} {q : BitVec 64} (hD : DAt D X m q md)
    (hj : Joined (fam X m q) md m') : ∀ b < nT m, SlotOk X m q b m'.dmem := by
  intro b hb
  have ht : 0 < nT m := by omega
  have hq := slotsQ hD ht
  refine Joined.each hj (Res := fun b d => SlotOk X m q b d) (fun s e m1 m1' hs he _ hout b h1 h2 => hout.1.1 b h1 h2)
    (fun s e b d d' h1 h2 he hag hr w hw => ?_) b (by rw [hD.n]; exact hb)
  rw [hD.n] at he
  have hnw : NoWrap (q + BitVec.ofNat 64 (64 * s)) (64 * (e - s)) := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have e1 : q + BitVec.ofNat 64 (64 * b + 8 * w) =
      q + BitVec.ofNat 64 (64 * s) + BitVec.ofNat 64 (64 * (b - s) + 8 * w) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * s + (64 * (b - s) + 8 * w) = 64 * b + 8 * w by omega]
  rw [e1, word_of_agree hnw (by omega) fun p hp => hag p (.inl hp), ← e1]
  exact hr w hw

/-- **Every chunk's rows** after the join. -/
theorem rows_of {D : Nat} {X : Ix} {m md m' : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md)
    (hj : Joined (fam X m q) md m') : ∀ i < nC m, X.rows m i m'.dmem := by
  have ho := (nums h).oN
  intro i hi
  have ht : 0 < nT m := by
    rcases Nat.eq_zero_or_pos (nT m) with h0 | h0
    · unfold nT at h0
      omega
    · exact h0
  obtain ⟨b, hb, h1, h2⟩ := cover (blk m) (blk_zero m) (nT m) i (by rw [blk_top ht]; exact hi)
  refine Joined.each hj (Res := fun b d => ∀ i, blk m b ≤ i → i < blk m (b + 1) → X.rows m i d)
    (fun s e m1 m1' hs he _ hout b hb1 hb2 i hi1 hi2 => hout.1.2 i (Nat.le_trans (blk_mono m hb1) hi1)
      (Nat.lt_of_lt_of_le hi2 (blk_mono m (show b + 1 ≤ e from hb2))))
    (fun s e b d d' hb1 hb2 he hag hr i hi1 hi2 => X.loc m i d d' (fun p hp => hag p (.inr ?_)) (hr i hi1 hi2))
    b (by rw [hD.n]; exact hb) i h1 h2
  have := (rows_iff ho).mp hp
  have m1 := blk_mono m hb1
  have m2 := blk_mono m (show b + 1 ≤ e from hb2)
  refine (rows_iff ho).mpr ⟨by omega, ?_⟩
  have : min (len m) (3200 * (i + 1)) ≤ min (len m) (3200 * blk m e) := by
    have := Nat.mul_le_mul_left 3200 (show i + 1 ≤ blk m e by omega)
    omega
  omega

end

end

end X86.Pilot.TWP
