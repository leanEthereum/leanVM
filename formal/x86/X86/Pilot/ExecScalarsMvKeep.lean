module

public import X86.Pilot.ExecScalarsVecKeep3
public import X86.Pilot.GrowKit

/-!
# `cpu::execute::execute_scalars`: a row's block moved by `grow_amortized`

`MvEff m d d' t`: row `t`'s block moved (`GrowKit.Moved`) to the block its header now names, every byte outside `XM`
(the header's capacity and pointer, the old block, the scratch, bytes not data memory, the registry) kept, data memory
outside the old block kept; the new capacity holds the length, its bytes below `2 ^ 63`, at most `2 len + 58`. Here:
the other blocks and the frame's other bytes are outside `XM`, their registry entries kept (`oth_live`); the blocks
after are the blocks before with row `t`'s replaced (`blocks_mv`).
-/

namespace X86.Pilot.ExecScalarsMvKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsLiveKit

@[expose] public section

/-! ## Lists with one element replaced -/

theorem mem_set_cases {α : Type} {l : List α} {i : Nat} {x b : α} (h : b ∈ l.set i x) :
    b = x ∨ ∃ j, ∃ hj : j < l.length, j ≠ i ∧ l[j] = b := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  rw [List.getElem_set] at e
  by_cases hji : i = j
  · exact .inl (by simp only [hji, ↓reduceIte] at e; exact e.symm)
  · simp only [hji, ↓reduceIte] at e
    exact .inr ⟨j, by rw [List.length_set] at hj; exact hj, Ne.symm hji, e⟩

theorem apartL_set {l : List (BitVec 64 × Nat)} (h : apartL l) {i : Nat} {x : BitVec 64 × Nat}
    (hx : ∀ j, ∀ hj : j < l.length, j ≠ i → l[j].2 ≠ 0 → x.2 ≠ 0 → Apart l[j].1 l[j].2 x.1 x.2) :
    apartL (l.set i x) := by
  unfold apartL at *
  rw [List.pairwise_iff_getElem] at h ⊢
  intro a b ha hb hab
  have ha' : a < l.length := by rwa [List.length_set] at ha
  have hb' : b < l.length := by rwa [List.length_set] at hb
  by_cases hia : a = i
  · subst hia
    rw [List.getElem_set_self, List.getElem_set_ne (by omega)]
    intro h1 h2
    exact apart_symm (hx b hb' (by omega) h2 h1)
  · by_cases hib : b = i
    · subst hib
      rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      exact hx a ha' hia
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      exact h a b ha' hb' hab

variable [AllocModel]

/-- The bytes `grow_amortized` on row `t` may change: the header's capacity and pointer, the old block, the scratch,
bytes not data memory, the registry. -/
def XM (m : MachineData) (d : DataMem) (t : Nat) (q : BitVec 64) : Prop :=
  InRange (tv (Fr m) t) 16 q ∨ InRange (tgt d (Fr m) t).1 (tgt d (Fr m) t).2 q ∨ Scr m q ∨ d.get? q = none ∨
    InRange base size q

/-- **Row `t`'s block moved** from `d` to `d'`. -/
structure MvEff (m : MachineData) (d d' : DataMem) (t : Nat) : Prop where
  mv : Moved d d' (tgt d (Fr m) t).1 (tgt d (Fr m) t).2 (ptrAt d' (tv (Fr m) t)) (capAt d' (tv (Fr m) t) * 4) 4
  same : SameOutside d d' (XM m d t)
  kept : ∀ q, ¬InRange (tgt d (Fr m) t).1 (tgt d (Fr m) t).2 q → (d.get? q).isSome → (d'.get? q).isSome
  le : lenAt d (tv (Fr m) t) ≤ capAt d' (tv (Fr m) t)
  c0 : capAt d' (tv (Fr m) t) ≠ 0
  capOk : capAt d' (tv (Fr m) t) * 4 < 2 ^ 63
  rcap : capAt d' (tv (Fr m) t) ≤ 2 * lenAt d (tv (Fr m) t) + 58

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} {t : Nat}
  (bd : Body GR m st) (ht : t < 6)
include bd ht

omit [AllocModel] bd in
theorem tgtB' : tgt st.data.dmem (Fr m) t ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := tgtB (GR := GR) (by omega)

/-- A frame byte outside row `t`'s capacity and pointer and the scratch is not in `XM`. -/
theorem fr_notXM {o n i : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true)
    (hh : o + n ≤ 736 + 24 * t ∨ 736 + 24 * t + 16 ≤ o) (hi : i < n) :
    ¬XM m st.data.dmem t (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have hs := bd.stk
  have hq := fr_win hs hon hi
  rintro (h | h | h | h | h)
  · exact fr_apart hs hon (by omega) (by omega) hi h
  · obtain ⟨hk, he⟩ := inRange_eq h
    have h1 := win_some bd hq
    rw [← he, bd.rep.fresh _ (tgtB' ht) _ hk] at h1
    exact absurd h1 (by decide)
  · exact fr_out hs hon hav hi h
  · have := bd.cf.kept _ (win_some bd hq)
    rw [h] at this
    exact absurd this (by decide)
  · exact win_notBase hs hq h

/-- Another block's byte is not in `XM`. -/
theorem oth_notXM {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) {i : Nat}
    (hi : i < b.2) : ¬XM m st.data.dmem t (b.1 + BitVec.ofNat 64 i) := by
  have hs := bd.stk
  have hr := bd.rep
  have hbB := other_mem hb
  have h0 : b.2 ≠ 0 := by omega
  rintro (h | h | h | h | h)
  · obtain ⟨hk, he⟩ := inRange_eq h
    have h1 := win_some bd (fr_win hs (o := 736 + 24 * t) (n := 16) (by omega) hk)
    have e : at' (Fr m) (736 + 24 * t) = tv (Fr m) t := rfl
    rw [e, he, hr.fresh b hbB i hi] at h1
    exact absurd h1 (by decide)
  · have h1 : (tgt st.data.dmem (Fr m) t).2 ≠ 0 := fun h1 => by unfold InRange at h; omega
    exact not_inRange_of_apart (tgt_apart (by omega) hr.apart hb h0 h1) (hr.own b hbB h0).2
      (hr.own _ (tgtB' ht) h1).2 hi h
  · exact blk_out hs hr hbB hi h
  · have := (hr.own b hbB h0).1 i hi
    rw [h] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart (hr.gh b hbB h0) (hr.own b hbB h0).2 base_nw hi h

/-- Another block's byte is not in the old block. -/
theorem oth_notOld {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) {i : Nat}
    (hi : i < b.2) : ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 (b.1 + BitVec.ofNat 64 i) :=
  fun h => oth_notXM bd ht hb hi (.inr (.inl h))

variable {st' : MachineState} (he : MvEff m st.data.dmem st'.data.dmem t)
include he

theorem fr_agreeM {o n : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true)
    (hh : o + n ≤ 736 + 24 * t ∨ 736 + 24 * t + 16 ≤ o) : Agree st.data.dmem st'.data.dmem (at' (Fr m) o) n :=
  fun _ hi => he.same _ (fr_notXM bd ht hon hav hh hi)

theorem oth_agreeM {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) :
    Agree st.data.dmem st'.data.dmem b.1 b.2 := fun _ hi => he.same _ (oth_notXM bd ht hb hi)

omit bd ht in
/-- The new block's bytes outside the old block were not data memory. -/
theorem new_none {i : Nat} (hi : i < capAt st'.data.dmem (tv (Fr m) t) * 4)
    (hn : ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2
      (ptrAt st'.data.dmem (tv (Fr m) t) + BitVec.ofNat 64 i)) :
    st.data.dmem.get? (ptrAt st'.data.dmem (tv (Fr m) t) + BitVec.ofNat 64 i) = none :=
  he.mv.2.2.2.2.2.2.1 i hi hn

omit bd ht in
/-- A byte data memory at `d` outside the old block is not in the new one. -/
theorem notNew {q : BitVec 64} (hq : (st.data.dmem.get? q).isSome)
    (h0 : ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 q) :
    ¬InRange (ptrAt st'.data.dmem (tv (Fr m) t)) (capAt st'.data.dmem (tv (Fr m) t) * 4) q :=
  he.mv.not_new hq h0

omit bd ht in
/-- A registry entry other than the old and the new block's is kept. -/
theorem live_mv {q : BitVec 64} (h1 : (st.data.dmem.get? q).isSome)
    (h0 : ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 q) :
    live st'.data.dmem q = live st.data.dmem q := by
  have hc0 := he.c0
  refine he.mv.2.2.2.2.2.2.2.2.2.2 q (fun hn e => h0 ?_) fun e => notNew he h1 h0 ?_
  · rw [e]
    unfold InRange
    rw [BitVec.sub_self, BitVec.toNat_zero]
    omega
  · rw [e]
    unfold InRange
    rw [BitVec.sub_self, BitVec.toNat_zero]
    omega

theorem oth_live {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) (h0 : b.2 ≠ 0) :
    live st'.data.dmem b.1 = live st.data.dmem b.1 := by
  have hbB := other_mem hb
  have e : b.1 + BitVec.ofNat 64 0 = b.1 := by rw [BitVec.add_zero]
  have h1 := (bd.rep.own b hbB h0).1 0 (by omega)
  rw [e] at h1
  have h2 := oth_notOld bd ht hb (i := 0) (by omega)
  rw [e] at h2
  exact live_mv he h1 h2

/-- Another vector through the move. -/
theorem vec_mv {v : BitVec 64} {e : Nat} (he0 : 0 < e) (hv : VecAt st.data.dmem v e)
    (hA : Agree st.data.dmem st'.data.dmem v 24)
    (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t (vblk st.data.dmem v e)) :
    VecAt st'.data.dmem v e := by
  have hblk : capAt st.data.dmem v ≠ 0 → (vblk st.data.dmem v e).2 = capAt st.data.dmem v * e := fun h0 => by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [h0, ↓reduceIte]
  refine vecAt_keepL hv hA (fun h0 => by have := oth_agreeM bd ht he hb; rwa [hblk h0] at this) fun h0 => ?_
  exact oth_live bd ht he hb (by rw [hblk h0]; exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h0) he0))

end

end

end X86.Pilot.ExecScalarsMvKeep
