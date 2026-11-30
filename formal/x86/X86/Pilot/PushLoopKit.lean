module

public import X86.Pilot.PushSiteKit

/-!
# Pushes in a loop: a vector against the loop's entry

`VecRel d0 d v e p0 n0`: the vector at `v` (`VecAt`) as the loop sees it against the entry's memory `d0`, whose block
was `(p0, n0)`: the current block at least the entry's, its bytes outside the entry's block not data memory at the
entry, the entry's block out of the registry if it moved, every other entry kept or removed (only an address that was
not data memory at the entry, or lay in the entry's block: a block a growth allocated and a later one freed), every
byte of data memory outside the entry's block still data memory. `refl` starts it, `keep` carries it over writes that
keep the header's capacity and pointer and the registry, `grow` over a call of `grow_one` (`PushKit.growPost`), and
`frame_grow` carries a frame from the entry through a growth.
-/

namespace X86.Pilot.PushLoopKit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.GrowKit X86.Pilot.PushSiteKit

@[expose] public section

theorem blkAt_eq (d : DataMem) (v : BitVec 64) (e : Nat) : blkAt d v e = capAt d v * e := by
  unfold blkAt
  split
  · next h => rw [h, Nat.zero_mul]
  · rfl

theorem not_in0 {p q : BitVec 64} : ¬InRange p 0 q := fun h => Nat.not_lt_zero _ h

variable [AllocModel]

/-- **The vector at `v` against the loop's entry** `d0`, whose block was `(p0, n0)`. -/
structure VecRel (d0 d : DataMem) (v : BitVec 64) (e : Nat) (p0 : BitVec 64) (n0 : Nat) : Prop where
  vec : VecAt d v e
  ge : n0 ≤ capAt d v * e
  nb : ∀ i < capAt d v * e, ¬InRange p0 n0 (ptrAt d v + BitVec.ofNat 64 i) →
    d0.get? (ptrAt d v + BitVec.ofNat 64 i) = none
  ol : n0 ≠ 0 → p0 ≠ ptrAt d v → live d p0 = none
  lv : ∀ q, (n0 ≠ 0 → q ≠ p0) → (capAt d v ≠ 0 → q ≠ ptrAt d v) →
    live d q = live d0 q ∨ (live d q = none ∧ (d0.get? q = none ∨ InRange p0 n0 q))
  ko : KeptOut d0 d (InRange p0 n0)

/-- **The entry**. -/
theorem VecRel.refl {d : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) :
    VecRel d d v e (ptrAt d v) (blkAt d v e) := by
  refine ⟨h, by rw [blkAt_eq]; exact Nat.le_refl _, fun i hi hn => absurd ?_ hn, fun _ h => absurd rfl h,
    fun q _ _ => .inl rfl, fun q _ h => h⟩
  have hc : capAt d v ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
  obtain ⟨-, -, -, o4, -, -⟩ := h.own hc
  rw [blkAt_eq]
  exact inRange_add o4 hi

/-- **Writes** that keep the header's capacity and pointer, the length within the capacity, the registry, and every
byte of data memory. -/
theorem VecRel.keep {d0 d d' : DataMem} {v p0 : BitVec 64} {e n0 : Nat} (h : VecRel d0 d v e p0 n0)
    (hc : word d' v = word d v) (hp : ptrAt d' v = ptrAt d v) (hle : lenAt d' v ≤ capAt d v)
    (hl : ∀ q, live d' q = live d q) (hk : Kept d d') : VecRel d0 d' v e p0 n0 := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨⟨by rw [hc']; exact hle, by rw [hc']; exact h.vec.capOk, fun h0 => ?_⟩, by rw [hc']; exact h.ge,
    by rw [hc', hp]; exact h.nb, fun a b => by rw [hl]; exact h.ol a (by rw [← hp]; exact b),
    fun q a b => by rw [hl]; exact h.lv q a (by rw [← hc', ← hp]; exact b), h.ko.trans hk⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.vec.own h0
  exact ⟨o1, by rw [hl]; exact o2, o3.of_kept hk, o4, o5, o6⟩

omit [AllocModel] in
/-- An address of a range is its base plus an offset in it. -/
theorem in_split {p q : BitVec 64} {n : Nat} (h : InRange p n q) : ∃ j < n, q = p + BitVec.ofNat 64 j :=
  of_inRange h

/-- **A growth**: `grow_one`'s move of the current block, its frame and `SavedOut`, the new block larger. -/
theorem VecRel.grow {d0 d1 d2 : DataMem} {v p0 : BitVec 64} {e n0 al : Nat} (h : VecRel d0 d1 v e p0 n0)
    (he : 0 < e) (hV : VecAt d2 v e) (hlt : capAt d1 v < capAt d2 v)
    (hM : Moved d1 d2 (ptrAt d1 v) (capAt d1 v * e) (ptrAt d2 v) (capAt d2 v * e) al)
    (hS : ∀ q, ¬InRange (ptrAt d1 v) (capAt d1 v * e) q → (d1.get? q).isSome → (d2.get? q).isSome) :
    VecRel d0 d2 v e p0 n0 := by
  obtain ⟨-, hge, hnb, hol, hlv, hko⟩ := h
  have hn1 : capAt d1 v * e < capAt d2 v * e := Nat.mul_lt_mul_of_pos_right hlt he
  have mnone : ∀ q, ¬InRange p0 n0 q → d1.get? q = none → d0.get? q = none := fun q hq h1 => by
    cases h0 : d0.get? q with
    | none => rfl
    | some x =>
      have := hko q hq (by rw [h0]; rfl)
      rw [h1] at this
      exact absurd this (by decide)
  refine ⟨hV, by omega, fun i hi hn => ?_, fun hn0 hne => ?_, fun q hq0 hq2 => ?_, fun q hq hs => ?_⟩
  · by_cases hin : InRange (ptrAt d1 v) (capAt d1 v * e) (ptrAt d2 v + BitVec.ofNat 64 i)
    · obtain ⟨j, hj, hq⟩ := in_split hin
      rw [hq] at hn ⊢
      exact hnb j hj hn
    · exact mnone _ hn (hM.2.2.2.2.2.2.1 i hi hin)
  · by_cases hp : p0 = ptrAt d1 v
    · have hc1 : capAt d1 v * e ≠ 0 := by omega
      rw [hp] at hne ⊢
      exact hM.2.2.2.2.2.2.2.2.2.1 hc1 hne
    · rw [hM.2.2.2.2.2.2.2.2.2.2 p0 (fun _ => hp) hne]
      exact hol hn0 hp
  · have hq2' : q ≠ ptrAt d2 v := hq2 (by omega)
    by_cases hp : capAt d1 v ≠ 0 ∧ q = ptrAt d1 v
    · obtain ⟨hc1, rfl⟩ := hp
      have hc1e : capAt d1 v * e ≠ 0 := Nat.mul_ne_zero hc1 (by omega)
      refine .inr ⟨hM.2.2.2.2.2.2.2.2.2.1 hc1e hq2', ?_⟩
      by_cases hin : InRange p0 n0 (ptrAt d1 v)
      · exact .inr hin
      · have := hnb 0 (Nat.pos_of_ne_zero hc1e)
        rw [BitVec.add_zero] at this
        exact .inl (this hin)
    · rw [hM.2.2.2.2.2.2.2.2.2.2 q (fun hc => fun he' => hp ⟨fun h0 => by rw [h0, Nat.zero_mul] at hc; exact hc rfl,
        he'⟩) hq2']
      exact hlv q hq0 fun hc => fun he' => hp ⟨hc, he'⟩
  · by_cases hin : InRange (ptrAt d1 v) (capAt d1 v * e) q
    · obtain ⟨j, hj, rfl⟩ := in_split hin
      have := hnb j hj hq
      rw [this] at hs
      exact absurd hs (by decide)
    · exact hS q hin (hko q hq hs)

/-- **A frame from the entry through a growth**: the entry's frame `Y`, the entry's block and the current one; the
growth's frame inside `Y` but for the blocks. -/
theorem frame_grow {d0 d1 d2 : DataMem} {v p0 : BitVec 64} {e n0 al : Nat} {Y Z : BitVec 64 → Prop}
    (h : VecRel d0 d1 v e p0 n0)
    (h01 : SameOutside d0 d1 fun q => Y q ∨ InRange p0 n0 q ∨ InRange (ptrAt d1 v) (capAt d1 v * e) q)
    (hM : Moved d1 d2 (ptrAt d1 v) (capAt d1 v * e) (ptrAt d2 v) (capAt d2 v * e) al)
    (h12 : SameOutside d1 d2 fun q => Z q ∨ InRange (ptrAt d1 v) (capAt d1 v * e) q ∨
      InRange (ptrAt d2 v) (capAt d2 v * e) q) (hZ : ∀ q, Z q → Y q) :
    SameOutside d0 d2 fun q => Y q ∨ InRange p0 n0 q ∨ InRange (ptrAt d2 v) (capAt d2 v * e) q := by
  intro q hq
  by_cases hin : InRange (ptrAt d1 v) (capAt d1 v * e) q
  · obtain ⟨j, hj, rfl⟩ := in_split hin
    rw [h.nb j hj fun h' => hq (.inr (.inl h')),
      hM.2.2.2.2.2.2.2.1 j hj fun h' => hq (.inr (.inr h'))]
  · rw [h12 q fun h' => by
      rcases h' with h' | h' | h'
      · exact hq (.inl (hZ q h'))
      · exact hin h'
      · exact hq (.inr (.inr h'))]
    exact h01 q fun h' => by
      rcases h' with h' | h' | h'
      · exact hq (.inl h')
      · exact hq (.inr (.inl h'))
      · exact hin h'

end

end X86.Pilot.PushLoopKit
