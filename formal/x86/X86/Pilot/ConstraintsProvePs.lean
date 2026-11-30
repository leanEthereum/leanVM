module

public import X86.Pilot.StackOpenPs

/-!
# `constraints::prove`: the transcript's bytes read only themselves

`psBytes_congr`: two memories agreeing at every byte `PsBytes` names name the same bytes (each pointer and length
`PsBytes` reads lies in a range it names), so a step that misses the transcript's bytes keeps both them and
`psOf` (`StackOpenPs.psOf_congr`).
-/

namespace X86.Pilot.ConstraintsProvePs

open X86 X86.Model X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenPs

@[expose] public section

theorem at_at' (a : BitVec 64) (o o' : Nat) : at' (at' a o) o' = at' a (o + o') := by
  simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The transcript's bytes, the memories agreeing on them.** -/
theorem psBytes_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, PsBytes d p q → d'.get? q = d.get? q)
    (q : BitVec 64) : PsBytes d' p q ↔ PsBytes d p q := by
  have h280 : ∀ q, InRange p 280 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨sp, sl⟩ := hdr_in (o := 232) (by decide) h280
  obtain ⟨mp, ml⟩ := hdr_in (o := 256) (by decide) h280
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr (.inl hq)))
  unfold PsBytes
  simp only []
  rw [sp, sl, mp, ml]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_)))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by omega) hv
  rw [vp, vl]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  have ha : ∀ q, InRange (ptrAt d (at' (ptrAt d (at' p 256)) (24 * i)))
      (56 * lenAt d (at' (ptrAt d (at' p 256)) (24 * i))) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr (.inr ⟨i, hi, .inl hq⟩)))
  obtain ⟨ap, al⟩ := hdr_in (o := 56 * j) (by omega) ha
  obtain ⟨bp, bl⟩ := hdr_in (o := 56 * j + 24) (by omega) ha
  rw [at_at', ap, al, bp, bl]

/-- **The hints' bytes, the memories agreeing on the transcript's.** -/
theorem mkBytes_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, PsBytes d p q → d'.get? q = d.get? q)
    (q : BitVec 64) : StackOpenHead.MkBytes d' p q ↔ StackOpenHead.MkBytes d p q := by
  have h280 : ∀ q, InRange p 280 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨mp, ml⟩ := hdr_in (o := 256) (by decide) h280
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr (.inl hq)))
  unfold StackOpenHead.MkBytes
  simp only []
  rw [mp, ml]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by omega) hv
  rw [vp, vl]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  have ha : ∀ q, InRange (ptrAt d (at' (ptrAt d (at' p 256)) (24 * i)))
      (56 * lenAt d (at' (ptrAt d (at' p 256)) (24 * i))) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr (.inr ⟨i, hi, .inl hq⟩)))
  obtain ⟨ap, al⟩ := hdr_in (o := 56 * j) (by omega) ha
  obtain ⟨bp, bl⟩ := hdr_in (o := 56 * j + 24) (by omega) ha
  rw [at_at', ap, al, bp, bl]

/-- **The hints' bytes, the memories agreeing on them.** -/
theorem mkBytes_congr' {d d' : DataMem} {p : BitVec 64}
    (h : ∀ q, StackOpenHead.MkBytes d p q → d'.get? q = d.get? q) (q : BitVec 64) :
    StackOpenHead.MkBytes d' p q ↔ StackOpenHead.MkBytes d p q := by
  have h24 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  have mp : ptrAt d' (at' p 256) = ptrAt d (at' p 256) := word_in (o := 8) (by decide) h24
  have ml : lenAt d' (at' p 256) = lenAt d (at' p 256) := by unfold lenAt; rw [word_in (o := 16) (by decide) h24]
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inl hq))
  unfold StackOpenHead.MkBytes
  simp only []
  rw [mp, ml]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by omega) hv
  rw [vp, vl]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  have ha : ∀ q, InRange (ptrAt d (at' (ptrAt d (at' p 256)) (24 * i)))
      (56 * lenAt d (at' (ptrAt d (at' p 256)) (24 * i))) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr ⟨i, hi, .inl hq⟩))
  obtain ⟨ap, al⟩ := hdr_in (o := 56 * j) (by omega) ha
  obtain ⟨bp, bl⟩ := hdr_in (o := 56 * j + 24) (by omega) ha
  rw [at_at', ap, al, bp, bl]

/-- The hints' bytes are the transcript's. -/
theorem mk_ps {d : DataMem} {p q : BitVec 64} (h : StackOpenHead.MkBytes d p q) : PsBytes d p q := by
  rcases h with h | h | h
  · exact .inl (inR_shift h (by decide))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end

end X86.Pilot.ConstraintsProvePs
