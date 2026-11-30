module

public import X86.Pilot.ConstraintsProvePs
public import X86.Pilot.StackOpenHeadPs

/-!
# `prove_balance`: the prover state's bytes, in parts

`PsBytes` is the state's 280 bytes, the stream's bytes (`StBytes`) and the hints' (`MkBytes`) (`psBytes_split`);
each part's bytes are the same in two memories agreeing on them (`st_congr`, `mk_congr`).
-/

namespace X86.Pilot.LeafBalancePsKit

open X86 X86.Model X86.Pilot.PushKit X86.Pilot.StackOpenDefs X86.Pilot.StackOpenPs
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

theorem at_zero' (a : BitVec 64) : at' a 0 = a := BitVec.add_zero a

/-- **The prover state's bytes in parts.** -/
theorem psBytes_split (d : DataMem) (p q : BitVec 64) :
    PsBytes d p q ↔ InRange p 280 q ∨ StBytes d p q ∨ MkBytes d p q := by
  unfold PsBytes StBytes MkBytes
  constructor
  · rintro (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · rintro (h | (h | h) | (h | h | h))
    · exact .inl h
    · exact .inl (inR_shift h (by decide))
    · exact .inr (.inl h)
    · exact .inl (inR_shift h (by decide))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- The stream's bytes, the memories agreeing on its header. -/
theorem st_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange (at' p 232) 24 q → d'.get? q = d.get? q)
    (q : BitVec 64) : StBytes d' p q ↔ StBytes d p q := by
  obtain ⟨sp, sl⟩ := hdr_in (a := at' p 232) (o := 0) (by decide) h
  rw [at_zero'] at sp sl
  unfold StBytes
  rw [sp, sl]

/-- **The hints' bytes**, the memories agreeing on them. -/
theorem mk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, MkBytes d p q → d'.get? q = d.get? q)
    (q : BitVec 64) : MkBytes d' p q ↔ MkBytes d p q := by
  have h24 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨mp, ml⟩ := hdr_in (a := at' p 256) (o := 0) (by decide) h24
  rw [at_zero'] at mp ml
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inl hq))
  unfold MkBytes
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
  rw [ConstraintsProvePs.at_at', ap, al, bp, bl]

end

end X86.Pilot.LeafBalancePsKit
