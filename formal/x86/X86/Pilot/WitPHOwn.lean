module

public import X86.Pilot.WitPHCall2
public import X86.Pilot.WitPHOwnDefs
public import X86.Pilot.ConstraintsProveKit
public import X86.Pilot.ConstraintsProvePs
public import X86.Pilot.SOCKit2

/-!
# `Witness::prove`'s head: the blocks a cut owns

`NPs`: a block holds none of the transcript's bytes (`PsBytes`) and lies outside the transcript's vectors' blocks
(`PsCap`). It stays so while those bytes are kept (`nps_keep`); a block allocated after a cut has it (`nps_fresh`).
`OwnB old rs`: the blocks `rs` pairwise apart, apart from `old`, each `NPs`, so that freeing one keeps the others and
the transcript.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (PsCap)
open X86.Pilot.WitPChal (bd_ps mapped_get)

@[expose] public section

theorem nps_keep {m : MachineData} {d d' : DataMem} (h : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q)
    {p : BitVec 64} {n : Nat} (hn : NPs m d p n) : NPs m d' p n := fun i hi =>
  ⟨fun hx => (hn i hi).1 ((ConstraintsProvePs.psBytes_congr h _).mp hx),
    fun hx => (hn i hi).2 ((ConstraintsProveKit.psCap_congr h _).mp hx)⟩

theorem OwnB.nil (m : MachineData) (d : DataMem) (old : List (BitVec 64 × Nat)) : OwnB m d old [] :=
  ⟨List.Pairwise.nil, by simp, by simp⟩

theorem OwnB.keep {m : MachineData} {d d' : DataMem} {old rs : List (BitVec 64 × Nat)} (h : OwnB m d old rs)
    (hp : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q) : OwnB m d' old rs :=
  ⟨h.sep, h.old, fun r hr => nps_keep hp (h.ps r hr)⟩

theorem OwnB.sub {m : MachineData} {d : DataMem} {old rs rs' : List (BitVec 64 × Nat)} (h : OwnB m d old rs)
    (hs : rs'.Sublist rs) : OwnB m d old rs' :=
  ⟨h.sep.sublist hs, fun r hr => h.old r (hs.subset hr), fun r hr => h.ps r (hs.subset hr)⟩

theorem OwnB.perm {m : MachineData} {d : DataMem} {old rs rs' : List (BitVec 64 × Nat)} (h : OwnB m d old rs)
    (hs : rs.Perm rs') : OwnB m d old rs' :=
  ⟨(hs.pairwise_iff fun {_ _} h1 h2 h3 => (h1 h3 h2).symm).mp h.sep, fun r hr => h.old r (hs.mem_iff.mpr hr),
    fun r hr => h.ps r (hs.mem_iff.mpr hr)⟩

/-- **A new block** apart from the owned and the old ones and from the transcript. -/
theorem OwnB.cons {m : MachineData} {d : DataMem} {old rs : List (BitVec 64 × Nat)} (h : OwnB m d old rs)
    {p : BitVec 64} {n : Nat} (hA : ∀ r ∈ rs ++ old, n ≠ 0 → r.2 ≠ 0 → Apart p n r.1 r.2) (hP : NPs m d p n) :
    OwnB m d old ((p, n) :: rs) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun r hr => hA r (List.mem_append_left _ hr), h.sep⟩, fun r hr o ho => ?_,
    fun r hr => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hA o (List.mem_append_right _ ho)
    · exact h.old r hr o ho
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hP
    · exact h.ps r hr

/-- **The head block** apart from the rest, from the old ones and the transcript. -/
theorem OwnB.head {m : MachineData} {d : DataMem} {old rs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}
    (h : OwnB m d old (r :: rs)) :
    (∀ s ∈ rs ++ old, r.2 ≠ 0 → s.2 ≠ 0 → Apart r.1 r.2 s.1 s.2) ∧ NPs m d r.1 r.2 ∧ OwnB m d old rs := by
  refine ⟨fun s hs => ?_, h.ps r (List.mem_cons_self ..), h.sub (List.sublist_cons_self _ _)⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact (List.pairwise_cons.mp h.sep).1 s hs
  · exact h.old r (List.mem_cons_self ..) s hs

/-! ## The transcript's bytes at a cut -/

theorem st_ps {d : DataMem} {p q : BitVec 64} (h : StBytes d p q) : PsBytes d p q := by
  rcases h with h | h
  · exact .inl (StackOpenPs.inR_shift (o := 232) h (by decide))
  · exact .inr (.inl h)

theorem inRange_zero {a q : BitVec 64} (h : InRange a 0 q) : False := by
  unfold InRange at h; omega

/-- A byte of the transcript's vectors' blocks is data memory. -/
theorem cap_some [AllocModel] {d : DataMem} {p q : BitVec 64} (h : PSOk d p) (hq : PsCap d p q) :
    (d.get? q).isSome := by
  rcases hq with hq | hq
  · by_cases h0 : capAt d (at' p 232) = 0
    · rw [h0] at hq; exact (inRange_zero hq).elim
    · obtain ⟨-, -, hM, -, -, -⟩ := h.stream.own h0
      exact mapped_get hM (by rwa [Nat.mul_comm] at hq)
  · by_cases h0 : capAt d (at' p 256) = 0
    · rw [h0] at hq; exact (inRange_zero hq).elim
    · obtain ⟨-, -, hM, -, -, -⟩ := h.merkle.own h0
      exact mapped_get hM (by rwa [Nat.mul_comm] at hq)

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- The stream and hints of a `Sep`'s memory are the transcript's bytes of the current one. -/
theorem sep_ps {K : Nat} {m : MachineData} {dg d : DataMem} (hs : Sep K m dg d) {q : BitVec 64}
    (hq : MkBytes dg (psP m) q ∨ StBytes dg (psP m) q) : PsBytes d (psP m) q := by
  rcases hq with h1 | h1
  · exact SOCKit.mk_sub ((Prove2BodyKit.mk_congr (fun q h => (hs q (.inl h)).1) q).mpr h1)
  · exact st_ps ((Prove2BodyKit.st_congr (fun q h => (hs q (.inr h)).1) q).mpr h1)

/-- A byte of the transcript at a cut is data memory. -/
theorem ps_some {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {st : MachineState}
    (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) {q : BitVec 64}
    (hq : PsBytes st.data.dmem (psP m) q) : (st.data.dmem.get? q).isSome := by
  obtain ⟨dg, hs⟩ := sep
  rcases ps_cases hq with h1 | h1
  · exact mapped_get (bd_ps hpre bd) h1
  · have h2 : MkBytes dg (psP m) q ∨ StBytes dg (psP m) q := h1.elim
      (fun h2 => .inr ((Prove2BodyKit.st_congr (fun q h => (hs q (.inr h)).1) q).mp h2))
      (fun h2 => .inl ((Prove2BodyKit.mk_congr (fun q h => (hs q (.inl h)).1) q).mp h2))
    obtain ⟨e, s, -⟩ := hs q h2
    rw [e]; exact s

/-- **A block not data memory after a cut** is apart from the transcript at the cut. -/
theorem nps_fresh {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {st : MachineState}
    (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) (tr : PSOk st.data.dmem (psP m)) {d1 : DataMem}
    (hk : Kept st.data.dmem d1) {p : BitVec 64} {n : Nat} (hf : ∀ i < n, d1.get? (p + BitVec.ofNat 64 i) = none) :
    NPs m st.data.dmem p n := fun i hi =>
  ⟨fun hx => by have := hk _ (ps_some hpre bd sep hx); rw [hf i hi] at this; exact absurd this (by decide),
    fun hx => by have := hk _ (cap_some tr hx); rw [hf i hi] at this; exact absurd this (by decide)⟩

end

/-- A block not data memory is apart from a mapped one. -/
theorem apart_fresh {d : DataMem} {p a : BitVec 64} {n k : Nat}
    (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hM : Mapped d a k) (ha : NoWrap a k) (hn : n ≠ 0)
    (hk : k ≠ 0) : Apart p n a k :=
  (apart_of_out ha (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hn) fun i hi hx => by
    have := mapped_get hM hx; rw [hf i hi] at this; exact absurd this (by decide)).symm

end

end X86.Pilot.WitPHead
