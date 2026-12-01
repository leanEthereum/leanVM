module

public import X86.Pilot.WitPChalKit
public import X86.Pilot.Prove2BodyKit
public import X86.Pilot.SOCKit2
public import X86.Pilot.ConstraintsProveKit

/-!
# `Witness::prove`: the transcript's bytes at a cut, blocks apart from them

`ps_some`, `cap_some`: the transcript's bytes and its vectors' blocks are data memory, so a block not data memory
after a cut is apart from them (`nps_fresh`). `NPs` holds while the transcript's bytes are kept (`nps_keep`), or only
its stream's and hints' bytes (`nps_sm`, through a change of the state's first 232 bytes). `old_eq`, `onp_keep`: the
challenges' blocks by their frame words.
-/

namespace X86.Pilot.WitPChal

open X86 X86.Model

@[expose] public section

/-- A byte of a mapped range is data memory. -/
theorem mapped_get {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := h _ hq
  rwa [e] at this

/-- A byte not data memory stays so backwards through `Kept`. -/
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some y =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

end

end X86.Pilot.WitPChal

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.WitPModel X86.Pilot.WitPDefs
  X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PSOk PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (PsCap)
open X86.Pilot.WitPChal (bd_ps mapped_get)

@[expose] public section

/-- The state's bytes: its 280, the stream's, the hints'. -/
theorem ps_cases {d : DataMem} {p q : BitVec 64} (h : PsBytes d p q) :
    InRange p 280 q ∨ StBytes d p q ∨ MkBytes d p q := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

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

theorem nps_keep {m : MachineData} {d d' : DataMem} (h : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q)
    {p : BitVec 64} {n : Nat} (hn : NPs m d p n) : NPs m d' p n := fun i hi =>
  ⟨fun hx => (hn i hi).1 ((ConstraintsProvePs.psBytes_congr h _).mp hx),
    fun hx => (hn i hi).2 ((ConstraintsProveKit.psCap_congr h _).mp hx)⟩

/-- Two changes keeping the transcript's bytes keep them. -/
theorem psb_trans {p : BitVec 64} {d d1 d2 : DataMem} (h1 : ∀ q, PsBytes d p q → d1.get? q = d.get? q)
    (h2 : ∀ q, PsBytes d1 p q → d2.get? q = d1.get? q) : ∀ q, PsBytes d p q → d2.get? q = d.get? q :=
  fun q hq => (h2 q ((ConstraintsProvePs.psBytes_congr h1 q).mpr hq)).trans (h1 q hq)

/-- **`NPs` through a change that keeps the stream's and the hints' bytes** (the state's first 232 may change). -/
theorem nps_sm {m : MachineData} {d d' : DataMem}
    (h : ∀ q, (StBytes d (psP m) q ∨ MkBytes d (psP m) q) → d'.get? q = d.get? q) {p : BitVec 64} {n : Nat}
    (hn : NPs m d p n) : NPs m d' p n := by
  have hS : ∀ q, StBytes d (psP m) q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  have hM : ∀ q, MkBytes d (psP m) q → d'.get? q = d.get? q := fun q hq => h q (.inr hq)
  have s24 : ∀ q, InRange (at' (psP m) 232) 24 q → d'.get? q = d.get? q := fun q hq => hS q (.inl hq)
  have m24 : ∀ q, InRange (at' (psP m) 256) 24 q → d'.get? q = d.get? q := fun q hq => hM q (.inl hq)
  obtain ⟨sp, -⟩ := StackOpenPs.hdr_in (a := at' (psP m) 232) (o := 0) (by decide) s24
  obtain ⟨mp, -⟩ := StackOpenPs.hdr_in (a := at' (psP m) 256) (o := 0) (by decide) m24
  have sc := StackOpenPs.word_in (a := at' (psP m) 232) (o := 0) (by decide) s24
  have mc := StackOpenPs.word_in (a := at' (psP m) 256) (o := 0) (by decide) m24
  simp only [at', BitVec.add_zero] at sp mp sc mc
  have hc : ∀ q, PsCap d' (psP m) q → PsCap d (psP m) q := fun q hq => by
    unfold PsCap capAt at hq ⊢
    simp only [at'] at hq ⊢
    rwa [sp, mp, sc, mc] at hq
  intro i hi
  refine ⟨fun hx => ?_, fun hx => (hn i hi).2 (hc _ hx)⟩
  rcases ps_cases hx with h1 | h1 | h1
  · exact (hn i hi).1 (.inl h1)
  · exact (hn i hi).1 (st_ps ((Prove2BodyKit.st_congr hS _).mp h1))
  · exact (hn i hi).1 (SOCKit.mk_sub ((Prove2BodyKit.mk_congr hM _).mp h1))

section
variable [XHostV] [AllocModel]

omit [XHostV] in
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

theorem vb_eq {d d' : DataMem} {v : BitVec 64} (h0 : word d' v = word d v)
    (h8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8)) : vb d' v = vb d v := by
  unfold vb capAt ptrAt
  rw [h0, h8]

theorem at_8 (m : MachineData) (o : Nat) : at' (B m) o + BitVec.ofNat 64 8 = at' (B m) (o + 8) := by
  show B m + BitVec.ofNat 64 o + BitVec.ofNat 64 8 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A vector's block by its frame words. -/
theorem vb_fw {m : MachineData} {d d' : DataMem} {o : Nat} (h0 : fw m d' o = fw m d o)
    (h8 : fw m d' (o + 8) = fw m d (o + 8)) : vb d' (at' (B m) o) = vb d (at' (B m) o) := by
  unfold fw at h0 h8
  rw [← at_8] at h8
  exact vb_eq h0 h8

/-- The challenges' blocks by their frame words. -/
theorem old_eq {m : MachineData} {d d' : DataMem} (h : ∀ o, o = 784 ∨ o = 792 ∨ o = 808 ∨ o = 816 →
    fw m d' o = fw m d o) : old m d' = old m d := by
  unfold old
  rw [vb_fw (h 784 (by simp)) (h 792 (by simp)), vb_fw (h 808 (by simp)) (h 816 (by simp))]

/-- **The challenges' blocks apart from the transcript** through a change keeping the transcript's bytes and the
challenges' headers. -/
theorem onp_keep {m : MachineData} {d d' : DataMem} (hps : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q)
    (hw : ∀ o, o = 784 ∨ o = 792 ∨ o = 808 ∨ o = 816 → fw m d' o = fw m d o)
    (h : ∀ r ∈ old m d, NPs m d r.1 r.2) : ∀ r ∈ old m d', NPs m d' r.1 r.2 := by
  rw [old_eq hw]
  exact fun r hr => nps_keep hps (h r hr)

end

end X86.Pilot.WitPHead

namespace X86.Pilot.WitPCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.WitPModel X86.Pilot.WitPDefs
open X86.Pilot.StackOpenDefs (at' PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (SBk MBk)

@[expose] public section

/-- The stream's block, the memories agreeing on its header. -/
theorem sbk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange (at' p 232) 24 q → d'.get? q = d.get? q)
    (q : BitVec 64) : SBk d' p q ↔ SBk d p q := by
  obtain ⟨sp, -⟩ := StackOpenPs.hdr_in (a := at' p 232) (o := 0) (by decide) h
  have sc := StackOpenPs.word_in (a := at' p 232) (o := 0) (by decide) h
  simp only [at', BitVec.add_zero] at sp sc
  unfold SBk capAt
  simp only [at']
  rw [sp, sc]

/-- The hints' block, the memories agreeing on its header. -/
theorem mbk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q)
    (q : BitVec 64) : MBk d' p q ↔ MBk d p q := by
  obtain ⟨mp, -⟩ := StackOpenPs.hdr_in (a := at' p 256) (o := 0) (by decide) h
  have mc := StackOpenPs.word_in (a := at' p 256) (o := 0) (by decide) h
  simp only [at', BitVec.add_zero] at mp mc
  unfold MBk capAt
  simp only [at']
  rw [mp, mc]

/-- **The hints apart** through a change keeping the stream's and the hints' bytes. -/
theorem MkS.keep {m : MachineData} {d d' : DataMem}
    (h : ∀ q, (StBytes d (psP m) q ∨ MkBytes d (psP m) q) → d'.get? q = d.get? q) (z : MkS m d) : MkS m d' := by
  have hM : ∀ q, MkBytes d (psP m) q → d'.get? q = d.get? q := fun q hq => h q (.inr hq)
  have hs := sbk_congr (d := d) (d' := d') fun q hq => h q (.inl (.inl hq))
  have hb := mbk_congr (d := d) (d' := d') fun q hq => hM q (.inl hq)
  have hk := Prove2BodyKit.mk_congr hM
  exact ⟨fun q hq => ⟨fun hx => (z.1 q ((hs q).mp hq)).1 ((hk q).mp hx),
    fun hx => (z.1 q ((hs q).mp hq)).2 ((hb q).mp hx)⟩, fun q hq => z.2 q ((hk q).mp hq)⟩

/-- **`FsZ`** through a change keeping the transcript's bytes. -/
theorem FsZ.keep {m : MachineData} {d d' : DataMem}
    (h : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q) (z : FsZ m d) : FsZ m d' := by
  have e := StackOpenPs.psOf_congr h
  exact ⟨e ▸ z.1, e ▸ z.2.1, SFr.keep (fun i _ h2 => h _ (.inl (StackOpenPs.inR (by omega)))) z.2.2.1,
    (word_congr fun i hi => h _ (.inl (StackOpenPs.inR (by omega)))).trans z.2.2.2.1,
    MkS.keep (fun q hq => h q (hq.elim WitPHead.st_ps SOCKit.mk_sub)) z.2.2.2.2⟩

/-- **The hints apart at the entry.** -/
theorem mks_entry {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHostV] [AllocModel]
    (hpre : Pre C R K m) : MkS m m.dmem := by
  refine ⟨fun q hs => ⟨fun hk => (hpre.mkA q hk).2 (by unfold SBk at hs; rwa [Nat.mul_comm] at hs), fun hb => ?_⟩,
    fun q hk => (hpre.mkA q hk).1⟩
  unfold SBk at hs
  unfold MBk at hb
  have c1 : capAt m.dmem (at' (psP m) 232) ≠ 0 := fun h0 => by rw [h0] at hs; unfold InRange at hs; omega
  have c2 : capAt m.dmem (at' (psP m) 256) ≠ 0 := fun h0 => by rw [h0] at hb; unfold InRange at hb; omega
  obtain ⟨-, -, -, n1, -, -⟩ := hpre.psOk.stream.own c1
  obtain ⟨-, -, -, n2, -, -⟩ := hpre.psOk.merkle.own c2
  have ap := hpre.sbH c1 c2
  rw [Nat.mul_comm] at hs hb
  rw [X86.Sym.inRange_iff n1] at hs
  rw [X86.Sym.inRange_iff n2] at hb
  unfold Apart at ap
  unfold NoWrap at n1 n2
  omega

end

end X86.Pilot.WitPCuts
