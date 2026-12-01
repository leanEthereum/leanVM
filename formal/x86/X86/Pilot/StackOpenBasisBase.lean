module

public import X86.Pilot.StackOpenBasisDefs

/-!
# `stack_open::open`'s basis: the patterns' loop's base state

`Since.refl`, `Since.of_mem`, `Since.step` (a step writing the stack, the registry, bytes not data memory then, and
bytes not data memory at the base); `PatsFresh.of_mem`, `PatsFresh.keep` (the patterns' header and block kept);
`BaseB.of_mem`, `BaseB.refl` (the base at the loop's start, no pattern yet).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
theorem Since.refl (K : Nat) (m : MachineData) (st : MachineState) : Since K m st st :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩

omit [XHostV] in
theorem Since.of_mem {K : Nat} {m : MachineData} {sb st st' : MachineState} (h : Since K m sb st)
    (hd : st'.data.dmem = st.data.dmem) : Since K m sb st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hd]; exact h1, by rw [hd]; exact h2, by rw [hd]; exact h3, by rw [hd]; exact h4,
    by rw [hd]; exact h5, by rw [hd]; exact h6, by rw [hd]; exact h7⟩

omit [XHostV] in
/-- **`Since` through a step** writing the stack, the registry, bytes not data memory before it and bytes not data
memory at the base, keeping the frame words and headers `Since` names and the data memory of the base. -/
theorem Since.step {K : Nat} {m : MachineData} {sb st st' : MachineState} (h : Since K m sb st)
    (hf : SameOutside st.data.dmem st'.data.dmem fun q => WrC K m st.data.dmem q ∨ sb.data.dmem.get? q = none)
    (hk : ∀ q, (sb.data.dmem.get? q).isSome → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome)
    (hl : ∀ q, (sb.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o))
    (k136 : word st'.data.dmem (at' (B m) 136) = word st.data.dmem (at' (B m) 136))
    (k624 : word st'.data.dmem (at' (B m) 624) = word st.data.dmem (at' (B m) 624))
    (kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st'.data.dmem.get? q = st.data.dmem.get? q) : Since K m sb st' := by
  refine ⟨fun q hq => (hf q fun hx => ?_).trans (h.fr q hq), fun q hq => hk q hq (h.kp q hq),
    fun q hq => (hl q hq).trans (h.lv q hq), fun o ho h1 h2 => (kw o ho h1 h2).trans (h.kw o ho h1 h2),
    k136.trans h.k136, k624.trans h.k624, fun q hq => (kb q hq).trans (h.kb q hq)⟩
  rcases hx with (hx | hx | hx) | hx
  · exact hq (.inl hx)
  · exact hq (.inr (.inl hx))
  · cases hs : sb.data.dmem.get? q with
    | none => exact hq (.inr (.inr hs))
    | some v =>
      have := h.kp q (by rw [hs]; rfl)
      rw [hx] at this
      exact absurd this (by decide)
  · exact hq (.inr (.inr hx))

omit [XHostV] [AllocModel] in
theorem PatsFresh.of_mem {d0 d d' : DataMem} {a : BitVec 64} (h : PatsFresh d0 d a) (hd : d' = d) :
    PatsFresh d0 d' a := by
  subst hd; exact h

omit [XHostV] in
/-- **The patterns' blocks stay fresh** through a change keeping the patterns' header and block. -/
theorem PatsFresh.keep {d0 d d' : DataMem} {a : BitVec 64} (h : PatsFresh d0 d a) (hv : VecAt d (at' a 24) 1048)
    (h24 : ∀ q, InRange (at' a 24) 24 q → d'.get? q = d.get? q)
    (hb : ∀ q, InBlk d (at' a 24) 1048 q → d'.get? q = d.get? q) : PatsFresh d0 d' a := by
  have hw := word_in (a := at' a 24) (o := 0) (by decide) h24
  obtain ⟨hp, hlen⟩ := hdr_in (a := at' a 24) (o := 0) (by decide) h24
  rw [show at' (at' a 24) 0 = at' a 24 from BitVec.add_zero _] at hp hlen hw
  have hc : capAt d' (at' a 24) = capAt d (at' a 24) := by unfold capAt; rw [hw]
  have hbl : InBlk d' (at' a 24) 1048 = InBlk d (at' a 24) 1048 := by unfold InBlk; rw [hp, hc]
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hp]
  have hpB : ∀ p < lenAt d (at' a 24), ∀ q, InRange (patV d a p) 1048 q → d'.get? q = d.get? q :=
    fun p hpl q hq => hb q (inR_shift (o := 1048 * p) hq (by
      have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by have := hv.le; omega); omega))
  have hpH : ∀ p < lenAt d (at' a 24), InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8 := fun p hpl => by
    unfold InBlk
    rw [hpv]
    have hw0 := word_in (a := patV d a p) (o := 0) (by decide) (hpB p hpl)
    obtain ⟨hp0, -⟩ := hdr_in (a := patV d a p) (o := 0) (by decide) (hpB p hpl)
    rw [show at' (patV d a p) 0 = patV d a p from BitVec.add_zero _] at hp0 hw0
    unfold capAt
    rw [hp0, hw0]
  refine ⟨fun q hq => h.pats q (by rw [← hbl]; exact hq), fun p hpl q hq => ?_, fun p hpl q hq => ?_,
    fun p hpl p' hpl' hne q hq => ?_⟩
  · rw [hlen] at hpl; rw [hpH p hpl] at hq; exact h.cl p hpl q hq
  · rw [hlen] at hpl; rw [hpH p hpl] at hq; rw [hbl]; exact h.clP p hpl q hq
  · rw [hlen] at hpl hpl'; rw [hpH p hpl] at hq; rw [hpH p' hpl']; exact h.clQ p hpl p' hpl' hne q hq

theorem BaseB.of_mem {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {sb st st' : MachineState}
    (h : BaseB C K m lam phi sb st) (hd : st'.data.dmem = st.data.dmem) : BaseB C K m lam phi sb st' :=
  ⟨h.fx, h.own, h.since.of_mem hd, h.pf.of_mem hd⟩

/-- **The base at the loop's start**: the state itself, no pattern block. -/
theorem BaseB.refl {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st : MachineState}
    (fx : FixB C K m lam phi st) (own : TermsOwn m st.data.dmem (at' (B m) 304))
    (hc : capAt st.data.dmem (at' (at' (B m) 304) 24) = 0) (hl : lenAt st.data.dmem (at' (at' (B m) 304) 24) = 0) :
    BaseB C K m lam phi st st := by
  refine ⟨fx, own, Since.refl K m st, fun q hq => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · unfold InBlk InRange at hq; rw [hc] at hq; omega
  · rw [hl] at hp; omega
  · rw [hl] at hp; omega
  · rw [hl] at hp; omega

end

end

end X86.Pilot.StackOpenBasis
