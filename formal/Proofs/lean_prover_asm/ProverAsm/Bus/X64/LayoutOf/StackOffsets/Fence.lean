module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.HoleGuard
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# A runtime that keeps the hole

`Runtime.fence rt H` is the runtime `rt` whose states also own the bytes `H`, and whose invariant says that no byte of
`H` is data memory. The allocator's contracts hold for it, because each call keeps the hole (`MallocSpec.fence`,
`CallocSpec.fence`, `FreeSpec.fence`). So a contract that is proved for every runtime, with the allocator's contracts as
premises, holds for it too, and its post then says that the call keeps the hole (`RtPost.of_fence`). `Runtime.guard` is
the same for a function that does not call the runtime.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The runtime `rt` whose states also own the bytes `H`, none of them data memory. -/
def Runtime.fence (rt : Runtime) (H : BitVec 64 → Prop) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := fun _ ↦ True
  Inv τ d := (∃ σ : RtState, τ = σ.guard H ∧ rt.Inv σ d) ∧ ∀ p, H p → (d.get? p).isNone
  inv_frame := fun _ d d' ⟨⟨σ, e, hi⟩, hn⟩ hs ↦ by
    subst e
    exact ⟨⟨σ, rfl, rt.inv_frame σ d d' hi fun p hp ↦ hs p (.inl hp)⟩, fun p hp ↦ by rw [hs p (.inr hp)]; exact hn p hp⟩
  inv_rec := fun _ d ⟨⟨σ, e, hi⟩, _⟩ i hi0 ht ↦ by
    subst e
    obtain ⟨h1, v, hv, h2, h3⟩ := rt.inv_rec σ d hi i hi0 ht
    exact ⟨fun q hq ↦ .inl (h1 q hq), v, hv, h2, fun h0 ↦ ⟨fun q hq ↦ .inl ((h3 h0).1 q hq), (h3 h0).2⟩⟩
  inv_tls := fun _ _ d ⟨⟨σ, e, hi⟩, _⟩ ⟨⟨σ', e', hi'⟩, _⟩ i h h' ↦ by
    subst e e'
    exact rt.inv_tls σ σ' d hi hi' i h h'

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S n : Nat} {σ σ' τ : RtState} {H G Rel : BitVec 64 → Prop}
  {m m' : MachineData} {p : BitVec 64} {al : BitVec 64 → Prop}

/-- The live blocks and the GOT slots at a guarded state. -/
theorem guard_apart (hH : ∀ p, H p → (m.dmem.get? p).isNone) (h : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) :
    LiveApart (σ.guard H) m.dmem ∧ GotSlots (σ.guard H) m.dmem :=
  ⟨⟨fun b hb i hin ↦ RtState.not_guard hH ((h.2.2 b hb).1 i hin) (h.1 b hb i hin), h.2⟩,
    ⟨fun l hl ↦ ⟨(hg.1 l hl).1, (hg.1 l hl).2.1, fun i hin ↦
      RtState.not_guard hH ((hg.1 l hl).1.1 i hin) ((hg.1 l hl).2.2 i hin)⟩, hg.2⟩⟩

theorem apart_guard (h : LiveApart (σ.guard H) m.dmem) (hg : GotSlots (σ.guard H) m.dmem) :
    LiveApart σ m.dmem ∧ GotSlots σ m.dmem :=
  ⟨⟨fun b hb i hin h' ↦ h.1 b hb i hin (.inl h'), h.2⟩,
    ⟨fun l hl ↦ ⟨(hg.1 l hl).1, (hg.1 l hl).2.1, fun i hin h' ↦ (hg.1 l hl).2.2 i hin (.inl h')⟩, hg.2⟩⟩

/-- **The premise of a call**, at the fenced runtime. -/
theorem RtPre.fence (h : RtPre rt S σ m) (hH : ∀ p, H p → (m.dmem.get? p).isNone) :
    RtPre (rt.fence H) S (σ.guard H) m := by
  obtain ⟨hst, hi, hl, hs, hg, hgs⟩ := h
  obtain ⟨h1, h2⟩ := guard_apart hH hl hg
  exact ⟨hst, ⟨⟨σ, rfl, hi⟩, hH⟩, h1, fun p hp ↦ RtState.not_guard hH (hst.2.2.isSome_of_inRange hp) (hs p hp), h2, hgs⟩

theorem RtPre.of_fence (h : RtPre (rt.fence H) S τ m) :
    ∃ σ, τ = σ.guard H ∧ RtPre rt S σ m ∧ ∀ p, H p → (m.dmem.get? p).isNone := by
  obtain ⟨hst, ⟨⟨σ, rfl, hi⟩, hn⟩, hl, hs, hg, hgs⟩ := h
  obtain ⟨h1, h2⟩ := apart_guard hl hg
  exact ⟨σ, rfl, ⟨hst, hi, h1, fun p hp h ↦ hs p hp (.inl h), h2, hgs⟩, hn⟩

/-- **The return of a call** that keeps the hole. -/
theorem RtPostRel.fence (h : RtPostRel rt S σ σ' G Rel m m') (hH : ∀ p, H p → InHole p)
    (hn : ∀ p, H p → (m.dmem.get? p).isNone) (hk : HoleKept m m') :
    RtPostRel (rt.fence H) S (σ.guard H) (σ'.guard H) G Rel m m' := by
  obtain ⟨hsv, hi, hl, hso, hown, hg, hth⟩ := h
  have hn' : ∀ p, H p → (m'.dmem.get? p).isNone := fun p hp ↦ hk p (hH p hp) (hn p hp)
  obtain ⟨h1, h2⟩ := guard_apart hn' hl hg
  refine ⟨⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (h.imp_left .inl)⟩, ⟨⟨σ', rfl, hi⟩, hn'⟩, h1,
    fun p hp ↦ hso p fun h ↦ hp (h.imp_left .inl), fun p h ↦ ?_, h2, hth⟩
  rcases h with h | h
  · exact (hown p h).imp_left .inl
  · exact .inr (.inl (hn p h))

theorem RtPost.of_fence {τ : RtState} (hn : ∀ p, H p → (m.dmem.get? p).isNone)
    (h : RtPost (rt.fence H) S (σ.guard H) τ G m m') :
    ∃ σ', τ = σ'.guard H ∧ RtPost rt S σ σ' G m m' ∧ ∀ p, H p → (m'.dmem.get? p).isNone := by
  obtain ⟨hsv, ⟨⟨σ', rfl, hi⟩, hn'⟩, hl, hso, hown, hg, hth⟩ := h
  obtain ⟨h1, h2⟩ := apart_guard hl hg
  refine ⟨σ', rfl, ⟨⟨hsv.1, fun p hp hs ↦ hsv.2 p (fun h ↦ ?_) hs⟩, hi, h1, fun p hp ↦ hso p fun h ↦ hp ?_,
    fun p h ↦ ?_, h2, hth⟩, hn'⟩
  · rcases h with (h | h) | h
    · exact hp (.inl h)
    · rw [Option.isNone_iff_eq_none.mp (hn p h)] at hs
      cases hs
    · exact hp (.inr h)
  · rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inr (.inr (hn p h)))
    · exact .inr h
  · rcases hown p (.inl h) with (h | h) | h
    · exact .inl h
    · exact .inr (.inl (hn p h))
    · exact .inr h

theorem Allocated.fence (h : Allocated rt S σ σ' m m' p n al) (hH : ∀ p, H p → InHole p)
    (hn : ∀ p, H p → (m.dmem.get? p).isNone) : Allocated (rt.fence H) S (σ.guard H) (σ'.guard H) m m' p n al := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.fence hH hn h3, h2.imp_right fun ⟨h4, ⟨h5, h6, h7⟩, h8⟩ ↦ ⟨h4, ⟨h5, h6, fun i hi ↦ ?_⟩, h8⟩, h3⟩
  obtain ⟨q1, q2, q3⟩ := h7 i hi
  exact ⟨q1.imp_left .inl, RtState.not_guard (fun p hp ↦ h3 p (hH p hp) (hn p hp)) (h5 i hi) q2, q3⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop}

theorem MallocSpec.fence (h : MallocSpec rt S) (hH : ∀ p, H p → InHole p) : MallocSpec (rt.fence H) S := by
  intro τ m ⟨hpre, h1⟩
  obtain ⟨σ, rfl, hpre, hn⟩ := hpre.of_fence
  exact (h σ m ⟨hpre, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ'.guard H, ha.fence hH hn⟩, e3⟩

theorem CallocSpec.fence (h : CallocSpec rt S) (hH : ∀ p, H p → InHole p) : CallocSpec (rt.fence H) S := by
  intro τ m ⟨hpre, h1⟩
  obtain ⟨σ, rfl, hpre, hn⟩ := hpre.of_fence
  exact (h σ m ⟨hpre, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hz⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ'.guard H, ha.fence hH hn, hz⟩, e3⟩

theorem FreeSpec.fence (h : FreeSpec rt S) (hH : ∀ p, H p → InHole p) : FreeSpec (rt.fence H) S := by
  intro τ n m ⟨⟨hpre, h1⟩, h2⟩
  obtain ⟨σ, rfl, hpre, hn⟩ := hpre.of_fence
  refine (h σ n m ⟨⟨hpre, h1⟩, h2⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ'.guard H, ?_, hk⟩, e3⟩
  exact ha.imp (fun ⟨h0, h3, h4⟩ ↦ ⟨h0, h3.fence hH hn hk, h4⟩) fun ⟨h0, h3, h4⟩ ↦ ⟨h0, h3.fence hH hn hk, h4⟩

end

end

end ProverAsm.Runtime
