module

public import ProverAsm.Runtime.Hole
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The hole left alone, from a contract that holds for every runtime

A contract proved for every runtime leaves the hole alone (`HoleKept`), though its post does not say so. Take the
bytes `H` of the hole that are not data memory at the call. `Runtime.guard rt σ H` is the runtime `rt` at `σ` with one
more fact in its invariant: no byte of `H` is data memory, and its threads are `σ`'s. A write outside its memory keeps
the invariant because its
state `RtState.guard σ H` also owns `H`. The call meets the contract's precondition at that runtime (`RtPre.guard`,
`Regions.guard`), since the caller's objects are data memory and so hold no byte of `H`; the postcondition's invariant
then says that `H` is still unmapped (`RtPost.of_guard`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The state `σ` that also owns the bytes `H`. -/
def RtState.guard (σ : RtState) (H : BitVec 64 → Prop) : RtState :=
  { σ with own := fun p ↦ σ.own p ∨ H p }

/-- The runtime `rt` at `σ` whose invariant also says that no byte of `H` is data memory. -/
def Runtime.guard (rt : Runtime) (σ : RtState) (H : BitVec 64 → Prop) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := (· = σ.guard H)
  Inv σ' d := (∀ p, σ.own p ∨ H p → σ'.own p) ∧ rt.Inv σ d ∧ (∀ p, H p → (d.get? p).isNone) ∧
    σ'.tls = σ.tls ∧ σ'.thr = σ.thr ∧ σ'.arg = σ.arg
  inv_frame := fun _ d d' ⟨ho, hi, hh, ht⟩ hs =>
    ⟨ho, rt.inv_frame σ d d' hi fun p hp => hs p (ho p (.inl hp)), fun p hp => by
      rw [hs p (ho p (.inr hp))]; exact hh p hp, ht⟩
  inv_rec := fun σ' d ⟨ho, hi, _, ht, hthr, ha⟩ i hi0 hn => by
    rw [ht] at hn
    obtain ⟨h1, v, hv, h2, h3⟩ := rt.inv_rec σ d hi i hi0 hn
    unfold ThreadRec
    rw [ht, hthr, ha]
    exact ⟨fun q hq => ho q (.inl (h1 q hq)), v, hv, h2, fun h0 =>
      ⟨fun q hq => ho q (.inl ((h3 h0).1 q hq)), (h3 h0).2⟩⟩
  inv_tls := fun σ' σ'' d ⟨_, _, _, ht, hthr, _⟩ ⟨_, _, _, ht', hthr', _⟩ i _ _ => by
    rw [ht, ht', hthr, hthr']; exact ⟨rfl, rfl⟩

variable {σ : RtState} {H : BitVec 64 → Prop} {m : MachineData}

/-- A byte of data memory that is not `σ`'s is not the guarded state's. -/
theorem RtState.not_guard (hH : ∀ p, H p → (m.dmem.get? p).isNone) {p : BitVec 64}
    (hm : (m.dmem.get? p).isSome) (ho : ¬σ.own p) : ¬(σ.guard H).own p := fun h => h.elim ho fun h => by
  rw [Option.isNone_iff_eq_none.mp (hH p h)] at hm; cases hm

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat}

/-- **The call's precondition at the guarded runtime.** -/
theorem RtPre.guard (h : RtPre rt S σ m) (hH : ∀ p, H p → (m.dmem.get? p).isNone) :
    RtPre (rt.guard σ H) S (σ.guard H) m := by
  obtain ⟨hst, hi, ⟨ho, hd, hl⟩, hs, ⟨hg, hgl, hgp⟩, hgs⟩ := h
  exact ⟨hst, ⟨fun _ h => h, hi, hH, rfl, rfl, rfl⟩,
    ⟨fun b hb i hin => RtState.not_guard hH ((hl b hb).1 i hin) (ho b hb i hin), hd, hl⟩,
    fun p hp => RtState.not_guard hH (hst.2.2.isSome_of_inRange hp) (hs p hp),
    ⟨fun l hl => ⟨(hg l hl).1, (hg l hl).2.1, fun i hin =>
      RtState.not_guard hH ((hg l hl).1.1 i hin) ((hg l hl).2.2 i hin)⟩, hgl, hgp⟩, hgs⟩

/-- **The regions at the guarded state**, each data memory. -/
theorem _root_.ProverAsm.Statement.Commit.X64.Regions.guard {rs : List (BitVec 64 × Nat)}
    (h : ProverAsm.Statement.Commit.X64.Regions σ m S rs) (hH : ∀ p, H p → (m.dmem.get? p).isNone)
    (hm : ∀ r ∈ rs, Mapped m.dmem r.1 r.2) :
    ProverAsm.Statement.Commit.X64.Regions (σ.guard H) m S rs :=
  ⟨fun r hr => ⟨(h.1 r hr).1, fun i hi => RtState.not_guard hH (hm r hr i hi) ((h.1 r hr).2.1 i hi),
    (h.1 r hr).2.2⟩, h.2⟩

/-- **The return at the guarded runtime** is the one at `rt`, and no byte of `H` is data memory. -/
theorem RtPost.of_guard {G : BitVec 64 → Prop} {m' : MachineData}
    (hH : ∀ p, H p → (m.dmem.get? p).isNone)
    (h : RtPost (rt.guard σ H) S (σ.guard H) (σ.guard H) G m m') :
    RtPost rt S σ σ G m m' ∧ ∀ p, H p → (m'.dmem.get? p).isNone := by
  obtain ⟨hsv, ⟨-, hi, hn, -⟩, ⟨ho, hd, hl⟩, hso, -, ⟨hg, hgl, hgp⟩, -⟩ := h
  refine ⟨⟨⟨hsv.1, fun p hp hs => hsv.2 p (fun h => by
      rcases h with (h | h) | h
      · exact hp (.inl h)
      · have h0 := Option.isNone_iff_eq_none.mp (hH p h)
        exact absurd hs (by rw [h0]; simp)
      · exact hp (.inr h)) hs⟩, hi, ⟨fun b hb i hin h => ho b hb i hin (.inl h), hd, hl⟩,
    fun p hp => hso p fun h => ?_,
    fun _ h => .inl h, ⟨fun l hl => ⟨(hg l hl).1, (hg l hl).2.1, fun i hin h => (hg l hl).2.2 i hin (.inl h)⟩,
      hgl, hgp⟩, ⟨rfl, rfl⟩⟩, hn⟩
  rcases h with (h | h) | h | h | h
  · exact hp (.inl h)
  · exact hp (.inr (.inr (.inr (hH p h))))
  · exact hp (.inr (.inl h))
  · exact hp (.inr (.inr (.inl h)))
  · exact hp (.inr (.inr (.inr h)))

end

end

end ProverAsm.Runtime
