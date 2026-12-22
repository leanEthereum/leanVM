module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Elf.X64.Sym.Run

/-!
# Calls that dispatch, one after the other

`DispatchRt` (the statement's `Commit/X64`) relates the runtime and the pool before and after one
call that dispatches. Code that dispatches more than once (a window loop: `grind`'s windows,
`commit_keeping`'s two `transform` windows) needs the relation across its calls: `DispatchRt.trans`.

The live blocks must be nonempty (`LivePos`): a block of no bytes that was live before the first call
could be the empty new scratch line the first call leaves, which the second call may then drop.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **Every live heap block has a byte.** `RtPre` will give it once `LiveMapped` states `0 < b.2`
(the allocators' preconditions then ask for a positive size). -/
def LivePos (σ : RtState) : Prop := ∀ b ∈ σ.live, 0 < b.2

theorem not_both_of_apart {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hqa : InRange a n q) (hqb : InRange b m q) : False := by
  rw [inRange_iff ha] at hqa
  rw [inRange_iff hb] at hqb
  unfold Apart at h
  omega

/-- Two distinct members of a pairwise list are related, for a symmetric relation. -/
theorem pairwise_of_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact absurd (ea.trans eb.symm) hne
    · exact ea ▸ h.1 b hb
    · exact eb ▸ hs _ _ (h.1 a ha)
    · exact pairwise_of_mem hs h.2 ha hb hne

/-- Two distinct live blocks share no byte. -/
theorem live_not_both {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {q : BitVec 64} (hq : InRange b.1 b.2 q)
    (hq' : InRange b'.1 b'.2 q) : False :=
  not_both_of_apart (pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hl.2.1 hb hb' hne)
    (hl.2.2 b hb).2.1 (hl.2.2 b' hb').2.1 hq hq'

/-- A byte unmapped after a call that keeps the mapped memory was unmapped before it. -/
theorem none_of_kept' {d d' : DataMem} (hk : Kept d d') {p : BitVec 64} (h : (d'.get? p).isNone) :
    (d.get? p).isNone := by
  cases hd : d.get? p with
  | none => rfl
  | some v =>
    have := hk p (by rw [hd]; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)

section
variable [Kraken.Labels]

/-- What the runtime could change at the second call is what it could change at the first, or a
block the first freed. -/
theorem rtMem_trans {rt : Runtime} {σ σ1 : RtState} {p wp cell : BitVec 64} {T : Nat}
    {sc : Scratches} {f1 : List (BitVec 64 × Nat)} {lines1 : Nat → BitVec 64 × Nat}
    {m m1 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell T sc f1 lines1 m m1)
    (hk : Kept m.dmem m1.dmem) {q : BitVec 64} (h : RtMem σ1 T lines1 m1.dmem q) :
    RtMem σ T sc.lines m.dmem q ∨ InRegions f1 q := by
  rcases h with h | h | ⟨i, hi, h⟩
  · rcases h1.2.2.2.2.2.2 q h with h | h | ⟨r, hr, h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · rcases List.mem_append.mp hr with hr | hr
      · exact .inr ⟨r, hr, h⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, h⟩))
  · exact .inl (.inr (.inl (none_of_kept' hk h)))
  · exact h1.2.2.2.2.1 i hi q h

/-- **Two calls that dispatch are one**: from `σ` (with the scratches' lines `sc.lines`) through
`σ1` (`lines1`) to `σ2` (`lines2`), the blocks either call freed freed, given the first call keeps
the mapped memory, the runtime and the pool at `σ` in `m`, the blocks the first frees live, and the
live blocks nonempty (`LivePos`). -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.trans {rt : Runtime}
    {σ σ1 σ2 : RtState} {p wp cell : BitVec 64} {T : Nat} {sc : Scratches}
    {f1 f2 : List (BitVec 64 × Nat)} {lines1 lines2 : Nat → BitVec 64 × Nat}
    {m m1 m2 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell T sc f1 lines1 m m1)
    (h2 : DispatchRt rt σ1 σ2 p wp cell T { sc with lines := lines1 } f2 lines2 m1 m2)
    (hk : Kept m.dmem m1.dmem) (hrt : RtAt rt σ m.dmem)
    (hready : PoolReady σ T p wp cell sc m.dmem) (hf1 : ∀ b ∈ f1, b ∈ σ.live)
    (hpos : LivePos σ) :
    DispatchRt rt σ σ2 p wp cell T sc (f1 ++ f2) lines2 m m2 := by
  have h1c := h1
  obtain ⟨-, hlive1, -, hpm1, hl1, hn1, ho1⟩ := h1c
  obtain ⟨hrt2, hlive2, hready2, hpm2, hl2, hn2, ho2⟩ := h2
  have hla := hrt.2.1
  have htls := hready.2.2.2
  -- The second call's `RtMem` and freed blocks, at the first's.
  have back : ∀ q, RtMem σ1 T lines1 m1.dmem q ∨ InRegions f2 q →
      RtMem σ T sc.lines m.dmem q ∨ InRegions (f1 ++ f2) q := fun q h ↦ by
    rcases h with h | ⟨r, hr, h⟩
    · rcases rtMem_trans h1 hk h with h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_append_left _ hr, h⟩
    · exact .inr ⟨r, List.mem_append_right _ hr, h⟩
  refine ⟨hrt2, fun b hb hns hnf ↦ ?_, hready2, fun q hq ↦ hpm1 q (hpm2 q hq),
    fun i hi q hq ↦ back q (hl2 i hi q hq), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_⟩
  · -- A live block that no call freed stays live: it is no new line of the first call.
    have hnf1 : b ∉ f1 := fun h ↦ hnf (List.mem_append_left _ h)
    have hb1 := hlive1 b hb hns hnf1
    refine hlive2 b hb1 (fun hl ↦ ?_) (fun h ↦ hnf (List.mem_append_right _ h))
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' := List.mem_range.mp hi
    have hq : InRange (lineBlock (lines1 i)).1 (lineBlock (lines1 i)).2 (lineBlock (lines1 i)).1 := by
      unfold InRange
      rw [BitVec.sub_self]
      exact hpos _ hb
    have hmap := (hla.2.2 _ hb).1 0 (hpos _ hb)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmap
    rcases hl1 i hi' _ hq with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩
    · have := hla.1 _ hb 0 (hpos _ hb)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hmap
      exact absurd hmap (by decide)
    · have hjpos : 0 < (sc.lines j).2 := by
        have : 0 < (lineBlock (sc.lines j)).2 := by
          unfold InRange at h
          omega
        unfold lineBlock lineBytes at this
        omega
      have hjl := ((htls j hj).2.1 hjpos)
      exact live_not_both hla hb hjl (fun e ↦ hns (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, e.symm⟩))
        hq h
    · exact live_not_both hla hb (hf1 r hr) (fun e ↦ hnf1 (e ▸ hr)) hq h
  · -- A block live after both calls and not before: from what the runtime could change.
    by_cases hb1 : b ∈ σ1.live
    · rcases hn1 b hb1 hnb q hq with h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_append_left _ hr, h⟩
    · exact back q (hn2 b hb hb1 q hq)
  · -- What the runtime owns after both calls.
    rcases ho2 q hq with h | h | ⟨r, hr, h⟩
    · rcases ho1 q h with h | h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩)
        · exact .inr (.inr ⟨r, List.mem_append_right _ hr, h⟩)
    · exact .inr (.inl (none_of_kept' hk h))
    · have hr' : r ∈ f2 ∨ ∃ i < T, r = lineBlock (lines1 i) := by
        rcases List.mem_append.mp hr with hr | hr
        · exact .inl hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          exact .inr ⟨i, List.mem_range.mp hi, rfl⟩
      rcases hr' with hr | ⟨i, hi, rfl⟩
      · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), h⟩)
      · rcases hl1 i hi q h with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨_, List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
        · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩)

end

end

end ProverAsm.Runtime
