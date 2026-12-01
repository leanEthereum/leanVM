module

public import X86.Pilot.TableBlocksInv

/-!
# `cpu::layout::table_blocks`: what the loop keeps

A byte that was data memory at the entry, outside `out`'s header and old block, the registry and the window, is
outside what the loop writes (`not_wrMid`): `out`'s current block and the paddings hold no such byte (their bytes
outside the old block were not data memory). So it keeps its value (`keep0`), and so do the trees of the coordinates
(`dec_keep`), whose bytes lie in `Yt`.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

/-- A byte of a range, at its offset. -/
theorem off_of_in {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    (q - a).toNat < n ∧ a + BitVec.ofNat 64 (q - a).toNat = q := by
  refine ⟨h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A byte data memory at the entry is in no block new since then. -/
theorem fresh_not_in {m : MachineData} {d : DataMem} {p q : BitVec 64} {n : Nat} (hF : FreshOut m d p n)
    (hq : (m.dmem.get? q).isSome) (h2 : ¬InRange (ptrM m) (blkM m) q) : ¬InRange p n q := fun h => by
  obtain ⟨hl, he⟩ := off_of_in h
  have := hF.2.1 _ hl
  rw [he] at this
  rw [this h2] at hq
  exact absurd hq (by decide)

/-- **Outside what the loop writes**: a byte data memory at the entry, outside `out`'s header and old block, the
registry and the window. -/
theorem not_wrMid {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    (h : Heap D m d ps i) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) (h1 : ¬InRange (outOf m) 24 q)
    (h2 : ¬InRange (ptrM m) (blkM m) q) (h3 : ¬InRange base size q) (h4 : ¬InRange (X D m) (xlo D) q) :
    ¬WrMid D m d ps i q := by
  rintro (h' | h' | h' | ⟨k, hk, h'⟩ | h' | h')
  · exact h1 h'
  · exact h2 h'
  · obtain ⟨hl, he⟩ := off_of_in h'
    have := h.newB _ hl
    rw [he] at this
    rw [this h2] at hq
    exact absurd hq (by decide)
  · by_cases hz : hlen m k = 0
    · unfold InRange at h'
      rw [hz] at h'
      omega
    · obtain ⟨-, hF, -, -⟩ := (h.pads.1 k hk).2 hz
      exact fresh_not_in hF hq h2 h'
  · exact h3 h'
  · exact h4 h'

/-- **Such a byte keeps its value.** -/
theorem keep0 {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    (h : Heap D m d ps i) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) (h1 : ¬InRange (outOf m) 24 q)
    (h2 : ¬InRange (ptrM m) (blkM m) q) (h3 : ¬InRange base size q) (h4 : ¬InRange (X D m) (xlo D) q) :
    d.get? q = m.dmem.get? q :=
  h.fr q (not_wrMid h hq h1 h2 h3 h4)

omit [XHostV] in
/-- The window below the return address lies in the whole window. -/
theorem notX {D : Nat} {m : MachineData} {q : BitVec 64} (h : ¬InRange (X D m) (xlo D + 16) q) :
    ¬InRange (X D m) (xlo D) q := fun h' => h (h'.mono (by omega))

/-- **The trees keep their bytes**, so they decode to the same coordinates. -/
theorem dec_keep {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    (h : Heap D m d ps i) {Y : BitVec 64 → Prop} (hY : ∀ a, Y a → Yt D m a) {p : BitVec 64} {c : Coord}
    (hc : CoordAt m.dmem Y p c) (htop : ∀ b < 32, Yt D m (p + BitVec.ofNat 64 b)) : CoordAt d Y p c := by
  refine CoordAt.congr h.fr (fun a ha hs => ?_) hc fun b hb => ?_
  · obtain ⟨y1, -, -, y4, y5, y6⟩ := hY a ha
    exact not_wrMid h hs y4 y5 y6 (notX y1)
  · obtain ⟨y1, -, -, y4, y5, y6⟩ := htop b hb
    exact not_wrMid h ((hc.mapped) b hb) y4 y5 y6 (notX y1)

end

end

end X86.Pilot.TableBlocks
