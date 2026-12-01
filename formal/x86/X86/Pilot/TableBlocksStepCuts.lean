module

public import X86.Pilot.TableBlocksKit

/-!
# `cpu::layout::table_blocks`: the cuts holding a padding block

`Heap` frames the writes since the entry by `WrMid`, which names only the first `i` paddings: once flush `i`'s padding
block is allocated its bytes are data memory, outside `WrMid`, so `Heap` cannot hold from `AtA` to `AtS`. `HeapP`
adds a range `Z` to the frame; the cuts from the allocation to the store (`CA`, `CI`, `CE`, `CM`, `CS`, as `AtA`,
`Inner`, `AtE`, `AtM`, `AtS`) carry it with flush `i`'s block. A window write keeps it (`HeapP.keepW`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

/-- A range inside another is apart from what that one is apart from. -/
theorem apart_sub {a b c : BitVec 64} {n k l : Nat} (h : Apart a n b k) (h1 : b.toNat ≤ c.toNat)
    (h2 : c.toNat + l ≤ b.toNat + k) : Apart a n c l := by
  unfold Apart at *
  omega

section
variable [AllocModel] [XHostV]

/-- **The heap after `i` flushes**, the writes framed by `WrMid` and `Z`. -/
structure HeapP (D : Nat) (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) (i : Nat) (Z : BitVec 64 → Prop) :
    Prop where
  vec : VecAt d (outOf m) 80
  len : lenAt d (outOf m) = lenM m + i
  el : elems d (ptrAt d (outOf m)) 10 (lenM m + i) = xsOf m ++ (List.range i).map (fun k => blockW m k (ps k))
  pads : Pads m d ps i
  padB : ∀ k < i, hlen m k ≠ 0 → capAt d (outOf m) ≠ 0 →
    Apart (ps k) (8 * hlen m k) (ptrAt d (outOf m)) (capAt d (outOf m) * 80)
  newB : ∀ b < capAt d (outOf m) * 80, ¬InRange (ptrM m) (blkM m) (ptrAt d (outOf m) + BitVec.ofNat 64 b) →
    m.dmem.get? (ptrAt d (outOf m) + BitVec.ofNat 64 b) = none
  live : ∀ q, (m.dmem.get? q).isSome → ¬InRange (ptrM m) (blkM m) q → live d q = live m.dmem q
  fr : SameOutside m.dmem d (fun q => WrMid D m d ps i q ∨ Z q)
  ko : KeptOut m.dmem d (InRange (ptrM m) (blkM m))

omit [XHostV] in
/-- A new block's bytes that were data memory lie in `out`'s old block. -/
theorem fresh_old {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hF : FreshOut m d p n) :
    ∀ q, InRange p n q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q := fun _ hq hs =>
  Classical.byContradiction fun h2 => fresh_not_in hF hs h2 hq

/-- **Outside what the loop writes**, `HeapP`'s `not_wrMid`: `Z`'s bytes that were data memory in the old block. -/
theorem not_wrMidP {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} (h : HeapP D m d ps i Z)
    (hZ : ∀ q, Z q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) (h1 : ¬InRange (outOf m) 24 q) (h2 : ¬InRange (ptrM m) (blkM m) q)
    (h3 : ¬InRange base size q) (h4 : ¬InRange (X D m) (xlo D) q) : ¬(WrMid D m d ps i q ∨ Z q) := by
  rintro ((h' | h' | h' | ⟨k, hk, h'⟩ | h' | h') | h')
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
  · exact h2 (hZ q h' hq)

/-- **The trees keep their bytes** under `HeapP`. -/
theorem dec_keepP {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} (h : HeapP D m d ps i Z)
    (hZ : ∀ q, Z q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q) {Y : BitVec 64 → Prop}
    (hY : ∀ a, Y a → Yt D m a) {p : BitVec 64} {c : Coord} (hc : CoordAt m.dmem Y p c)
    (htop : ∀ b < 32, Yt D m (p + BitVec.ofNat 64 b)) : CoordAt d Y p c := by
  refine CoordAt.congr h.fr (fun a ha hs => ?_) hc fun b hb => ?_
  · obtain ⟨y1, -, -, y4, y5, y6⟩ := hY a ha
    exact not_wrMidP h hZ hs y4 y5 y6 (notX y1)
  · obtain ⟨y1, -, -, y4, y5, y6⟩ := htop b hb
    exact not_wrMidP h hZ ((hc.mapped) b hb) y4 y5 y6 (notX y1)

/-- **A byte data memory at the entry keeps its value** under `HeapP`. -/
theorem keepP {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    (h : HeapP D m d ps i Z) (hZ : ∀ q, Z q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q)
    {q : BitVec 64} (hq : (m.dmem.get? q).isSome) (h1 : ¬InRange (outOf m) 24 q)
    (h2 : ¬InRange (ptrM m) (blkM m) q) (h3 : ¬InRange base size q) (h4 : ¬InRange (X D m) (xlo D) q) :
    d.get? q = m.dmem.get? q :=
  h.fr q (not_wrMidP h hZ hq h1 h2 h3 h4)

/-- A range apart from `out`'s old block (when it has one) misses it. -/
theorem oldOut {D : Nat} {m : MachineData} (hpre : Pre D m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 80) a n) :
    ∀ b < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 b) := by
  intro b hb
  unfold blkM blkAt
  split
  · intro hin
    unfold InRange at hin
    omega
  · next hc => exact not_inRange_of_apart (h hc).symm hn (hpre.vec.own hc).2.2.2.1 hb

/-- **A window byte**: data memory at the entry, outside `out`'s header and old block and the registry. -/
theorem winF {D : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64}
    (hq : InRange (X D m) (xlo D + 16) q) :
    (m.dmem.get? q).isSome ∧ ¬InRange (outOf m) 24 q ∧ ¬InRange (ptrM m) (blkM m) q ∧ ¬InRange base size q := by
  obtain ⟨hl, he⟩ := off_of_in hq
  rw [← he]
  exact ⟨hpre.wMap _ hl, not_inRange_of_apart hpre.oW.symm hpre.wNw hpre.oNw hl,
    oldOut hpre hpre.wNw (fun hc => hpre.bW hc) _ hl, not_inRange_of_apart hpre.wG hpre.wNw base_nw hl⟩

/-- `out`'s current block misses the window. -/
theorem cur_notW {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    (hpre : Pre D m) (h : HeapP D m d ps i Z) {b : Nat} (hb : b < capAt d (outOf m) * 80) :
    ¬InRange (X D m) (xlo D + 16) (ptrAt d (outOf m) + BitVec.ofNat 64 b) := fun hx => by
  obtain ⟨hs, -, h2, -⟩ := winF hpre hx
  rw [h.newB b hb h2] at hs
  exact absurd hs (by decide)

/-- A new block misses the window. -/
theorem fresh_notW {D : Nat} {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hpre : Pre D m)
    (hF : FreshOut m d p n) {b : Nat} (hb : b < n) : ¬InRange (X D m) (xlo D + 16) (p + BitVec.ofNat 64 b) :=
  fun hx => by
    obtain ⟨hs, -, h2, -⟩ := winF hpre hx
    rw [hF.2.1 b hb h2] at hs
    exact absurd hs (by decide)

omit [AllocModel] [XHostV] in
/-- A word of a range missing a frame keeps its value. -/
theorem word_miss {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {n o : Nat}
    (ho : o + 8 ≤ n) (h : ∀ b < n, ¬X (a + BitVec.ofNat 64 b)) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  hf.word fun b hb => by rw [← add_ofNat_add]; exact h _ (by omega)

/-- **Through writes in the window**, `HeapP` holds. -/
theorem HeapP.keepW {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} (hpre : Pre D m) (h : HeapP D m d ps i Z)
    (hf : SameOutside d d' (InRange (X D m) (xlo D))) (hk : Kept d d') : HeapP D m d' ps i Z := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (outOf m + BitVec.ofNat 64 o) = word d (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_miss hf ho fun b hb hx => (winF hpre (hx.mono (by omega))).2.1 (inRange_add hpre.oNw hb)
  have h0 : word d' (outOf m) = word d (outOf m) := by
    have := hw 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hp : ptrAt d' (outOf m) = ptrAt d (outOf m) := hw 8 (by decide)
  have hl : lenAt d' (outOf m) = lenAt d (outOf m) := by unfold lenAt; rw [hw 16 (by decide)]
  have hc : capAt d' (outOf m) = capAt d (outOf m) := by unfold capAt; rw [h0]
  have hlv : ∀ q, AllocModel.live d' q = AllocModel.live d q := live_eq hf fun b hb hx =>
    (winF hpre (hx.mono (by omega))).2.2.2 (inRange_add base_nw hb)
  have hle := h.vec.le
  refine ⟨h.vec.keep h0 hp hl hlv hk, hl.trans h.len, ?_, ⟨fun k hk' => ⟨(h.pads.1 k hk').1, fun hz => ?_⟩,
    h.pads.2⟩, ?_, ?_, ?_, ?_, h.ko.trans hk⟩
  · rw [hp, elems_keep hf fun b hb => notX (cur_notW hpre h (by rw [h.len] at hle; omega))]
    exact h.el
  · obtain ⟨p0, hF, hL, hv⟩ := (h.pads.1 k hk').2 hz
    refine ⟨p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, (hlv _).trans hL, fun j hj => ?_⟩
    rw [word_miss hf (n := 8 * hlen m k) (by omega) fun b hb => notX (fresh_notW hpre hF hb)]
    exact hv j hj
  · rw [hp, hc]; exact h.padB
  · rw [hp, hc]; exact h.newB
  · exact fun q a b => (hlv q).trans (h.live q a b)
  · refine (h.fr.trans hf).mono fun q hq => ?_
    rcases hq with (hq | hq) | hq
    · left
      unfold WrMid at hq ⊢
      rw [hp, hc]
      exact hq
    · exact .inr hq
    · exact .inl (.inr (.inr (.inr (.inr (.inr hq)))))

end

end

end X86.Pilot.TableBlocks
