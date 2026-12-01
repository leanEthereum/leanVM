module

public import X86.Pilot.TableBlocksStepEK

/-!
# `cpu::layout::table_blocks`: the heap through `grow_one`

`out`'s block moves from its current place `(ptrAt d, blkAt d)` (`old1`) to a new one (`GrowKit.Moved`). The entry's
data outside the entry's block lies outside `old1` (`notCur`); a padding block lies outside `out`'s header, `old1`, the
new block, the registry and the window (`padOut`). `HeapP.grow` and `Blk.grow` carry the heap and a block through.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.GrowKit

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem inR_self {a : BitVec 64} {n : Nat} (h : n ≠ 0) : InRange a n a := by
  unfold InRange
  rw [BitVec.sub_self, BitVec.toNat_zero]
  omega

omit [AllocModel] [XHostV] in
theorem cur_blk {d : DataMem} {v q : BitVec 64} (h : InRange (ptrAt d v) (capAt d v * 80) q) :
    InRange (ptrAt d v) (blkAt d v 80) q := by
  unfold blkAt
  split
  · next h0 => rw [h0] at h; unfold InRange at h; omega
  · exact h

/-- The entry's data outside its block lies outside `out`'s current block. -/
theorem notCur {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    (h : HeapP D m d ps i Z) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) (h2 : ¬InRange (ptrM m) (blkM m) q) :
    ¬InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) q := fun hc => by
  unfold blkAt at hc
  split at hc
  · unfold InRange at hc; omega
  · obtain ⟨hl, he⟩ := off_of_in hc
    have := h.newB _ hl
    rw [he] at this
    rw [this h2] at hq
    exact absurd hq (by decide)

/-- **A padding block's bytes** miss `out`'s header, its current block, a block it moves to, the registry and the
window. -/
theorem padOut {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    {p p2 : BitVec 64} {n n2 : Nat} (hpre : Pre D m) (h : HeapP D m d ps i Z) (hF : FreshOut m d p n)
    (hB : capAt d (outOf m) ≠ 0 → Apart p n (ptrAt d (outOf m)) (capAt d (outOf m) * 80))
    (hM : Moved d d' (ptrAt d (outOf m)) (blkAt d (outOf m) 80) p2 n2 8) {b : Nat} (hb : b < n) :
    (d.get? (p + BitVec.ofNat 64 b)).isSome ∧ ¬InRange (outOf m) 24 (p + BitVec.ofNat 64 b) ∧
      ¬InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) (p + BitVec.ofNat 64 b) ∧
      ¬InRange p2 n2 (p + BitVec.ofNat 64 b) ∧ ¬InRange base size (p + BitVec.ofNat 64 b) ∧
      ¬InRange (X D m) (xlo D + 16) (p + BitVec.ofNat 64 b) := by
  have hs := hF.2.2.1 b hb
  have h3 : ¬InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) (p + BitVec.ofNat 64 b) := by
    unfold blkAt
    split
    · intro hin; unfold InRange at hin; omega
    · next hc => exact not_inRange_of_apart (hB hc) hF.1 (h.vec.own hc).2.2.2.1 hb
  refine ⟨hs, fun ho => ?_, h3, hM.not_new hs h3, not_inRange_of_apart hF.2.2.2 hF.1 base_nw hb,
    fresh_notW hpre hF hb⟩
  obtain ⟨hl, he⟩ := off_of_in ho
  have e1 := hpre.oMap _ hl
  have e2 := oldOut hpre hpre.oNw (fun hc => (hpre.vec.own hc).2.2.2.2.2) _ hl
  rw [he] at e1 e2
  exact e2 (fresh_old hF _ (inRange_add hF.1 hb) e1)

/-- **The heap through `grow_one`.** -/
theorem HeapP.grow {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} {Wg : BitVec 64 → Prop} (hpre : Pre D m) (h : HeapP D m d ps i Z)
    (hV : VecAt d' (outOf m) 80) (hln : lenAt d' (outOf m) = lenAt d (outOf m))
    (hel : elems d' (ptrAt d' (outOf m)) 10 (lenAt d (outOf m)) = elems d (ptrAt d (outOf m)) 10 (lenAt d (outOf m)))
    (hM : Moved d d' (ptrAt d (outOf m)) (blkAt d (outOf m) 80) (ptrAt d' (outOf m)) (capAt d' (outOf m) * 80) 8)
    (hF : SameOutside d d' (fun q => InRange (outOf m) 16 q ∨ InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) q ∨
      InRange (ptrAt d' (outOf m)) (capAt d' (outOf m) * 80) q ∨ InRange base size q ∨ Wg q))
    (hW : ∀ q, Wg q → InRange (X D m) (xlo D) q)
    (hko : KeptOut d d' (InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80))) (hc2 : 0 < capAt d' (outOf m)) :
    HeapP D m d' ps i Z := by
  have hpos : 0 < capAt d' (outOf m) * 80 := by omega
  have hR := Realloc.of_moved hM
  have pO : ∀ k < i, hlen m k ≠ 0 → ∀ b < 8 * hlen m k, _ := fun k hk hz b hb =>
    padOut hpre h ((h.pads.1 k hk).2 hz).2.1 (h.padB k hk hz) hM hb
  refine ⟨hV, hln.trans h.len, by rw [h.len] at hel; rw [hel]; exact h.el,
    ⟨fun k hk => ⟨(h.pads.1 k hk).1, fun hz => ?_⟩, h.pads.2⟩, fun k hk hz _ => ?_, fun b hb hb' => ?_,
    fun q a b => ?_, fun q hq => ?_, fun q a b => ?_⟩
  · obtain ⟨p0, hFk, hL, hv⟩ := (h.pads.1 k hk).2 hz
    have hpk : 0 < 8 * hlen m k := by omega
    obtain ⟨s1, -, s3, s4, -, -⟩ := pO k hk hz 0 hpk
    rw [add_ofNat_zero] at s1 s3 s4
    refine ⟨p0, ⟨hFk.1, hFk.2.1, fun b hb => hko _ (pO k hk hz b hb).2.2.1 (pO k hk hz b hb).1, hFk.2.2.2⟩,
      (hR.2.2 _ (fun hn h' => s3 (by rw [h']; exact inR_self hn))
        fun h' => s4 (by rw [h']; exact inR_self (by omega))).trans hL,
      fun j hj => ?_⟩
    rw [word_miss hF (n := 8 * hlen m k) (by omega) fun b hb hy => ?_]
    · exact hv j hj
    obtain ⟨-, o2, o3, o4, o5, o6⟩ := pO k hk hz b hb
    rcases hy with hy | hy | hy | hy | hy
    · exact o2 (hy.mono (by omega))
    · exact o3 hy
    · exact o4 hy
    · exact o5 hy
    · exact o6 ((hW _ hy).mono (by omega))
  · obtain ⟨-, hFk, -, -⟩ := (h.pads.1 k hk).2 hz
    exact (moved_apart hM hFk.2.2.1 hpos (by omega) fun b hb => (pO k hk hz b hb).2.2.1).symm
  · by_cases hc : InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) (ptrAt d' (outOf m) + BitVec.ofNat 64 b)
    · obtain ⟨hl, he⟩ := off_of_in hc
      have hl' : (ptrAt d' (outOf m) + BitVec.ofNat 64 b - ptrAt d (outOf m)).toNat < capAt d (outOf m) * 80 := by
        unfold blkAt at hl; split at hl <;> omega
      have := h.newB _ hl'
      rw [he] at this
      exact this hb'
    · rcases hm' : m.dmem.get? (ptrAt d' (outOf m) + BitVec.ofNat 64 b) with _ | x
      · rfl
      · have h1 := h.ko _ hb' (by rw [hm']; rfl)
        rw [hM.2.2.2.2.2.2.1 b hb hc] at h1
        exact absurd h1 (by decide)
  · have hs := h.ko q b a
    have hn1 := notCur h a b
    have hn2 := hM.not_new hs hn1
    exact (hR.2.2 q (fun hn h' => hn1 (by rw [h']; exact inR_self hn))
      fun h' => hn2 (by rw [h']; exact inR_self (by omega))).trans (h.live q a b)
  · have hw' : ∀ {q}, WrMid D m d ps i q → ¬InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) q →
        WrMid D m d' ps i q := fun hq hn => by
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact absurd (cur_blk hq) hn
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr (.inl hq))))
      · exact .inr (.inr (.inr (.inr (.inr hq))))
    by_cases hc : InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) q
    · have h1 : ¬InRange (ptrM m) (blkM m) q := fun h' => hq (.inl (.inr (.inl h')))
      have h2 : ¬InRange (ptrAt d' (outOf m)) (capAt d' (outOf m) * 80) q := fun h' => hq (.inl (.inr (.inr (.inl h'))))
      obtain ⟨hl, he⟩ := off_of_in hc
      have e1 := hM.2.2.2.2.2.2.2.1 _ hl (by rw [he]; exact h2)
      rw [he] at e1
      rw [e1]
      rcases hm' : m.dmem.get? q with _ | x
      · rfl
      · exact absurd hc (notCur h (by rw [hm']; rfl) h1)
    · rw [hF q fun hy => ?_]
      · exact h.fr q fun hy => hq (hy.elim (fun h' => .inl (hw' h' hc)) .inr)
      rcases hy with hy | hy | hy | hy | hy
      · exact hq (.inl (.inl (hy.mono (by omega))))
      · exact hc hy
      · exact hq (.inl (.inr (.inr (.inl hy))))
      · exact hq (.inl (.inr (.inr (.inr (.inr (.inl hy))))))
      · exact hq (.inl (.inr (.inr (.inr (.inr (.inr (hW _ hy)))))))
  · exact hko q (notCur h b a) (h.ko q a b)

/-- **A padding block through `grow_one`.** -/
theorem Blk.grow {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} {Wg : BitVec 64 → Prop} {p : BitVec 64} (hpre : Pre D m) (h : HeapP D m d ps i Z)
    (hB : Blk D m ps i d p) (hj : Done m d i p (hlen m i)) (hz : hlen m i ≠ 0)
    (hM : Moved d d' (ptrAt d (outOf m)) (blkAt d (outOf m) 80) (ptrAt d' (outOf m)) (capAt d' (outOf m) * 80) 8)
    (hF : SameOutside d d' (fun q => InRange (outOf m) 16 q ∨ InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80) q ∨
      InRange (ptrAt d' (outOf m)) (capAt d' (outOf m) * 80) q ∨ InRange base size q ∨ Wg q))
    (hW : ∀ q, Wg q → InRange (X D m) (xlo D) q)
    (hko : KeptOut d d' (InRange (ptrAt d (outOf m)) (blkAt d (outOf m) 80))) (hc2 : 0 < capAt d' (outOf m)) :
    Blk D m ps i d' p ∧ Done m d' i p (hlen m i) := by
  have hpos : 0 < capAt d' (outOf m) * 80 := by omega
  have hR := Realloc.of_moved hM
  have pO : ∀ b < 8 * hlen m i, _ := fun b hb => padOut hpre h hB.pF hB.pB hM hb
  have hpk : 0 < 8 * hlen m i := by omega
  obtain ⟨s1, -, s3, s4, -, -⟩ := pO 0 hpk
  rw [add_ofNat_zero] at s1 s3 s4
  refine ⟨⟨hB.p0, ⟨hB.pF.1, hB.pF.2.1, fun b hb' => hko _ (pO b hb').2.2.1 (pO b hb').1, hB.pF.2.2.2⟩,
    (hR.2.2 _ (fun hn h' => s3 (by rw [h']; exact inR_self hn))
      fun h' => s4 (by rw [h']; exact inR_self (by omega))).trans hB.pL, hB.pA,
    fun _ => (moved_apart hM hB.pF.2.2.1 hpos hpk fun b hb' => (pO b hb').2.2.1).symm, hB.pX⟩, fun j hj' => ?_⟩
  rw [word_miss hF (n := 8 * hlen m i) (by omega) fun b hb' hy => ?_]
  · exact hj j hj'
  obtain ⟨-, o2, o3, o4, o5, o6⟩ := pO b hb'
  rcases hy with hy | hy | hy | hy | hy
  · exact o2 (hy.mono (by omega))
  · exact o3 hy
  · exact o4 hy
  · exact o5 hy
  · exact o6 ((hW _ hy).mono (by omega))

end

end X86.Pilot.TableBlocks
