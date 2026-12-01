module

public import X86.Pilot.TableBlocksStepMK
public import X86.Pilot.TableBlocksStepCP

/-!
# `cpu::layout::table_blocks`: the push

The store writes `out`'s length and the slot after its elements (`slot`), inside `out`'s current block; a padding block
misses both (`yOut`). `HeapP.push` gives the heap after `i + 1` flushes, flush `i`'s padding now among the paddings.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

/-- The slot after the first `n` blocks. -/
def slot (d : DataMem) (v : BitVec 64) (n : Nat) : BitVec 64 := ptrAt d v + BitVec.ofNat 64 (80 * n)

/-- The words of an element, one by one. -/
theorem elem_of {d : DataMem} {p : BitVec 64} {w n : Nat} {l : List (BitVec 64)} (hl : l.length = w)
    (h : ∀ j (hj : j < w), word d (p + BitVec.ofNat 64 (8 * (w * n + j))) = l[j]'(by omega)) : elem d p w n = l := by
  apply List.ext_getElem (by simp [elem, hl])
  intro j h1 h2
  simp only [elem, List.getElem_map, List.getElem_range]
  exact h j (by simp [elem] at h1; omega)

variable [AllocModel] [XHostV]

/-- **A padding block misses the push's writes.** -/
theorem yOut {D : Nat} {m : MachineData} {d : DataMem} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    (hpre : Pre D m) (h : HeapP D m d ps i Z) (hc : capAt d (outOf m) ≠ 0) {a : BitVec 64} {n : Nat}
    (hF : FreshOut m d a n) (hB : Apart a n (ptrAt d (outOf m)) (capAt d (outOf m) * 80)) {b : Nat} (hb : b < n)
    (hn : lenM m + i < capAt d (outOf m)) :
    ¬(InRange (outOf m + BitVec.ofNat 64 16) 8 (a + BitVec.ofNat 64 b) ∨
      InRange (slot d (outOf m) (lenM m + i)) 80 (a + BitVec.ofNat 64 b) ∨
      InRange (X D m) (xlo D) (a + BitVec.ofNat 64 b)) := by
  obtain ⟨-, -, -, o4, -, -⟩ := h.vec.own hc
  have o4' := o4
  unfold NoWrap at o4'
  rintro (hy | hy | hy)
  · have ho : InRange (outOf m) 24 (a + BitVec.ofNat 64 b) := by
      have := hpre.oNw
      unfold NoWrap at this
      refine inRange_part hpre.oNw (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hy
    obtain ⟨hl, he⟩ := off_of_in ho
    have e1 := hpre.oMap _ hl
    have e2 := oldOut hpre hpre.oNw (fun hc => (hpre.vec.own hc).2.2.2.2.2) _ hl
    rw [he] at e1 e2
    exact e2 (fresh_old hF _ (inRange_add hF.1 hb) e1)
  · have es : (slot d (outOf m) (lenM m + i)).toNat = (ptrAt d (outOf m)).toNat + 80 * (lenM m + i) := by
      unfold slot; rw [toNat_add_ofNat _ _ (by omega)]
    refine not_inRange_of_apart hB hF.1 o4 hb (inRange_part o4 (by unfold NoWrap; omega) (by omega) (by omega) hy)
  · exact notX (fresh_notW hpre hF hb) hy

/-- **The push**: the heap after `i + 1` flushes. -/
theorem HeapP.push {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat} (hpre : Pre D m)
    (h : HeapP D m d ps i (InRange (ps i) (8 * hlen m i))) (hn : lenM m + i < capAt d (outOf m))
    (he0 : hlen m i = 0 → ps i = 8) (hblk : hlen m i ≠ 0 → Blk D m ps i d (ps i))
    (hdone : Done m d i (ps i) (hlen m i))
    (hf : SameOutside d d' (fun q => InRange (outOf m + BitVec.ofNat 64 16) 8 q ∨
      InRange (slot d (outOf m) (lenM m + i)) 80 q ∨ InRange (X D m) (xlo D) q)) (hk : Kept d d')
    (hl16 : word d' (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenM m + i + 1))
    (hel : elem d' (ptrAt d (outOf m)) 10 (lenM m + i) = blockW m i (ps i)) :
    HeapP D m d' ps (i + 1) (fun _ => False) := by
  have hc : capAt d (outOf m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.vec.own hc
  have o4' := o4
  have oN := hpre.oNw
  have hcO := h.vec.capOk
  unfold NoWrap at o4' oN
  have hcur : ∀ b < capAt d (outOf m) * 80, ¬InRange (outOf m + BitVec.ofNat 64 16) 8 (ptrAt d (outOf m) +
      BitVec.ofNat 64 b) ∧ ¬InRange base size (ptrAt d (outOf m) + BitVec.ofNat 64 b) ∧
      ¬InRange (X D m) (xlo D) (ptrAt d (outOf m) + BitVec.ofNat 64 b) := fun b hb =>
    ⟨fun hy => not_inRange_of_apart o6 o4 hpre.oNw hb (inRange_part hpre.oNw
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hy),
      not_inRange_of_apart o5 o4 base_nw hb, notX (cur_notW hpre h hb)⟩
  have es : (slot d (outOf m) (lenM m + i)).toNat = (ptrAt d (outOf m)).toNat + 80 * (lenM m + i) := by
    unfold slot; rw [toNat_add_ofNat _ _ (by omega)]
  have hsl : ∀ q, InRange (slot d (outOf m) (lenM m + i)) 80 q →
      InRange (ptrAt d (outOf m)) (capAt d (outOf m) * 80) q := fun q hy =>
    inRange_part o4 (by unfold NoWrap; omega) (by omega) (by omega) hy
  have hY1 : ∀ q, (InRange (outOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (slot d (outOf m) (lenM m + i)) 80 q ∨
      InRange (X D m) (xlo D) q) → ¬InRange base size q ∧ (InRange (outOf m) 24 q ∨
        InRange (ptrAt d (outOf m)) (capAt d (outOf m) * 80) q ∨ InRange (X D m) (xlo D) q) := by
    rintro q (hy | hy | hy)
    · have e16 : (outOf m + BitVec.ofNat 64 16).toNat = (outOf m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
      have ho : InRange (outOf m) 24 q := inRange_part hpre.oNw (by unfold NoWrap; omega) (by omega) (by omega) hy
      obtain ⟨hl, he⟩ := off_of_in ho
      exact ⟨by rw [← he]; exact not_inRange_of_apart hpre.oG hpre.oNw base_nw hl, .inl ho⟩
    · obtain ⟨hl, he⟩ := off_of_in (hsl q hy)
      exact ⟨by rw [← he]; exact (hcur _ hl).2.1, .inr (.inl (hsl q hy))⟩
    · exact ⟨(winF hpre (hy.mono (by omega))).2.2.2, .inr (.inr hy)⟩
  have hlv : ∀ q, AllocModel.live d' q = AllocModel.live d q := live_eq hf fun b hb hy =>
    (hY1 _ hy).1 (inRange_add base_nw hb)
  have hw : ∀ o, o + 8 ≤ 16 → word d' (outOf m + BitVec.ofNat 64 o) = word d (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_miss hf (n := 16) ho fun b hb hy => by
      rcases hy with hy | hy | hy
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hy
        omega
      · exact not_inRange_of_apart o6.symm hpre.oNw o4 (by omega) (hsl _ hy)
      · exact (winF hpre (hy.mono (by omega))).2.1 (inRange_add hpre.oNw (by omega))
  have h0 : word d' (outOf m) = word d (outOf m) := by
    have := hw 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hp' : ptrAt d' (outOf m) = ptrAt d (outOf m) := hw 8 (by decide)
  have hc' : capAt d' (outOf m) = capAt d (outOf m) := by unfold capAt; rw [h0]
  have hl' : lenAt d' (outOf m) = lenM m + i + 1 := by
    unfold lenAt
    rw [hl16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hkeepB : ∀ {a : BitVec 64} {n : Nat}, FreshOut m d a n →
      Apart a n (ptrAt d (outOf m)) (capAt d (outOf m) * 80) → ∀ o, o + 8 ≤ n →
      word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := fun hF hB o ho =>
    word_miss hf ho fun b hb => yOut hpre h hc hF hB hb hn
  refine ⟨⟨by rw [hl', hc']; omega, by rw [hc']; exact hcO, fun hc0 => ?_⟩, by rw [hl']; omega, ?_,
    ⟨fun k hk' => ?_, fun k hk1 k' hk' hne hz hz' => ?_⟩, fun k hk1 hz _ => ?_, by rw [hp', hc']; exact h.newB,
    fun q a b => (hlv q).trans (h.live q a b), (h.fr.trans hf).mono fun q hq => .inl ?_, h.ko.trans hk⟩
  · rw [hc'] at hc0 ⊢
    rw [hp']
    exact ⟨o1, (hlv _).trans o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hp', show lenM m + (i + 1) = lenM m + i + 1 by omega, elems_push' hf fun b hb hy => ?_, hel, h.el,
      List.range_succ, List.map_append, List.append_assoc]
    · rfl
    have hb' : b < capAt d (outOf m) * 80 := by omega
    rcases hy with hy | hy | hy
    · exact (hcur b hb').1 hy
    · rw [inRange_iff (by omega), es, toNat_add_ofNat _ _ (by omega)] at hy
      omega
    · exact (hcur b hb').2.2 hy
  · rcases Nat.lt_or_ge k i with hki | hki
    · refine ⟨(h.pads.1 k hki).1, fun hz => ?_⟩
      obtain ⟨p0, hF, hL, hv⟩ := (h.pads.1 k hki).2 hz
      exact ⟨p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, (hlv _).trans hL, fun j hj => by
        rw [hkeepB hF (h.padB k hki hz hc) _ (by omega)]; exact hv j hj⟩
    · have hki' : k = i := by omega
      subst hki'
      refine ⟨he0, fun hz => ?_⟩
      have B := hblk hz
      exact ⟨B.p0, ⟨B.pF.1, B.pF.2.1, B.pF.2.2.1.of_kept hk, B.pF.2.2.2⟩, (hlv _).trans B.pL, fun j hj => by
        rw [hkeepB B.pF (B.pB hc) _ (by omega)]; exact hdone j hj⟩
  · rcases Nat.lt_or_ge k i with hki | hki <;> rcases Nat.lt_or_ge k' i with hki' | hki'
    · exact h.pads.2 k hki k' hki' hne hz hz'
    · rw [show k' = i by omega]
      exact ((hblk (by rw [show k' = i by omega] at hz'; exact hz')).pA k hki hz).symm
    · rw [show k = i by omega]
      exact (hblk (by rw [show k = i by omega] at hz; exact hz)).pA k' hki' hz'
    · omega
  · rw [hp', hc']
    rcases Nat.lt_or_ge k i with hki | hki
    · exact h.padB k hki hz hc
    · rw [show k = i by omega] at hz ⊢
      exact (hblk hz).pB hc
  · have hw' : WrMid D m d ps i q → WrMid D m d' ps (i + 1) q := fun hq => by
      unfold WrMid at hq ⊢
      rw [hp', hc']
      rcases hq with hq | hq | hq | ⟨k, hk, hq⟩ | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl ⟨k, by omega, hq⟩)))
      · exact .inr (.inr (.inr (.inr (.inl hq))))
      · exact .inr (.inr (.inr (.inr (.inr hq))))
    rcases hq with (hq | hq) | hq
    · exact hw' hq
    · exact .inr (.inr (.inr (.inl ⟨i, by omega, hq⟩)))
    · rcases (hY1 q hq).2 with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inl (by rw [hp', hc']; exact hq)))
      · exact .inr (.inr (.inr (.inr (.inr hq))))

end

end X86.Pilot.TableBlocks
