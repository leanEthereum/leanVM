module

public import X86.Pilot.TableBlocksStepEK
public import X86.Pilot.TableBlocksStepCP

/-!
# `cpu::layout::table_blocks`: through `__rust_alloc`

A fresh block misses data memory (`fresh_not`, `fresh_apart'`); the heap through an allocation of `p` gains `p` in its
frame (`HeapP.alloc`); `__rust_alloc`'s precondition at the call (`allocPre`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
theorem fresh_not {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hq : (d.get? q).isSome) :
    ¬InRange p n q := fun h => by
  obtain ⟨hl, he⟩ := off_of_in h
  have := hF.2.1 _ hl
  rw [he] at this
  rw [this] at hq
  exact absurd hq (by decide)

omit [XHostV] in
theorem fresh_apart' {d d' : DataMem} {p a : BitVec 64} {n k : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hm : Mapped d a k) (hk : 0 < k) : Apart p n a k :=
  LeafCoord.apart_of_notIn hn hk hF.1 fun b hb hin => by
    obtain ⟨hl, he⟩ := off_of_in hin
    have h1 := hm _ hl
    rw [he, hF.2.1 b hb] at h1
    exact absurd h1 (by decide)

omit [XHostV] in
/-- A fresh block's address is no address of a data byte. -/
theorem fresh_ne {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hq : (d.get? q).isSome) : q ≠ p := fun h => by
  have := hF.2.1 0 hn
  rw [add_ofNat_zero, ← h] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- **`out`'s header through an allocation.** -/
theorem hdr_alloc {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} {p : BitVec 64} {n : Nat} (hpre : Pre D m) (h : HeapP D m d ps i Z) (hF : Fresh d d' p n)
    (hf : SameOutside d d' (fun q => InRange p n q ∨ InRange base size q ∨ InRange (X D m) (xlo D) q)) :
    capAt d' (outOf m) = capAt d (outOf m) ∧ ptrAt d' (outOf m) = ptrAt d (outOf m) ∧
      lenAt d' (outOf m) = lenAt d (outOf m) := by
  have oM : Mapped d (outOf m) 24 :=
    fun b hb => h.ko _ (oldOut hpre hpre.oNw (fun hc => (hpre.vec.own hc).2.2.2.2.2) b hb) (hpre.oMap b hb)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (outOf m + BitVec.ofNat 64 o) = word d (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_miss hf ho fun b hb hy => by
      rcases hy with hy | hy | hy
      · exact fresh_not hF (oM b hb) hy
      · exact not_inRange_of_apart hpre.oG hpre.oNw base_nw hb hy
      · exact (winF hpre (hy.mono (by omega))).2.1 (inRange_add hpre.oNw hb)
  have h0 : word d' (outOf m) = word d (outOf m) := by
    have := hw 0 (by decide)
    rwa [add_ofNat_zero] at this
  exact ⟨by unfold capAt; rw [h0], hw 8 (by decide), by unfold lenAt; rw [hw 16 (by decide)]⟩

/-- **The heap through an allocation** of `p` (`n` bytes, fresh, added), the rest written in the registry and the
window. -/
theorem HeapP.alloc {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} {p : BitVec 64} {n : Nat} (hpre : Pre D m) (h : HeapP D m d ps i Z) (hF : Fresh d d' p n)
    (hn : 0 < n) (hadd : Adds d d' p n)
    (hf : SameOutside d d' (fun q => InRange p n q ∨ InRange base size q ∨ InRange (X D m) (xlo D) q))
    (hk : Kept d d') : HeapP D m d' ps i (fun q => Z q ∨ InRange p n q) := by
  obtain ⟨hc, hp, hl⟩ := hdr_alloc hpre h hF hf
  have hle := h.vec.le
  have hcur : ∀ b < capAt d (outOf m) * 80, ¬(InRange p n (ptrAt d (outOf m) + BitVec.ofNat 64 b) ∨
      InRange base size (ptrAt d (outOf m) + BitVec.ofNat 64 b) ∨
      InRange (X D m) (xlo D) (ptrAt d (outOf m) + BitVec.ofNat 64 b)) := by
    intro b hb hy
    have hc0 : capAt d (outOf m) ≠ 0 := by intro h0; rw [h0] at hb; omega
    obtain ⟨-, -, o3, o4, o5, -⟩ := h.vec.own hc0
    rcases hy with hy | hy | hy
    · exact fresh_not hF (o3 b hb) hy
    · exact not_inRange_of_apart o5 o4 base_nw hb hy
    · exact notX (cur_notW hpre h hb) hy
  refine ⟨⟨by rw [hl, hc]; exact hle, by rw [hc]; exact h.vec.capOk, fun hc0 => ?_⟩, hl.trans h.len, ?_,
    ⟨fun k hk' => ⟨(h.pads.1 k hk').1, fun hz => ?_⟩, h.pads.2⟩, ?_, ?_, fun q a b => ?_, ?_, h.ko.trans hk⟩
  · rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.vec.own hc0
    have hpos : 0 < capAt d (outOf m) * 80 := by omega
    have hne : ptrAt d (outOf m) ≠ p := fresh_ne hF hn (by have := o3 0 hpos; rwa [add_ofNat_zero] at this)
    exact ⟨o1, (hadd.2 _ hne).trans o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hp, elems_keep hf fun b hb => hcur b (by rw [h.len] at hle; omega)]
    exact h.el
  · obtain ⟨p0, hF', hL, hv⟩ := (h.pads.1 k hk').2 hz
    have hpos : 0 < 8 * hlen m k := by omega
    have hne : ps k ≠ p := fresh_ne hF hn (by have := hF'.2.2.1 0 hpos; rwa [add_ofNat_zero] at this)
    refine ⟨p0, ⟨hF'.1, hF'.2.1, hF'.2.2.1.of_kept hk, hF'.2.2.2⟩, (hadd.2 _ hne).trans hL, fun j hj => ?_⟩
    rw [word_miss hf (n := 8 * hlen m k) (by omega) fun b hb hy => ?_]
    · exact hv j hj
    rcases hy with hy | hy | hy
    · exact fresh_not hF (hF'.2.2.1 b hb) hy
    · exact not_inRange_of_apart hF'.2.2.2 hF'.1 base_nw hb hy
    · exact notX (fresh_notW hpre hF' hb) hy
  · rw [hp, hc]; exact h.padB
  · rw [hp, hc]; exact h.newB
  · have hs := h.ko q b a
    exact (hadd.2 q (fresh_ne hF hn hs)).trans (h.live q a b)
  · refine (h.fr.trans hf).mono fun q hq => ?_
    have hw' : WrMid D m d ps i q → WrMid D m d' ps i q := fun hq => by unfold WrMid at hq ⊢; rw [hp, hc]; exact hq
    rcases hq with (hq | hq) | hq | hq | hq
    · exact .inl (hw' hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr hq)))))

/-- `__rust_alloc`'s window at the call (RSP at `G + 8`) lies in the window. -/
theorem allocW {D : Nat} {m d : MachineData} (hpre : Pre D m) (hrsp : rspOf d = G m + BitVec.ofNat 64 8) :
    stack + 32 ≤ (rspOf d).toNat ∧ (RustAlloc.W d).toNat = (rspOf m).toNat - (stack + 240) := by
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  have hr : (rspOf d).toNat = (rspOf m).toNat - 208 := by rw [hrsp, toNat_add_ofNat _ _ (by omega), gg]; omega
  have hs : stack + 32 ≤ (rspOf d).toNat := by rw [hr]; unfold xlo at glo; omega
  refine ⟨hs, ?_⟩
  unfold RustAlloc.W
  rw [toNat_below hs, hr]
  unfold xlo at glo
  omega

/-- **`__rust_alloc`'s precondition** at the call, RSP at `G + 8`, align 8. -/
theorem allocPre {D : Nat} {m d : MachineData} (hpre : Pre D m) (hfr : Frame m d)
    (hrsp : rspOf d = G m + BitVec.ofNat 64 8) (hsi : (reg d .rsi).toNat = 8) : RustAlloc.Pre d := by
  obtain ⟨hs, hW⟩ := allocW hpre hrsp
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have wN := hpre.wNw
  unfold NoWrap at wN
  have wM : Mapped d.dmem (X D m) (xlo D + 16) :=
    CallFrameOut.kept_of hfr hpre.wMap (oldOut hpre hpre.wNw fun hc => hpre.bW hc)
  have h1 : (X D m).toNat ≤ (RustAlloc.W d).toNat := by rw [hW, gx]; unfold xlo; omega
  have h2 : (RustAlloc.W d).toNat + (stack + 40) ≤ (X D m).toNat + (xlo D + 16) := by
    rw [hW, gx]; unfold xlo at glo ⊢; omega
  obtain ⟨m1, n1⟩ := part_ok wM hpre.wNw (Kept.refl _) h1 h2
  exact ⟨by unfold RustAlloc.alignOf; rw [hsi]; decide, hs, m1, n1, (apart_sub hpre.wG.symm h1 h2).symm,
    hfr.df.trans hpre.df⟩

end

end X86.Pilot.TableBlocks
