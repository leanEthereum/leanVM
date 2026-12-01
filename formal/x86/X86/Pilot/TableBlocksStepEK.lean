module

public import X86.Pilot.TableBlocksStepPts

/-!
# `cpu::layout::table_blocks`: writes in the window or a padding block, and renamed paddings

A write set `Y` missing `out`'s header, the registry, `out`'s block and the first `i` paddings, inside `WrMid` or `Z`,
keeps `HeapP` (`HeapP.keepG`) and a block (`Blk.keepG`). Paddings changed only from `i` on change nothing
(`HeapP.ps_congr`, `Blk.ps_congr`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`out`'s header through writes missing it and the registry.** -/
theorem hdr_keepG {D : Nat} {m : MachineData} {d d' : DataMem} {Y : BitVec 64 → Prop} (hpre : Pre D m)
    (hf : SameOutside d d' Y) (h1 : ∀ q, Y q → ¬InRange (outOf m) 24 q) (h2 : ∀ q, Y q → ¬InRange base size q) :
    capAt d' (outOf m) = capAt d (outOf m) ∧ ptrAt d' (outOf m) = ptrAt d (outOf m) ∧
      lenAt d' (outOf m) = lenAt d (outOf m) ∧ ∀ q, live d' q = live d q := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (outOf m + BitVec.ofNat 64 o) = word d (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_miss hf ho fun b hb hy => h1 _ hy (inRange_add hpre.oNw hb)
  have h0 : word d' (outOf m) = word d (outOf m) := by
    have := hw 0 (by decide)
    rwa [add_ofNat_zero] at this
  exact ⟨by unfold capAt; rw [h0], hw 8 (by decide), by unfold lenAt; rw [hw 16 (by decide)],
    live_eq hf fun b hb hy => h2 _ hy (inRange_add base_nw hb)⟩

/-- **Through writes `Y`**, `HeapP` holds. -/
theorem HeapP.keepG {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i : Nat}
    {Z Y : BitVec 64 → Prop} (hpre : Pre D m) (h : HeapP D m d ps i Z) (hf : SameOutside d d' Y) (hk : Kept d d')
    (h1 : ∀ q, Y q → ¬InRange (outOf m) 24 q) (h2 : ∀ q, Y q → ¬InRange base size q)
    (h3 : ∀ b < capAt d (outOf m) * 80, ¬Y (ptrAt d (outOf m) + BitVec.ofNat 64 b))
    (h4 : ∀ k < i, hlen m k ≠ 0 → ∀ b < 8 * hlen m k, ¬Y (ps k + BitVec.ofNat 64 b))
    (h5 : ∀ q, Y q → WrMid D m d ps i q ∨ Z q) : HeapP D m d' ps i Z := by
  obtain ⟨hc, hp, hl, hlv⟩ := hdr_keepG hpre hf h1 h2
  have h0 : word d' (outOf m) = word d (outOf m) := by
    have := (word_miss hf (a := outOf m) (n := 24) (o := 0) (by decide)
      fun b hb hy => h1 _ hy (inRange_add hpre.oNw hb))
    rwa [add_ofNat_zero] at this
  have hle := h.vec.le
  refine ⟨h.vec.keep h0 hp hl hlv hk, hl.trans h.len, ?_, ⟨fun k hk' => ⟨(h.pads.1 k hk').1, fun hz => ?_⟩,
    h.pads.2⟩, ?_, ?_, ?_, ?_, h.ko.trans hk⟩
  · rw [hp, elems_keep hf fun b hb => h3 b (by rw [h.len] at hle; omega)]
    exact h.el
  · obtain ⟨p0, hF, hL, hv⟩ := (h.pads.1 k hk').2 hz
    refine ⟨p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, (hlv _).trans hL, fun j hj => ?_⟩
    rw [word_miss hf (n := 8 * hlen m k) (by omega) fun b hb => h4 k hk' hz b hb]
    exact hv j hj
  · rw [hp, hc]; exact h.padB
  · rw [hp, hc]; exact h.newB
  · exact fun q a b => (hlv q).trans (h.live q a b)
  · refine (h.fr.trans hf).mono fun q hq => ?_
    have hw : WrMid D m d ps i q → WrMid D m d' ps i q := fun hq => by unfold WrMid at hq ⊢; rw [hp, hc]; exact hq
    rcases hq with (hq | hq) | hq
    · exact .inl (hw hq)
    · exact .inr hq
    · exact (h5 q hq).elim (fun h => .inl (hw h)) .inr

/-- **The block through writes `Y`** missing `out`'s header and the registry. -/
theorem Blk.keepG {D : Nat} {m : MachineData} {ps : Nat → BitVec 64} {i : Nat} {d d' : DataMem} {p : BitVec 64}
    {Y : BitVec 64 → Prop} (hpre : Pre D m) (h : Blk D m ps i d p) (hf : SameOutside d d' Y) (hk : Kept d d')
    (h1 : ∀ q, Y q → ¬InRange (outOf m) 24 q) (h2 : ∀ q, Y q → ¬InRange base size q) : Blk D m ps i d' p := by
  obtain ⟨hc, hp, -, hl⟩ := hdr_keepG hpre hf h1 h2
  exact ⟨h.p0, ⟨h.pF.1, h.pF.2.1, h.pF.2.2.1.of_kept hk, h.pF.2.2.2⟩, (hl p).trans h.pL, h.pA,
    by rw [hc, hp]; exact h.pB, h.pX⟩

/-- **Paddings renamed from `i` on.** -/
theorem HeapP.ps_congr {D : Nat} {m : MachineData} {d : DataMem} {ps ps' : Nat → BitVec 64} {i : Nat}
    {Z : BitVec 64 → Prop} (h : HeapP D m d ps i Z) (he : ∀ k < i, ps' k = ps k) : HeapP D m d ps' i Z := by
  have hin : ∀ q, InPads m ps' i q ↔ InPads m ps i q := fun q =>
    ⟨fun ⟨k, hk, hq⟩ => ⟨k, hk, by rw [← he k hk]; exact hq⟩, fun ⟨k, hk, hq⟩ => ⟨k, hk, by rw [he k hk]; exact hq⟩⟩
  have hwr : ∀ q, WrMid D m d ps' i q ↔ WrMid D m d ps i q := fun q => by unfold WrMid; rw [hin]
  refine ⟨h.vec, h.len, ?_, ⟨fun k hk => by rw [he k hk]; exact h.pads.1 k hk, fun k hk k' hk' hne hz hz' => by
    rw [he k hk, he k' hk']; exact h.pads.2 k hk k' hk' hne hz hz'⟩, fun k hk => by rw [he k hk]; exact h.padB k hk,
    h.newB, h.live,
    h.fr.mono fun q hq => hq.elim (fun h => .inl ((hwr q).mpr h)) .inr, h.ko⟩
  rw [h.el]
  congr 1
  exact List.map_congr_left fun k hk => by rw [he k (List.mem_range.mp hk)]

omit [XHostV] in
theorem Blk.ps_congr {D : Nat} {m : MachineData} {ps ps' : Nat → BitVec 64} {i : Nat} {d : DataMem} {p : BitVec 64}
    (h : Blk D m ps i d p) (he : ∀ k < i, ps' k = ps k) : Blk D m ps' i d p :=
  ⟨h.p0, h.pF, h.pL, fun k hk => by rw [he k hk]; exact h.pA k hk, h.pB, h.pX⟩

end

end X86.Pilot.TableBlocks
