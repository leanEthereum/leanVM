module

public import X86.Pilot.ADGrind4
public import X86.Pilot.ADWalks
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym

/-!
# `aggregate_deferred_claims`: vectors born at a point

A block whose bytes were not data memory is apart from every range that was (`apart_fresh`); the ranges `Heap` holds
apart are data memory at a cut (`fix_map`); so a vector with a fresh block joins `Heap`'s headers (`heap_snoc`), a fresh
block its extra blocks (`heap_ex`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel

@[expose] public section

/-- **A block whose bytes were not data memory is apart from a range that was.** -/
theorem apart_fresh {d : DataMem} {p a : BitVec 64} {n na : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hm : Mapped d a na) (hn : 0 < n) (hna : 0 < na) : Apart p n a na :=
  apart_of_out hp hn hna fun i hi h => by
    have e : a + BitVec.ofNat 64 i = p + BitVec.ofNat 64 ((a + BitVec.ofNat 64 i) - p).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]
    have := hm i hi
    rw [e, hf _ h] at this
    exact absurd this (by decide)

/-- An element inserted into a separated list, apart from the others. -/
theorem sep_insert {l1 l2 : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (h : ADCallees.Sep (l1 ++ l2))
    (hx : ∀ y ∈ l1 ++ l2, x.2 ≠ 0 → y.2 ≠ 0 → Apart x.1 x.2 y.1 y.2) : ADCallees.Sep (l1 ++ x :: l2) := by
  unfold ADCallees.Sep at h ⊢
  rw [List.pairwise_append] at h ⊢
  obtain ⟨h1, h2, h12⟩ := h
  refine ⟨h1, List.pairwise_cons.mpr ⟨fun y hy => hx y (List.mem_append_right _ hy), h2⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact fun ha0 hb0 => Or.symm (hx a (List.mem_append_left _ ha) hb0 ha0)
  · exact h12 a ha b hb

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A range data memory at the entry and apart from `sums`' block, at a cut. -/
theorem kept_map (hpre : Pre K Kc m) {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    {a : BitVec 64} {n : Nat} (hM : Mapped m.dmem a n) (hnw : NoWrap a n)
    (hap : (sBlk m).2 ≠ 0 → Apart a n (sBlk m).1 (sBlk m).2) : Mapped d a n := fun i hi => by
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  unfold NoWrap at hsn hnw
  refine hk _ (fun hin => ?_) (hM i hi)
  have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  have a1 := hap h0
  unfold Apart at a1
  rw [inRange_iff hsn, toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- The fixed ranges `Heap` separates. -/
def fixL (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)]

/-- **The fixed ranges but the registry are data memory at a cut.** -/
theorem fix_map (hpre : Pre K Kc m) {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2)) :
    ∀ r ∈ fixL K m, r ≠ (base, size) → Mapped d r.1 r.2 := by
  intro r hr hb
  simp only [fixL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact kept_map hpre hk hpre.oMap hpre.oNw fun h0 => (wsep hpre h0).2.2.1
  · exact win_map hpre hk
  · exact kept_map hpre hk hpre.aMap hpre.aNw fun h0 => (wsep hpre h0).2.1
  · exact kept_map hpre hk hpre.sMap hpre.sNw fun h0 => (wsep hpre h0).2.2.2
  · exact absurd rfl hb

omit [XHostV] in
/-- A vector's block, data memory. -/
theorem blk_map {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) (h0 : (blkR d v 16).2 ≠ 0) :
    Mapped d (blkR d v 16).1 (blkR d v 16).2 ∧ NoWrap (blkR d v 16).1 (blkR d v 16).2 ∧
      Apart (blkR d v 16).1 (blkR d v 16).2 base size := by
  have hc : capAt d v ≠ 0 := fun e => h0 (by show blkAt d v 16 = 0; unfold blkAt; rw [ite_eq_left e])
  have e : (blkR d v 16).2 = capAt d v * 16 := by show blkAt d v 16 = _; unfold blkAt; rw [ite_eq_right hc]
  obtain ⟨-, -, hM, hN, hB, -⟩ := h.own hc
  rw [e]
  exact ⟨hM, hN, hB⟩

/-- **A fresh block is apart from `Heap`'s ranges.** -/
theorem fresh_heap (hpre : Pre K Kc m) {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hex : ∀ r ∈ ex, r.2 ≠ 0 → Mapped d r.1 r.2) {x : BitVec 64 × Nat}
    (hf : ∀ i < x.2, d.get? (x.1 + BitVec.ofNat 64 i) = none) (hnw : NoWrap x.1 x.2) (hb : Apart x.1 x.2 base size) :
    ∀ y ∈ hs.map (blkR d · 16) ++ ex ++ fixL K m, x.2 ≠ 0 → y.2 ≠ 0 → Apart x.1 x.2 y.1 y.2 := by
  intro y hy hx0 hy0
  rcases List.mem_append.mp hy with hy | hy
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact apart_fresh hf hnw (blk_map (hH.vec u hu) hy0).1 (by omega) (by omega)
    · exact apart_fresh hf hnw (hex y hy hy0) (by omega) (by omega)
  · by_cases hyb : y = (base, size)
    · subst hyb; exact hb
    · exact apart_fresh hf hnw (fix_map hpre hk y hy hyb) (by omega) (by omega)

omit [XHostV] [AllocModel] in
/-- A block fresh at a cut is new since the entry. -/
theorem fresh_new {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2)) {x : BitVec 64 × Nat}
    (hf : ∀ i < x.2, d.get? (x.1 + BitVec.ofNat 64 i) = none) : NewBlk m.dmem (sBlk m).1 (sBlk m).2 x :=
  fun i hi hn => by
    cases h : m.dmem.get? (x.1 + BitVec.ofNat 64 i) with
    | none => rfl
    | some b => have := hk _ hn (by rw [h]; rfl); rw [hf i hi] at this; cases this

/-- **A vector with a fresh block joins the headers.** -/
theorem heap_snoc (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} (hH : Heap K m d hs [])
    (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hold : ∀ u ∈ hs, VecAt d' u 16 ∧ blkR d' u 16 = blkR d u 16) {v : BitVec 64} (hv : VecAt d' v 16)
    (hf : ∀ i < (blkR d' v 16).2, d.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) = none) :
    Heap K m d' (hs ++ [v]) [] := by
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left fun u hu => (hold u hu).2
  have hnw : NoWrap (blkR d' v 16).1 (blkR d' v 16).2 := by
    by_cases h0 : (blkR d' v 16).2 = 0
    · rw [h0]; unfold NoWrap; have := (blkR d' v 16).1.isLt; omega
    · exact (blk_map hv h0).2.1
  have hb : (blkR d' v 16).2 ≠ 0 → Apart (blkR d' v 16).1 (blkR d' v 16).2 base size := fun h0 =>
    (blk_map hv h0).2.2
  have hsep := hH.sep
  simp only [List.append_nil] at hsep
  refine ⟨fun u hu => ?_, ?_, fun r hr => ?_, fun r hr => by simp at hr⟩
  · rcases List.mem_append.mp hu with hu | hu
    · exact (hold u hu).1
    · rw [List.mem_singleton] at hu; subst hu; exact hv
  · simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil, List.append_assoc,
      List.singleton_append, hmap]
    refine sep_insert hsep fun y hy hx0 hy0 => ?_
    have := fresh_heap hpre hH hk (fun r hr => by simp at hr) hf hnw (hb hx0) y (by simpa [fixL] using hy) hx0 hy0
    exact this
  · simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil, List.mem_append,
      List.mem_singleton, hmap] at hr
    rcases hr with hr | rfl
    · exact hH.new r (List.mem_append_left _ hr)
    · exact fresh_new hk hf

/-- **A fresh live block joins the extra blocks.** -/
theorem heap_ex (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} (hH : Heap K m d hs [])
    (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hold : ∀ u ∈ hs, VecAt d' u 16 ∧ blkR d' u 16 = blkR d u 16) {x : BitVec 64 × Nat}
    (hf : ∀ i < x.2, d.get? (x.1 + BitVec.ofNat 64 i) = none) (hnw : NoWrap x.1 x.2)
    (hb : x.2 ≠ 0 → Apart x.1 x.2 base size) (hl : x.2 ≠ 0 → live d' x.1 = some x.2) : Heap K m d' hs [x] := by
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left fun u hu => (hold u hu).2
  have hsep := hH.sep
  simp only [List.append_nil] at hsep
  refine ⟨fun u hu => (hold u hu).1, ?_, fun r hr => ?_, fun r hr h0 => ?_⟩
  · rw [hmap, List.append_assoc, List.singleton_append]
    exact sep_insert hsep fun y hy hx0 hy0 =>
      fresh_heap hpre hH hk (fun r hr => by simp at hr) hf hnw (hb hx0) y (by simpa [fixL] using hy) hx0 hy0
  · rw [hmap, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hH.new r (List.mem_append_left _ hr)
    · rw [List.mem_singleton] at hr; subst hr; exact fresh_new hk hf
  · rw [List.mem_singleton] at hr; subst hr; exact hl h0

end

end

end X86.Pilot.ADGrind
