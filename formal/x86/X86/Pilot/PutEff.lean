module

public import X86.Pilot.ExecScalarsMemCall

/-!
# `Mem::put`: effects on the `Mem`, composed

`Eff d d' M X`: `MemEff`'s frame, new blocks, live blocks and kept bytes without the decoded `Mem` and its invariant;
it composes (`Eff.trans`). `MemInv.keep`: the invariant, the blocks and the decoded `Mem` through a change missing the
header, the `Mem`'s blocks and the registry.
-/

namespace X86.Pilot.Put

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel]

/-- `MemEff` without the decoded `Mem` and its invariant. -/
structure Eff (d d' : DataMem) (M : BitVec 64) (X : BitVec 64 → Prop) : Prop where
  same : SameOutside d d' fun q => InRange M 144 q ∨ InMem d M q ∨ X q ∨ d.get? q = none ∨ InRange base size q
  new : ∀ b ∈ memBlocks d' M, ∀ i < b.2,
    InMem d M (b.1 + BitVec.ofNat 64 i) ∨ d.get? (b.1 + BitVec.ofNat 64 i) = none
  live : ∀ q n, 0 < n → live d q = some n → Mapped d q n → (∀ i < n, ¬InMem d M (q + BitVec.ofNat 64 i)) →
    live d' q = some n
  kept : KeptOut d d' (InMem d M)

variable {d0 d1 d2 : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop}

theorem Eff.inMem (h : Eff d0 d1 M X) {q : BitVec 64} (hq : InMem d1 M q) : InMem d0 M q ∨ d0.get? q = none := by
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨hk, he⟩ := inRange_eq hin
  rw [← he]
  exact h.new b hb _ hk

theorem Eff.trans (h1 : Eff d0 d1 M X) (h2 : Eff d1 d2 M X) : Eff d0 d2 M X := by
  have nm : ∀ q, ¬InMem d0 M q → (d0.get? q).isSome → ¬InMem d1 M q := fun q h0 hs h => by
    rcases h1.inMem h with h | h
    · exact h0 h
    · rw [h] at hs; exact absurd hs (by decide)
  refine ⟨fun q hq => ?_, fun b hb i hi => ?_, fun q n hn hl hm ho => ?_, fun q hq hs => ?_⟩
  · have e1 := h1.same q hq
    have hs : (d0.get? q).isSome := by
      rcases h : d0.get? q with _ | x
      · exact absurd (.inr (.inr (.inr (.inl h)))) hq
      · rfl
    rw [h2.same q fun h => ?_, e1]
    rcases h with h | h | h | h | h
    · exact hq (.inl h)
    · exact nm q (fun h' => hq (.inr (.inl h'))) hs h
    · exact hq (.inr (.inr (.inl h)))
    · rw [e1] at h; rw [h] at hs; exact absurd hs (by decide)
    · exact hq (.inr (.inr (.inr (.inr h))))
  · rcases h2.new b hb i hi with h | h
    · exact h1.inMem h
    · rcases hd : d0.get? (b.1 + BitVec.ofNat 64 i) with _ | x
      · exact .inr rfl
      · by_cases hin : InMem d0 M (b.1 + BitVec.ofNat 64 i)
        · exact .inl hin
        · have := h1.kept _ hin (by rw [hd]; rfl)
          rw [h] at this
          exact absurd this (by decide)
  · refine h2.live q n hn (h1.live q n hn hl hm ho) (fun i hi => h1.kept _ (ho i hi) (hm i hi)) fun i hi => ?_
    exact nm _ (ho i hi) (hm i hi)
  · exact h2.kept q (nm q hq hs) (h1.kept q hq hs)

theorem Eff.mem {X' : BitVec 64 → Prop} (h : Eff d0 d1 M X) (hi : MemInv d1 M)
    (hX : ∀ q, X q → InRange M 144 q ∨ InMem d0 M q ∨ X' q ∨ d0.get? q = none ∨ InRange base size q) :
    MemEff d0 d1 M X' (memOf d1 M) :=
  ⟨rfl, hi, fun q hq => h.same q fun h => by
    rcases h with h | h | h | h | h
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (hX q h)
    · exact hq (.inr (.inr (.inr (.inl h))))
    · exact hq (.inr (.inr (.inr (.inr h)))), h.new, h.live, h.kept⟩

omit [AllocModel] in
theorem inRange_self {a : BitVec 64} {n i : Nat} (hn : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  unfold NoWrap at hn
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte of a block is a byte of the `Mem`. -/
theorem inMem_of (hi : MemInv d0 M) {b : BitVec 64 × Nat} (hb : b ∈ memBlocks d0 M) {i : Nat} (hlt : i < b.2) :
    InMem d0 M (b.1 + BitVec.ofNat 64 i) :=
  ⟨b, hb, inRange_self (hi.own b hb (by omega)).2 hlt⟩

/-- The header, a block's or the registry's byte. -/
def Near (d : DataMem) (M : BitVec 64) (q : BitVec 64) : Prop :=
  InRange M 144 q ∨ InMem d M q ∨ InRange base size q

omit [AllocModel] in
theorem mem_arr : vblk d0 M 24 ∈ memBlocks d0 M := List.mem_append_right _ (by simp)
omit [AllocModel] in
theorem mem_links : (GPowX.mP d0 (at' M 24), 24 * GPowX.mN d0 (at' M 24)) ∈ memBlocks d0 M :=
  List.mem_append_right _ (by simp)
omit [AllocModel] in
theorem mem_chains : vblk d0 (at' M 56) 8 ∈ memBlocks d0 M := List.mem_append_right _ (by simp)
omit [AllocModel] in
theorem mem_edges : vblk d0 (at' M 80) 8 ∈ memBlocks d0 M := List.mem_append_right _ (by simp)
omit [AllocModel] in
theorem mem_unread : vblk d0 (at' M 104) 4 ∈ memBlocks d0 M := List.mem_append_right _ (by simp)
omit [AllocModel] in
theorem mem_page {j : Nat} (hj : j < lenAt d0 M) : (pptr d0 M j, 1572864) ∈ memBlocks d0 M :=
  List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- A block of the `Mem` agrees through a change missing the `Mem`'s bytes. -/
theorem blk_agree (hi : MemInv d0 M) {Y : BitVec 64 → Prop} (hf : SameOutside d0 d1 Y)
    (hY : ∀ q, Y q → ¬InMem d0 M q) {b : BitVec 64 × Nat} (hb : b ∈ memBlocks d0 M) : Agree d0 d1 b.1 b.2 :=
  fun _ hi' => hf _ fun h => hY _ h (inMem_of hi hb hi')

/-- The footprint through a change missing the header and the `Mem`'s blocks. -/
theorem foot_keep (hi : MemInv d0 M) {Y : BitVec 64 → Prop} (hf : SameOutside d0 d1 Y)
    (hY : ∀ q, Y q → ¬InRange M 144 q ∧ ¬InMem d0 M q) (hMn : NoWrap M 144) : MemFoot d0 d1 M := by
  have hB := fun {b} (hb : b ∈ memBlocks d0 M) => blk_agree hi hf (fun q h => (hY q h).2) hb
  refine ⟨fun i hi' => hf _ fun h => (hY _ h).1 (inRange_self hMn hi'), agree_mono (hB mem_arr)
    (vec_part hi.pages.vec), fun j hj => hB (mem_page hj), hB mem_links, agree_mono (hB mem_chains)
    (vec_part hi.chains), agree_mono (hB mem_edges) (vec_part hi.edges),
    agree_mono (hB mem_unread) (vec_part hi.unread)⟩

omit [AllocModel] in
/-- The blocks through a change keeping the header and the array. -/
theorem blocks_eq (hh : Agree d0 d1 M 144) (ha : Agree d0 d1 (ptrAt d0 M) (24 * lenAt d0 M)) :
    memBlocks d1 M = memBlocks d0 M := by
  have hl : lenAt d1 M = lenAt d0 M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d1 M = ptrAt d0 M := Agree.atR hh (o := 8) (by decide)
  have hpp : ∀ j < lenAt d0 M, pptr d1 M j = pptr d0 M j := fun j hj => by
    unfold pptr
    rw [hp]
    exact Agree.atR ha (o := 24 * j + 8) (by omega)
  have hA : (List.range (lenAt d1 M)).map (fun j => (pptr d1 M j, 1572864)) =
      (List.range (lenAt d0 M)).map (fun j => (pptr d0 M j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have eP : GPowX.mP d1 (at' M 24) = GPowX.mP d0 (at' M 24) := by
    unfold GPowX.mP; exact Agree.atR (Agree.sub hh (o := 24) (k := 32) (by decide)) (o := 8) (by decide)
  have eN : GPowX.mN d1 (at' M 24) = GPowX.mN d0 (at' M 24) := by
    unfold GPowX.mN; rw [Agree.atR (Agree.sub hh (o := 24) (k := 32) (by decide)) (o := 16) (by decide)]
  unfold memBlocks
  rw [hA, eP, eN, vblk_eq (agree_mono hh (by decide)),
    vblk_eq (Agree.sub hh (o := 56) (k := 24) (by decide)), vblk_eq (Agree.sub hh (o := 80) (k := 24) (by decide)),
    vblk_eq (Agree.sub hh (o := 104) (k := 24) (by decide))]

/-- **The invariant through a change** missing the header, the `Mem`'s blocks and the registry, data memory kept:
the blocks and the decoded `Mem` the same. -/
theorem inv_keep (hi : MemInv d0 M) {Y : BitVec 64 → Prop} (hf : SameOutside d0 d1 Y)
    (hY : ∀ q, Y q → ¬Near d0 M q) (hMn : NoWrap M 144) (hk : Kept d0 d1) :
    MemInv d1 M ∧ memBlocks d1 M = memBlocks d0 M ∧ memOf d1 M = memOf d0 M := by
  have hY' : ∀ q, Y q → ¬InRange M 144 q ∧ ¬InMem d0 M q := fun q h =>
    ⟨fun h' => hY q h (.inl h'), fun h' => hY q h (.inr (.inl h'))⟩
  have hF := foot_keep hi hf hY' hMn
  have hl : ∀ q, live d1 q = live d0 q := fun q => congrFun (live_congr fun i hi' => hf _ fun h => hY _ h (.inr
    (.inr (inRange_self base_nw hi')))) q
  have eB := blocks_eq hF.hdr hF.arr
  have hO : Outside d0 M Y := ⟨fun i hi' h => (hY' _ h).1 (inRange_self hMn (by omega)),
    fun i hi' h => (hY' _ h).2 (inMem_of hi mem_arr hi'),
    fun j hj i hi' h => (hY' _ h).2 (inMem_of hi (mem_page hj) hi')⟩
  have hmk : ∀ q, Y q → ¬InRange (at' M 24) 32 q ∧ (GPowX.mN d0 (at' M 24) ≠ 0 →
      ¬InRange (GPowX.mP d0 (at' M 24)) (24 * GPowX.mN d0 (at' M 24)) q) := fun q h => by
    refine ⟨fun h' => (hY' q h).1 ?_, fun hn h' => (hY' q h).2 ⟨_, mem_links, h'⟩⟩
    obtain ⟨hk', he⟩ := inRange_eq h'
    generalize (q - at' M 24).toNat = k at hk' he
    subst he
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_self hMn (by omega)
  obtain ⟨hlk, hlIs, -⟩ := hi.links.keep hf hmk fun _ => hl _
  have eN : GPowX.mN d1 (at' M 24) = GPowX.mN d0 (at' M 24) := hlIs.1
  have eL : GPowX.mL d1 (at' M 24) = GPowX.mL d0 (at' M 24) := hlIs.2.1
  have hu : usedAt d1 M = usedAt d0 M := by unfold usedAt; rw [Agree.atR hF.hdr (o := 128) (by decide)]
  have hlen : lenAt d1 M = lenAt d0 M := by unfold lenAt; rw [Agree.atR hF.hdr (o := 16) (by decide)]
  refine ⟨⟨(hi.pages.keep hf hO hl hk).1, by unfold UsedOk; rw [hu, hlen]; exact hi.used, hlk,
    vecAt_keep hi.chains (Agree.sub hF.hdr (o := 56) (k := 24) (by decide)) hl hk,
    vecAt_keep hi.edges (Agree.sub hF.hdr (o := 80) (k := 24) (by decide)) hl hk,
    vecAt_keep hi.unread (Agree.sub hF.hdr (o := 104) (k := 24) (by decide)) hl hk, by rw [eB]; exact hi.apart,
    fun b hb h0 => by rw [eB] at hb; exact ⟨(hi.own b hb h0).1.of_kept hk, (hi.own b hb h0).2⟩,
    by rw [eN, eL]; exact hi.half, by rw [eB]; exact hi.gh⟩, eB, memOf_congr hF⟩

/-- **An effect through such a change.** -/
theorem eff_keep (hi : MemInv d0 M) {Y : BitVec 64 → Prop} (hf : SameOutside d0 d1 Y)
    (hY : ∀ q, Y q → ¬Near d0 M q) (hYX : ∀ q, Y q → X q) (hMn : NoWrap M 144) (hk : Kept d0 d1) :
    Eff d0 d1 M X := by
  obtain ⟨-, eB, -⟩ := inv_keep hi hf hY hMn hk
  have hl : ∀ q, live d1 q = live d0 q := fun q => congrFun (live_congr fun i hi' => hf _ fun h => hY _ h (.inr
    (.inr (inRange_self base_nw hi')))) q
  refine ⟨hf.mono fun q h => .inr (.inr (.inl (hYX q h))), fun b hb i hi' => ?_,
    fun q n _ hq _ _ => by rw [hl]; exact hq, fun q _ hs => hk q hs⟩
  rw [eB] at hb
  exact .inl (inMem_of hi hb hi')

end

end X86.Pilot.Put
