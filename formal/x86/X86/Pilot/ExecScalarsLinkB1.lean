module

public import X86.Pilot.ExecScalarsLinkBAt
public import X86.Pilot.ExecScalarsLinkWr
public import X86.Pilot.ExecScalarsLiveKit

/-!
# `cpu::execute::execute_scalars`: a callee's change to one of the `Mem`'s blocks

`OneB s d M k o n B0 B1 Y`: the `Mem`'s block `k` after its pages and array (1 the links' table, 2 `chains`, 3
`edges`) moved from `B0` to `B1` (`get_or_insert`'s rehash, `grow_one`), the header bytes `[o, o + n)` (within that
block's header), the registry and `Y` (bytes of no part of the `Mem`) written; `B1`'s bytes `B0`'s or not data
memory; registry entries but the two blocks' kept; data memory outside `B0` kept. Then the other header bytes and
blocks are kept (`hdrAg`, `blkA`) with their registry entries (`liveB`), the pages (`pages`), and the blocks after are
the old ones with `B1` at `k` (`mb_set`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsLiveKit

@[expose] public section

variable [AllocModel]

/-- **A change to the `Mem`'s block `k`**: see the module doc. -/
structure OneB (s d : DataMem) (M : BitVec 64) (k o n : Nat) (B0 B1 : BitVec 64 × Nat) (Y : BitVec 64 → Prop) :
    Prop where
  inv : MemInv s M
  hm : Mapped s M 144
  nw : NoWrap M 144
  hG : Apart M 144 base size
  hdr : ∀ b ∈ memBlocks s M, b.2 ≠ 0 → Apart b.1 b.2 M 144
  on : (k = 1 ∧ 24 ≤ o ∧ o + n ≤ 56) ∨ (k = 2 ∧ 56 ≤ o ∧ o + n ≤ 80) ∨ (k = 3 ∧ 80 ≤ o ∧ o + n ≤ 104)
  b0 : (memBlocks s M)[lenAt s M + k]? = some B0
  same : SameOutside s d fun q => InRange (at' M o) n q ∨ InRange B0.1 B0.2 q ∨ InRange B1.1 B1.2 q ∨
    InRange base size q ∨ Y q
  yo : ∀ q, Y q → ¬Put.Near s M q
  fresh : ∀ i < B1.2, InRange B0.1 B0.2 (B1.1 + BitVec.ofNat 64 i) ∨ s.get? (B1.1 + BitVec.ofNat 64 i) = none
  pos : B1.2 ≠ 0
  bm : Mapped d B1.1 B1.2
  bn : NoWrap B1.1 B1.2
  bg : Apart B1.1 B1.2 base size
  live : ∀ q, (B0.2 ≠ 0 → q ≠ B0.1) → q ≠ B1.1 → live d q = live s q
  kept : KeptOut s d (InRange B0.1 B0.2)

omit [AllocModel] in
theorem inRange_base {a : BitVec 64} {n : Nat} (h : n ≠ 0) : InRange a n a := by
  unfold InRange
  rw [BitVec.sub_self, BitVec.toNat_zero]
  omega

namespace OneB

variable {s d : DataMem} {M : BitVec 64} {k o n : Nat} {B0 B1 : BitVec 64 × Nat} {Y : BitVec 64 → Prop}
  (h : OneB s d M k o n B0 B1 Y)
include h

theorem b0mem : B0 ∈ memBlocks s M := List.mem_of_getElem? h.b0

/-- A byte data memory outside the old block is not in the new one. -/
theorem notB1 {q : BitVec 64} (hs : (s.get? q).isSome) (h0 : ¬InRange B0.1 B0.2 q) : ¬InRange B1.1 B1.2 q :=
  fun h1 => by
    obtain ⟨hk, he⟩ := inRange_eq h1
    rcases h.fresh _ hk with h2 | h2
    · rw [he] at h2
      exact h0 h2
    · rw [he] at h2
      rw [h2] at hs
      exact absurd hs (by decide)

/-- A byte data memory, the header's or a block's, outside the header bytes written, the old block and the registry,
is not written. -/
theorem notX {q : BitVec 64} (hs : (s.get? q).isSome) (h1 : ¬InRange (at' M o) n q) (h2 : ¬InRange B0.1 B0.2 q)
    (h3 : ¬InRange base size q) (h4 : Put.Near s M q) : ¬(InRange (at' M o) n q ∨ InRange B0.1 B0.2 q ∨
      InRange B1.1 B1.2 q ∨ InRange base size q ∨ Y q) := fun hq => by
  rcases hq with hq | hq | hq | hq | hq
  · exact h1 hq
  · exact h2 hq
  · exact h.notB1 hs h2 hq
  · exact h3 hq
  · exact h.yo q hq h4

/-- A header byte outside the bytes written is not written. -/
theorem hdrNX {i : Nat} (hi : i < 144) (hn : i < o ∨ o + n ≤ i) : ¬(InRange (at' M o) n (M + BitVec.ofNat 64 i) ∨
    InRange B0.1 B0.2 (M + BitVec.ofNat 64 i) ∨ InRange B1.1 B1.2 (M + BitVec.ofNat 64 i) ∨
    InRange base size (M + BitVec.ofNat 64 i) ∨ Y (M + BitVec.ofNat 64 i)) := by
  have hin : InRange M 144 (M + BitVec.ofNat 64 i) := inRange_add h.nw hi
  have hN := h.nw
  unfold NoWrap at hN
  have hon := h.on
  refine h.notX (h.hm i hi) (fun h1 => ?_) (fun h2 => ?_) (nin h.hG h.nw base_nw hin) (.inl hin)
  · unfold at' at h1
    rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h1
    omega
  · exact nin (h.hdr B0 h.b0mem (ne0 h2)) (h.inv.own B0 h.b0mem (ne0 h2)).2 h.nw h2 hin

/-- **A header byte outside the bytes written** is kept. -/
theorem hdrA {i : Nat} (hi : i < 144) (hn : i < o ∨ o + n ≤ i) :
    d.get? (M + BitVec.ofNat 64 i) = s.get? (M + BitVec.ofNat 64 i) :=
  h.same _ (h.hdrNX hi hn)

theorem hdrAg {o' l : Nat} (hl : o' + l ≤ 144) (hd : o' + l ≤ o ∨ o + n ≤ o') : Agree s d (at' M o') l :=
  fun i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.hdrA (by omega) (by omega)

/-- A byte of another block is not written. -/
theorem blkNX {j : Nat} {b : BitVec 64 × Nat} (hj : j ≠ lenAt s M + k) (hb : (memBlocks s M)[j]? = some b)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬(InRange (at' M o) n q ∨ InRange B0.1 B0.2 q ∨
      InRange B1.1 B1.2 q ∨ InRange base size q ∨ Y q) := by
  have hbm := List.mem_of_getElem? hb
  have hon := h.on
  exact h.notX (blk_some h.inv hbm hq)
    (fun h1 => blk_out h.inv h.hdr h.nw hbm hq (inRange_sub h.nw (by omega) h1))
    (fun h2 => mb_disj h.inv hj hb h.b0 hq h2) (blk_out h.inv h.inv.gh base_nw hbm hq) (.inr (.inl ⟨b, hbm, hq⟩))

/-- **Another block** is kept. -/
theorem blkA {j : Nat} {b : BitVec 64 × Nat} (hj : j ≠ lenAt s M + k) (hb : (memBlocks s M)[j]? = some b) :
    Agree s d b.1 b.2 := fun i hi =>
  h.same _ (h.blkNX hj hb (inRange_add (h.inv.own b (List.mem_of_getElem? hb) (by omega)).2 hi))

/-- **Another block's registry entry** is kept. -/
theorem liveB {j : Nat} {b : BitVec 64 × Nat} (hj : j ≠ lenAt s M + k) (hb : (memBlocks s M)[j]? = some b)
    (h0 : b.2 ≠ 0) : AllocModel.live d b.1 = AllocModel.live s b.1 := by
  have hbm := List.mem_of_getElem? hb
  have hin : InRange b.1 b.2 b.1 := inRange_base h0
  have hs := blk_some h.inv hbm hin
  have hn0 : ¬InRange B0.1 B0.2 b.1 := fun h2 => mb_disj h.inv hj hb h.b0 hin h2
  refine h.live _ (fun hz e => hn0 ?_) fun e => h.notB1 hs hn0 ?_
  · rw [e]
    exact inRange_base hz
  · rw [e]
    exact inRange_base h.pos

/-- **The pages after.** -/
theorem pages : PagesAt d M ∧ ptrAt d M = ptrAt s M ∧ lenAt d M = lenAt s M ∧
    ∀ j < lenAt s M, pptr d M j = pptr s M j := by
  have hon := h.on
  have hA : ∀ i < blkAt s M 24, InRange (vblk s M 24).1 (vblk s M 24).2 (ptrAt s M + BitVec.ofNat 64 i) :=
    fun i hi => inRange_add (h.inv.own _ (List.mem_of_getElem? (mb_arr s M)) (by show blkAt _ _ _ ≠ 0; omega)).2 hi
  refine pagesAt_keepL h.inv.pages h.same ⟨fun i hi => h.hdrNX (by omega) (by omega),
    fun i hi => h.blkNX (by omega) (mb_arr s M) (hA i hi),
    fun j hj i hi => h.blkNX (by omega) (mb_pg hj) (inRange_add ((h.inv.pages.own j hj).2.2.2.1) hi)⟩
    (fun h0 => ?_) fun j hj => h.liveB (by omega) (mb_pg hj) (show (1572864 : Nat) ≠ 0 by decide)
  exact h.liveB (j := lenAt s M) (by omega) (mb_arr s M) (by show blkAt _ _ _ ≠ 0; rw [blk_eq h0]; omega)

/-- **The blocks after**: the old ones, `B1` at `k`. -/
theorem mb_set (ht : (memBlocks d M)[lenAt d M + k]? = some B1) :
    memBlocks d M = (memBlocks s M).set (lenAt s M + k) B1 := by
  obtain ⟨-, -, hl, hpp⟩ := h.pages
  have hon := h.on
  have hP : (List.range (lenAt d M)).map (fun j => (pptr d M j, (1572864 : Nat))) =
      (List.range (lenAt s M)).map (fun j => (pptr s M j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have ea : vblk d M 24 = vblk s M 24 := by
    have := vblk_eq (e := 24) (h.hdrAg (o' := 0) (l := 24) (by decide) (by omega))
    rwa [at0] at this
  have eu : vblk d (at' M 104) 4 = vblk s (at' M 104) 4 := vblk_eq (h.hdrAg (by decide) (by omega))
  unfold memBlocks
  rw [hP, List.set_append_right _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [ea, eu]
  rcases hon with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have e1 := Option.some.inj ((mb_lk d M).symm.trans ht)
    rw [e1, vblk_eq (e := 8) (h.hdrAg (o' := 56) (l := 24) (by decide) (by omega)),
      vblk_eq (e := 8) (h.hdrAg (o' := 80) (l := 24) (by decide) (by omega))]
    rfl
  · have e1 := Option.some.inj ((mb_ch d M).symm.trans ht)
    have hA := h.hdrAg (o' := 24) (l := 32) (by decide) (by omega)
    have eP : GPowX.mP d (at' M 24) = GPowX.mP s (at' M 24) := Agree.atR hA (o := 8) (by decide)
    have eN : GPowX.mN d (at' M 24) = GPowX.mN s (at' M 24) := by
      unfold GPowX.mN
      rw [Agree.atR hA (o := 16) (by decide)]
    rw [e1, eP, eN, vblk_eq (e := 8) (h.hdrAg (o' := 80) (l := 24) (by decide) (by omega))]
    rfl
  · have e1 := Option.some.inj ((mb_ed d M).symm.trans ht)
    have hA := h.hdrAg (o' := 24) (l := 32) (by decide) (by omega)
    have eP : GPowX.mP d (at' M 24) = GPowX.mP s (at' M 24) := Agree.atR hA (o := 8) (by decide)
    have eN : GPowX.mN d (at' M 24) = GPowX.mN s (at' M 24) := by
      unfold GPowX.mN
      rw [Agree.atR hA (o := 16) (by decide)]
    rw [e1, eP, eN, vblk_eq (e := 8) (h.hdrAg (o' := 56) (l := 24) (by decide) (by omega))]
    rfl

end OneB

end

end X86.Pilot.ExecScalarsLink
