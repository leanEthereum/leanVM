module

public import X86.Pilot.ExecScalarsReadBytes

/-!
# `cpu::execute::execute_scalars`: the link's writes to the `Mem`

The link's walks write the `Mem` in place: the chains' and edges' length words, a cell's state byte (a page), a
chain's or an edge's slot (their blocks), besides scratch `X`. `WrIn d d' M X`: such a change, with the `Mem`'s
invariant before it. Through it: the header but the two length words (`hdr`), the array, the links' table and the
unwritten reads' block (`blk`) are kept, so the blocks (`blocks`), the invariant (`inv`) and the decoded `Mem` but its
cells, chains and edges (`dec`). `eff`: the change as a `MemEff`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead

@[expose] public section

variable [AllocModel]

/-- The bytes a link walk may write in the `Mem` at `M`: the chains' and edges' lengths, the pages, the chains' and
edges' blocks. -/
def WrM (d : DataMem) (M q : BitVec 64) : Prop :=
  InRange (at' M 72) 8 q ∨ InRange (at' M 96) 8 q ∨ InPg d M q ∨
    InRange (vblk d (at' M 56) 8).1 (vblk d (at' M 56) 8).2 q ∨
    InRange (vblk d (at' M 80) 8).1 (vblk d (at' M 80) 8).2 q

/-- **A change within `WrM` and `X`**, from a `Mem` with its invariant: the chains' and edges' lengths within their
capacities, the registry and data memory kept. -/
structure WrIn (d d' : DataMem) (M : BitVec 64) (X : BitVec 64 → Prop) : Prop where
  inv : MemInv d M
  nw : NoWrap M 144
  hdr : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Apart b.1 b.2 M 144
  same : SameOutside d d' fun q => WrM d M q ∨ X q
  xo : ∀ q, X q → ¬InRange M 144 q ∧ ¬InMem d M q
  kept : Kept d d'
  live : ∀ q, live d' q = live d q
  lc : lenAt d' (at' M 56) ≤ capAt d (at' M 56)
  le : lenAt d' (at' M 80) ≤ capAt d (at' M 80)

/-- The cells as `memOf` reads them, with `d`'s pages. -/
def cellW (d' d : DataMem) (M : BitVec 64) (c : Nat) : CellW :=
  if c / 65536 < lenAt d M then cellOf d' (cellAddr d M c) else .unw

omit [AllocModel] in
theorem inRange_sub {M q : BitVec 64} (hN : NoWrap M 144) {o n : Nat} (hon : o + n ≤ 144)
    (h : InRange (at' M o) n q) : InRange M 144 q := by
  unfold at' at h
  unfold NoWrap at hN
  rw [inRange_add_iff (by omega)] at h
  rw [X86.Sym.inRange_iff hN]
  omega

/-- A vector whose length changed within its capacity. -/
theorem vecAt_len {D D' : DataMem} {v : BitVec 64} {e : Nat} (hv : VecAt D v e) (hc : X86.word D' v = X86.word D v)
    (hp : ptrAt D' v = ptrAt D v) (hl : lenAt D' v ≤ capAt D v) (hlive : ∀ q, live D' q = live D q)
    (hk : Kept D D') : VecAt D' v e := by
  have hc' : capAt D' v = capAt D v := by unfold capAt; rw [hc]
  refine ⟨by rw [hc']; exact hl, by rw [hc']; exact hv.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
  exact ⟨o1, by rw [hlive]; exact o2, o3.of_kept hk, o4, o5, o6⟩

namespace WrIn

variable {d d' : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} (h : WrIn d d' M X)
include h

/-- A byte of a block is not in the header. -/
theorem blk_hdr {b : BitVec 64 × Nat} (hb : b ∈ memBlocks d M) {q : BitVec 64} (hq : InRange b.1 b.2 q)
    (hin : InRange M 144 q) : False :=
  nin (h.hdr b hb (ne0 hq)) (h.inv.own b hb (ne0 hq)).2 h.nw hq hin

/-- **The header but the two length words is kept.** -/
theorem hdrK {i : Nat} (hi : i < 144) (h1 : ¬(72 ≤ i ∧ i < 80)) (h2 : ¬(96 ≤ i ∧ i < 104)) :
    d'.get? (M + BitVec.ofNat 64 i) = d.get? (M + BitVec.ofNat 64 i) := by
  have hN := h.nw
  have hin : InRange M 144 (M + BitVec.ofNat 64 i) := inRange_add hN hi
  refine h.same _ fun hx => ?_
  unfold NoWrap at hN
  rcases hx with (hw | hw | hw | hw | hw) | hx
  · unfold at' at hw
    rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hw
    omega
  · unfold at' at hw
    rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hw
    omega
  · obtain ⟨j, hj, hq⟩ := hw
    exact h.blk_hdr (List.mem_of_getElem? (mb_pg hj)) hq hin
  · exact h.blk_hdr (List.mem_of_getElem? (mb_ch d M)) hw hin
  · exact h.blk_hdr (List.mem_of_getElem? (mb_ed d M)) hw hin
  · exact (h.xo _ hx).1 hin

theorem agree_hdr {o n : Nat} (hon : o + n ≤ 144) (h1 : o + n ≤ 72 ∨ (80 ≤ o ∧ o + n ≤ 96) ∨ 104 ≤ o) :
    Agree d d' (at' M o) n := fun i hi => by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.hdrK (by omega) (by omega) (by omega)

/-- **The array, the links' table and the unwritten reads' block are kept.** -/
theorem blkK {k : Nat} (hk : k = 0 ∨ k = 1 ∨ k = 4) {b : BitVec 64 × Nat}
    (hb : (memBlocks d M)[lenAt d M + k]? = some b) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    d'.get? q = d.get? q := by
  have hI := h.inv
  have hbm := List.mem_of_getElem? hb
  refine h.same _ fun hx => ?_
  rcases hx with (hw | hw | hw | hw | hw) | hx
  · exact h.blk_hdr hbm hq (inRange_sub h.nw (by decide) hw)
  · exact h.blk_hdr hbm hq (inRange_sub h.nw (by decide) hw)
  · obtain ⟨j, hj, hq'⟩ := hw
    exact mb_disj hI (by omega) (mb_pg hj) hb hq' hq
  · exact mb_disj hI (i := lenAt d M + 2) (by omega) (mb_ch d M) hb hw hq
  · exact mb_disj hI (i := lenAt d M + 3) (by omega) (mb_ed d M) hb hw hq
  · obtain ⟨hk1, he⟩ := inRange_eq hq
    exact (h.xo _ hx).2 ⟨b, hbm, hq⟩

theorem agree_blk {k : Nat} (hk : k = 0 ∨ k = 1 ∨ k = 4) {b : BitVec 64 × Nat}
    (hb : (memBlocks d M)[lenAt d M + k]? = some b) {n : Nat} (hn : n ≤ b.2) : Agree d d' b.1 n := fun i hi =>
  h.blkK hk hb (inRange_add (h.inv.own b (List.mem_of_getElem? hb) (by omega)).2 (by omega))

theorem cap0 : X86.word d' M = X86.word d M := by
  have := (h.agree_hdr (o := 0) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
  rwa [at0] at this
theorem ptr0 : ptrAt d' M = ptrAt d M := by
  have := (h.agree_hdr (o := 8) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
  exact this
theorem len0 : lenAt d' M = lenAt d M := by
  have := (h.agree_hdr (o := 16) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
  unfold lenAt
  rw [show M + BitVec.ofNat 64 16 = at' M 16 from rfl, this]
theorem capA0 : capAt d' M = capAt d M := by unfold capAt; rw [h.cap0]
theorem blkA0 : blkAt d' M 24 = blkAt d M 24 := by unfold blkAt; rw [h.capA0]

theorem pptrK {j : Nat} (hj : j < lenAt d M) : pptr d' M j = pptr d M j := by
  have hle := h.inv.pages.vec.le
  have hc : capAt d M ≠ 0 := by omega
  have hA := h.agree_blk (k := 0) (.inl rfl) (mb_arr d M) (n := blkAt d M 24) (Nat.le_refl _)
  unfold pptr
  rw [h.ptr0]
  exact hA.atR (by rw [blk_eq hc]; omega)

theorem vblk0 : vblk d' M 24 = vblk d M 24 := by unfold vblk; rw [h.ptr0, h.blkA0]

/-- The chains' and edges' headers but their lengths. -/
theorem vcap {o : Nat} (ho : o = 56 ∨ o = 80) : X86.word d' (at' M o) = X86.word d (at' M o) := by
  rcases ho with rfl | rfl
  · exact (h.agree_hdr (o := 56) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
  · exact (h.agree_hdr (o := 80) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
theorem vptr {o : Nat} (ho : o = 56 ∨ o = 80) : ptrAt d' (at' M o) = ptrAt d (at' M o) := by
  unfold ptrAt
  rcases ho with rfl | rfl
  · rw [show at' M 56 + BitVec.ofNat 64 8 = at' M 64 from at_add M 56 8]
    exact (h.agree_hdr (o := 64) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
  · rw [show at' M 80 + BitVec.ofNat 64 8 = at' M 88 from at_add M 80 8]
    exact (h.agree_hdr (o := 88) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
theorem vblkV {o : Nat} (ho : o = 56 ∨ o = 80) : vblk d' (at' M o) 8 = vblk d (at' M o) 8 := by
  unfold vblk blkAt capAt
  rw [h.vptr ho, h.vcap ho]

theorem hrd : Agree d d' (at' M 104) 40 := h.agree_hdr (by decide) (by decide)
theorem hlk : Agree d d' (at' M 24) 32 := h.agree_hdr (by decide) (by decide)

theorem mP0 : GPowX.mP d' (at' M 24) = GPowX.mP d (at' M 24) := by
  unfold GPowX.mP
  exact h.hlk.atR (by decide)
theorem mN0 : GPowX.mN d' (at' M 24) = GPowX.mN d (at' M 24) := by
  unfold GPowX.mN
  rw [h.hlk.atR (by decide)]
theorem mL0 : GPowX.mL d' (at' M 24) = GPowX.mL d (at' M 24) := by
  unfold GPowX.mL
  rw [h.hlk.atR (by decide)]

theorem ptrR : ptrAt d' (at' M 104) = ptrAt d (at' M 104) := by
  unfold ptrAt
  rw [show at' M 104 + BitVec.ofNat 64 8 = at' M 112 from at_add M 104 8]
  exact (h.agree_hdr (o := 112) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
theorem lenR : lenAt d' (at' M 104) = lenAt d (at' M 104) := by
  unfold lenAt
  rw [show at' M 104 + BitVec.ofNat 64 16 = at' M 120 from at_add M 104 16,
    (h.agree_hdr (o := 120) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)]
theorem capR : X86.word d' (at' M 104) = X86.word d (at' M 104) :=
  (h.agree_hdr (o := 104) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)

theorem vblkR : vblk d' (at' M 104) 4 = vblk d (at' M 104) 4 := by
  unfold vblk blkAt capAt
  rw [h.ptrR, h.capR]

/-- **The blocks are kept.** -/
theorem blocks : memBlocks d' M = memBlocks d M := by
  unfold memBlocks
  rw [h.len0, h.vblk0, h.mP0, h.mN0, h.vblkV (.inl rfl), h.vblkV (.inr rfl), h.vblkR]
  congr 1
  exact List.map_congr_left fun j hj => by rw [h.pptrK (List.mem_range.mp hj)]

theorem mapK : mapOf d' (at' M 24) = mapOf d (at' M 24) :=
  mapOf_congr h.hlk (h.agree_blk (k := 1) (.inr (.inl rfl)) (mb_lk d M) (Nat.le_refl _))

theorem rdK : u32s d' (ptrAt d' (at' M 104)) (lenAt d' (at' M 104)) =
    u32s d (ptrAt d (at' M 104)) (lenAt d (at' M 104)) := by
  rw [h.ptrR, h.lenR]
  have hv := h.inv.unread
  have hle := hv.le
  by_cases hc : capAt d (at' M 104) = 0
  · rw [show lenAt d (at' M 104) = 0 by omega]
    rfl
  · refine u32s_congr (h.agree_blk (k := 4) (.inr (.inr rfl)) (mb_rd d M) ?_)
    unfold vblk blkAt
    simp only [hc, ↓reduceIte]
    omega

/-- **The decoded `Mem`** but its cells, chains and edges. -/
theorem dec : memOf d' M = { memOf d M with
    cell := cellW d' d M
    chains := pairAt d' (ptrAt d (at' M 56)) (lenAt d' (at' M 56))
    nch := lenAt d' (at' M 56)
    edges := pairAt d' (ptrAt d (at' M 80)) (lenAt d' (at' M 80))
    ned := lenAt d' (at' M 80) } := by
  have hu : usedAt d' M = usedAt d M := by
    unfold usedAt
    exact congrArg BitVec.toNat ((h.agree_hdr (o := 128) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8))
  have hc : u32 d' (at' M 136) = u32 d (at' M 136) := (h.agree_hdr (o := 136) (n := 4) (by decide)
    (by decide)).u4 (o := 0) (by decide) |> fun e => by simpa [at0] using e
  unfold memOf
  rw [hu, hc, h.mapK, h.vptr (.inl rfl), h.vptr (.inr rfl), h.rdK]
  congr 1
  funext c
  unfold cellW
  rw [h.len0]
  by_cases hj : c / 65536 < lenAt d M
  · simp only [hj, ↓reduceIte]
    unfold cellAddr
    rw [h.pptrK hj]
  · simp only [hj, ↓reduceIte]

/-- The pages after. -/
theorem pages : PagesAt d' M := by
  have hP := h.inv.pages
  have hpp := fun j (hj : j < lenAt d M) => h.pptrK hj
  have hle := hP.vec.le
  have harr : ∀ o, o + 8 ≤ 24 * lenAt d M → X86.word d' (ptrAt d M + BitVec.ofNat 64 o) =
      X86.word d (ptrAt d M + BitVec.ofNat 64 o) := fun o ho => by
    have hc : capAt d M ≠ 0 := by omega
    exact (h.agree_blk (k := 0) (.inl rfl) (mb_arr d M) (n := blkAt d M 24) (Nat.le_refl _)).atR
      (by rw [blk_eq hc]; omega)
  refine ⟨h.inv.pages.vec.keep h.cap0 h.ptr0 h.len0 h.live h.kept, by rw [h.capA0]; exact hP.cap,
    by rw [h.len0]; exact hP.len, fun j hj => ?_, fun j hj => ?_, fun i j hi hj hne => ?_, fun hc => ?_⟩
  · rw [h.len0] at hj
    rw [h.ptr0, harr _ (by omega), harr _ (by omega)]
    exact hP.desc j hj
  · rw [h.len0] at hj
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hP.own j hj
    rw [hpp j hj, h.live, h.ptr0, h.capA0]
    exact ⟨o1, o2, o3.of_kept h.kept, o4, o5, o6, o7⟩
  · rw [h.len0] at hi hj
    rw [hpp i hi, hpp j hj]
    exact hP.pp i j hi hj hne
  · rw [h.capA0] at hc ⊢
    rw [h.ptr0]
    exact hP.am hc

/-- **The invariant after.** -/
theorem inv' : MemInv d' M := by
  have hI := h.inv
  have hbl := h.blocks
  have hlk := hI.links.keep (d' := d') (X := fun q => d'.get? q ≠ d.get? q) (fun q hq => by
      refine Classical.byContradiction fun hc => hq hc) (fun q hq => ?_) fun _ => h.live _
  · refine ⟨h.pages, ?_, hlk.1, ?_, ?_, ?_, by rw [hbl]; exact hI.apart, fun b hb h0 => ?_,
      by rw [h.mN0, h.mL0]; exact hI.half, by rw [hbl]; exact hI.gh⟩
    · have e : X86.word d' (at' M 128) = X86.word d (at' M 128) :=
        (h.agree_hdr (o := 128) (n := 8) (by decide) (by decide)).wd (Nat.le_refl 8)
      unfold UsedOk usedAt
      rw [show M + BitVec.ofNat 64 128 = at' M 128 from rfl, e, h.len0]
      exact hI.used
    · exact vecAt_len hI.chains (h.vcap (.inl rfl)) (h.vptr (.inl rfl)) h.lc h.live h.kept
    · exact vecAt_len hI.edges (h.vcap (.inr rfl)) (h.vptr (.inr rfl)) h.le h.live h.kept
    · exact hI.unread.keep h.capR h.ptrR h.lenR h.live h.kept
    · rw [hbl] at hb
      obtain ⟨hm, hn⟩ := hI.own b hb h0
      exact ⟨hm.of_kept h.kept, hn⟩
  · refine ⟨fun hin => ?_, fun hn hin => ?_⟩
    · obtain ⟨hk, he⟩ := inRange_eq hin
      rw [← he] at hq
      exact hq (h.hlk _ hk)
    · obtain ⟨hk, he⟩ := inRange_eq hin
      rw [← he] at hq
      exact hq (h.agree_blk (k := 1) (.inr (.inl rfl)) (mb_lk d M) (Nat.le_refl _) _ hk)

/-- **The change as a `Mem` callee's effect.** -/
theorem eff {mw : MemW} (hd : memOf d' M = mw) : MemEff d d' M X mw := by
  refine ⟨hd, h.inv', h.same.mono fun q hq => ?_, fun b hb i hi => .inl ?_, fun q n _ hl _ _ => by
    rw [h.live]; exact hl, fun q _ hs => h.kept q hs⟩
  · rcases hq with (hw | hw | hw | hw | hw) | hx
    · exact .inl (inRange_sub h.nw (by decide) hw)
    · exact .inl (inRange_sub h.nw (by decide) hw)
    · obtain ⟨j, hj, hq⟩ := hw
      exact .inr (.inl ⟨_, List.mem_of_getElem? (mb_pg hj), hq⟩)
    · exact .inr (.inl ⟨_, List.mem_of_getElem? (mb_ch d M), hw⟩)
    · exact .inr (.inl ⟨_, List.mem_of_getElem? (mb_ed d M), hw⟩)
    · exact .inr (.inr (.inl hx))
  · rw [h.blocks] at hb
    exact inMem_of h.inv hb hi

end WrIn

end

end X86.Pilot.ExecScalarsLink
