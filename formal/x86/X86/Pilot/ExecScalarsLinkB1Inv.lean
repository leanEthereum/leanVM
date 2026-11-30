module

public import X86.Pilot.ExecScalarsLinkB1
public import X86.Pilot.ExecScalarsReadDec
public import X86.Pilot.ExecScalarsMvKeep

/-!
# `cpu::execute::execute_scalars`: a change to one of the `Mem`'s blocks, the invariant and the effect

Through `OneB`: the decoded `Mem`'s cells, `used`, `counts` and unwritten reads kept (`cells`, `usedW`, `countsW`,
`unreadW`), the other vectors and the links (`vec`, `pairs`, `links`, `half`); `memInv` assembles `MemInv` after from
the changed block's structure, `eff` the change as a `MemEff`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsLiveKit X86.Pilot.ExecScalarsMvKeep

@[expose] public section

variable [AllocModel]

namespace OneB

variable {s d : DataMem} {M : BitVec 64} {k o n : Nat} {B0 B1 : BitVec 64 × Nat} {Y : BitVec 64 → Prop}
  (h : OneB s d M k o n B0 B1 Y)
include h

/-- `UsedOk` after. -/
theorem used : UsedOk d M := by
  obtain ⟨-, -, hl, -⟩ := h.pages
  have hon := h.on
  have e : word d (at' M 128) = word s (at' M 128) :=
    (h.hdrAg (o' := 128) (l := 8) (by decide) (by omega)).wd (Nat.le_refl 8)
  unfold UsedOk usedAt
  rw [show M + BitVec.ofNat 64 128 = at' M 128 from rfl, e, hl]
  exact h.inv.used

/-- A vector's block among the others: its first `len` elements kept. -/
theorem vblkAg {o' e j : Nat} (hv : VecAt s (at' M o') e) (hj : j ≠ lenAt s M + k)
    (hb : (memBlocks s M)[j]? = some (vblk s (at' M o') e)) :
    Agree s d (ptrAt s (at' M o')) (e * lenAt s (at' M o')) := fun i hi => by
  have hle := hv.le
  have hc0 : capAt s (at' M o') ≠ 0 := fun h0 => by
    rw [h0] at hle
    have : lenAt s (at' M o') = 0 := by omega
    rw [this] at hi
    omega
  have hm : e * lenAt s (at' M o') ≤ capAt s (at' M o') * e := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hle
  refine h.blkA hj hb i ?_
  show i < blkAt _ _ _
  unfold blkAt
  simp only [hc0, ↓reduceIte]
  omega

/-- **Another vector** after. -/
theorem vec {o' e j : Nat} (hv : VecAt s (at' M o') e) (he : 0 < e) (hj : j ≠ lenAt s M + k)
    (hb : (memBlocks s M)[j]? = some (vblk s (at' M o') e)) (hl : o' + 24 ≤ 144) (hd : o' + 24 ≤ o ∨ o + n ≤ o') :
    VecAt d (at' M o') e := by
  have eb : ∀ h0 : capAt s (at' M o') ≠ 0, blkAt s (at' M o') e = capAt s (at' M o') * e := fun h0 => by
    unfold blkAt
    simp [h0]
  refine vecAt_keepL hv (h.hdrAg hl hd) (fun h0 => ?_) fun h0 => ?_
  · have := h.blkA hj hb
    unfold vblk at this
    rw [eb h0] at this
    exact this
  · exact h.liveB hj hb (by
      show blkAt _ _ _ ≠ 0
      rw [eb h0]
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h0) he))

/-- Another `Vec<(u32, u32)>`'s elements and length kept. -/
theorem pairs {o' j : Nat} (hv : VecAt s (at' M o') 8) (hj : j ≠ lenAt s M + k)
    (hb : (memBlocks s M)[j]? = some (vblk s (at' M o') 8)) (hl : o' + 24 ≤ 144) (hd : o' + 24 ≤ o ∨ o + n ≤ o') :
    pairAt d (ptrAt d (at' M o')) (lenAt d (at' M o')) = pairAt s (ptrAt s (at' M o')) (lenAt s (at' M o')) ∧
      lenAt d (at' M o') = lenAt s (at' M o') := by
  obtain ⟨-, hp, hl'⟩ := vec_hdr (h.hdrAg hl hd)
  rw [hp, hl']
  exact ⟨funext fun i => pairAt_congr (h.vblkAg hv hj hb) i, rfl⟩

/-- **The cells** kept. -/
theorem cells : (memOf d M).cell = (memOf s M).cell := by
  obtain ⟨-, -, hl, hpp⟩ := h.pages
  have hon := h.on
  funext c
  show (if c / 65536 < lenAt d M then cellOf d (cellAddr d M c) else .unw) =
    (if c / 65536 < lenAt s M then cellOf s (cellAddr s M c) else .unw)
  rw [hl]
  by_cases hc : c / 65536 < lenAt s M
  · simp only [hc, ↓reduceIte]
    have ea : cellAddr d M c = cellAddr s M c := by
      unfold cellAddr
      rw [hpp _ hc]
    rw [ea]
    have hA := h.blkA (by omega) (mb_pg hc)
    exact cellOf_congr fun i hi => by
      rw [cell_add]
      exact hA _ (by omega)
  · simp only [hc, ↓reduceIte]

theorem usedW : (memOf d M).used = (memOf s M).used := by
  have hon := h.on
  show (word d (at' M 128)).toNat = (word s (at' M 128)).toNat
  rw [(h.hdrAg (o' := 128) (l := 8) (by decide) (by omega)).wd (Nat.le_refl 8)]

theorem countsW : (memOf d M).counts = (memOf s M).counts := by
  have hon := h.on
  show ExecScalarsDec.u32 d (at' M 136) = ExecScalarsDec.u32 s (at' M 136)
  unfold ExecScalarsDec.u32
  rw [Agree.wdN (h.hdrAg (o' := 136) (l := 4) (by decide) (by omega)) (Nat.le_refl 4)]

theorem unreadW : (memOf d M).unread = (memOf s M).unread := by
  have hon := h.on
  show u32s d (ptrAt d (at' M 104)) (lenAt d (at' M 104)) = u32s s (ptrAt s (at' M 104)) (lenAt s (at' M 104))
  obtain ⟨-, hp, hl'⟩ := vec_hdr (h.hdrAg (o' := 104) (l := 24) (by decide) (by omega))
  rw [hp, hl']
  exact u32s_congr (h.vblkAg h.inv.unread (j := lenAt s M + 4) (by omega) (mb_rd s M))

theorem unread : VecAt d (at' M 104) 4 := by
  have hon := h.on
  exact h.vec h.inv.unread (by decide) (j := lenAt s M + 4) (by omega) (mb_rd s M) (by decide) (by omega)

/-- **The links**, another block changed: kept. -/
theorem links (hk : k ≠ 1) : GPowX.MapOk d (at' M 24) ∧ mapOf d (at' M 24) = mapOf s (at' M 24) ∧
    GPowX.mN d (at' M 24) = GPowX.mN s (at' M 24) ∧ GPowX.mL d (at' M 24) = GPowX.mL s (at' M 24) := by
  have hon := h.on
  have hA := h.hdrAg (o' := 24) (l := 32) (by decide) (by omega)
  have hT := h.blkA (j := lenAt s M + 1) (by omega) (mb_lk s M)
  have eN : GPowX.mN d (at' M 24) = GPowX.mN s (at' M 24) := by
    unfold GPowX.mN
    rw [Agree.atR hA (o := 16) (by decide)]
  have eL : GPowX.mL d (at' M 24) = GPowX.mL s (at' M 24) := by
    unfold GPowX.mL
    rw [Agree.atR hA (o := 24) (by decide)]
  refine ⟨(h.inv.links.keep (d' := d) (X := fun q => d.get? q ≠ s.get? q)
    (fun q hq => Classical.byContradiction fun hc => hq hc) (fun q hq => ⟨fun hin => ?_, fun hn hin => ?_⟩)
    fun hn => h.liveB (by omega) (mb_lk s M) (by show 24 * _ ≠ 0; omega)).1, mapOf_congr hA hT, eN, eL⟩
  · obtain ⟨hk', he⟩ := inRange_eq hin
    rw [← he] at hq
    exact hq (hA _ hk')
  · obtain ⟨hk', he⟩ := inRange_eq hin
    rw [← he] at hq
    exact hq (hT _ hk')

/-- **The blocks after are apart.** -/
theorem apart (ht : (memBlocks d M)[lenAt d M + k]? = some B1) : apartL (memBlocks d M) := by
  rw [h.mb_set ht]
  refine apartL_set h.inv.apart fun j hj hji h0 h1 => ?_
  have hb : (memBlocks s M)[j]? = some (memBlocks s M)[j] := List.getElem?_eq_getElem hj
  exact apart_of_bytes (by omega) (by omega) fun q hq hq1 =>
    h.notB1 (blk_some h.inv (List.getElem_mem hj) hq) (fun h2 => mb_disj h.inv hji hb h.b0 hq h2) hq1

/-- **The invariant after**, from the changed block's structure. -/
theorem memInv (ht : (memBlocks d M)[lenAt d M + k]? = some B1) (hlk : GPowX.MapOk d (at' M 24))
    (hch : VecAt d (at' M 56) 8) (hed : VecAt d (at' M 80) 8)
    (hhalf : GPowX.mN d (at' M 24) ≠ 0 → 2 ≤ GPowX.mN d (at' M 24) ∧ GPowX.mL d (at' M 24) < GPowX.mN d (at' M 24)) :
    MemInv d M := by
  have hset := h.mb_set ht
  refine ⟨h.pages.1, h.used, hlk, hch, hed, h.unread, h.apart ht, fun b hb h0 => ?_, hhalf, fun b hb h0 => ?_⟩
  · rw [hset] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, hji, e⟩
    · exact ⟨h.bm, h.bn⟩
    · subst e
      have hb' := List.getElem?_eq_getElem hj
      have ho := h.inv.own _ (List.getElem_mem hj) h0
      exact ⟨Agree.mapped (h.blkA hji hb') ho.1, ho.2⟩
  · rw [hset] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, -, e⟩
    · exact h.bg
    · subst e
      exact h.inv.gh _ (List.getElem_mem hj) h0

/-- **The change as a `Mem` callee's effect**, with `Y` within `X`. -/
theorem eff {X : BitVec 64 → Prop} (hYX : ∀ q, Y q → X q) (ht : (memBlocks d M)[lenAt d M + k]? = some B1)
    {mw : MemW} (hd : memOf d M = mw) (hi : MemInv d M) : MemEff s d M X mw := by
  have hset := h.mb_set ht
  have hon := h.on
  refine ⟨hd, hi, h.same.mono fun q hq => ?_, fun b hb i hi' => ?_, fun q m0 hn hl hmp ho => ?_,
    fun q hq hs => h.kept q (fun h1 => hq ⟨B0, h.b0mem, h1⟩) hs⟩
  · rcases hq with hq | hq | hq | hq | hq
    · exact .inl (inRange_sub h.nw (by omega) hq)
    · exact .inr (.inl ⟨B0, h.b0mem, hq⟩)
    · obtain ⟨hk, he⟩ := inRange_eq hq
      rcases h.fresh _ hk with h1 | h1
      · rw [he] at h1
        exact .inr (.inl ⟨B0, h.b0mem, h1⟩)
      · rw [he] at h1
        exact .inr (.inr (.inr (.inl h1)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inr (.inr (.inl (hYX q hq)))
  · rw [hset] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, -, e⟩
    · rcases h.fresh i hi' with h1 | h1
      · exact .inl ⟨B0, h.b0mem, h1⟩
      · exact .inr h1
    · subst e
      exact .inl (inMem_of h.inv (List.getElem_mem hj) hi')
  · have h0 : (s.get? q).isSome := by
      have := hmp 0 hn
      rwa [BitVec.add_zero] at this
    have hq0 : ¬InRange B0.1 B0.2 q := fun h1 => ho 0 hn (by rw [BitVec.add_zero]; exact ⟨B0, h.b0mem, h1⟩)
    rw [h.live q (fun hz e => hq0 (by rw [e]; exact inRange_base hz))
      fun e => h.notB1 h0 hq0 (by rw [e]; exact inRange_base h.pos)]
    exact hl

end OneB

end

end X86.Pilot.ExecScalarsLink
