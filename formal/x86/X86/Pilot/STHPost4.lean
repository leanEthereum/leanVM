module

public import X86.Pilot.STHPost3

/-!
# `Hints::push`'s postcondition: a miss

`missCase`: after a miss (`Hints::stream` pushed the name's copy and an empty stream, `MCtx`) the push into that
stream (`Ctx` at index `hs.length`) gives `HPush.Post`'s hints, separation and new blocks; data memory outside the old
blocks stays data memory.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

/-- The new stream has no block. -/
theorem MCtx.cap0 {m1 mS : MachineData} {hs : List Strm} {e q : BitVec 64} (c : MCtx m1 mS hs e q) :
    blkAt mS.dmem (sA mS.dmem (STStream.vOf m1) hs.length) 24 = 0 := by
  obtain ⟨-, -, -, -, -, hel⟩ := c.geo
  have hj1 := elem_of hel (Nat.lt_succ_self _)
  rw [List.getElem?_append_right (by simp [elems]), show hs.length -
    (elems m1.dmem (STStream.ptrM m1) 6 hs.length).length = 0 by simp [elems], List.getElem?_cons_zero] at hj1
  obtain ⟨-, -, -, c2, -, -⟩ := ent6v (Option.some.inj hj1)
  unfold blkAt capAt sA hEnt
  rw [c2]
  simp

section
variable {K : Nat} {hs : List Strm} {m m1 mS m' : MachineData}

/-- **A miss.** -/
theorem missCase (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1)
    (hsv : SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1))) (hidx : STStream.idxOf m1 = none)
    (hpp : STStream.PushPost m1 mS)
    (hvp : STPush.VPush (reg mS .rax) (STPush.ewords m) mS.dmem m'.dmem (InRange (STPush.W m) (stack + 328)))
    (hko : KeptOut mS.dmem m'.dmem (InRange (ptrAt mS.dmem (reg mS .rax)) (blkAt mS.dmem (reg mS .rax) 24))) :
    P3 hs m m' ∧ KO hs m m' := by
  have F := far_of hsz h
  obtain ⟨H1, B1, KE1, BE1⟩ := hints1' hsz hK h hA
  obtain ⟨q, pp⟩ := pp_iff.mp hpp
  have hv : STStream.vOf m1 = HPush.hOf m := hA.rdi
  obtain ⟨ce1, pe1, le1⟩ := hdr_at (x := HPush.eOf m) (x' := HPush.eOf m) KE1 (Nat.le_refl _)
  have eB1 : blkR m1.dmem (HPush.eOf m) 16 = blkR m.dmem (HPush.eOf m) 16 := blkR_eq ce1 pe1 16
  have hB1 : blkR m1.dmem (HPush.hOf m) 48 = blkR m.dmem (HPush.hOf m) 48 := by
    obtain ⟨c, p, -⟩ := hdr_at (x := HPush.hOf m) (x' := HPush.hOf m) (kb1 hK h hA h.hMap.2 F.hW) (Nat.le_refl _)
    exact blkR_eq c p 48
  have far : ∀ r ∈ (HPush.hOf m, 24) :: (HPush.eOf m, 24) :: blkR m.dmem (HPush.eOf m) 16 ::
      hBlksOf m.dmem (HPush.hOf m) hs, r.2 ≠ 0 → NoWrap r.1 r.2 ∧ Apart r.1 r.2 (W K m) (stack + K + 8) := by
    intro r hr h0
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨h.hMap.2, F.hW⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨h.eMap.2, F.eW⟩
    · exact blkFar hsz h hr h0
  have c : MCtx m1 mS hs (HPush.eOf m) q := by
    refine ⟨by rw [hv]; exact H1, by rw [hv, B1, eB1]; exact sepB h, by rw [hv]; exact h.hMap.1.of_kept hA.kept,
      by rw [hv]; exact h.hMap.2, by rw [hv]; exact F.hG, h.eMap.1.of_kept hA.kept, h.eMap.2, (eFar hsz h).2,
      vec_keep h.evec (by decide) KE1 BE1, fun r hr t ht => ?_, pp, ?_⟩
    · rw [hv, B1, eB1] at hr
      exact (notWin hK h hA (far r hr (by omega)).1 (far r hr (by omega)).2 ht).2
    · have := h.fit.1
      unfold STStream.nOf HPush.nlOf at *
      rw [hA.rdx]
      omega
  obtain ⟨kE, bE⟩ := c.eK
  obtain ⟨ce, pe, le⟩ := hdr_at (x := HPush.eOf m) (x' := HPush.eOf m) kE (Nat.le_refl _)
  have eB : blkR mS.dmem (HPush.eOf m) 16 = blkR m.dmem (HPush.eOf m) 16 := (blkR_eq ce pe 16).trans eB1
  have eV : vecV mS.dmem (HPush.eOf m) = vecV m.dmem (HPush.eOf m) :=
    (vecV_move c.ev pe le bE).trans (vecV_move h.evec pe1 le1 BE1)
  have eW : hw3 mS.dmem (HPush.eOf m) = STPush.ewords m := by
    unfold hw3
    rw [ce, word_at kE (o := 8) (by decide), word_at kE (o := 16) (by decide), ce1, word_at KE1 (o := 8) (by decide),
      word_at KE1 (o := 16) (by decide)]
    rfl
  have hlen := lenM1 hsz hK h hA
  have hr : reg mS .rax = sA mS.dmem (HPush.hOf m) hs.length := by
    rw [pp.2.2.2.2.2.2.2.2, hv, hlen]
    unfold sA hEnt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hr] at hvp hko
  rw [← eW] at hvp
  have nm : nm1 m1 = HPush.nameOf m := by
    have hnm : STStream.nmOf m1 = HPush.nmOf m := hA.rsi
    have hn : STStream.nOf m1 = HPush.nlOf m := by unfold STStream.nOf HPush.nlOf; rw [hA.rdx]
    unfold nm1 HPush.nameOf
    rw [bytesAt_eq, hnm, hn]
    by_cases h0 : HPush.nlOf m = 0
    · rw [h0]
      rfl
    · exact List.map_congr_left fun i hi => by
        rw [kb1 hK h hA h.nMap.2 (F.nW h0) i (List.mem_range.mp hi)]
  have hv1 := c.hints1
  have hs1 := c.sep1
  have hn1 := c.new1
  rw [hv] at hv1 hs1 hn1
  rw [B1] at hn1
  have kept1 : ∀ p, ¬InRange (blkR m.dmem (HPush.hOf m) 48).1 (blkR m.dmem (HPush.hOf m) 48).2 p →
      (m.dmem.get? p).isSome → (mS.dmem.get? p).isSome := fun p hp hs' => by
    refine hsv.2.1 p (fun h' => hp ?_) (hA.kept p hs')
    rw [← hB1]
    unfold STStream.ptrM STStream.blkM at h'
    rw [hv] at h'
    exact h'
  have nO : ∀ {a : BitVec 64} {n : Nat}, SR (a, n) (blkR m.dmem (HPush.hOf m) 48) → NoWrap a n →
      ∀ t < n, ¬InRange (blkR m.dmem (HPush.hOf m) 48).1 (blkR m.dmem (HPush.hOf m) 48).2 (a + BitVec.ofNat 64 t) :=
    fun hs' hN => notIn_of_sr hs' hN fun h0 => (blks_own h.hints _ mem_blk0 h0).2.1
  obtain ⟨s1, -⟩ := sep_cons.mp (sepE h)
  have c' : Ctx mS.dmem m'.dmem (HPush.hOf m) (HPush.eOf m) (hs ++ [(nm1 m1, [])]) hs.length
      (InRange (STPush.W m) (stack + 328)) := by
    refine ⟨hv1, by simp, hs1, fun t ht => kept1 _ (nO (s1 _ (List.mem_cons_of_mem _ mem_blk0)) h.hMap.2 t ht)
      (h.hMap.1 t ht), h.hMap.2, F.hG, vec_keep c.ev (by decide) kE bE, hvp, fun r hr t ht hw => ?_,
      hko⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (notWin hK h hA h.hMap.2 F.hW ht).1 hw
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [eB] at ht hw
      exact (notWin hK h hA (far _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by omega)).1 (far _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega)).2
        ht).1 hw
    rcases hn1 r hr t ht with ⟨r', hr', hin⟩ | hnone
    · obtain ⟨t', ht', he⟩ := PushSiteKit.of_inRange hin
      rw [he] at hw
      have hf := far r' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))) (by omega)
      exact (notWin hK h hA hf.1 hf.2 ht').1 hw
    · obtain ⟨b, hb'⟩ : ∃ b, b = r.1 + BitVec.ofNat 64 t := ⟨_, rfl⟩
      rw [← hb'] at hw hnone
      have hb := winK hK h hA (.inl hw)
      have w0 := h.stk.wNw
      unfold NoWrap at w0
      have e2 : W K m + BitVec.ofNat 64 (b.toNat - (W K m).toNat) = b := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      have := h.stk.wMap _ (show b.toNat - (W K m).toNat < stack + K + 8 by omega)
      rw [e2, STPush.none_of_kept hA.kept hnone] at this
      exact absurd this (by decide)
  obtain ⟨p1, p2, p3⟩ := c'.post
  have hp : hsI (hs ++ [(nm1 m1, [])]) hs.length (vecV mS.dmem (HPush.eOf m)) =
      hPush hs (HPush.nameOf m) (vecV m.dmem (HPush.eOf m)) := by
    rw [eV, nm, hPush_miss (by rw [← idx_eq hsz hK h hA]; exact hidx)]
  rw [hp] at p1 p2 p3
  refine ⟨⟨p1, p2, fun r hr t ht => ?_⟩, fun p hp' hs' => ?_⟩
  · rcases p3 r hr t ht with ⟨r', hr', hin⟩ | hnone
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [eB] at hin
        exact .inl ⟨_, List.mem_cons_self, hin⟩
      · obtain ⟨t', ht', he⟩ := PushSiteKit.of_inRange hin
        rw [he]
        rcases hn1 r' hr' t' ht' with h1 | h1
        · obtain ⟨r'', hr'', hin'⟩ := h1
          exact .inl ⟨r'', List.mem_cons_of_mem _ hr'', hin'⟩
        · exact .inr (STPush.none_of_kept hA.kept h1)
    · by_cases hO : InRange (blkR m.dmem (HPush.hOf m) 48).1 (blkR m.dmem (HPush.hOf m) 48).2
        (r.1 + BitVec.ofNat 64 t)
      · exact .inl ⟨_, List.mem_cons_of_mem _ mem_blk0, hO⟩
      · refine .inr ?_
        rcases e1 : m.dmem.get? (r.1 + BitVec.ofNat 64 t) with _ | x
        · rfl
        · have := kept1 _ hO (by rw [e1]; rfl)
          rw [hnone] at this
          exact absurd this (by decide)
  · refine hko p (fun hin => ?_) (kept1 p (fun h' => hp' ⟨_, mem_blk0, h'⟩) hs')
    rw [← hv, c.cap0] at hin
    unfold InRange at hin
    omega

end

end

end X86.Pilot.STHPush
