module

public import X86.Pilot.AddProdTail

/-!
# `constraints::Form::add_product`: the memory at the tail jump

`Mid` from a found group (`mid_found`: only the pushes written) and from a pushed one (`mid_new`).
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

theorem firstKey_spec {c : BitVec 64} : ∀ {xs : List (List (BitVec 64))}, firstKey c xs < xs.length →
    (xs.getD (firstKey c xs) []).head? = some c
  | [], h => absurd h (by simp)
  | x :: xs, h => by
    by_cases hx : x.head? = some c
    · simp only [firstKey, hx, ↓reduceIte, List.getD_cons_zero]
    · simp only [firstKey, hx, ↓reduceIte, List.getD_cons_succ, List.length_cons] at h ⊢
      exact firstKey_spec (by omega)

section
variable [AllocModel]

/-- A vector with no capacity. -/
theorem vecAt_empty {d : DataMem} {v : BitVec 64} {e : Nat} (hc : capAt d v = 0) (hl : lenAt d v = 0) :
    VecAt d v e :=
  ⟨by rw [hc, hl]; exact Nat.le_refl _, by rw [hc]; omega, fun h => absurd hc h⟩

omit [AllocModel] in
theorem g_key {m : MachineData} (hg : gOf m < lenM m) : word m.dmem (slot m (gOf m)) = mnOf m := by
  have h := firstKey_spec (c := mnOf m) (xs := xsOf m) (by unfold gOf at hg; simpa [xsOf, elems] using hg)
  rw [show firstKey (mnOf m) (xsOf m) = gOf m from rfl, xs_key hg] at h
  exact Option.some.inj h

/-- **A pushed group**: the new slot's terms empty. -/
theorem mid_new {m : MachineData} (hpre : Pre m) {d0 : DataMem} (h : MP m d0) : Mid m d0 := by
  obtain ⟨hg, hV, hl, hxs, hnew, hR, hbW, hko, hfr⟩ := h
  have hgn : ¬gOf m < lenM m := by omega
  have hW : ∀ o, o < 4 → word d0 (ptrAt d0 (gv m) + BitVec.ofNat 64 (32 * lenM m) + BitVec.ofNat 64 (8 * o)) =
      [mnOf m, 0, 8, 0].getD o 0 := fun o ho => by
    rw [← hnew, elem_eq, show 32 * lenM m = 8 * (4 * lenM m) by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ho, Option.map_some,
      Option.getD_some]
  have hL : linV d0 m = ptrAt d0 (gv m) + BitVec.ofNat 64 (32 * lenM m) + BitVec.ofNat 64 (8 * 1) := by
    unfold linV slotAt; rw [hg]
  have hc : capAt d0 (linV d0 m) = 0 := by
    unfold capAt; rw [hL, hW 1 (by decide)]; rfl
  have hp : ptrAt d0 (linV d0 m) = 8 := by
    unfold ptrAt; rw [hL, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 1 + 8 = 8 * 2 by rfl, hW 2 (by decide)]
    rfl
  have hn : lenAt d0 (linV d0 m) = 0 := by
    unfold lenAt; rw [hL, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 1 + 16 = 8 * 3 by rfl, hW 3 (by decide)]
    rfl
  have hb0 : linBlk0 m = 0 := by unfold linBlk0; simp only [hgn, ↓reduceIte]
  refine ⟨hV, by rw [hl]; simp only [hgn, ↓reduceIte], fun t ht => ?_, ?_, vecAt_empty hc hn, ?_, ?_,
    fun h => absurd hb0 h, hbW,
    fun h => absurd hc h, fun h => absurd hc h, fun h => absurd hc h, fun _ => by rw [hc]; decide, fun i hi => ?_,
    fun q h1 h2 => hR.2.2 q (fun _ => h1) h2, hko, hfr, AddTerm.keepM hko hpre.stk.wMap (oldW hpre)⟩
  · have e := congrArg (fun l => l.getD t []) hxs
    simp only [AddTerm.elems_getD ht] at e
    rw [e]
    unfold xsOf
    exact AddTerm.elems_getD ht
  · have := hW 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold slotAt; rw [hg]; exact this
  · rw [hn]; unfold linXs; simp only [hgn, ↓reduceIte]; rfl
  · unfold blkAt; rw [hc, hb0]; rfl
  · by_cases ho : InRange (ptrM m) (blkM m) (ptrAt d0 (gv m) + BitVec.ofNat 64 i)
    · exact .inr (.inl ho)
    · exact .inl (hR.1 i hi ho)

/-- **A found group**: only the pushes written, the group's terms as `LinOk` says. -/
theorem mid_found {m : MachineData} (hpre : Pre m) {d0 : DataMem} (h : MF m d0) : Mid m d0 := by
  obtain ⟨hg, hfr0, hk⟩ := h
  have hfr : SameOutside m.dmem d0 (InRange (B m) 80) := hfr0.mono fun q h => B32_in hpre h
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hfr hk
  have hL := hpre.lin hg
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  have hcap : capAt d0 (gv m) = capM m := by unfold capAt capM capAt; rw [hv0]
  obtain ⟨-, -, o3, o4, o5, o6⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  have hblk : blkM m = capM m * 32 := by unfold blkM blkAt; exact AddTerm.if_neg' hc
  have hout := blk_outB hpre hc
  have hlv : linV d0 m = linV0 m := by unfold linV slotAt linV0 slot; rw [hv8]
  obtain ⟨sM, sN, sB, sV, se⟩ := slot_ok hpre hg
  have hlw : ∀ o, o + 8 ≤ 24 →
      word d0 (linV0 m + BitVec.ofNat 64 o) = word m.dmem (linV0 m + BitVec.ofNat 64 o) :=
    fun o ho => hfr.word fun i hi => by
      unfold linV0
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      unfold NoWrap at sN
      unfold Apart at sB
      range_omega
  have hc0 : capAt d0 (linV0 m) = lcap m := by
    unfold capAt lcap capAt; rw [← BitVec.add_zero (linV0 m), ← hlw 0 (by decide)]
  have hp0 : ptrAt d0 (linV0 m) = lptr m := hlw 8 (by decide)
  have hn0 : lenAt d0 (linV0 m) = lenAt m.dmem (linV0 m) := by unfold lenAt; rw [hlw 16 (by decide)]
  have hlive : ∀ q, live d0 q = live m.dmem q := GrowKit.live_of_same hfr fun i hi => by range_omega
  have hlin : lcap m ≠ 0 → ∀ i < lcap m * 24, ¬InRange (B m) 80 (lptr m + BitVec.ofNat 64 i) := fun h i hi => by
    obtain ⟨-, -, -, p4, -, -⟩ := hL.vec.own h
    have := hL.bW h
    unfold NoWrap at p4
    unfold Apart at this
    unfold lcap lptr at *
    range_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hlv, hv8, hcap]
  · exact hV
  · rw [hv16]; simp only [hg, ↓reduceIte]
  · intro t ht
    unfold elem
    refine List.map_congr_left fun i hi => hfr.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := bound (w := 4) (n := lenM m) ht (List.mem_range.mp hi) hj
    exact hout _ (by unfold lenM capM at *; omega)
  · unfold slotAt
    rw [hv8]
    show word d0 (slot m (gOf m)) = mnOf m
    rw [hfr.word fun i hi => not_inRange_of_apart (sB.mono (Nat.le_refl _) (by decide)) sN
      ((frame_ok hpre.stk).2.mono (by decide)) (by omega)]
    exact g_key hg
  · exact hL.vec.keep (by rw [← BitVec.add_zero (linV0 m), hlw 0 (by decide)]) hp0 hn0 hlive hk
  · rw [hp0, hn0]
    unfold linXs
    simp only [hg, ↓reduceIte]
    by_cases h0 : lcap m = 0
    · have := hL.vec.le
      have e : lenAt m.dmem (linV0 m) = 0 := by unfold lcap at h0; omega
      rw [e]; rfl
    · refine elems_keep hfr fun i hi => hlin h0 i ?_
      have := hL.vec.le
      unfold lcap at *
      omega
  · unfold blkAt linBlk0 blkAt; simp only [hg, ↓reduceIte, hc0]; rfl
  · intro _; unfold linP0; simp only [hg, ↓reduceIte, hp0]; rfl
  · exact bW
  · rw [hc0, hp0]; exact hL.bW
  · rw [hc0, hp0]; exact hL.bB
  · rw [hc0, hp0]; exact hL.bV
  · rw [hc0, hn0]; exact hL.fit
  · intro i hi
    refine .inr (.inl ?_)
    rw [hblk]
    have o4' : NoWrap (ptrM m) (capM m * 32) := o4
    unfold NoWrap at o4'
    rw [inRange_iff o4', toNat_add_ofNat _ _ (by omega)]
    omega
  · exact fun q _ _ => hlive q
  · exact KeptOut.of_kept hk _
  · exact hfr.mono fun q h => .inr (.inr (.inr (.inr (B_in hpre h))))
  · exact hpre.stk.wMap.of_kept hk

end

end

end X86.Pilot.AddProd
