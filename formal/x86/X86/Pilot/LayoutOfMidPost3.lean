module

public import X86.Pilot.LayoutOfMidPost2

/-!
# `cpu::layout::layout_of`: the new blocks of a `table_blocks` call

A new padding's bytes are bytes the blocks read (`pad_ym`); `table_blocks`' element `i` of the side's `Vec<Block>`
read from its words (`elem_get`, `elems_get`); the new block of flush `j` is `tblock` of the side's coordinates `j`
(`newBlock`): its `Vec<Coord>` moved in, its padding `coord_at` of each coordinate on the table's row.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

theorem elem_get (d : DataMem) (p : BitVec 64) {w i k : Nat} (hk : k < w) :
    (elem d p w i)[k]? = some (word d (p + BitVec.ofNat 64 (8 * (w * i + k)))) := by
  simp [elem, hk]

theorem elems_get {d : DataMem} {p : BitVec 64} {w n : Nat} {L : List (List (BitVec 64))} (h : elems d p w n = L)
    {i : Nat} (hi : i < n) : L[i]? = some (elem d p w i) := by
  rw [← h]; simp [elems, hi]

/-- A block's word `o` at `p + 80 i`, as element `i`'s. -/
theorem blk_off (p : BitVec 64) (i o : Nat) :
    p + BitVec.ofNat 64 (80 * i) + BitVec.ofNat 64 (8 * o) = p + BitVec.ofNat 64 (8 * (10 * i + o)) := by
  rw [off2]; congr 2; omega

variable [XHost] [AllocModel]

section
variable {m md : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {d' : DataMem} {ps : Nat → BitVec 64}

/-- **A new padding's byte** is a byte the blocks read. -/
theorem pad_ym (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps)
    (hvo : TableBlocks.outOf md = vo m s) {j : Nat} (hj : j < (css m t s).length)
    (hz : TableBlocks.hlen md j ≠ 0) {b : Nat} (hb : b < 8 * TableBlocks.hlen md j) :
    YM m (s + 1) d' (ps j + BitVec.ofNat 64 b) := by
  obtain ⟨-, ⟨pn, pf, pm, pg⟩, -, -⟩ := (hx.pads.1 j hj).2 hz
  have pf' : ¬OBs m s md.dmem (ps j + BitVec.ofNat 64 b) → md.dmem.get? (ps j + BitVec.ofNat 64 b) = none := by
    have := pf b hb; unfold TableBlocks.ptrM TableBlocks.blkM at this; rw [hvo] at this; exact this
  obtain ⟨r1, r2, -⟩ := hx.rowH hpre hms hs
  have hrow := hms.row
  -- The byte is in the side's old buffer, or not data memory before the call.
  have key : ∀ (A : BitVec 64) (n : Nat), NoWrap A n → Mapped md.dmem A n →
      (∀ hc : capAt md.dmem (vo m s) ≠ 0, Apart A n (ptrAt md.dmem (vo m s)) (capAt md.dmem (vo m s) * 80)) →
      ¬InRange A n (ps j + BitVec.ofNat 64 b) := fun A n hA hm hap => by
    by_cases hO : OBs m s md.dmem (ps j + BitVec.ofNat 64 b)
    · obtain ⟨hc, hin⟩ := in_blk hO
      exact ap_out (hap hc) hA ((hms.buf s hs).2.2.2 hc).2.2.2.1 hin
    · exact notIn_fresh hm (pf' hO)
  refine ⟨?_, pm b hb, not_inRange_of_apart pg pn AllocModel.base_nw hb, ?_, fun i hi hc => ?_,
    fun i hi hsi hc => ?_⟩
  · by_cases hO : OBs m s md.dmem (ps j + BitVec.ofNat 64 b)
    · obtain ⟨hc, hin⟩ := in_blk hO
      obtain ⟨i, hi, e⟩ := in_off' hin
      rw [e]
      exact ((hms.buf s hs).2.2.2 hc).2.2.2.2.2 i hi
    · exact fresh_of_kept hms.kp (pf' hO)
  · rw [r1, r2]
    exact key _ _ hrow.nw hrow.map fun hc => hms.rb s hs hc
  · by_cases hne : i = s
    · subst hne
      have hnw := (hx.vec.own hc).2.2.2.1
      exact not_inRange_of_apart (hx.padB j hj hz) pn hnw hb
    · obtain ⟨c1, c2, -⟩ := hx.hdrO hpre hms hs hi hne
      rw [c1] at hc
      rw [c1, c2]
      obtain ⟨-, -, -, b4⟩ := hms.buf i hi
      exact key _ _ (b4 hc).2.2.2.1 (b4 hc).2.2.1 fun hc' => hms.ap i hi s hs hne hc hc'
  · obtain ⟨c1, c2, -⟩ := hx.hdrV hpre hms hs i
    rw [c1] at hc
    rw [c1, c2]
    obtain ⟨-, -, o3, o4, -, -⟩ := (hms.vv i hi (by omega_only [hsi])).own hc
    exact key _ _ o4 o3 fun hc' => hms.vb i hi s hs (by omega_only [hsi]) hc hc'

/-- **A byte the blocks read keeps its value** through the call. -/
theorem ym_keep (hs : s < 3) (hx : TBX m md t s d' ps) {a : BitVec 64}
    (ha : YM m s md.dmem a) : d'.get? a = md.dmem.get? a :=
  hx.keep a ha.2.1 (.inl ha.1) (notIn_blk (ha.2.2.2.2.1 s hs)) (notIn_blk (ha.2.2.2.2.2 s hs (Nat.le_refl _)))
    ha.2.2.1

/-- **A coordinate read through the call.** -/
theorem coord_succ (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps)
    {q : BitVec 64} {c : Coord} (hc : CoordAt md.dmem (YM m s md.dmem) q c)
    (htop : ∀ b < 32, YM m s md.dmem (q + BitVec.ofNat 64 b)) : CoordAt d' (YM m (s + 1) d') q c := by
  have hf : SameOutside md.dmem d' (fun a => d'.get? a ≠ md.dmem.get? a) := fun a ha => Classical.byContradiction ha
  exact CoordAt.mono (fun a ha => ym_succ hpre hms hs hx ha)
    (CoordAt.congr hf (fun a ha _ hx' => hx' (ym_keep hs hx ha)) hc fun b hb hx' =>
      hx' (ym_keep hs hx (htop b hb)))

end

/-- **The new block of flush `j`**: `tblock` of the side's coordinates `j`. -/
theorem newBlock {k : Nat} {m : MachineData} (hpre : Pre m) (htp : TPre m) {t : Nat} {d0 : DataMem} {s : Nat}
    {st : MachineState} (h : TBc k m t d0 s st) {d' : DataMem} {ps : Nat → BitVec 64}
    (hx : TBX m st.data t s d' ps) {j : Nat} (hj : j < (css m t s).length) {p : BitVec 64}
    (hw : ∀ o < 10, some (word d' (p + BitVec.ofNat 64 (8 * o))) = (TableBlocks.blockW st.data j (ps j))[o]?) :
    BlockAt d' (YM m (s + 1) d') p (tblock (LeafCoord.gpw m) (rowsOf m) t (css m t s)[j]) := by
  have hms := h.ms
  have hs := h.s3
  have ht := hms.t6
  obtain ⟨vO, vP, vN, -, -, -, -, vsi⟩ := tbView h
  obtain ⟨hhd, hl, hv, hc⟩ := tbCoord h hj
  have hl63 := hv.l63
  have w0 : word d' p = 1 := by
    have := hw 0 (by decide); rw [Nat.mul_zero, BitVec.add_zero] at this; exact Option.some.inj this
  have w1 : word d' (p + BitVec.ofNat 64 8) = BitVec.ofNat 64 t := (Option.some.inj (hw 1 (by decide))).trans h.rsi
  have w3 : word d' (p + BitVec.ofNat 64 24) = word st.data.dmem (TableBlocks.hd st.data j + 8#64) :=
    Option.some.inj (hw 3 (by decide))
  have w4 : word d' (p + BitVec.ofNat 64 32) = BitVec.ofNat 64 ((css m t s)[j]).length :=
    (Option.some.inj (hw 4 (by decide))).trans hv.len
  have w6 : word d' (p + BitVec.ofNat 64 48) = ps j := Option.some.inj (hw 6 (by decide))
  have w7 : word d' (p + BitVec.ofNat 64 56) = BitVec.ofNat 64 ((css m t s)[j]).length :=
    (Option.some.inj (hw 7 (by decide))).trans hv.len
  have w8 : word d' (p + BitVec.ofNat 64 64) = BitVec.ofNat 64 (tauOf m t) :=
    (Option.some.inj (hw 8 (by decide))).trans h.rdx
  have w9 : word d' (p + BitVec.ofNat 64 72) = rowW m t := (Option.some.inj (hw 9 (by decide))).trans h.rcx
  have hp16 : PushKit.ptrAt d' (p + 16#64) = word st.data.dmem (TableBlocks.hd st.data j + 8#64) := by
    unfold PushKit.ptrAt; rw [off2]; exact w3
  have hp40 : PushKit.ptrAt d' (p + 40#64) = ps j := by unfold PushKit.ptrAt; rw [off2]; exact w6
  have hbase : TableBlocks.baseOf st.data = baseT t := by
    unfold TableBlocks.baseOf; rw [vsi]; exact base_w hpre hms.fr ht
  refine ⟨w0, fun o ho => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, w8, ?_⟩
  · cases ho; exact w1
  · unfold lenAt; rw [off2, w4]; exact lt64 (by omega_only [hl63])
  · have hi' : i < (css m t s)[j].length := hi
    rw [hp16]
    exact coord_succ hpre hms hs hx (hv.c i hi) fun b hb => by rw [off2]; exact hv.y _ (by omega_only [hi', hb])
  · rw [hp16]; exact ym_succ hpre hms hs hx (hv.y i hi)
  · unfold lenAt; rw [off2, w7]; simp only [tblock, List.length_map]; exact lt64 (by omega_only [hl63])
  · simp only [tblock, List.length_map] at hi ⊢
    have hz : TableBlocks.hlen st.data j ≠ 0 := by rw [hl]; omega_only [hi]
    obtain ⟨-, -, -, hval⟩ := (hx.pads.1 j hj).2 hz
    rw [hp40, hval i (by rw [hl]; exact hi), List.getElem_map]
    unfold TableBlocks.val
    rw [hc i hi, hbase, vP]
    have hcs := hv.c i hi
    refine LeafCoord.coordAt_congr hcs (cssOk hpre htp ht hs hj hi).2 (gpw_eq hpre hms.fr) fun x hx' => ?_
    exact hms.row.val x hx'
  · simp only [tblock, List.length_map] at hi
    have hz : TableBlocks.hlen st.data j ≠ 0 := by rw [hl]; omega_only [hi]
    rw [hp40]
    exact pad_ym hpre hms hs hx vO hj hz (by rw [hl]; exact hi)
  · show word d' (p + 72#64) = BitVec.ofNat 64 (rowW m t).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact w9

end

end X86.Pilot.LayoutOf
