module

public import X86.Pilot.DropPgmModel

/-!
# The drop glue of `Program` as a drop callee

`DropPgm`'s precondition and blocks read the `Program`'s 232 bytes, `Drop4`'s footprint (its elements and the jump
table) and the blocks (each element a vector reads lies in its vector's buffer, which is a block): `stable`, so the
drop is a `DropCall.Callee` (`pgmC`).
-/

namespace X86.Pilot.FvPPgm

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_cap same_ptr same_len bufB_congr)
open X86.Pilot.DropSeq2 (K pM W Core OwnB)
open X86.Pilot.DropPgm

@[expose] public section

section
variable [AllocModel]

/-- A vector's buffer reads its header's first 16 bytes and its buffer's entry. -/
theorem buf_congr {d d' : DataMem} {v : BitVec 64} (hv : SameB d d' v 16)
    (hl : capOf d v ≠ 0 → live d' (ptrOf d v) = live d (ptrOf d v)) : bufB d' v = bufB d v :=
  bufB_congr (same_cap hv (by omega)) (same_ptr hv (by omega)) hl

theorem goodV_congr {w : Nat} {d d' : DataMem} {v : BitVec 64} (hv : SameB d d' v 24)
    (hl : capOf d v ≠ 0 → live d' (ptrOf d v) = live d (ptrOf d v)) (hg : GoodV w d v) : GoodV w d' v := by
  have hc := same_cap hv (by omega)
  have hp := same_ptr hv (by omega)
  have hn := same_len hv (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hc] at h; rw [hn]; exact hg.1 h
  · rw [hc] at h; rw [hn, hp]; unfold szOf; rw [hl h]; exact hg.2 h

/-- An element's bytes lie in its vector's buffer. -/
theorem elt_same {w : Nat} {d d' : DataMem} {v : BitVec 64} (hg : GoodV w d v)
    (hb : capOf d v ≠ 0 → SameB d d' (ptrOf d v) (szOf d (ptrOf d v))) {j o c : Nat} (hj : j < lenOf d v)
    (hc : o + c ≤ w) : SameB d d' (elt d v w j + BitVec.ofNat 64 o) c := fun i hi => by
  have h0 : capOf d v ≠ 0 := fun h => by rw [hg.1 h] at hj; omega
  have hle := hg.2 h0
  have hlt : w * j + o + i < w * lenOf d v := by
    have := Nat.mul_le_mul_left w (show j + 1 ≤ lenOf d v by omega)
    rw [Nat.mul_succ] at this
    omega
  have e : elt d v w j + BitVec.ofNat 64 o + BitVec.ofNat 64 i = ptrOf d v + BitVec.ofNat 64 (w * j + o + i) := by
    unfold elt; rw [add_ofNat_add, add_ofNat_add]
  rw [e]
  exact hb h0 _ (by omega)

end

section
variable [AllocModel] [Labels]

/-- What the drop's precondition and blocks read. -/
def foot (m : MachineData) : List (BitVec 64 × Nat) := (pM m, 232) :: (Drop4.foot (d4m m) ++ blkM m)

omit [AllocModel] [Labels] in
theorem d4m_eq {d d' : MachineData} (hr : rspOf d' = rspOf d) (hs : SameB d.dmem d'.dmem (pM d) 232)
    (hp : pM d' = pM d) : rspOf (d4m d') = rspOf (d4m d) ∧
    ∀ r ∈ [Reg64.rdi, Reg64.rsi], reg (d4m d') r = reg (d4m d) r := by
  refine ⟨by rw [d4m_rsp, d4m_rsp]; unfold DropSeq.F; rw [hr], fun r hr' => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · rw [d4m_rdi, d4m_rdi, hp]; exact same_ptr (same_off hs (o := 24) (w := 24) (by omega)) (by omega)
  · rw [d4m_rsi, d4m_rsi, hp,
      show fa (pM d) 24 + BitVec.ofNat 64 16 = pM d + BitVec.ofNat 64 40 by unfold fa; rw [← add_ofNat_add]]
    exact word_congr (same_off hs (o := 40) (w := 8) (by omega))

/-- **The drop's precondition, blocks and footprint**, kept by any change outside the footprint that keeps the blocks'
registry entries. -/
theorem stable {d d' : MachineData} (hq : Pre d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blkM d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 K) (K + 8)) :
    Pre d' ∧ blkM d' = blkM d ∧ foot d' = foot d := by
  have hp : pM d' = pM d := ha .rdi (by simp)
  generalize hsd : pM d = s at hp
  have hS : SameB d.dmem d'.dmem s 232 := hsd ▸ hf _ (List.mem_cons_self ..)
  have hB : ∀ b ∈ blkM d, SameB d.dmem d'.dmem b.1 b.2 ∧ live d'.dmem b.1 = live d.dmem b.1 := fun b hb =>
    ⟨hf b (List.mem_cons_of_mem _ (List.mem_append_right _ hb)), hl b hb⟩
  have hD4 : ∀ x ∈ Drop4.foot (d4m d), ∀ i < x.2,
      (d4m d').dmem.get? (x.1 + BitVec.ofNat 64 i) = (d4m d).dmem.get? (x.1 + BitVec.ofNat 64 i) := fun x hx i hi => by
    rw [d4m_dmem, d4m_dmem]; exact hf x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) i hi
  have hblk : blkM d = headB d.dmem s ++ tailB d.dmem s := by unfold blkM blks; rw [hsd]
  have hH : ∀ b ∈ headB d.dmem s, b ∈ blkM d := fun b h => hblk ▸ List.mem_append_left _ h
  have hT : ∀ b ∈ tailB d.dmem s, b ∈ blkM d := fun b h => hblk ▸ List.mem_append_right _ h
  -- A field vector's header and buffer.
  have fld : ∀ o, o + 24 ≤ 232 → (∀ b ∈ bufB d.dmem (fa s o), b ∈ blkM d) →
      SameB d.dmem d'.dmem (fa s o) 24 ∧ (capOf d.dmem (fa s o) ≠ 0 →
        live d'.dmem (ptrOf d.dmem (fa s o)) = live d.dmem (ptrOf d.dmem (fa s o))) := fun o ho hm =>
    ⟨same_off hS ho, fun h => (hB _ (hm _ (mem_buf h))).2⟩
  have hbuf : ∀ v, SameB d.dmem d'.dmem v 24 → (capOf d.dmem v ≠ 0 →
      live d'.dmem (ptrOf d.dmem v) = live d.dmem (ptrOf d.dmem v)) → bufB d'.dmem v = bufB d.dmem v :=
    fun v hv hlv => buf_congr (fun i hi => hv i (by omega)) hlv
  have hsame : ∀ v, SameB d.dmem d'.dmem v 24 → capOf d'.dmem v = capOf d.dmem v ∧
      ptrOf d'.dmem v = ptrOf d.dmem v ∧ lenOf d'.dmem v = lenOf d.dmem v := fun v hv =>
    ⟨same_cap hv (by omega), same_ptr hv (by omega), same_len hv (by omega)⟩
  have mA : ∀ b ∈ bufB d.dmem s, b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))))
  have mB : ∀ b ∈ d4B d.dmem s, b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ h)))))
  have mC : ∀ b ∈ bufB d.dmem (fa s 24), b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h))))
  have mD : ∀ b ∈ strs d.dmem s (lenOf d.dmem (fa s 48)), b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have mE : ∀ b ∈ bufB d.dmem (fa s 48), b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have mF : ∀ b ∈ bufB d.dmem (fa s 72), b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_left _ (List.mem_append_right _ h)
  have mG : ∀ b ∈ bufB d.dmem (fa s 104), b ∈ headB d.dmem s := fun b h => by
    unfold headB
    exact List.mem_append_right _ h
  obtain ⟨s24, l24⟩ := fld 24 (by omega) fun b h => hH b (mC b h)
  obtain ⟨-, p24', n24'⟩ := hsame _ s24
  obtain ⟨s48, l48⟩ := fld 48 (by omega) fun b h => hH b (mE b h)
  obtain ⟨s72, l72⟩ := fld 72 (by omega) fun b h => hH b (mF b h)
  obtain ⟨s104, l104⟩ := fld 104 (by omega) fun b h => hH b (mG b h)
  have s0' : SameB d.dmem d'.dmem s 24 := fun i hi => hS i (by omega)
  have l0' : capOf d.dmem s ≠ 0 → live d'.dmem (ptrOf d.dmem s) = live d.dmem (ptrOf d.dmem s) := fun h =>
    (hB _ (hH _ (mA _ (mem_buf h)))).2
  -- `Drop4`'s part.
  obtain ⟨hr4, ha4⟩ := d4m_eq hr (hsd ▸ hS) (hp.trans hsd.symm)
  have hw4 : Mapped (d4m d').dmem (rspOf (d4m d) - BitVec.ofNat 64 DropSeq.K) (DropSeq.K + 8) := by
    rw [d4m_dmem, d4m_rsp]
    have e : DropSeq.F d - BitVec.ofNat 64 DropSeq.K = rspOf d - BitVec.ofNat 64 K := by
      unfold DropSeq.F DropSeq.K K
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 64 + (stack + 64) = stack + 128 by omega]
    rw [e]
    exact hw.mono (by unfold DropSeq.K K; omega)
  obtain ⟨hq4', hb4, hf4⟩ := Drop4.stable hq.d4 hr4 ha4 (by rw [d4m_df, d4m_df, hdf]) hD4
    (fun b hb => by
      rw [d4m_dmem, d4m_dmem]
      rw [d4m_blk, hsd] at hb
      exact hl b (hH b (mB b hb)))
    hw4
  have hd4B : d4B d'.dmem s = d4B d.dmem s := by
    have e1 := d4m_blk d
    have e2 := d4m_blk d'
    rw [hp] at e2
    rw [hsd] at e1
    rw [← e1, ← e2, hb4]
  -- The strings at 48.
  have g48 := hq.g48
  rw [hsd] at g48
  have b48 : capOf d.dmem (fa s 48) ≠ 0 →
      SameB d.dmem d'.dmem (ptrOf d.dmem (fa s 48)) (szOf d.dmem (ptrOf d.dmem (fa s 48))) := fun h =>
    (hB _ (hH _ (mE _ (mem_buf h)))).1
  obtain ⟨c48, p48, n48⟩ := hsame _ s48
  have hstr : strs d'.dmem s (lenOf d'.dmem (fa s 48)) = strs d.dmem s (lenOf d.dmem (fa s 48)) := by
    rw [n48]
    unfold strs cat
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have he : elt d'.dmem (fa s 48) 32 i = elt d.dmem (fa s 48) 32 i := by unfold elt; rw [p48]
    rw [he]
    have hv := elt_same g48 b48 hi' (o := 0) (c := 24) (by omega)
    rw [BitVec.add_zero] at hv
    refine hbuf _ hv fun h => (hB (ptrOf d.dmem (elt d.dmem (fa s 48) 32 i),
      szOf d.dmem (ptrOf d.dmem (elt d.dmem (fa s 48) 32 i))) (hH _ (mD _ ?_))).2
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩, mem_buf h⟩
  -- The tag and its blocks.
  have htag : tagOf d'.dmem s = tagOf d.dmem s := by
    unfold tagOf fa; rw [wordN_congr fun i hi => same_off hS (o := 224) (w := 4) (by omega) i hi]
  have g160 := hq.g160
  rw [hsd] at g160
  have htail : tailB d'.dmem s = tailB d.dmem s ∧ (tagOf d.dmem s = 0 → GoodV 24 d'.dmem (fa s 160) ∧
      ∀ i < lenOf d'.dmem (fa s 160), GoodV 32 d'.dmem (elt d'.dmem (fa s 160) 24 i)) := by
    unfold tailB
    rw [htag]
    by_cases h0 : tagOf d.dmem s = 0
    · simp only [h0, ↓reduceIte, true_implies]
      obtain ⟨gv, ge⟩ := g160 h0
      have hT' : ∀ b ∈ outer d.dmem s (lenOf d.dmem (fa s 160)) ++ bufB d.dmem (fa s 160), b ∈ blkM d :=
        fun b hb => hT b (by unfold tailB; simp only [h0, ↓reduceIte]; exact hb)
      have s160 : SameB d.dmem d'.dmem (fa s 160) 24 := same_off hS (by omega)
      have l160 : capOf d.dmem (fa s 160) ≠ 0 →
          live d'.dmem (ptrOf d.dmem (fa s 160)) = live d.dmem (ptrOf d.dmem (fa s 160)) := fun h =>
        (hB _ (hT' _ (List.mem_append_right _ (mem_buf h)))).2
      obtain ⟨c160, p160, n160⟩ := hsame _ s160
      have b160 : capOf d.dmem (fa s 160) ≠ 0 →
          SameB d.dmem d'.dmem (ptrOf d.dmem (fa s 160)) (szOf d.dmem (ptrOf d.dmem (fa s 160))) := fun h =>
        (hB _ (hT' _ (List.mem_append_right _ (mem_buf h)))).1
      -- Each element vector of the vector at 160.
      have hO : ∀ i < lenOf d.dmem (fa s 160), elt d'.dmem (fa s 160) 24 i = elt d.dmem (fa s 160) 24 i ∧
          oblk d'.dmem (elt d.dmem (fa s 160) 24 i) = oblk d.dmem (elt d.dmem (fa s 160) 24 i) ∧
          GoodV 32 d'.dmem (elt d.dmem (fa s 160) 24 i) := fun i hi => by
        have he : elt d'.dmem (fa s 160) 24 i = elt d.dmem (fa s 160) 24 i := by unfold elt; rw [p160]
        generalize hov : elt d.dmem (fa s 160) 24 i = ov
        have hv := elt_same gv b160 hi (o := 0) (c := 24) (by omega)
        rw [BitVec.add_zero, hov] at hv
        have hmo : ∀ b ∈ oblk d.dmem ov, b ∈ blkM d := fun b hb => hT' b (List.mem_append_left _
          (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [hov]⟩, hb⟩))
        have hlo : capOf d.dmem ov ≠ 0 → live d'.dmem (ptrOf d.dmem ov) = live d.dmem (ptrOf d.dmem ov) :=
          fun h => (hB _ (hmo _ (List.mem_append_right _ (mem_buf h)))).2
        have gi := ge i hi
        rw [hov] at gi
        have bo : capOf d.dmem ov ≠ 0 → SameB d.dmem d'.dmem (ptrOf d.dmem ov) (szOf d.dmem (ptrOf d.dmem ov)) :=
          fun h => (hB _ (hmo _ (List.mem_append_right _ (mem_buf h)))).1
        obtain ⟨co, po, no⟩ := hsame _ hv
        refine ⟨he.trans hov, ?_, goodV_congr hv hlo gi⟩
        unfold oblk inner cat
        rw [no, hbuf _ hv hlo]
        congr 2
        refine List.map_congr_left fun j hj => ?_
        have hj' := List.mem_range.mp hj
        have he' : elt d'.dmem ov 32 j = elt d.dmem ov 32 j := by unfold elt; rw [po]
        rw [he']
        refine buf_congr (elt_same gi bo hj' (o := 8) (c := 16) (by omega)) fun h =>
          (hB (ptrOf d.dmem (elt d.dmem ov 32 j + BitVec.ofNat 64 8),
            szOf d.dmem (ptrOf d.dmem (elt d.dmem ov 32 j + BitVec.ofNat 64 8))) (hmo _ ?_)).2
        exact List.mem_append_left _
          (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩, mem_buf h⟩)
      refine ⟨?_, goodV_congr s160 l160 gv, fun i hi => ?_⟩
      · rw [hbuf _ s160 l160, n160]
        unfold outer cat
        congr 2
        refine List.map_congr_left fun i hi => ?_
        obtain ⟨he, ho, -⟩ := hO i (List.mem_range.mp hi)
        rw [he, ho]
      · rw [n160] at hi
        obtain ⟨he, -, hg⟩ := hO i hi
        rw [he]
        exact hg
    · simp only [h0, ↓reduceIte, false_implies, and_true]
  have hhead : headB d'.dmem s = headB d.dmem s := by
    unfold headB
    rw [hbuf _ s0' l0', hd4B, hbuf _ s24 l24, hstr, hbuf _ s48 l48, hbuf _ s72 l72, hbuf _ s104 l104]
  have hbl : blkM d' = blkM d := by unfold blkM blks; rw [hp, hhead, htail.1, ← hsd]
  have hW : W d' = W d := by unfold W; rw [hr]
  have c := hq.core
  have hft : foot d' = foot d := by unfold foot; rw [hp, hf4, hbl, ← hsd]
  refine ⟨⟨⟨hr ▸ c.sp, hW ▸ hw, hW ▸ c.wNw, hW ▸ c.wG, fun i hi => ?_, ?_, ?_, ?_, hdf.trans c.df,
    fun b hb => ?_, hbl ▸ c.dist⟩, ?_, hq4', ?_, ?_, ?_, ?_, ?_, ?_⟩, hbl, hft⟩
  · have hi' : i < 232 := hi
    rw [hp, hS i hi']
    have := c.tMap i
    rw [hsd] at this
    exact this hi
  · rw [hp, ← hsd]; exact c.tNw
  · rw [hp, hW, ← hsd]; exact c.tW
  · rw [hp, ← hsd]; exact c.tG
  · rw [hbl] at hb
    obtain ⟨h0, hlv, hm, hnw, hg', hwb, hsb⟩ := c.own b hb
    exact ⟨h0, (hl b hb).trans hlv, fun i hi => by rw [(hB b hb).1 i hi]; exact hm i hi, hnw, hg', hW ▸ hwb,
      by rw [hp, ← hsd]; exact hsb⟩
  · rw [hp, htag, ← hsd]; exact hq.tag
  · rw [hp, hW, p24', n24', ← hsd]; exact hq.eW
  · rw [hp, p24', n24', hbuf _ s0' l0', ← hsd]; exact hq.eS
  · rw [hW]; exact hq.jW
  · rw [hp, hbuf _ s0' l0', ← hsd]; exact hq.jS
  · rw [hp]; exact goodV_congr s48 l48 g48
  · rw [hp, htag]; exact htail.2

/-- **The drop glue of `Program` as a callee.** -/
def pgmC : Callee where
  K := K
  args := [.rdi]
  Q := Pre
  blk := blkM
  foot := foot
  stable := fun hq hr ha hdf hf hl hw => stable hq hr ha hdf hf hl hw

end

end

end X86.Pilot.FvPPgm
