module

public import X86.Pilot.LayoutOfMidPre

/-!
# `cpu::layout::layout_of`: `table_blocks`' precondition (`tbPre`)

Its window (`stack + 952` bytes below the frame's end) inside `W`; `out` and `&flushes` frame words; the side's
`Vec<Block>`, `Vec<Vec<Coord>>` and row buffers fresh at the entry, so apart from what is data memory there (the
window, the frame, the read-only objects); the coordinates' bytes in `YM`, so in `table_blocks`' `Yt`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc)

@[expose] public section

variable [XHost] [AllocModel]

/-- The frame's bytes data memory at the entry. -/
theorem frM {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 944) :
    Mapped m.dmem (F m + BitVec.ofNat 64 o) n := by
  have := (frameM hpre (fun _ h => h)).1.shift (o := o + 16) (n' := n) (by omega)
  rwa [Fb_add] at this

/-- The call's coordinates' fields of `table_blocks`' precondition. -/
theorem tbPreC {k : Nat} {m : MachineData} (hpre : Pre m) (htp : TPre m) {t : Nat} {d0 : DataMem} {s : Nat}
    {st : MachineState} (h : TBc k m t d0 s st) :
    (∀ i < TableBlocks.fn st.data, ∀ j < TableBlocks.hlen st.data i,
      CoordAt st.data.dmem (TableBlocks.Yt 8 st.data) (TableBlocks.cp st.data i j) (TableBlocks.cOf st.data i j)) ∧
    (∀ i < TableBlocks.fn st.data, ∀ j < TableBlocks.hlen st.data i, ∀ b < 32,
      TableBlocks.Yt 8 st.data (TableBlocks.cp st.data i j + BitVec.ofNat 64 b)) ∧
    (∀ i < TableBlocks.fn st.data, ∀ j < TableBlocks.hlen st.data i, NoWrap (TableBlocks.cp st.data i j) 32) ∧
    (∀ i < TableBlocks.fn st.data, ∀ j < TableBlocks.hlen st.data i, (TableBlocks.cOf st.data i j).depth ≤ 8) ∧
    ∀ i < TableBlocks.fn st.data, ∀ j < TableBlocks.hlen st.data i,
      TableOk (TableBlocks.padN st.data) (TableBlocks.baseOf st.data) (TableBlocks.cOf st.data i j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨vO, vP, vN, -, -, -, vn, vsi⟩ := tbView h
  have hs := h.s3
  have ht := h.ms.t6
  have hrs : (rspOf st.data).toNat = (F m).toNat - 8 := by
    rw [h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega_only [g1, g3, g5])]
  have xlo8 : TableBlocks.xlo 8 = stack + 936 := by unfold TableBlocks.xlo; omega_only []
  have hX : (TableBlocks.X 8 st.data).toNat = (F m).toNat - 8 - (stack + 936) := by
    unfold TableBlocks.X; rw [toNat_below (by rw [hrs, xlo8]; omega_only [g1, g3, g5]), hrs, xlo8]
  have hXm : Mapped m.dmem (TableBlocks.X 8 st.data) (TableBlocks.xlo 8 + 16) := by
    have e : TableBlocks.X 8 st.data = W m + BitVec.ofNat 64 ((F m).toNat - 8 - (stack + 936) - (W m).toNat) :=
      BitVec.eq_of_toNat_eq (by
        rw [hX, toNat_add_ofNat _ _ (by omega_only [g0, g1, g3, g4, g5])]
        omega_only [g0, g1, g3, g5])
    rw [e, xlo8]
    exact hpre.wMap.shift (by omega_only [g0, g1, g3, g5])
  have hvoM : Mapped m.dmem (vo m s) 24 := frM hpre (by omega_only [hs])
  have hrc := h.ms.row.cap
  have hYt : ∀ a, YM m s st.data.dmem a → TableBlocks.Yt 8 st.data a := fun a ⟨y1, _, y3, y4, y5, _⟩ => by
    refine ⟨notIn_fresh hXm y1, ?_, notIn_fresh (hpre.obMap .lJt trivial) y1, by rw [vO]; exact notIn_fresh hvoM y1,
      ?_, y3⟩
    · rw [vP, vN]; intro hin; apply y4; unfold InRange at hin ⊢; omega_only [hin, hrc]
    · unfold TableBlocks.ptrM TableBlocks.blkM; rw [vO]; exact notIn_blk (y5 s hs)
  have hbase : TableBlocks.baseOf st.data = baseT t := by
    unfold TableBlocks.baseOf; rw [vsi]; exact base_w hpre h.ms.fr ht
  refine ⟨fun i hi j hj => ?_, fun i hi j hj b hb => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_,
    fun i hi j hj => ?_⟩ <;> rw [vn] at hi <;> obtain ⟨-, hl, hv, hc⟩ := tbCoord h hi <;> rw [hl] at hj
  · rw [hc j hj]
    exact (hv.c j hj).mono hYt
  · show TableBlocks.Yt 8 st.data (word st.data.dmem (TableBlocks.hd st.data i + 8#64) + BitVec.ofNat 64 (32 * j) +
      BitVec.ofNat 64 b)
    rw [off2]
    exact hYt _ (hv.y _ (by omega_only [hj, hb]))
  · have hn := hv.nw
    unfold NoWrap at hn ⊢
    show (word st.data.dmem (TableBlocks.hd st.data i + 8#64) + BitVec.ofNat 64 (32 * j)).toNat + 32 ≤ _
    rw [toNat_add_ofNat _ _ (by omega_only [hn, hj])]
    omega_only [hn, hj]
  · rw [hc j hj]
    exact (cssOk hpre htp ht hs hi hj).1
  · rw [hc j hj, vN, hbase]
    exact (cssOk hpre htp ht hs hi hj).2

/-- **`table_blocks`' precondition** at a call, trees of depth at most 8. -/
theorem tbPre {k : Nat} {m : MachineData} (hpre : Pre m) (htp : TPre m) {t : Nat} {d0 : DataMem} {s : Nat}
    {st : MachineState} (h : TBc k m t d0 s st) : TableBlocks.Pre 8 st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨vO, vP, vN, vF, vC, vPt, vn, vsi⟩ := tbView h
  have ms := h.ms
  have hs := h.s3
  have ht := ms.t6
  have hkp := ms.kp
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hrs : (rspOf st.data).toNat = (F m).toNat - 8 := by
    rw [h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega_only [g1, g3, g5])]
  have xlo8 : TableBlocks.xlo 8 = stack + 936 := by unfold TableBlocks.xlo; omega_only []
  have hX : (TableBlocks.X 8 st.data).toNat = (F m).toNat - 8 - (stack + 936) := by
    unfold TableBlocks.X; rw [toNat_below (by rw [hrs, xlo8]; omega_only [g1, g3, g5]), hrs, xlo8]
  have hXm : Mapped m.dmem (TableBlocks.X 8 st.data) (TableBlocks.xlo 8 + 16) := by
    have e : TableBlocks.X 8 st.data = W m + BitVec.ofNat 64 ((F m).toNat - 8 - (stack + 936) - (W m).toNat) :=
      BitVec.eq_of_toNat_eq (by
        rw [hX, toNat_add_ofNat _ _ (by omega_only [g0, g1, g3, g4, g5])]
        omega_only [g0, g1, g3, g5])
    rw [e, xlo8]
    exact hpre.wMap.shift (by omega_only [g0, g1, g3, g5])
  have tF : ∀ o, o < 944 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat (F m) o (by omega_only [g1, g4, ho])
  have hvoT : (vo m s).toNat = (F m).toNat + (272 + 24 * s) := tF _ (by omega_only [hs])
  have hO := hvO_lt s
  have hhvT : (hv m s).toNat = (F m).toNat + hvO s := tF _ (by omega_only [hO])
  have hvo8 : 272 + 24 * s + 24 ≤ 944 := by omega_only [hs]
  have hhv8 : hvO s + 24 ≤ 272 ∧ 32 ≤ hvO s := by omega_only [hO]
  have hvoM : Mapped m.dmem (vo m s) 24 := frM hpre hvo8
  have hhvM : Mapped m.dmem (hv m s) 24 := frM hpre (by omega_only [hhv8])
  -- The side's `Vec<Block>` buffer, its `Vec<Vec<Coord>>` buffer and the row: fresh at the entry.
  obtain ⟨b1, b2, b3, b4⟩ := ms.buf s hs
  have bufAp : capAt st.data.dmem (vo m s) ≠ 0 → ∀ a n, 0 < n → Mapped m.dmem a n →
      Apart (ptrAt st.data.dmem (vo m s)) (capAt st.data.dmem (vo m s) * 80) a n := fun hc a n hn hm =>
    fresh_ap (b4 hc).2.2.2.2.2 (b4 hc).2.2.2.1 (by omega_only [hc]) hm hn
  have hvv := ms.vv s hs (Nat.le_refl _)
  have vvF : capAt st.data.dmem (hv m s) ≠ 0 → ∀ i < capAt st.data.dmem (hv m s) * 24,
      m.dmem.get? (ptrAt st.data.dmem (hv m s) + BitVec.ofNat 64 i) = none := fun hc i hi =>
    fresh_of_kept ms.k0 ((hvv.own hc).2.2.2.2.2 i hi)
  have vvAp : capAt st.data.dmem (hv m s) ≠ 0 → ∀ a n, 0 < n → Mapped m.dmem a n →
      Apart (ptrAt st.data.dmem (hv m s)) (capAt st.data.dmem (hv m s) * 24) a n := fun hc a n hn hm =>
    fresh_ap (vvF hc) (hvv.own hc).2.2.2.1 (by omega_only [hc]) hm hn
  have hrow := ms.row
  have hwp := widths_pos ht
  have hrc := hrow.cap
  have rowF : ∀ i < rowC m st.data.dmem * 8, m.dmem.get? (rowP m st.data.dmem + BitVec.ofNat 64 i) = none :=
    fun i hi => fresh_of_kept ms.k0 (hrow.f0 i hi)
  have rowAp : ∀ a n, 0 < n → Mapped m.dmem a n → Apart (rowP m st.data.dmem) (8 * widths.getD t 0) a n :=
    fun a n hn hm => by
      have h1 := fresh_ap rowF hrow.nw (by omega_only [hwp, hrc]) hm hn
      unfold Apart at h1 ⊢; omega_only [h1, hrc]
  -- The read-only objects.
  have obAp : ∀ o : Ob, o.ok → ∀ a n, (W m).toNat ≤ a.toNat → a.toNat + n ≤ (W m).toNat + wN + 8 →
      Apart (oAt o).1 (oAt o).2 a n := fun o ho a n h1 h2 => ob_apart hpre ho h1 h2
  have obM : ∀ o : Ob, o.ok → Mapped st.data.dmem (oAt o).1 (oAt o).2 := fun o ho => (hpre.obMap o ho).of_kept hkp
  have hcss := css_len m ht s
  have hlenM : lenAt st.data.dmem (vo m s) = (oldB m t s).length := by
    have := (ms.bl s hs).1
    rwa [show sideB m t s s = oldB m t s by simp [sideB]] at this
  have hold := oldB_len m ht s
  have eA : TableBlocks.anonT = lab basesL := rfl
  have nB : NoWrap (lab basesL) 48 := hpre.obNw .bases trivial
  have mB : Mapped m.dmem (lab basesL) 48 := hpre.obMap .bases trivial
  have gB : Apart (lab basesL) 48 base size := hpre.obG .bases trivial
  unfold NoWrap at nB
  have shr : ∀ {a b : BitVec 64} {n n' k : Nat}, Apart a n b k → n' ≤ n → Apart a n' b k := fun h h' => by
    unfold Apart at h ⊢; omega_only [h, h']
  have hW1 : (W m).toNat ≤ (TableBlocks.X 8 st.data).toNat := by rw [hX]; omega_only [g0, g1, g3, g5]
  have hW2 : (TableBlocks.X 8 st.data).toNat + (TableBlocks.xlo 8 + 16) ≤ (W m).toNat + wN + 8 := by
    rw [hX, xlo8]; omega_only [g0, g1, g3, g5]
  have hW3 : (W m).toNat ≤ (vo m s).toNat := by rw [hvoT]; omega_only [g0, g1, g3, g5]
  have hW4 : (vo m s).toNat + 24 ≤ (W m).toNat + wN + 8 := by rw [hvoT]; omega_only [g0, g1, g3, g5, hvo8]
  have hC := tbPreC hpre htp h
  have b8 : 8 * ((reg st.data .rsi).toNat + 1) ≤ 48 := by rw [vsi]; omega_only [ht]
  exact {
    sp := by rw [hrs, xlo8]; omega_only [g1, g3, g5]
    wMap := hXm.of_kept hkp
    wNw := by unfold NoWrap; rw [hX, xlo8]; omega_only [g1, g3, g4, g5]
    wG := by have hwG := hpre.wG; unfold Apart at hwG ⊢; rw [hX, xlo8]; omega_only [hwG, g0, g1, g3, g5]
    al := by rw [hrs]; have := hpre.al; omega_only [this, g1, g3, g5]
    df := h.cf.df.trans hpre.df
    oMap := by rw [vO]; exact hvoM.of_kept hkp
    oNw := by rw [vO]; unfold NoWrap; rw [hvoT]; omega_only [g1, g4, hvo8]
    oG := by
      rw [vO]; have hwG := hpre.wG; unfold Apart at hwG ⊢; rw [hvoT]; omega_only [hwG, g0, g1, g3, g5, hvo8]
    oW := by rw [vO]; unfold Apart; rw [hvoT, hX, xlo8]; omega_only [g1, g3, g5]
    vec := by
      rw [vO]
      exact ⟨b1, b2, fun hc => ⟨(b4 hc).1, (b4 hc).2.1, (b4 hc).2.2.1, (b4 hc).2.2.2.1, (b4 hc).2.2.2.2.1,
        bufAp hc _ _ (by decide) hvoM⟩⟩
    bW := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢; exact bufAp hc _ _ (by omega_only []) hXm
    fit := by
      unfold TableBlocks.lenM; rw [vO, vn, hlenM]
      simp only [ncap, GrowAmortized.minNZ]
      simp only [show (80 : Nat) = 1 ↔ False by decide, show (80 : Nat) < 1025 by decide, ite_true, ite_false]
      omega_only [hold, hcss]
    hMap := by rw [vF]; exact hhvM.of_kept hkp
    hNw := by rw [vF]; unfold NoWrap; rw [hhvT]; omega_only [g1, g4, hhv8]
    hG := by
      rw [vF]; have hwG := hpre.wG; unfold Apart at hwG ⊢; rw [hhvT]; omega_only [hwG, g0, g1, g3, g5, hhv8]
    hW := by rw [vF]; unfold Apart; rw [hhvT, hX, xlo8]; omega_only [g1, g3, g5, hhv8]
    hO := by rw [vF, vO]; unfold Apart; rw [hhvT, hvoT]; omega_only [hhv8]
    hB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢; rw [vF]
      exact apart_symm (bufAp hc _ _ (by decide) hhvM)
    fle := by rw [vn, vC]; exact hvv.le
    fcapOk := by rw [vC]; exact hvv.c63
    fOwn := fun hc => by
      rw [vC] at hc
      rw [vC, vPt, vF, vO]
      obtain ⟨o1, o2, o3, o4, o5, -⟩ := hvv.own hc
      refine ⟨o1, o2, o3, o4, o5, vvAp hc _ _ (by omega_only []) hXm, vvAp hc _ _ (by decide) hvoM,
        vvAp hc _ _ (by decide) hhvM, fun hc' => ?_⟩
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc' ⊢
      exact ms.vb s hs s hs (Nat.le_refl _) hc hc'
    capOk := fun i hi => by
      rw [vn] at hi
      obtain ⟨-, -, hv, -⟩ := tbCoord h hi
      have hl := hv.l63
      unfold TableBlocks.hcap; rw [hv.cap, lt64 (by omega_only [hl])]; omega_only [hl]
    lenOk := fun i hi => by
      rw [vn] at hi
      obtain ⟨-, hl, hv, -⟩ := tbCoord h hi
      rw [hl]; exact hv.l63
    rMap := by rw [vP, vN]; exact fun i hi => hrow.map i (by omega_only [hi, hrc])
    rNw := by rw [vP, vN]; have r := hrow.nw; unfold NoWrap at r ⊢; omega_only [r, hrc]
    rW := by rw [vP, vN]; exact rowAp _ _ (by omega_only []) hXm
    rG := by
      rw [vP, vN]; have r1 := hrow.rg; have r2 := hrow.nw; unfold Apart at r1 ⊢; unfold NoWrap at r2
      omega_only [r1, r2, hrc]
    rO := by rw [vP, vN, vO]; exact rowAp _ _ (by decide) hvoM
    rB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢; rw [vP, vN]
      have r1 := ms.rb s hs hc
      unfold Apart at r1 ⊢; omega_only [r1, hrc]
    tMap := by rw [eA]; exact fun i hi => obM .bases trivial i (by show i < 48; omega_only [hi, b8])
    tNw := by rw [eA]; unfold NoWrap; omega_only [nB, b8]
    tW := by rw [eA]; exact shr (obAp .bases trivial _ _ hW1 hW2) b8
    tG := by rw [eA]; unfold Apart at gB ⊢; omega_only [gB, b8]
    tO := by rw [eA, vO]; exact shr (obAp .bases trivial _ _ hW3 hW4) b8
    tB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢; rw [eA]
      exact shr (apart_symm (bufAp hc _ _ (by decide) mB)) b8
    jMap := obM .lJt trivial
    jNw := hpre.obNw .lJt trivial
    jt := fun i hi => by
      rw [← hpre.lJt i hi]
      exact word_congr fun j hj => by
        rw [off2]
        exact ob_get hpre ms.fr (hpre.obMap .lJt trivial) (hpre.obNw .lJt trivial) (hpre.obW .lJt trivial)
          (hpre.obG .lJt trivial) (hpre.obO .lJt trivial) _ (by show _ < 56; omega_only [hi, hj])
    jW := obAp .lJt trivial _ _ hW1 hW2
    jG := hpre.obG .lJt trivial
    jR := by rw [vP, vN]; exact apart_symm (rowAp _ _ (by decide) (hpre.obMap .lJt trivial))
    jO := by rw [vO]; exact obAp .lJt trivial _ _ hW3 hW4
    jB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢
      exact apart_symm (bufAp hc _ _ (by decide) (hpre.obMap .lJt trivial))
    lMap := obM .gLo trivial
    lNw := hpre.obNw .gLo trivial
    gHMap := obM .gHi trivial
    gHNw := hpre.obNw .gHi trivial
    mAt := ob_bytes hpre ms.fr (o := .gM) trivial rfl hpre.gMAt
    mNw := hpre.obNw .gM trivial
    lW := obAp .gLo trivial _ _ hW1 hW2
    gHW := obAp .gHi trivial _ _ hW1 hW2
    mW := obAp .gM trivial _ _ hW1 hW2
    lO := by rw [vO]; exact obAp .gLo trivial _ _ hW3 hW4
    gHO := by rw [vO]; exact obAp .gHi trivial _ _ hW3 hW4
    mO := by rw [vO]; exact obAp .gM trivial _ _ hW3 hW4
    lB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢
      exact apart_symm (bufAp hc _ _ (by decide) (hpre.obMap .gLo trivial))
    gHB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢
      exact apart_symm (bufAp hc _ _ (by decide) (hpre.obMap .gHi trivial))
    mB := fun hc => by
      simp only [TableBlocks.capM, TableBlocks.ptrM, vO] at hc ⊢
      exact apart_symm (bufAp hc _ _ (by decide) (hpre.obMap .gM trivial))
    lh := hpre.obAp .gLo .gHi trivial trivial (by decide)
    lG := hpre.obG .gLo trivial
    gHG := hpre.obG .gHi trivial
    mG := hpre.obG .gM trivial
    dec := hC.1
    top := hC.2.1
    cNw := hC.2.2.1
    depth := hC.2.2.2.1
    ok := hC.2.2.2.2 }

end

end X86.Pilot.LayoutOf
