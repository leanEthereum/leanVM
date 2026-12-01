module

public import X86.Pilot.TableBlocksStepMK
public import X86.Pilot.TableBlocksStepC
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# `cpu::layout::table_blocks`: the merge before the push

`w77`: `out` not full, straight to the store (`CS`); full, `grow_one` (`growPre`, `growPost`, `HeapP.grow`) and back to
the store.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c X86.Pilot.GrowKit

@[expose] public section

/-- `RawVec<Block>::grow_one`'s label. -/
def goL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecNtNtCs6aX68PUoJQI_19stable_lean_vm_core4leaf5BlockE8grow_oneBQ_"

theorem ncap_mono {e c c' : Nat} (h : c ≤ c') : ncap e c ≤ ncap e c' := by
  unfold ncap
  omega

variable [AllocModel] [XHostV]

/-- `grow_one`'s window at the call (RSP at `G + 8`) lies in the window. -/
theorem growW {D : Nat} {m d : MachineData} (hpre : Pre D m) (hrsp : rspOf d = G m + BitVec.ofNat 64 8) :
    stack + 216 ≤ (rspOf d).toNat ∧ (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 424) ∧
      (X D m).toNat ≤ (GrowOne.W d).toNat ∧
      (GrowOne.W d).toNat + (stack + 224) ≤ (X D m).toNat + (xlo D + 16) ∧
      ∀ q, InRange (GrowOne.W d) (stack + 216) q → InRange (X D m) (xlo D) q := by
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  have hr : (rspOf d).toNat = (rspOf m).toNat - 208 := by rw [hrsp, toNat_add_ofNat _ _ (by omega), gg]; omega
  have hs : stack + 216 ≤ (rspOf d).toNat := by rw [hr]; unfold xlo at glo; omega
  have hW : (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 424) := by
    unfold GrowOne.W
    rw [toNat_below hs, hr]
    unfold xlo at glo
    omega
  have wN := hpre.wNw
  unfold NoWrap at wN
  refine ⟨hs, hW, ?_, ?_, fun q hq => inRange_part (by unfold NoWrap; omega) (by unfold NoWrap; rw [hW]; omega)
    (by rw [hW, gx]; unfold xlo at glo ⊢; omega) (by rw [hW, gx]; unfold xlo at glo ⊢; omega) hq⟩ <;>
    rw [hW, gx] <;> unfold xlo at glo ⊢ <;> omega

/-- A frame byte from offset 16 misses `grow_one`'s frame. -/
theorem grow_miss {D : Nat} {m d : MachineData} {ps : Nat → BitVec 64} {i : Nat} {Z : BitVec 64 → Prop}
    (hpre : Pre D m) (hfr : Frame m d) (h : HeapP D m d.dmem ps i Z) (hrsp : rspOf d = G m + BitVec.ofNat 64 8)
    {o j : Nat} (ho : 16 ≤ o) (hoj : o + j < 232) :
    ¬(InRange (outOf m) 16 (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (ptrAt d.dmem (outOf m)) (blkAt d.dmem (outOf m) 80) (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      d.dmem.get? (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (GrowOne.W d) (stack + 216) (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨-, hW, -, -, -⟩ := growW hpre hrsp
  have ea : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (G m).toNat + (o + j) := by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
  have hx : InRange (X D m) (xlo D + 16) (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    have := hpre.wNw
    unfold NoWrap at this
    rw [inRange_iff (by omega), ea, gx]
    omega
  obtain ⟨-, w2, -, w4⟩ := winF hpre hx
  rintro (hy | hy | hy | hy | hy)
  · exact w2 (hy.mono (by omega))
  · unfold blkAt at hy
    split at hy
    · unfold InRange at hy; omega
    · obtain ⟨hl, he⟩ := off_of_in hy
      exact cur_notW hpre h hl (by rw [he]; exact hx)
  · have := (frameM hpre hfr).1 (o + j) hoj
    rw [add_ofNat_add, hy] at this
    exact absurd this (by decide)
  · exact w4 hy
  · unfold xlo at glo
    rw [inRange_iff (by omega), ea, hW] at hy
    omega

/-- **The merge**: to the store, through `grow_one` when `out` is full. -/
theorem stepM {D k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 8 80) (GrowOne.Post 8 80)) {m : MachineData} (hpre : Pre D m)
    {ps : Nat → BitVec 64} {i : Nat} (st : MachineState) (hM : CM D k m ps i st) :
    Eventually (stepX) (CS D k m ps i) st := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frameM hpre hM.fr
  have hGn' := hGn
  unfold NoWrap at hGn'
  have oN := hpre.oNw
  have oW := hpre.oW
  unfold NoWrap at oN
  unfold Apart at oW
  have oM : Mapped st.data.dmem (outOf m) 24 :=
    CallFrameOut.kept_of hM.fr hpre.oMap (oldOut hpre hpre.oNw fun hc => (hpre.vec.own hc).2.2.2.2.2)
  let E := Env.ofMachine st.data [(G m, 232), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 85)).toBitVec
  have hwf : E.WF := by env_with [⟨hGm, hGn⟩, ⟨oM, hpre.oNw⟩] [hGn', gx, gg, glo, gtop, h216, oN, oW]
  have hL : ∀ o, o + 8 ≤ 232 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hGm ho
  have h96 : E.load 0 96 8 = outOf m := (hL 96 (by decide)).trans (hM.fr.words (96, outOf m) (by simp [ws]))
  have hm : Match E S77 st.data := by
    match_with using [S77] [hM.rsp] [gg, gal, glo]
    refine alias_nat (env := E) (r := 1) (o := 0) rfl ?_
    show (E.load 0 96 8).toNat = _
    rw [h96, Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hle := hM.heap.vec.le
  have hcO := hM.heap.vec.capOk
  rw [hM.heap.len] at hle
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (lenM m + i) := by
    rw [load_eq (r := 1) rfl oM (by decide), ← hM.heap.len]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl0 : E.load 1 0 8 = BitVec.ofNat 64 (capAt st.data.dmem (outOf m)) := by
    rw [load_eq (r := 1) rfl oM (by decide), add_ofNat_zero]
    unfold capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hZ : ∀ q, InRange (ps i) (8 * hlen m i) q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q :=
    fun q hq hs => by
      by_cases hz : hlen m i = 0
      · rw [hz] at hq; unfold InRange at hq; omega
      · exact fresh_old (hM.blk hz).pF q hq hs
  ok_split w77_ok with hk0 hbx0 h140 hsp0 h1600 h1520 hww0 hrg0 hk1 hbx1 h141 hdi1 hsp1 hra1 h1601 h1521 hww1 hrg1
  walk_open hp w77 hwf hM.pc hm [hl16, hl0] [hle, hcO] as st1 hm1 hc1 hpc1
  · have hne : lenM m + i ≠ capAt st.data.dmem (outOf m) := by leaf_only hc1 [hl16, hl0] [hle, hcO]
    have hk := hm1.kept hwf
    have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (X D m) (xlo D)) :=
      (frR hm1 hwf hww0 (r := 0) rfl (by decide)).mono fun q hq => by
        have h := inLim (lo := 0) (hi := 216) (by decide) hq
        exact inXG hpre (by omega) (by omega)
    have hW : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w77.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [hrg0]; rfl) rfl ho
    have hfw := WordsAt.walk1 hM.fw hm1 hwf hww0 (r := 0) rfl (by simp [wordsAvoid, flushW]) (by decide)
    obtain ⟨hc, -, -, -⟩ := hdr_keepW hpre hfW
    refine .done _ ⟨hpc1, hM.lt, (reg_of hm1 hbx0).trans hl16, (reg_all hm1 hk0 (by simp)).trans hM.r12,
      (reg_of hm1 h140).trans h96, (reg_all hm1 hk0 (by simp)).trans hM.rbp, (reg_of hm1 hsp0).trans (eval_ptr rfl 16),
      frame_of hM.fr (CallFrame.walk1 (frame_cf hM.fr) hm1 hwf hww0 (r := 0) rfl (by simp [wordsAvoid, ws])
        (by decide)), wordsAt_cons (hfw (144, hlenW m i) (by simp)) (wordsAt_cons ((hW 152 (by decide)).trans ?_)
        (wordsAt_cons ((hW 160 (by decide)).trans ?_) (WordsAt.sub hfw fun q hq => List.mem_cons_of_mem _ hq))),
      hM.heap.keepW hpre hfW hk, by rw [hc]; omega, hM.e0, fun hz => (hM.blk hz).keepW hpre hfW hk, ?_⟩
    · rw [h1520]; exact hM.rax
    · rw [h1600]; exact hM.r15
    · by_cases hz : hlen m i = 0
      · intro j hj; omega
      · exact done_keepW hpre (hM.blk hz).pF (Nat.le_refl _) hM.done hfW
  · have hfull : lenM m + i = capAt st.data.dmem (outOf m) := by leaf_only hc1 [hl16, hl0] [hle, hcO]
    have hk := hm1.kept hwf
    have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (X D m) (xlo D)) :=
      (frR hm1 hwf hww1 (r := 0) rfl (by decide)).mono fun q hq => by
        have h := inLim (lo := 0) (hi := 216) (by decide) hq
        exact inXG hpre (by omega) (by omega)
    have hW : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w77.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [hrg1]; rfl) rfl ho
    have hfw0 := WordsAt.walk1 hM.fw hm1 hwf hww1 (r := 0) rfl (by simp [wordsAvoid, flushW]) (by decide)
    have hfw1 : WordsAt st1.data.dmem (G m) (storeW m i (ps i)) :=
      wordsAt_cons (hfw0 (144, hlenW m i) (by simp)) (wordsAt_cons ((hW 152 (by decide)).trans
        (by rw [h1521]; exact hM.rax)) (wordsAt_cons ((hW 160 (by decide)).trans (by rw [h1601]; exact hM.r15))
        (WordsAt.sub hfw0 fun q hq => List.mem_cons_of_mem _ hq)))
    have hfr1 : Frame m st1.data := frame_of hM.fr (CallFrame.walk1 (frame_cf hM.fr) hm1 hwf hww1 (r := 0) rfl
      (by simp [wordsAvoid, ws]) (by decide))
    have hh1 := hM.heap.keepW hpre hfW hk
    obtain ⟨hc1', -, hl1', -⟩ := hdr_keepW hpre hfW
    have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 hsp1).trans (eval_ptr rfl 8)
    have hdi : reg st1.data .rdi = outOf m := (reg_of hm1 hdi1).trans h96
    obtain ⟨hs, hWn, hx1, hx2, hWg⟩ := growW hpre hrsp1
    have wM : Mapped st1.data.dmem (X D m) (xlo D + 16) :=
      CallFrameOut.kept_of hfr1 hpre.wMap (oldOut hpre hpre.wNw fun hc => hpre.bW hc)
    obtain ⟨gM, gN⟩ := part_ok wM hpre.wNw (Kept.refl _) hx1 hx2
    have oM1 : Mapped st1.data.dmem (outOf m) 24 := oM.of_kept hk
    have hfull1 : lenAt st1.data.dmem (outOf m) = capAt st1.data.dmem (outOf m) := by
      rw [hh1.len, hc1']; exact hfull
    have hfit : ncap 80 (capAt st1.data.dmem (outOf m)) * 80 ≤ 2 ^ 63 - 8 := by
      have := hpre.fit
      have := ncap_mono (e := 80) (show capAt st1.data.dmem (outOf m) ≤ lenM m + fn m by
        rw [hc1', ← hfull]; have := hM.lt; omega)
      have := Nat.mul_le_mul_right 80 this
      omega
    have hvW : Apart (outOf m) 24 (GrowOne.W st1.data) (stack + 224) := apart_sub hpre.oW hx1 hx2
    have hbW : capAt st1.data.dmem (outOf m) ≠ 0 → Apart (ptrAt st1.data.dmem (outOf m))
        (capAt st1.data.dmem (outOf m) * 80) (GrowOne.W st1.data) (stack + 224) := fun hc =>
      LeafCoord.apart_of_notIn (by omega) (by omega) (hh1.vec.own hc).2.2.2.1 fun b hb hin =>
        cur_notW hpre hh1 hb (inRange_part hpre.wNw gN hx1 hx2 hin)
    have hgp := growPre (a := 8) hdi hh1.vec hfit hs (by rw [hrsp1, toNat_add_ofNat _ _ (by omega), gg]; omega)
      gM gN (apart_sub hpre.wG.symm hx1 hx2).symm oM1 hpre.oNw hpre.oG hvW hbW (hfr1.df.trans hpre.df)
    have hpost : ∀ d', GrowOne.Post 8 80 st1.data d' → _ := fun d' hq => growPost (w := 10) hdi hh1.vec hfull1 hfit
      (by decide) rfl (by decide) oM1 hpre.oNw hpre.oG hvW gN hq
    refine CallFrame.free (frame_cf hfr1) hpc1 hgo hgp (Rf := InRange (ptrAt st1.data.dmem (outOf m))
      (blkAt st1.data.dmem (outOf m) 80)) (X := fun q => InRange (outOf m) 16 q ∨
        InRange (ptrAt st1.data.dmem (outOf m)) (blkAt st1.data.dmem (outOf m) 80) q ∨
        st1.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q)
      (fun d' hq => ?_) (fun q hq b hb => grow_miss hpre hfr1 hh1 hrsp1 (ws_off q hq).1
        (by have := ws_off q hq; omega)) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
    · obtain ⟨-, -, -, -, hMv, hF, hS⟩ := hpost d' hq
      refine ⟨hF.mono fun q hy => ?_, hS⟩
      rcases hy with hy | hy | hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · by_cases h0 : InRange (ptrAt st1.data.dmem (outOf m)) (blkAt st1.data.dmem (outOf m) 80) q
        · exact .inr (.inl h0)
        · obtain ⟨hl, he⟩ := off_of_in hy
          rw [← he] at h0 ⊢
          exact .inr (.inr (.inl (hMv.2.2.2.2.2.2.1 _ hl h0)))
      · exact .inr (.inr (.inr (.inl hy)))
      · exact .inr (.inr (.inr (.inr hy)))
    obtain ⟨hV2, hcap2, hlen2, hel2, hMv, hF, hS⟩ := hpost _ hq
    have hc2 : 0 < capAt st2.data.dmem (outOf m) := by rw [hcap2]; unfold ncap; omega
    rw [← hcap2] at hMv hF
    have hh2 := hh1.grow hpre hV2 hlen2 hel2 hMv hF hWg hS.2.1 hc2
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], st2.data.regs.get64 r = st1.data.regs.get64 r :=
      fun r hrm => hcs2 r (by simp at hrm; rcases hrm with rfl | rfl | rfl | rfl <;> rfl)
    have hbd : hlen m i ≠ 0 → Blk D m ps i st2.data.dmem (ps i) ∧ Done m st2.data.dmem i (ps i) (hlen m i) :=
      fun hz => Blk.grow hpre hh1 ((hM.blk hz).keepW hpre hfW hk)
        (done_keepW hpre (hM.blk hz).pF (Nat.le_refl _) hM.done hfW) hz hMv hF hWg hS.2.1 hc2
    refine ⟨hpc2, hM.lt, (hr .rbx (by simp)).trans ((reg_of hm1 hbx1).trans hl16),
      (hr .r12 (by simp)).trans ((reg_all hm1 hk1 (by simp)).trans hM.r12),
      (hr .r14 (by simp)).trans ((reg_of hm1 h141).trans h96),
      (hr .rbp (by simp)).trans ((reg_all hm1 hk1 (by simp)).trans hM.rbp), rsp_back (o := 8) hrsp1 hsp2,
      ⟨hcfo.words, hcfo.df.trans hfr1.df, fun q hq hm => hcfo.kept q (notCur hh1 hm hq) (hfr1.kept q hq hm)⟩,
      hfw1.keep hF fun q hq b hb => ?_, hh2, ?_, hM.e0, fun hz => (hbd hz).1, ?_⟩
    · have ho : 120 ≤ q.1 ∧ q.1 ≤ 160 := by
        simp only [storeW, flushW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      intro hy
      refine grow_miss hpre hfr1 hh1 hrsp1 (o := q.1) (j := b) (by omega) (by omega) ?_
      rcases hy with hy | hy | hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · by_cases h0 : InRange (ptrAt st1.data.dmem (outOf m)) (blkAt st1.data.dmem (outOf m) 80)
          (G m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 b)
        · exact .inr (.inl h0)
        · obtain ⟨hl, he⟩ := off_of_in hy
          rw [← he] at h0 ⊢
          exact .inr (.inr (.inl (hMv.2.2.2.2.2.2.1 _ hl h0)))
      · exact .inr (.inr (.inr (.inl hy)))
      · exact .inr (.inr (.inr (.inr hy)))
    · rw [hcap2, hc1', ← hfull]; unfold ncap; omega
    · by_cases hz : hlen m i = 0
      · intro j hj; omega
      · exact (hbd hz).2

end

end X86.Pilot.TableBlocks
