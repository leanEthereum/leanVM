module

public import X86.Pilot.RegVCoordKit

/-!
# `tables::C::coord` with the registry kept: the loop

`callStepV` (the recursive call by `PostV`) and `copyStepV`, with `LvKeep` (`HeadV`, `AtCV`).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The recursive call** of turn `j`. -/
theorem callStepV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    (hself : Spec (Labels.label selfL) (fun m' => Pre m' ∧ dOf m' < dOf m) PostV) {q : BitVec 64} {cs : List C}
    (hs : SOk m q cs) {pb : BitVec 64} {j : Nat} {st : MachineState} (hHV : HeadV k m q cs pb j st) :
    Eventually (stepX) (AtCV k m q cs pb j) st := by
  obtain ⟨hH, hLv⟩ := hHV
  have hk0 := hH.cf.kept
  have hwf := envR hpre hk0 (Host.addrOf (k + 76)).toBitVec
  have hm : Match (Env.ofMachine st.data [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 76)).toBitVec) SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with ldx lsi ldi lsp lcs lww lr
  walk_leaves hp wL hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have gk := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at gk
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by cf_walk hH.cf hm1 hwf lww
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf01 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf lww (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wl m) :=
    (hH.frame.trans hf01).mono fun a h => h.elim id fun h => .inl (inF hpre h (by decide) (by decide))
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ lsp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hdi1 : outOf st1.data = B m + BitVec.ofNat 64 32 := (hm1.regs .rdi _ ldi).trans (eval_ptr rfl 32)
  have hsi1 : pOf st1.data = q + BitVec.ofNat 64 (24 * j) := (hm1.regs .rsi _ lsi).trans hH.r15
  have hdx1 : baseOf st1.data = baseOf m := (hm1.regs .rdx _ ldx).trans hH.r14
  obtain ⟨hc, hdd, hP⟩ := recPre hpre hs hH.lt hdi1 hsi1 hsp1 hk1 hfr1 (hm1.df.trans (hH.cf.df.trans hpre.df))
  have hnF1 : nF st1.data = 112 * dOf st1.data + stack + 144 := rfl
  have hF1 : (F st1.data).toNat + nF st1.data = (B m).toNat := by
    have e := f_nat hP.kLo
    have := hP.kLo
    rw [hsp1] at e this
    omega
  have hkm1 := kmap hpre hk1
  have hB32 : (B m + BitVec.ofNat 64 32).toNat = (B m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hX : ∀ p ∈ ws m, ∀ i < 8, ¬Wr st1.data (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi h
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at h
    have hbi : (B m + BitVec.ofNat 64 (p.1 + i)).toNat = (B m).toNat + (p.1 + i) := toNat_add_ofNat _ _ (by omega)
    unfold Wr at h
    rcases h with h | h | h | h
    · rw [hdi1, inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · have := hkm1 (p.1 + i) (by omega)
      rw [h] at this
      exact absurd this (by decide)
  refine CallFrame.step (env := Env.ofMachine st.data [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 76)).toBitVec)
    hcf1 hpc1 hself ⟨hP, hdd⟩ (X := Wr st1.data) (fun d' hq => ⟨hq.1.2.1, hq.1.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨⟨hel, hf2, hsv2⟩, hqL⟩ := hq
  rw [hc, hdx1, hdi1] at hel
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hreg : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    (hcs2 r hr).trans (reg_cs hm1 lcs hr)
  have hX2 : ∀ a, Wr st1.data a → Wl m a := fun a h => by
    unfold Wr at h
    rcases h with h | h | h | h
    · exact .inl (by rw [hdi1] at h; exact inF hpre h (by decide) (by decide))
    · refine .inl ?_
      rw [inRange_iff (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rcases hm' : m.dmem.get? a with _ | x
      · rfl
      · have := hk1 a (by rw [hm']; rfl)
        rw [h] at this
        exact absurd this (by decide)
  have hfr2 : SameOutside m.dmem st2.data.dmem (Wl m) := (hfr1.trans hf2).mono fun a h => h.elim id (hX2 a)
  have hf02 := hf01.trans hf2
  have hXa : ∀ a, Yf m a → (st.data.dmem.get? a).isSome →
      ¬(InRange (B m + BitVec.ofNat 64 0) (8 - 0) a ∨ Wr st1.data a) := by
    intro a ha hsa h
    have hn := not_in_of_none hpre.kMap hpre.kNw ha.1
    rcases h with h | h
    · refine hn ?_
      rw [add_ofNat_zero, inRange_iff (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · unfold Wr at h
      rcases h with h | h | h | h
      · refine hn ?_
        rw [hdi1, inRange_iff (by omega)] at h
        rw [inRange_iff (by omega)]
        omega
      · refine hn ?_
        rw [inRange_iff (by omega)] at h
        rw [inRange_iff (by omega)]
        omega
      · exact ha.2 h
      · have := hk01 a hsa
        rw [h] at this
        exact absurd this (by decide)
  have hw : ∀ o, 8 ≤ o → o + 8 ≤ 32 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf02.word fun i hi h => by
      rw [← add_ofNat_add] at h
      have hbi : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rcases h with h | h
      · rw [add_ofNat_zero, inRange_iff (by omega)] at h; omega
      · unfold Wr at h
        rcases h with h | h | h | h
        · rw [hdi1, inRange_iff (by omega)] at h; omega
        · rw [inRange_iff (by omega)] at h; omega
        · rw [inRange_iff (by omega)] at h; omega
        · have := hkm1 (o + i) (by omega)
          rw [h] at this
          exact absurd this (by decide)
  have hfn := hH.fnw
  unfold NoWrap at hfn
  have hj := hH.lt
  have hdone : ∀ i (h : i < cs.length), i < j → CoordAt st2.data.dmem (Yp m pb (32 * cs.length))
      (pb + BitVec.ofNat 64 (32 * i)) (cs[i].coord (baseOf m)) := fun i h hi =>
    (hH.done i h hi).congr hf02 (fun a ha hsa => hXa a ha.1 hsa) fun i' hi' => by
      rw [← add_ofNat_add]
      exact hXa _ (hH.fy _ (by omega)) (hH.fmap _ (by omega))
  have helem : CoordAt st2.data.dmem (Yp m pb (32 * cs.length)) (B m + BitVec.ofNat 64 32)
      (cs[j].coord (baseOf m)) := hel.mono fun a ha => ⟨⟨by
        rcases hm' : m.dmem.get? a with _ | x
        · rfl
        · have := hk1 a (by rw [hm']; rfl)
          rw [ha.1] at this
          exact absurd this (by decide), ha.2⟩, not_in_of_none (hH.fmap.of_kept hk01) hH.fnw ha.1⟩
  exact .done _ ⟨⟨hpc2, hH.lt, (hreg .r12 rfl).trans hH.r12, (hreg .r13 rfl).trans hH.r13,
    (hreg .r15 rfl).trans hH.r15, (hreg .rbp rfl).trans hH.rbp, (hreg .r14 rfl).trans hH.r14,
    (hreg .rbx rfl).trans hH.rbx, rsp_back (o := 0) (by rw [hsp1, add_ofNat_zero]) hsp2, hcf2,
    (hw 8 (by decide) (by decide)).trans hH.w8, (hw 16 (by decide) (by decide)).trans hH.w16, hH.fnw, hH.fy,
    hH.fmap.of_kept (hk01.trans hk2), hdone, helem, hfr2⟩,
    (hLv.walk hf01 fun a h => nbB hpre h (by decide) (by decide)).call hk1 hqL⟩

/-- **The copy**: the head of turn `j + 1`, or the output and the return. -/
theorem copyStepV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List C}
    (hs : SOk m q cs) {pb : BitVec 64} {j : Nat} {st : MachineState} (hAV : AtCV k m q cs pb j st) :
    Eventually (stepX)
      (fun st' => HeadV k m q cs pb (j + 1) st' ∨ RetCV m (.sum (C.coordL (baseOf m) cs)) st') st := by
  obtain ⟨hA, hLv⟩ := hAV
  have hwf2 := ec_wf hpre hA
  have hm2 := ec_match hA
  obtain ⟨a1, a2, hpe⟩ := atc_geo hpre hA
  obtain ⟨hYX, hTop⟩ := ec_miss hpre hA
  have hj := hA.lt
  have hlt := hs.lt
  have hk := hA.cf.kept
  have hkm := kmap hpre hk
  have hom := hpre.oMap.of_kept hk
  have hfn := hA.fnw
  unfold NoWrap at hfn
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hr13 : (BitVec.ofNat 64 j + BitVec.ofNat 64 1).toNat = j + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  ok_split wC_ok with c12 c13 c15 csp ckp ccp cww cr rsp1 rpo rcp rtag rw8 rw16 rw24 rww rr
  walk_leaves hp wC hwf2 hA.pc hm2 [hA.rbp, hA.r13, BitVec.toNat_add] as st3 hm3 hc3 hpc3
  · have hj1 : j + 1 < cs.length := by leaf_nat hc3 [hA.rbp, hA.r13, BitVec.toNat_add]
    have hk3 := hm3.kept hwf2
    have hf0 : SameOutside st.data.dmem st3.data.dmem (InRange (pb + BitVec.ofNat 64 (32 * j)) 32) := by
      have h := hm3.sameOutside_range hwf2 cww (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl
        (by unfold NoWrap; omega) (by decide)
      simp only [add_ofNat_zero, Nat.sub_zero] at h
      exact h
    have hf0' : SameOutside st.data.dmem st3.data.dmem (X1 m pb j) := hf0.mono fun a h => .inr (.inl h)
    have helem3 := hA.elem.move (bytes_of_words hA.elem.mapped ((hA.fmap.shift (by omega)).of_kept hk3)
      (ec_copy hpre hA hm3 cr ccp)) hf0' fun a ha _ => hYX a ha
    have hwk : ∀ o, o + 8 ≤ 120 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
        word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => hf0.word fun i hi h => by
      unfold Apart at a1
      have hbi : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rw [← add_ofNat_add, inRange_iff (by omega)] at h
      omega
    refine .done _ (.inl ⟨⟨hpc3, hj1, (hm3.regs .r12 _ c12).trans ?_, (hm3.regs .r13 _ c13).trans ?_,
      (hm3.regs .r15 _ c15).trans ?_, (reg_all hm3 ckp (q := .rbp) (by simp)).trans hA.rbp,
      (reg_all hm3 ckp (q := .r14) (by simp)).trans hA.r14, (reg_all hm3 ckp (q := .rbx) (by simp)).trans hA.rbx,
      (hm3.regs .rsp _ csp).trans (eval_ptr rfl 8),
      hA.cf.walk hm3 hwf2 cww (r := 0) (sz := 120) rfl rfl fun q hq hne b sz' hb => ?_,
      (hwk 8 (by decide)).trans hA.w8, (hwk 16 (by decide)).trans hA.w16, hA.fnw, hA.fy, hA.fmap.of_kept hk3,
      fun i h hi => ?_, (hA.frame.trans hf0).mono fun a h => h.elim id fun h => .inr (.inr (ec_fresh hpre hA h))⟩,
      hLv.walk hf0' fun a h => x1_nb hpre hA h⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r12) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r12, addK]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r13, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r15) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r15, addK]
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact a1
    · rcases Nat.lt_or_ge i j with hij | hij
      · exact (hA.done i h hij).congr hf0' (fun a ha _ => hYX a ha) (hTop i hij)
      · obtain rfl : i = j := by omega
        exact helem3
  · have hj1 : j + 1 = cs.length := by leaf_nat hc3 [hA.rbp, hA.r13, BitVec.toNat_add]
    have hk3 := hm3.kept hwf2
    have hb24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    have hf3 : SameOutside st.data.dmem st3.data.dmem (X1 m pb j) := by
      unfold Apart at a1 a2
      refine (hm3.sameOutside_within hwf2 rww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inl (by rw [inRange_iff (by omega), hb24]; omega)
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inr (.inr (by rw [inRange_iff hpre.oNw]; omega))
    have helem3 := hA.elem.move (bytes_of_words hA.elem.mapped ((hA.fmap.shift (by omega)).of_kept hk3)
      (ec_copy hpre hA hm3 rr rcp)) hf3 fun a ha _ => hYX a ha
    have hom3 := hom.of_kept hk3
    have htag : TagAt st3.data.dmem (outOf m) 6 := tagAt_of (hom3.mono (by decide)) (by
      have h := wordN_walk hm3 hwf2 (r := 2) (o := 0) (w := 4) (sz := 32) (by rw [rr]; rfl) rfl (by decide)
        (by decide)
      rw [add_ofNat_zero, rtag] at h
      exact h)
    have hw16 : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = pb := by
      rw [hm3.word hwf2 (r := 2) (sz := 32) (by rw [rr]; rfl) rfl (o := 16) (by decide), rw16]
      show (EC m pb j st).load 0 16 8 = pb
      rw [load_eq (r := 0) rfl hkm (by decide)]
      exact hA.w16
    have hw24 : word st3.data.dmem (outOf m + BitVec.ofNat 64 24) =
        BitVec.ofNat 64 (C.coordL (baseOf m) cs).length := by
      rw [hm3.word hwf2 (r := 2) (sz := 32) (by rw [rr]; rfl) rfl (o := 24) (by decide), rw24, C.coordL_length]
      exact hA.rbp
    have hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = m.regs.get64 r :=
      exit_saved hm3 rfl hkm rpo (fun p hp => ?_) (fun q hq hn => absurd ?_ hn)
    · refine .done _ (.inr (RetC.v ⟨exit_ret (r := 0) rfl hkm (o := 112)
        (by decide) (hA.cf.word_at (by simp [ws])) hpc3,
        exit_rsp hm3 rfl rsp1 (k := 120) (by rw [← bk m, BitVec.add_assoc]; congr 1),
        .sum (q := pb) htag hom3 hw16 hw24 (by rw [C.coordL_length]; omega) (by rw [C.coordL_length]; exact hA.fnw)
          (fun i hi => hA.fy i (by rw [C.coordL_length] at hi; exact hi)) (fun i hi => ?_),
        (hA.frame.trans hf3).mono fun a h => ?_, hsv, hk.trans hk3, hm3.df.trans hA.cf.df⟩
        (hLv.walk hf3 fun a h => x1_nb hpre hA h)))
      · have hi' : i < cs.length := by rw [C.coordL_length] at hi; exact hi
        rw [C.coordL_get (baseOf m) cs i hi']
        rcases Nat.lt_or_ge i j with hij | hij
        · exact ((hA.done i hi' hij).congr hf3 (fun a ha _ => hYX a ha) (hTop i hij)).mono fun a h => h.1
        · obtain rfl : i = j := by omega
          exact helem3.mono fun a h => h.1
      · rcases h with h | h
        · unfold Wl at h
          rcases h with h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · unfold X1 at h
          rcases h with h | h | h
          · exact .inr (.inl (inF hpre h (by decide) (by decide)))
          · exact .inr (.inr (.inr (ec_fresh hpre hA h)))
          · exact .inl h
    · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
    · have h := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]

end

end X86.Pilot.Coord
