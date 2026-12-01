module

public import X86.Pilot.TryMapLvDefs
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept: the temporary freed

`msStepLv`: `TryMap.msStep` carrying `Lv` and the output's block live: `free` drops the temporary, new since the entry,
apart from the earlier layouts' blocks (`Tmp.ap`) and the output's (`MS.oap`).
-/

namespace X86.Pilot.TryMapLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks X86.Pilot.TryMap

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Back from `stack_offsets`**: the temporary freed when it is one, the output in R15, R12, RBX, RCX. -/
theorem msStepLv {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label freeL) Alloc.FreePre Alloc.FreePost)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hS : MS k m i st) (hlv : Lv m i st.data.dmem)
    (hO : LvL m st.data.dmem (B m + BitVec.ofNat 64 32) i) (hA : OA m st.data.dmem i) :
    Eventually (stepX) (fun st' => ST k m i st' ∧ Lv m i st'.data.dmem ∧
      LvL m st'.data.dmem (B m + BitVec.ofNat 64 32) i ∧ OA m st'.data.dmem i) st := by
  have hk := hS.inv.cf.kept
  have hlt := hS.lt
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -⟩ := geo hpre
  have hBW := B_W hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S57 st.data := by match_with using [S57] [hS.rsp] []
  ok_split w57_ok with hkp0 hbx0 hcx0 hsp0 h120 h150 hmem0 hrg0 hkp1 hbx1 hdi1 hsp1 h121 h131 h151 hra1 hww1
    hrg1
  have hL : ∀ o, o + 8 ≤ 216 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm ho
  walk_open hp w57 hwf hS.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- no temporary
    have hww : writesWithin w57.S0 [] = true := by rw [writesWithin, hmem0]; rfl
    obtain ⟨hI1, hfw⟩ := Inv.walk hpre (by omega) hS.inv hm1 hwf hww rfl (by decide) (by simp [wordsAvoid, ws])
      (by simp)
    have hf0 := frR hm1 hwf hww (r := 0) rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = E.load 0 o 8 := fun o ho =>
      (word_off hf0 (by omega_only [hBn', ho]) rfl).trans (hL o ho).symm
    exact .done _ ⟨⟨hpc1, hlt, hI1, (reg_of hm1 hsp0).trans (eval_ptr rfl 8),
      (reg_all hm1 hkp0 (by simp)).trans hS.rbp, (reg_all hm1 hkp0 (by simp)).trans hS.r14,
      hS.out.keepB hf0 (fun j hj ⟨p, hp, _⟩ => by simp at hp) (fun _ _ _ ⟨p, hp, _⟩ => by simp at hp) (hm1.kept hwf),
      (reg_of hm1 h150).trans (hw 32 (by decide)).symm, (reg_of hm1 h120).trans (hw 40 (by decide)).symm,
      (reg_of hm1 hbx0).trans (hw 48 (by decide)).symm, (reg_of hm1 hcx0).trans (hw 56 (by decide)).symm⟩,
      hlv.walk (fr_live hpre hfw) (blkW_walk hfw),
      hO.keep (hf0.word fun _ _ ⟨p, hp, _⟩ => by simp at hp) (fr_live hpre hfw _),
      hA.keep (hf0.word fun _ _ ⟨p, hp, _⟩ => by simp at hp) (blkW_walk hfw)⟩
  · -- `free(temporary)`
    obtain ⟨hI1, hfF⟩ := Inv.walk hpre (by omega) hS.inv hm1 hwf hww1 rfl (by decide) (by simp [wordsAvoid, ws])
      (by simp)
    have hf0 := frR hm1 hwf hww1 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hk1m := hI1.cf.kept
    have hc24 : (word st.data.dmem (B m + BitVec.ofNat 64 24)).toNat ≠ 0 := by
      leaf_only hc1 [hL 24 (by decide)] []
    obtain ⟨hn, -, ht⟩ : nT m i ≠ 0 ∧ word st.data.dmem (B m + BitVec.ofNat 64 24) = nW m i ∧
        Tmp m i st.data.dmem (st.data.regs.get64 .r13) (nT m i) := by
      rcases hS.cap with ⟨-, hc⟩ | h
      · rw [hc] at hc24; exact absurd rfl hc24
      · exact h
    have hoap := hS.oap hn
    generalize hpv : st.data.regs.get64 .r13 = p at ht hoap
    have ht1 : Tmp m i st1.data.dmem p (nT m i) := ht.walk hpre hfF hk1
    have hdi : st1.data.regs.get64 .rdi = p := (reg_of hm1 hdi1).trans hpv
    have hsp : rspOf st1.data = B m := (reg_of hm1 hsp1).trans (ptr0 rfl)
    have hrs : (rspOf st1.data).toNat = (B m).toNat := by rw [hsp]
    have ewin : Alloc.win st1.data = W m + BitVec.ofNat 64 168 := by
      apply BitVec.eq_of_toNat_eq
      unfold Alloc.win
      rw [toNat_below (by omega_only [hrs, hBW]), toNat_add_ofNat _ _ (by omega_only [w0]), hrs]
      omega_only [hBW]
    have ewn : (W m + BitVec.ofNat 64 168).toNat = (W m).toNat + 168 := toNat_add_ofNat _ _ (by omega_only [w0])
    obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1m (b := W m + BitVec.ofNat 64 168) (n := stack + 8)
      (by omega_only [ewn]) (by omega_only [ewn, hBW])
    have wM0 : Mapped m.dmem (W m + BitVec.ofNat 64 168) (stack + 8) :=
      (part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := W m + BitVec.ofNat 64 168) (n := stack + 8)
        (by omega_only [ewn]) (by omega_only [ewn, hBW])).1
    have hP : Alloc.FreePre st1.data :=
      ⟨⟨by omega_only [hrs, hBW], by rw [ewin]; exact wM, by rw [ewin]; exact wN,
        by rw [ewin]; unfold Apart; omega_only [ewn, wG], hI1.cf.df.trans hpre.df⟩,
        .inr ⟨8 * nT m i, by rw [reg, hdi]; exact ⟨ht1.lv, ht1.map, ht1.nw, ht1.g,
          by rw [ewin]; exact freshApart ht1.fresh ht1.nw wM0 (by omega) (by omega)⟩⟩⟩
    let X : BitVec 64 → Prop := fun q => InRange p (8 * nT m i) q ∨ InRange base size q ∨
      InRange (W m) (stack + 168) q
    have hwX : ∀ q, InRange (Alloc.win st1.data) stack q → InRange (W m) (stack + 168) q := fun q h => by
      rw [ewin, inRange_iff (by omega_only [ewn, w0]), ewn] at h
      exact (inW hpre (by omega_only [])).mpr (by omega_only [h])
    have hQ : ∀ d', Alloc.FreePost st1.data d' →
        SameOutside st1.data.dmem d'.dmem X ∧ Alloc.SavedOut st1.data d' (InRange p (8 * nT m i)) := by
      intro d' hq
      by_cases hp0 : p = 0
      · obtain ⟨-, hA, hso⟩ := hq.1 (by rw [reg, hdi, hp0])
        exact ⟨hA.mono fun q h => h.elim (fun h => h.elim) fun h => h.elim (fun h => .inr (.inl h))
          fun h => .inr (.inr (hwX q h)), ⟨hso.1, fun q _ hq => hso.2.1 q (fun h => h) hq, hso.2.2⟩⟩
      · obtain ⟨-, -, -, hA, hso⟩ := hq.2 (8 * nT m i) (by rw [reg, hdi]; exact ht1.lv) (by rw [reg, hdi]; exact hp0)
        rw [reg, hdi] at hA hso
        exact ⟨hA.mono fun q h => h.elim (fun h => .inl h) fun h => h.elim (fun h => .inr (.inl h))
          fun h => .inr (.inr (hwX q h)), hso⟩
    have hXfr : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 216 → ¬X q := fun q h1 h2 hx => by
      rcases hx with h | h | h
      · obtain ⟨u, hu, rfl⟩ := inR_ex h
        have := frame_map hpre (Kept.refl _) ⟨h1, h2⟩
        rw [ht.fresh u hu] at this
        exact absurd this (by decide)
      · rw [inRange_iff (by omega_only [b0])] at h; omega_only [h, h1, h2, hBW, w0, wG]
      · rw [inW hpre (by omega_only [])] at h; omega_only [h, h1, hBW]
    refine X86.Cfg.CallFrame.free hI1.cf hpc1 hfree hP hQ (fun q hq j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · have ho := ws_off hq
      have e := ws_nat hpre (o := q.1) (j := j) (by omega)
      exact hXfr _ (by omega) (by omega)
    obtain ⟨hf2, hso⟩ := hQ _ hq
    have hkm2 : Kept m.dmem st2.data.dmem := fun q hq' => hcfo.kept q (fun h => by
      obtain ⟨u, hu, rfl⟩ := inR_ex h
      rw [ht.fresh u hu] at hq'
      exact absurd hq' (by decide)) hq'
    have hcf2 : CallFrame m (B m) (ws m) st2.data := X86.Cfg.CallFrame.rebase hcfo rfl hkm2
    have hS2 : ∀ t < i, ∀ j < 32, ¬X (slot m t + BitVec.ofNat 64 j) := fun t ht' j hj => by
      have e := ws_nat hpre (o := 64 + 32 * t) (j := j) (by omega)
      exact hXfr _ (by unfold slot; omega) (by unfold slot; omega)
    have blkX : ∀ (a : BitVec 64) (na : Nat), Apart p (8 * nT m i) a na → NoWrap a na → Apart a na base size →
        (∀ u < na, m.dmem.get? (a + BitVec.ofNat 64 u) = none) → ∀ u < na, ¬X (a + BitVec.ofNat 64 u) :=
      fun a na hap haN haG haF u hu hx => by
        rcases hx with h | h | h
        · exact hap.notIn0 ht1.nw haN (Nat.le_refl _) hu h
        · exact (show Apart base size a na from haG.elim Or.inr Or.inl).notIn0 base_nw haN (Nat.le_refl _) hu h
        · exact fresh_notW hpre (haF u hu) (by omega) h
    have out1 : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 32) i := hS.out.keepB hf0
      (fun j hj => by
        have e := ws_nat hpre (o := 32) (j := j) (by omega)
        rintro ⟨q, hq, h1, h2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        dsimp only at h1 h2
        omega)
      (fun hn' u hu h => by
        obtain ⟨q, hq, h1, h2⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        dsimp only at h1 h2
        exact hS.out.blk_notW hpre hn' hu (Nat.le_refl _)
          ((inW hpre (by omega_only [])).mpr (by omega_only [h1, h2, hBW])))
      hk1
    have hob : word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) =
        word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
      rw [← add_ofNat_add]
      exact word_off hf0 (by omega_only [hBn']) (by decide)
    have hI2 : Inv m i st2.data := ⟨hcf2, (hI1.fr.trans hf2).mono fun q h => h.elim id fun h => by
        rcases h with h | h | h
        · obtain ⟨u, hu, rfl⟩ := inR_ex h
          exact .inr (.inr (ht.fresh u hu))
        · exact .inr (.inl h)
        · exact .inl (inW_mono' hpre h),
      fun t ht' => by
        have hl := hI1.lay t ht'
        refine hl.keepM hf2 (hS2 t ht') (fun hn' => ?_) (fun hn' u hu => ?_)
        · obtain ⟨-, -, pN, -, pG, pF⟩ := hl.2.2.2.2.1 hn'
          exact blkX _ _ (ht1.ap t ht' hn') pN pG pF
        · obtain ⟨-, -, pN, pM, pG, pF⟩ := hl.2.2.2.2.1 hn'
          exact hso.2.1 _ (fun h => blkX _ _ (ht1.ap t ht' hn') pN pG pF u hu (.inl h)) (pM u hu)⟩
    have out2 : LayAt m st2.data.dmem (B m + BitVec.ofNat 64 32) i := by
      obtain ⟨-, -, pN, pM, pG, pF⟩ := out1.2.2.2.2.1 hn
      have hap : Apart p (8 * nT m i) (word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8))
          (8 * nT m i) := by rw [hob]; exact hoap
      refine out1.keepM hf2 (fun j hj => ?_) (fun _ => blkX _ _ hap pN pG pF)
        (fun _ u hu => hso.2.1 _ (fun h => blkX _ _ hap pN pG pF u hu (.inl h)) (pM u hu))
      have e := ws_nat hpre (o := 32) (j := j) (by omega)
      exact hXfr _ (by omega) (by omega)
    have hp0 : p ≠ 0 := fun e => by
      have := ht1.lv
      rw [e, live_null] at this
      cases this
    have hfk := (hq.2 (8 * nT m i) (by rw [reg, hdi]; exact ht1.lv) (by rw [reg, hdi]; exact hp0)).2.2.1
    rw [reg, hdi] at hfk
    have hLv2 : Lv m i st2.data.dmem := (hlv.walk (fr_live hpre hfF) (blkW_walk hfF)).call hfk
      (fun q hq' => ne_fresh (by omega) ht.fresh hq')
      (fun t ht' hn' => (ne_of_apart (ht1.ap t ht' hn') (by omega) (by omega)).symm) (blkW_off hf2 hS2)
    have hw40 : word st2.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) =
        word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
      rw [← add_ofNat_add]
      show word _ (B m + BitVec.ofNat 64 40) = word _ (B m + BitVec.ofNat 64 40)
      exact hf2.word fun j hj => by
        have e := ws_nat hpre (o := 40) (j := j) (by omega)
        exact hXfr _ (by omega) (by omega)
    have hLvO2 : LvL m st2.data.dmem (B m + BitVec.ofNat 64 32) i :=
      (hO.keep hob (fr_live hpre hfF _)).keep hw40 (hfk _ (by
        rw [hob]; exact (ne_of_apart hoap (by omega) (by omega)).symm))
    have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := by
      rw [rsp_back (o := 0) (by rw [hsp]; exact (BitVec.add_zero _).symm) hsp2]
    obtain ⟨hBm2, hBn2⟩ := frame_ok hpre hkm2
    let E2 := Env.ofMachine st2.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
    have hwf2 : E2.WF := by env_with [⟨hBm2, hBn2⟩] [hBn']
    have hm2 : Match E2 S57 st2.data := by match_with using [S57] [hsp2'] []
    ok_split w66_ok with hkp6 hcx6 hsp6 hmem6 hrg6
    walk_open hp w66 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hww6 : writesWithin w66.S0 [] = true := by rw [writesWithin, hmem6]; rfl
    obtain ⟨hI3, hf3w⟩ := Inv.walk hpre (by omega) hI2 hm3 hwf2 hww6 rfl (by decide) (by simp [wordsAvoid, ws])
      (by simp)
    have hf3 := frR hm3 hwf2 hww6 (r := 0) rfl (by decide)
    have fw : ∀ o, 24 ≤ o → o + 8 ≤ 64 →
        word st3.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => (word_off hf3 (by omega_only [hBn', h2]) rfl).trans ((hf2.word fun u hu => by
        have e := ws_nat hpre (o := o) (j := u) (by omega)
        exact hXfr _ (by omega) (by omega)).trans (word_off hf0 (by omega_only [hBn', h2]) (by simp; omega)))
    have hr : ∀ q ∈ [Reg64.rbx, .r12, .r15], st3.data.regs.get64 q = st1.data.regs.get64 q := fun q hq =>
      (reg_all hm3 hkp6 (by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)).trans
        (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl <;> rfl))
    refine .done _ ⟨⟨hpc3, hlt, hI3, (reg_of hm3 hsp6).trans (eval_ptr rfl 8), ?_, ?_,
      out2.keepB hf3 (fun j hj ⟨q, hq, _⟩ => by simp at hq) (fun _ _ _ ⟨q, hq, _⟩ => by simp at hq) (hm3.kept hwf2),
      ?_, ?_, ?_, ?_⟩, hLv2.walk (fr_live hpre hf3w) (blkW_walk hf3w),
      hLvO2.keep (hf3.word fun _ _ ⟨q, hq, _⟩ => by simp at hq) (fr_live hpre hf3w _),
      ((hA.keep hob (blkW_walk hfF)).keep hw40 (blkW_off hf2 hS2)).keep
        (hf3.word fun _ _ ⟨q, hq, _⟩ => by simp at hq) (blkW_walk hf3w)⟩
    · exact (reg_all hm3 hkp6 (q := .rbp) (by simp)).trans ((hcs2 .rbp rfl).trans
        ((reg_all hm1 hkp1 (q := .rbp) (by simp)).trans hS.rbp))
    · exact (reg_all hm3 hkp6 (q := .r14) (by simp)).trans ((hcs2 .r14 rfl).trans
        ((reg_all hm1 hkp1 (q := .r14) (by simp)).trans hS.r14))
    · rw [hr _ (by simp), reg_of hm1 h151, fw 32 (by decide) (by decide)]; exact hL 32 (by decide)
    · rw [hr _ (by simp), reg_of hm1 h121, fw 40 (by decide) (by decide)]; exact hL 40 (by decide)
    · rw [hr _ (by simp), reg_of hm1 hbx1, fw 48 (by decide) (by decide)]; exact hL 48 (by decide)
    · rw [reg_of hm3 hcx6, fw 56 (by decide) (by decide)]
      show st2.data.regs.get64 .r13 = _
      rw [hcs2 _ rfl, reg_of hm1 h131]
      exact hL 56 (by decide)

end

end X86.Pilot.TryMapLv
