module

public import X86.Pilot.TryMapLvDefs
public import X86.Pilot.TmHead
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept: the entry, the head, `__rust_alloc`

`entryLv`, `headStepLv`, `allocStepLv`: `TryMap.entry`, `headStep`, `allocStep` carrying `Lv` (the walks by
`fr_live`, `__rust_alloc`'s new block fresh: `Lv.call`).
-/

namespace X86.Pilot.TryMapLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks X86.Pilot.TryMap

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The entry**: turn 0's head. -/
theorem entryLv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H k m 0 st ∧ Lv m 0 st.data.dmem) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (Kept.refl _)
  have hrsp : rspOf m = B m + BitVec.ofNat 64 208 := (below_add _ _).symm
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine m [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S0 m := by match_with using [S0] [hrsp] []
  ok_split w0_ok with hk hbx hcx hbp hsp h14 hw16 hw160 hw168 hw176 hw184 hw192 hw200 hw208 hww hr
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hW8 : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl ho
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (fun q => ∃ p ∈ [(0, 16, 24), (0, 160, 208)],
      (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW8 160 (by decide)).trans (by rw [hw160]; rfl)
    · exact (hW8 168 (by decide)).trans (by rw [hw168]; rfl)
    · exact (hW8 176 (by decide)).trans (by rw [hw176]; rfl)
    · exact (hW8 184 (by decide)).trans (by rw [hw184]; rfl)
    · exact (hW8 192 (by decide)).trans (by rw [hw192]; rfl)
    · exact (hW8 200 (by decide)).trans (by rw [hw200]; rfl)
    · refine (hW8 208 (by decide)).trans ?_
      rw [hw208]
      show E.load 0 208 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  refine .done _ ⟨⟨hpc1, by decide, ⟨hcf1, hf1.mono fun q ⟨p, hp, h1, h2⟩ => ?_, fun t ht => absurd ht (by omega)⟩,
    by reg_fast [] [], by reg_fast [] [],
    (reg_of hm1 h14).trans (by rw [Nat.mul_zero, BitVec.add_zero]; rfl), by reg_fast [] [], by reg_fast [] []⟩,
    ⟨fun q _ => fr_live' hpre hf1 (by decide) q, fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega)⟩⟩
  left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [inW hpre (by omega)]
  rcases hp with rfl | rfl
  all_goals dsimp only at h1 h2; omega_only [h1, h2, hB, hW, h0]

/-- **A turn's head**: to `__rust_alloc` and back, or (an empty slice) to the call to `stack_offsets`. -/
theorem headStepLv {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H k m i st) (hlv : Lv m i st.data.dmem) :
    Eventually (stepX) (fun st' => (AL k m i st' ∨ MP k m i st') ∧ Lv m i st'.data.dmem) st := by
  have hk := hH.inv.cf.kept
  have hlt := hH.lt
  have hn8 := hpre.n8 i hlt
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, a0, aW, aG⟩ := geo hpre
  have hBW := B_W hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have eA : (arrOf m + BitVec.ofNat 64 (16 * i)).toNat = (arrOf m).toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega_only [a0, hlt])
  have aM : Mapped st.data.dmem (arrOf m + BitVec.ofNat 64 (16 * i)) 16 :=
    (hpre.aMap.shift (by omega_only [hlt])).of_kept hk
  have aN : NoWrap (arrOf m + BitVec.ofNat 64 (16 * i)) 16 := by unfold NoWrap; omega_only [eA, a0, hlt]
  have hBn' := hBn
  have aN' := aN
  unfold NoWrap at hBn' aN'
  let E := Env.ofMachine st.data [(B m, 216), (arrOf m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 28)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨aM, aN⟩] [hBn', aN', eA, hB, hW, h0, hBW, aW, hlt]
  have hm : Match E S13 st.data := by
    match_with using [S13] [hH.rsp, hH.rbx, hH.rcx] []
    refine alias_nat (o := 0) rfl ?_
    show (st.data.regs.get64 .r14).toNat = _
    rw [hH.r14]
    simp only [Nat.add_zero]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  -- the slice's words, as at the entry
  have hnx : ∀ o, o < 48 → ¬Xf m (arrOf m + BitVec.ofNat 64 o) := fun o ho hx => by
    have e3 : (arrOf m + BitVec.ofNat 64 o).toNat = (arrOf m).toNat + o := toNat_add_ofNat _ _ (by omega_only [a0, ho])
    rcases hx with h | h | h
    · rw [inW hpre (by omega_only []), e3] at h; omega_only [h, aW, ho]
    · rw [inRange_iff (by omega_only [b0]), e3] at h; omega_only [h, aG, ho]
    · have := hpre.aMap o ho
      rw [h] at this
      exact absurd this (by decide)
  have hA : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word m.dmem (arrOf m + BitVec.ofNat 64 (16 * i + o)) := by
    intro o ho
    rw [load_eq (r := 1) rfl aM (by omega_only [ho]), add_ofNat_add]
    refine hH.inv.fr.word fun u hu => ?_
    rw [show arrOf m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 o + BitVec.ofNat 64 u =
      arrOf m + BitVec.ofNat 64 (16 * i + o + u) by rw [add_ofNat_add, add_ofNat_add]]
    exact hnx _ (by omega_only [hlt, ho, hu])
  have hl8 : E.load 1 8 8 = BitVec.ofNat 64 (nT m i) := (hA 8 (by decide)).trans (by
    unfold nT nW; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hl0 : E.load 1 0 8 = bpT m i := hA 0 (by decide)
  have hov : ovf.eval E = true := ovf_true (by rw [hl8, BitVec.toNat_ofNat]; omega_only [hn8])
  have hK : nT m i * 8 < 2 ^ 64 := by unfold K at hn8; omega_only [hn8]
  ok_split w13_ok with hr0 hkp1 hbx1 hsp1 h131 h121 hw1 hww1 hrg1 hrg2 hkp3 hbx3 hdi3 hsi3 hsp3 h123 h153 hra3
    hww3 hrg3
  walk_open hp w13 hwf hH.pc hm [hl8] [hK] as st1 hm1 hc1 hpc1
  · -- the overflow test: excluded
    exfalso
    have h1 : (SBool.not ovf).eval E = true := hc1.1
    simp only [SBool.eval, hov] at h1
    exact absurd h1 (by decide)
  · -- an empty slice: to the call
    have hn0 : nT m i = 0 := by leaf_only hc1 [hl8] [hK]
    obtain ⟨hI1, hfw⟩ := Inv.walk hpre (by omega) hH.inv hm1 hwf hww1 rfl (by decide)
      (by simp [wordsAvoid, ws]) (by simp)
    have hw24 := hm1.word hwf (r := 0) (o := 24) (sz := 216) (by rw [hrg1]; rfl) rfl (by decide)
    rw [hw1] at hw24
    have hnW : nW m i = 0 := BitVec.eq_of_toNat_eq (by unfold nT at hn0; rw [hn0]; rfl)
    refine .done _ ⟨.inr ⟨hpc1, hlt, hI1, (reg_of hm1 hsp1).trans (eval_ptr rfl 8),
      (reg_all hm1 hkp1 (by simp)).trans hH.rbp, (reg_all hm1 hkp1 (by simp)).trans hH.r14,
      (reg_of hm1 hbx1).trans (eval_ptr rfl 32), (reg_of hm1 h121).trans hnW.symm, .inl ⟨hn0, hw24⟩,
      fun h => absurd hn0 h⟩, hlv.walk (fr_live hpre hfw) (blkW_walk hfw)⟩
  · -- `__rust_alloc(8 n, 8)`
    have hn0 : nT m i ≠ 0 := by leaf_only hc1 [hl8] [hK]
    obtain ⟨hI1, hf1⟩ := Inv.walk hpre (by omega) hH.inv hm1 hwf hww3 rfl (by decide)
      (by simp [wordsAvoid, ws]) (by simp)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hk1m : Kept m.dmem st1.data.dmem := hI1.cf.kept
    have hsp : rspOf st1.data = B m := (reg_of hm1 hsp3).trans (ptr0 rfl)
    have hrs : (rspOf st1.data).toNat = (B m).toNat := by rw [hsp]
    have hal : RustAlloc.alignOf st1.data = 8 := by
      unfold RustAlloc.alignOf; rw [reg, reg_of hm1 hsi3]; rfl
    have hsz : RustAlloc.sizeOf st1.data = 8 * nT m i := by
      unfold RustAlloc.sizeOf
      rw [reg, reg_of hm1 hdi3]
      show (BinOp.apply .mul .W64 (E.load 1 8 8) (BitVec.ofNat 64 8)).toNat = _
      rw [hl8, mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK, Nat.mul_comm]
    have eRW : RustAlloc.W st1.data = W m + BitVec.ofNat 64 136 := by
      apply BitVec.eq_of_toNat_eq
      unfold RustAlloc.W
      rw [toNat_below (by omega_only [hrs, hBW]), toNat_add_ofNat _ _ (by omega_only [w0]), hrs]
      omega_only [hBW]
    have eRn : (W m + BitVec.ofNat 64 136).toNat = (W m).toNat + 136 := toNat_add_ofNat _ _ (by omega_only [w0])
    obtain ⟨rM, rN⟩ := part_ok hpre.wMap hpre.wNw hk1m (b := W m + BitVec.ofNat 64 136) (n := stack + 40)
      (by omega_only [eRn]) (by omega_only [eRn, hBW])
    have hP : RustAlloc.Pre st1.data :=
      ⟨by rw [hal]; decide, by omega_only [hrs, hBW], by rw [eRW]; exact rM, by rw [eRW]; exact rN,
        by rw [eRW]; unfold Apart; omega_only [eRn, wG], hI1.cf.df.trans hpre.df⟩
    let X : BitVec 64 → Prop := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (W m) (stack + 168) q
    have hQX : ∀ d', MallocKit.NonNull RustAlloc.Post st1.data d' →
        SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := fun d' ⟨⟨_, hnz, hsv⟩, hax⟩ => by
      obtain ⟨hF, -, -, hfr⟩ := hnz hax
      refine ⟨hfr.mono fun q h => ?_, hsv⟩
      rcases h with h | h | h
      · obtain ⟨u, hu, rfl⟩ := inR_ex h
        exact .inl (hF.2.1 u hu)
      · exact .inr (.inl h)
      · rw [eRW, inRange_iff (by omega_only [eRn, w0]), eRn] at h
        exact .inr (.inr ((inW hpre (by omega_only [])).mpr (by omega_only [h])))
    have hXfr : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 216 → ¬X q := fun q h1 h2 hx => by
      rcases hx with h | h | h
      · have := frame_map hpre hk1m ⟨h1, h2⟩
        rw [h] at this; exact absurd this (by decide)
      · rw [inRange_iff (by omega_only [b0])] at h; omega_only [h, h1, h2, hBW, w0, wG]
      · rw [inW hpre (by omega_only [])] at h; omega_only [h, h1, hBW]
    refine CallFrame.step hI1.cf hpc1 hra hP hQX (fun q hq j hj => ?_)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
    · have ho := ws_off hq
      have e := ws_nat hpre (o := q.1) (j := j) (by omega)
      exact hXfr _ (by omega) (by omega)
    obtain ⟨hf2, -⟩ := hQX _ hq
    obtain ⟨⟨-, hnz, hsv⟩, hax⟩ := hq
    obtain ⟨hF, -, hadd, -⟩ := hnz hax
    rw [hsz] at hF hadd
    have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
    have hS : ∀ t < i, ∀ u < 32, ¬X (slot m t + BitVec.ofNat 64 u) := fun t ht u hu => by
      have e := ws_nat hpre (o := 64 + 32 * t) (j := u) (by omega)
      exact hXfr _ (by unfold slot; omega) (by unfold slot; omega)
    have hblk : ∀ t < i, blkW m st2.data.dmem t = blkW m st1.data.dmem t := fun t ht =>
      hf2.word fun u hu => by
        rw [slot, ← add_ofNat_add, ← add_ofNat_add]
        have := hS t ht (8 + u) (by omega)
        rwa [slot, ← add_ofNat_add] at this
    have hLv : Lv m i st2.data.dmem := (hlv.walk (fr_live hpre hf1) (blkW_walk hf1)).call hadd.keep
      (fun q hq => ne_fresh (by omega) hF.2.1 (hk1m q hq)) (fun t ht hn => blk_ne (hI1.lay t ht) hn (by omega) hF.2.1)
      hblk
    refine .done _ ⟨.inl ⟨hpc2, hlt, hI1.keep hcf2 hf2 (fun q h => ?_) hS (fun t ht hn u hu h => ?_) hk2,
      by rw [rsp_back (o := 0) (by rw [hsp]; exact (BitVec.add_zero _).symm) hsp2],
      by rw [hcs2 _ rfl]; exact (reg_all hm1 hkp3 (by simp)).trans hH.rbp,
      by rw [hcs2 _ rfl]; exact (reg_all hm1 hkp3 (by simp)).trans hH.r14,
      by rw [hcs2 _ rfl]; exact (reg_of hm1 hbx3).trans (eval_ptr rfl 32),
      by rw [hcs2 _ rfl, reg_of hm1 h123]; exact (hA 8 (by decide)),
      by rw [hcs2 _ rfl, reg_of hm1 h153]; exact hl0, hn0, hax,
      ⟨hF.1, hF.2.2.1, hF.2.2.2, hadd.1, fun u hu => noneOfKept hk1m (hF.2.1 u hu),
        fun t ht hn => ?_⟩⟩, hLv⟩
    · rcases h with h | h | h
      · exact .inr (.inr (noneOfKept hk1m h))
      · exact .inr (.inl h)
      · exact .inl (inW_mono' hpre h)
    · have hl := hI1.lay t ht
      rcases h with h | h | h
      · have := hl.blk_map hn hu
        unfold blkW slot at h
        rw [h] at this; exact absurd this (by decide)
      · exact hl.blk_notG hn hu h
      · exact hl.blk_notW hpre hn hu (by omega) h
    · rw [hblk t ht]
      exact freshApart hF.2.1 hF.1 ((hI1.lay t ht).2.2.2.2.1 hn).2.2.2.1 (by omega) (by omega)

/-- **Back from `__rust_alloc`**: the capacity saved, the copy loop's head. -/
theorem allocStepLv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : AL k m i st) (hlv : Lv m i st.data.dmem) :
    Eventually (stepX) (fun st' => CL k m i 0 st' ∧ Lv m i st'.data.dmem) st := by
  have hk := hA.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S28 st.data := by match_with using [S28] [hA.rsp, hA.rbx] []
  have hax : 0 < (st.data.regs.get64 .rax).toNat := by
    have := hA.ax
    rcases Nat.eq_zero_or_pos (st.data.regs.get64 .rax).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) this
    · exact h
  have hn12 : 0 < (st.data.regs.get64 .r12).toNat := by rw [hA.r12]; exact Nat.pos_of_ne_zero hA.n0
  ok_split w28_ok with hr0 hr1 hkp hax0 hbx hsp h13 h15 h24 hww hr
  walk_open hp w28 hwf hA.pc hm [] [hax, hn12] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, hf1⟩ := Inv.walk hpre (by have := hA.lt; omega) hA.inv hm1 hwf hww rfl (by decide)
    (by simp [wordsAvoid, ws]) (by simp)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hr13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .rax := reg_of hm1 h13
  have hr15 : st1.data.regs.get64 .r15 = bpT m i + BitVec.ofNat 64 (80 * 0 + 64) := by
    rw [reg_of hm1 h15]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .r15) = _
    rw [hA.r15, add_lit0]
  refine .done _ ⟨⟨hpc1, hA.lt, Nat.pos_of_ne_zero hA.n0, hI1, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    (reg_all hm1 hkp (by simp)).trans hA.rbp, (reg_all hm1 hkp (by simp)).trans hA.r14,
    (reg_of hm1 hbx).trans (eval_ptr rfl 32), (reg_all hm1 hkp (by simp)).trans hA.r12, reg_of hm1 hax0,
    hr15, ?_, by rw [hr13]; exact hA.tmp.walk hpre hf1 hk1, fun t ht => absurd ht (by omega)⟩,
    hlv.walk (fr_live hpre hf1) (blkW_walk hf1)⟩
  refine (hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl (by decide)).trans ?_
  rw [h24]
  exact hA.r12

end

end X86.Pilot.TryMapLv
