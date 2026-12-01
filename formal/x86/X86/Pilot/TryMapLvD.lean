module

public import X86.Pilot.TryMapLvDefs
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept: the stores and the return

`store0Lv`, `store1Lv`, `storeRetLv`: `TryMap.store0`, `store1`, `storeRet` carrying `Lv`; the output's block, live
(`LvL` at `B + 32`), becomes the slot's, at the return `out`'s.
-/

namespace X86.Pilot.TryMapLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks X86.Pilot.TryMap

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Turn 0's stores**: turn 1's head. -/
theorem store0Lv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hT : ST k m 0 st) (hlv : Lv m 0 st.data.dmem) (hOL : LvL m st.data.dmem (B m + BitVec.ofNat 64 32) 0)
    (_hOA : OA m st.data.dmem 0) :
    Eventually (stepX) (fun st' => H k m 1 st' ∧ Lv m 1 st'.data.dmem) st := by
  have hk := hT.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E SS0 st.data := by match_with using [SS0] [hT.rsp, hT.rbp] []
  ok_split wS0_ok with hkp hbx hcx hbp hsp h14 hw64 hw72 hw80 hw88 hww hr
  walk_open hp wS0 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, hfr⟩ := Inv.walk hpre (by omega) hT.inv hm1 hwf hww rfl (by decide) (by simp [wordsAvoid, ws])
    (by simp)
  have hf0 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hW : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wS0.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl ho
  have hout : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 32) 0 := hT.out.walkFr hpre (by decide) hf0
    (fun j hj => by rw [ws_nat hpre (by omega)]; omega) hk1
  have hfw : ∀ o, 32 ≤ o → o + 8 ≤ 64 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    word_off hf0 (by omega_only [hBn', h2]) (by simp; omega)
  have h8s : word st1.data.dmem (slot m 0 + BitVec.ofNat 64 8) =
      word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
    rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 72 (by decide), hw72, hfw 40 (by decide) (by decide)]
    exact hT.r12
  have h40 : word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) =
      word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
    rw [← add_ofNat_add]
    exact hfw 40 (by decide) (by decide)
  have hLs : LvL m st1.data.dmem (slot m 0) 0 := (hOL.keep h40 (fr_live hpre hfr _)).copy h8s
  have hL1 := hlv.walk (fr_live hpre hfr) (blkW_walk hfr)
  have hslot : LayAt m st1.data.dmem (slot m 0) 0 := by
    refine hout.copy ?_ ?_ ?_ ?_
    · refine (hW 64 (by decide)).trans ?_
      rw [hw64, hfw 32 (by decide) (by decide)]
      exact hT.r15
    · exact h8s
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 80 (by decide), hw80, hfw 48 (by decide) (by decide)]
      exact hT.rbx
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 88 (by decide), hw88, hfw 56 (by decide) (by decide)]
      exact hT.rcx
  refine .done _ ⟨⟨hpc1, by decide, ⟨hI1.cf, hI1.fr, fun t ht => ?_⟩, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    reg_of hm1 hbp, ?_, (reg_of hm1 hbx).trans (eval_ptr rfl 32), reg_of hm1 hcx⟩,
    ⟨hL1.e, fun t ht => ?_, fun t ht t' ht' => absurd ht' (by omega)⟩⟩
  · rw [show t = 0 by omega]
    exact hslot
  · rw [reg_of hm1 h14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
    rw [hT.r14, add_lit]
  · rw [show t = 0 by omega]
    exact hLs

/-- **Turn 1's stores**: turn 2's head. -/
theorem store1Lv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hT : ST k m 1 st) (hlv : Lv m 1 st.data.dmem) (hOL : LvL m st.data.dmem (B m + BitVec.ofNat 64 32) 1)
    (hOA : OA m st.data.dmem 1) :
    Eventually (stepX) (fun st' => H k m 2 st' ∧ Lv m 2 st'.data.dmem) st := by
  have hk := hT.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E SS1 st.data := by match_with using [SS1] [hT.rsp, hT.rbp] []
  ok_split wS1_ok with hkp hbx hcx hbp hsp h14 hw96 hw104 hw112 hw120 hww hr
  walk_open hp wS1 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, hfr⟩ := Inv.walk hpre (by omega) hT.inv hm1 hwf hww rfl (by decide) (by simp [wordsAvoid, ws])
    (by simp)
  have hf0 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hW : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wS1.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl ho
  have hout : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 32) 1 := hT.out.walkFr hpre (by decide) hf0
    (fun j hj => by rw [ws_nat hpre (by omega)]; omega) hk1
  have hfw : ∀ o, 32 ≤ o → o + 8 ≤ 64 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    word_off hf0 (by omega_only [hBn', h2]) (by simp; omega)
  have h8s : word st1.data.dmem (slot m 1 + BitVec.ofNat 64 8) =
      word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
    rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 104 (by decide), hw104, hfw 40 (by decide) (by decide)]
    exact hT.r12
  have h40 : word st1.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) =
      word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
    rw [← add_ofNat_add]
    exact hfw 40 (by decide) (by decide)
  have hLs : LvL m st1.data.dmem (slot m 1) 1 := (hOL.keep h40 (fr_live hpre hfr _)).copy h8s
  have hL1 := hlv.walk (fr_live hpre hfr) (blkW_walk hfr)
  have hslot : LayAt m st1.data.dmem (slot m 1) 1 := by
    refine hout.copy ?_ ?_ ?_ ?_
    · refine (hW 96 (by decide)).trans ?_
      rw [hw96, hfw 32 (by decide) (by decide)]
      exact hT.r15
    · exact h8s
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 112 (by decide), hw112, hfw 48 (by decide) (by decide)]
      exact hT.rbx
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 120 (by decide), hw120, hfw 56 (by decide) (by decide)]
      exact hT.rcx
  refine .done _ ⟨⟨hpc1, by decide, ⟨hI1.cf, hI1.fr, fun t ht => ?_⟩, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    reg_of hm1 hbp, ?_, (reg_of hm1 hbx).trans (eval_ptr rfl 32), reg_of hm1 hcx⟩,
    ⟨hL1.e, fun t ht => ?_, fun t ht t' ht' hn hn' => ?_⟩⟩
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hI1.lay 0 (by decide)
    · exact hslot
  · rw [reg_of hm1 h14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
    rw [hT.r14, add_lit]
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hL1.l 0 (by decide)
    · exact hLs
  · obtain rfl : t = 1 := by omega
    obtain rfl : t' = 0 := by omega
    have e1 : blkW m st1.data.dmem 1 = word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) :=
      h8s.trans h40
    rw [e1, blkW_walk hfr 0 (by decide)]
    exact hOA hn 0 (by decide) hn'

/-- **Turn 2's stores and the return**: `out` the three layouts. -/
theorem storeRetLv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hT : ST k m 2 st) (hlv : Lv m 2 st.data.dmem) (hOL : LvL m st.data.dmem (B m + BitVec.ofNat 64 32) 2)
    (hOA : OA m st.data.dmem 2) :
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ PostLv m st'.data) st := by
  have hk := hT.inv.cf.kept
  obtain ⟨hB, hW, h0, w0, wG, b0, o0, oW, oG, -, -, -⟩ := geo hpre
  have hBW := B_W hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have oM : Mapped st.data.dmem (outOf m) 96 := hpre.oMap.of_kept hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216), (outOf m, 96)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨oM, hpre.oNw⟩] [hBn', o0, oW, hB, hW, h0, hBW]
  have hL : ∀ o, o + 8 ≤ 216 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm ho
  have hout16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = outOf m := hT.inv.cf.word_at (by simp [ws])
  have hm : Match E SS2 st.data := by
    match_with using [SS2] [hT.rsp, hT.rbp] []
    refine alias_nat (o := 0) rfl ?_
    show (E.load 0 16 8).toNat = _
    rw [hL 16 (by decide), hout16]
    simp only [Nat.add_zero]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  ok_split wS2_ok with hsp hpops hcp hw64 hw72 hw80 hw88 hww hr
  have hc0 : loadSym wS2.S0.mem 1 0 8 = .load 0 64 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 0 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc1 : loadSym wS2.S0.mem 1 8 8 = .load 0 72 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 1 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc2 : loadSym wS2.S0.mem 1 16 8 = .load 0 80 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 2 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc3 : loadSym wS2.S0.mem 1 24 8 = .load 0 88 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 3 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc4 : loadSym wS2.S0.mem 1 32 8 = .load 0 96 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 4 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc5 : loadSym wS2.S0.mem 1 40 8 = .load 0 104 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 5 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc6 : loadSym wS2.S0.mem 1 48 8 = .load 0 112 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 6 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  have hc7 : loadSym wS2.S0.mem 1 56 8 = .load 0 120 8 := by
    have := beq_iff_eq.mp (List.all_eq_true.mp hcp 7 (by decide))
    simpa only [Nat.reduceMul, Nat.reduceAdd] using this
  walk_open hp wS2 hwf hT.pc hm [] [] as st1 hm1 hcw hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  let X1 : BitVec 64 → Prop := fun q => ((B m).toNat + 128 ≤ q.toNat ∧ q.toNat < (B m).toNat + 160) ∨
    InRange (outOf m) 96 q
  have hf1 : SameOutside st.data.dmem st1.data.dmem X1 :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨pp, hpp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpp
      rcases hpp with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        exact .inr ((inRange_iff o0).mpr ⟨by omega, by omega⟩)
  -- the frame below 128 and the blocks are outside the writes
  have hX1s : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 128 → ¬X1 q := fun q h1 h2 hx => by
    rcases hx with h | h
    · omega_only [h, h2]
    · rw [inRange_iff o0] at h
      omega_only [h, h1, h2, hBW, oW]
  have hX1b : ∀ q, ¬InRange (W m) (stack + 384) q → m.dmem.get? q = none → ¬X1 q := fun q hw hq hx => by
    rcases hx with h | h
    · exact hw ((inW hpre (Nat.le_refl _)).mpr (by omega_only [h, hBW]))
    · obtain ⟨u, hu, rfl⟩ := inR_ex h
      have := hpre.oMap u hu
      rw [hq] at this
      exact absurd this (by decide)
  have hFs : ∀ o, o + 8 ≤ 128 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun u hu => by
    have e := ws_nat hpre (o := o) (j := u) (by omega)
    exact hX1s _ (by omega) (by omega)
  have hO : ∀ o, o + 8 ≤ 96 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wS2.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 96) (by rw [hr]; rfl) rfl ho
  have hb : B m + BitVec.ofNat 64 216 = rspOf m + 8#64 := by
    rw [show (216 : Nat) = 208 + 8 from rfl, add_ofNat_add, B, below_add]
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun j hj hx => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [b0, hj])
    rcases hx with h | h
    · rw [e] at h; omega_only [h, hBW, w0, wG, hj]
    · rw [inRange_iff o0, e] at h; omega_only [h, oG, hj]
  have hcp0 : word st1.data.dmem (outOf m + BitVec.ofNat 64 (32 * 0) + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m 0 + BitVec.ofNat 64 8) := by
    simp only [slot, ← add_ofNat_add, Nat.reduceMul, Nat.reduceAdd]
    rw [hO 8 (by decide), hc1]
    exact hL 72 (by decide)
  have hcp1 : word st1.data.dmem (outOf m + BitVec.ofNat 64 (32 * 1) + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m 1 + BitVec.ofNat 64 8) := by
    simp only [slot, ← add_ofNat_add, Nat.reduceMul, Nat.reduceAdd]
    rw [hO 40 (by decide), hc5]
    exact hL 104 (by decide)
  have hcp2 : word st1.data.dmem (outOf m + BitVec.ofNat 64 (32 * 2) + BitVec.ofNat 64 8) =
      word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
    simp only [← add_ofNat_add, Nat.reduceMul, Nat.reduceAdd]
    rw [hO 72 (by decide), hw72]
    exact hT.r12
  have hLs : ∀ t < 3, LvL m st1.data.dmem (outOf m + BitVec.ofNat 64 (32 * t)) t := by
    intro t ht
    unfold LvL
    intro hn
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · rw [hcp0, hl1]; exact hlv.l 0 (by decide) hn
    · rw [hcp1, hl1]; exact hlv.l 1 (by decide) hn
    · rw [hcp2, hl1]; exact hOL hn
  have hAP : ∀ t < 3, ∀ t' < t, nT m t ≠ 0 → nT m t' ≠ 0 →
      Apart (word st1.data.dmem (outOf m + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) (8 * nT m t)
        (word st1.data.dmem (outOf m + BitVec.ofNat 64 (32 * t') + BitVec.ofNat 64 8)) (8 * nT m t') := by
    intro t ht t' ht' hn hn'
    rcases (by omega : t = 1 ∧ t' = 0 ∨ t = 2 ∧ t' = 0 ∨ t = 2 ∧ t' = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcp1, hcp0]; exact hlv.ap 1 (by decide) 0 (by decide) hn hn'
    · rw [hcp2, hcp0]; exact hOA hn 0 (by decide) hn'
    · rw [hcp2, hcp1]; exact hOA hn 1 (by decide) hn'
  refine .done _ ⟨exit_ret (r := 0) rfl hBm (o := 208) (by decide) (hT.inv.cf.word_at (by simp [ws])) hpc1,
    exit_rsp hm1 (r := 0) rfl hsp hb, ⟨fun t ht => ?_, (hT.inv.fr.trans hf1).mono fun q h => ?_,
    exit_saved hm1 (r := 0) rfl hBm hpops (fun p hp => ?_) (fun q hq hn => ?_), hk.trans hk1,
    hm1.df.trans hT.inv.cf.df⟩, fun q hq => (hl1 q).trans (hlv.e q hq), hLs, hAP⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · -- layout 0
      have hl0 := hT.inv.lay 0 (by decide)
      have hl : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 (64 + 32 * 0)) 0 := hl0.keepB hf1
        (fun j hj => by
          have e := ws_nat hpre (o := 64 + 32 * 0) (j := j) (by omega)
          exact hX1s _ (by omega) (by omega))
        (fun hn u hu => hX1b _ (hl0.blk_notW hpre hn hu (Nat.le_refl _)) ((hl0.2.2.2.2.1 hn).2.2.2.2.2 u hu)) hk1
      show LayAt m st1.data.dmem (outOf m + BitVec.ofNat 64 0) 0
      refine hl.copy ?_ ?_ ?_ ?_ <;> simp only [← add_ofNat_add, Nat.reduceMul, Nat.reduceAdd]
      · rw [hO 0 (by decide), hc0, hFs 64 (by decide)]; exact hL 64 (by decide)
      · rw [hO 8 (by decide), hc1, hFs 72 (by decide)]; exact hL 72 (by decide)
      · rw [hO 16 (by decide), hc2, hFs 80 (by decide)]; exact hL 80 (by decide)
      · rw [hO 24 (by decide), hc3, hFs 88 (by decide)]; exact hL 88 (by decide)
    · -- layout 1
      have hl0 := hT.inv.lay 1 (by decide)
      have hl : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 (64 + 32 * 1)) 1 := hl0.keepB hf1
        (fun j hj => by
          have e := ws_nat hpre (o := 64 + 32 * 1) (j := j) (by omega)
          exact hX1s _ (by omega) (by omega))
        (fun hn u hu => hX1b _ (hl0.blk_notW hpre hn hu (Nat.le_refl _)) ((hl0.2.2.2.2.1 hn).2.2.2.2.2 u hu)) hk1
      show LayAt m st1.data.dmem (outOf m + BitVec.ofNat 64 32) 1
      refine hl.copy ?_ ?_ ?_ ?_ <;> simp only [← add_ofNat_add, Nat.reduceMul, Nat.reduceAdd]
      · rw [hO 32 (by decide), hc4, hFs 96 (by decide)]; exact hL 96 (by decide)
      · rw [hO 40 (by decide), hc5, hFs 104 (by decide)]; exact hL 104 (by decide)
      · rw [hO 48 (by decide), hc6, hFs 112 (by decide)]; exact hL 112 (by decide)
      · rw [hO 56 (by decide), hc7, hFs 120 (by decide)]; exact hL 120 (by decide)
    · -- layout 2
      have hl0 := hT.out
      have hl : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 32) 2 := hl0.keepB hf1
        (fun j hj => by
          have e := ws_nat hpre (o := 32) (j := j) (by omega)
          exact hX1s _ (by omega) (by omega))
        (fun hn u hu => hX1b _ (hl0.blk_notW hpre hn hu (Nat.le_refl _)) ((hl0.2.2.2.2.1 hn).2.2.2.2.2 u hu)) hk1
      show LayAt m st1.data.dmem (outOf m + BitVec.ofNat 64 64) 2
      refine hl.copy ?_ ?_ ?_ ?_ <;> try simp only [← add_ofNat_add, Nat.reduceAdd]
      · rw [hO 64 (by decide), hw64, hFs 32 (by decide)]; exact hT.r15
      · rw [hO 72 (by decide), hw72, hFs 40 (by decide)]; exact hT.r12
      · rw [hO 80 (by decide), hw80, hFs 48 (by decide)]; exact hT.rbx
      · rw [hO 88 (by decide), hw88, hFs 56 (by decide)]; exact hT.rcx
  · rcases h with (h | h | h) | (h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl ((inW hpre (by omega_only [])).mpr (by omega_only [h, hBW])))
    · exact .inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hT.inv.cf.word_at (by simp [ws])⟩
  · exfalso
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hn

end

end X86.Pilot.TryMapLv
