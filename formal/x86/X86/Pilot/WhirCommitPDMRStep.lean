module

public import X86.Pilot.WhirCommitPDMRCall

/-!
# `New_call_24`: the chunk step

`callStep`: from the head (`Hd`) through the checks and `hash_many` to directive 57 (`AtB`).
-/

namespace X86.Pilot.NC24.R

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
theorem rbp_eval {i : Nat} :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568)
      (BitVec.ofNat 64 2048 - BitVec.ofNat 64 (2048 * i)) =
      BitVec.ofNat 64 2048 - BitVec.ofNat 64 (2048 * (i + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

omit [XHostV] in
theorem lim_eval {i c : Nat} (h : 2048 * i ≤ c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568)
      (BinOp.apply .add .W64 (BitVec.ofNat 64 2048 - BitVec.ofNat 64 (2048 * i)) (BitVec.ofNat 64 c)) =
      BitVec.ofNat 64 (c - 2048 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

omit [XHostV] in
theorem shl_toNat (x : BitVec 64) {k : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 k)).toNat = x.toNat * 2 ^ k % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

omit [XHostV] in
theorem word_ofNat (d : DataMem) (a : BitVec 64) : word d a = BitVec.ofNat 64 (word d a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`hash_many`'s description at chunk `i`'s call**, from the registers and the memory the task wrote. -/
theorem descAt {m d : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m)
    (hdi : d.regs.get64 .rdi = cptr m + BitVec.ofNat 64 (65536 * i))
    (hsi : (d.regs.get64 .rsi).toNat = 64 * cnt m i) (hdx : (d.regs.get64 .rdx).toNat = 64)
    (hcx : d.regs.get64 .rcx = tbl zL) (h8 : d.regs.get64 .r8 = outA m i 0)
    (h9 : (d.regs.get64 .r9).toNat = 32 * cnt m i) (hsp : rspOf d = B m) (hdf : d.df = false)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (Wr m i)) : Desc d (K m) 3112 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := chunk hpre h1 h2
  have hs : sOf m < eOf m := Nat.lt_of_le_of_lt h1 h2
  have cn := hpre.cNw
  have pn := hpre.pNw
  have cL := hpre.cLt
  have cK := hpre.cK
  have cP := hpre.cP
  have pK := pK_chunk hpre h1 h2
  have zK := hpre.zK
  have zP := hpre.zP
  unfold NoWrap at cn pn
  unfold Apart at cK cP zK zP
  have hwi : wd m * i ≤ plen m := by omega
  have eD : (cptr m + BitVec.ofNat 64 (65536 * i)).toNat = (cptr m).toNat + 65536 * i :=
    toNat_add_ofNat _ _ (by omega)
  have eO : (outA m i 0).toNat = (pptr m).toNat + 32 * (wd m * i) := by
    unfold outA; rw [toNat_add_ofNat _ _ (by omega), Nat.add_zero]
  have hsp' : (rspOf d).toNat = (rspOf m).toNat - 80 := by rw [hsp, g1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp -failIfUnchanged only [HashMany.datOf, HashMany.dlenOf, HashMany.lenOf, HashMany.stOf, HashMany.outOf,
      HashMany.olenOf, HashMany.nOf, hdi, hsi, hdx, hcx, h8, h9, hsp']
  · omega
  · omega
  · omega
  · exact (hpre.cMap.of_kept hk).shift (by omega)
  · unfold NoWrap; rw [eD]; omega
  · rw [eD]; omega
  · intro j hj
    have := hpre.zAt j (by rw [List.length_replicate]; exact hj)
    exact hk _ (by rw [this]; rfl)
  · exact hpre.zNw
  · exact (pMap_chunk hpre h1 h2).of_kept hk
  · unfold NoWrap; rw [eO]; omega
  · omega_only [g0, g2]
  · omega_only [g0, g2, g3]
  · exact hpre.kMap.of_kept hk
  · exact hpre.kNw
  · exact hdf
  · unfold Apart; rw [eD]; omega
  · unfold Apart; omega
  · unfold Apart; rw [eO]; omega
  · unfold Apart; rw [eD, eO]; omega
  · unfold Apart; rw [eO]; omega
  · have ht := hpre.tabs
    exact ht.keep hf (fun j hj h => notWr hpre hs hpre.tP.rc hpre.tK.rc ht.rcNw j hj h)
      (fun j hj h => notWr hpre hs hpre.tP.m0 hpre.tK.m0 ht.m0Nw j hj h)
      (fun j hj h => notWr hpre hs hpre.tP.m1 hpre.tK.m1 ht.m1Nw j hj h)
      (fun j hj h => notWr hpre hs hpre.tP.e hpre.tK.e ht.eNw j hj h)
  · exact hpre.tK
  · exact hpre.tP.mono (by rw [eO]; omega) (by rw [eO]; omega)

/-- **A chunk**: the checks, `hash_many` of its child pairs into its parents, the state at directive 57. -/
theorem callStep {k : Nat} (hp : Placed code k) (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post)
    {m : MachineData} (hpre : PreR m) {i : Nat} (st : MachineState) (hH : Hd k m i st) :
    Eventually (stepX) (AtB k m i) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := chunk hpre hH.lo hH.lt
  have hs : sOf m < eOf m := Nat.lt_of_le_of_lt hH.lo hH.lt
  have hk := hH.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have h1 := hpre.hNw
  have pn := hpre.pNw
  have cn := hpre.cNw
  unfold NoWrap at h1 pn cn fn
  have hhd : ∀ o, o + 8 ≤ 24 →
      word st.data.dmem (hdr m + BitVec.ofNat 64 o) = word m.dmem (hdr m + BitVec.ofNat 64 o) :=
    fun o ho => hH.fr.word fun j hj h => notWr hpre hs hpre.hP hpre.hK hpre.hNw (o + j) (by omega)
      (by rw [add_ofNat_add]; exact h)
  have hK : Apart (B m) 88 (hdr m) 24 := by
    have := hpre.hK
    unfold Apart at this ⊢
    omega_only [this, g0, g1, g2]
  let E := Env.ofMachine st.data [(B m, 88), (hdr m, 24)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fm, by unfold NoWrap; omega⟩, ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩
    (List.pairwise_pair.mpr hK)
  have hm : Match E SH st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.r15.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (clen m) :=
    ((load_eq (r := 1) rfl (hpre.hMap.of_kept hk) (by decide)).trans (hhd 16 (by decide))).trans (word_ofNat _ _)
  have hl8 : E.load 1 8 8 = cptr m :=
    (load_eq (r := 1) rfl (hpre.hMap.of_kept hk) (by decide)).trans (hhd 8 (by decide))
  have hl08 : E.load 0 8 8 = BitVec.ofNat 64 (32 * wd m) := (load_eq (r := 0) rfl fm (by decide)).trans hH.w8
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (wd m) := hH.r12
  have hr13 : E.regs .r13 = BitVec.ofNat 64 (plen m - wd m * i) := hH.r13
  have hr14 : E.regs .r14 = BitVec.ofNat 64 (2048 * i) := hH.r14
  have hw64 : wd m < 2 ^ 64 := BitVec.isLt _
  have hp64 : plen m < 2 ^ 64 := BitVec.isLt _
  have hcnt : cntS.eval E = BitVec.ofNat 64 (cnt m i) := eval_cnt hr12 hr13 hw64 hp64
  ok_split wH_ok with k2 r152 bx2 cx2 dx2 si2 di2 bp2 sp2 r92 r132 r142 ra2 w82 w162 w242 ww2 rg2
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : (!CmpOp.apply .ult .W64 (E.regs .r14) (E.load 1 16 8) &&
        !CmpOp.apply .eq .W64 (E.regs .r14) (E.load 1 16 8)) = true := hc.1
    rw [hr14, hl16, ultN, eqN, lt64 (by omega), lt64 (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · exfalso
    have h : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (cntS.eval E) (cntS.eval E))
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568)
          (BinOp.apply .add .W64 (E.regs .rbp) (E.load 1 16 8))) &&
        !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (cntS.eval E) (cntS.eval E))
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568)
          (BinOp.apply .add .W64 (E.regs .rbp) (E.load 1 16 8)))) = true := hc.1
    rw [hcnt, show E.regs .rbp = _ from hH.rbp, hl16, addN, lim_eval (by omega), ultN, eqN,
      lt64 (by omega), lt64 (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  -- The call.
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = B m :=
    (reg_of hm1 sp2).trans ((eval_ptr (sz := 88) rfl 0).trans (BitVec.add_zero _))
  have hdat : st1.data.regs.get64 .rdi = cptr m + BitVec.ofNat 64 (65536 * i) := by
    rw [reg_of hm1 di2]
    show BinOp.apply .add .W64 (E.load 1 8 8) (E.regs .rdi) = _
    rw [hl8, show E.regs .rdi = _ from hH.rdi]
    rfl
  have hdlen : (st1.data.regs.get64 .rsi).toNat = 64 * cnt m i := by
    rw [reg_of hm1 si2]
    show (BinOp.apply .shl .W64 (cntS.eval E) (BitVec.ofNat 64 6)).toNat = _
    rw [shl_toNat _ rfl, hcnt, lt64 (by omega)]
    omega
  have holen : (st1.data.regs.get64 .r9).toNat = 32 * cnt m i := by
    rw [reg_of hm1 r92]
    show (BinOp.apply .shl .W64 (cntS.eval E) (BitVec.ofNat 64 5)).toNat = _
    rw [shl_toNat _ rfl, hcnt, lt64 (by omega)]
    omega
  have hst : st1.data.regs.get64 .rcx = tbl zL := by
    rw [reg_of hm1 cx2]
    exact ext_low_W32 hpre.zLo
  have hout : st1.data.regs.get64 .r8 = outA m i 0 := (reg_all hm1 k2 (q := .r8) (by simp)).trans hH.r8
  have hfw : SameOutside st.data.dmem st1.data.dmem (InRange (K m) 3104) :=
    (frR hm1 hwf ww2 (r := 0) rfl rfl).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [inRange_iff (by omega_only [g0, g2, g3]), g0]
      rcases hg with rfl | rfl <;> dsimp only at h1 h2 <;> omega_only [h1, h2, g1, g2]
  have hfd : SameOutside m.dmem st1.data.dmem (Wr m i) := (hH.fr.trans hfw).mono fun q h => h.elim id .inr
  have hD := descAt hpre hH.lo hH.lt hdat hdlen (by rw [reg_of hm1 dx2]; rfl) hst hout holen hsp1
    (hm1.df.trans (hH.cf.df.trans hpre.df)) hk1 hfd
  have hcf1 : CallFrame m (B m) (ws m) st1.data := CallFrame.walk1 hH.cf hm1 hwf ww2 (r := 0) rfl rfl rfl
  have hT : (HashMany.T st1.data).toNat = (rspOf m).toNat - 3104 := by
    rw [t_nat (by rw [hsp1, g1]; omega_only [g2]), hsp1, g1]
    omega_only [g2]
  have hn : HashMany.nOf st1.data = cnt m i := by
    unfold HashMany.nOf HashMany.olenOf
    rw [holen]
    omega
  have pK := pK_chunk hpre hH.lo hH.lt
  -- What `hash_many` writes misses the frame.
  have hWB : ∀ a < 88, ¬HashMany.Wr st1.data (HashMany.nOf st1.data) (B m + BitVec.ofNat 64 a) := by
    intro a ha hx
    have ea : (B m + BitVec.ofNat 64 a).toNat = (rspOf m).toNat - 80 + a := by
      rw [toNat_add_ofNat _ _ (by omega_only [g1, g3, ha]), g1]
    unfold HashMany.Wr at hx
    rw [hn, show HashMany.outOf st1.data = outA m i 0 from hout] at hx
    have eO : (outA m i 0).toNat = (pptr m).toNat + 32 * (wd m * i) := by
      unfold outA; rw [toNat_add_ofNat _ _ (by omega), Nat.add_zero]
    rcases hx with hx | hx
    · rw [inRange_iff (by rw [eO]; omega), ea, eO] at hx
      omega_only [hx, pK, c2, g0, g1, g2, ha, pn]
    · rw [inRange_iff (by omega_only [hT, g2, g3]), ea, hT] at hx
      omega_only [hx, g2, ha]
  refine CallFrame.step hcf1 hpc1 hhm (pre_of hD) (X := HashMany.Wr st1.data (HashMany.nOf st1.data))
    (fun _ hq => ⟨hq.2.1, hq.2.2⟩) (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have ho : 32 ≤ q.1 ∧ q.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    exact hWB _ (by omega) hx
  obtain ⟨hdone, hfr2, hsv⟩ := hq
  have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wH.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 88) (by rw [rg2]; rfl) rfl ho
  have hW2 : ∀ o, o + 8 ≤ 88 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st1.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => hfr2.word fun j hj h => hWB (o + j) (by omega) (by rw [add_ofNat_add]; exact h)
  have hfr' : SameOutside m.dmem st2.data.dmem (Wr m (i + 1)) := (hfd.trans hfr2).mono fun q h => by
    rcases h with h | h
    · exact wr_succ hpre hH.lo hH.lt (.inl h)
    · unfold HashMany.Wr at h
      rw [hn, show HashMany.outOf st1.data = outA m i 0 from hout] at h
      rcases h with h | h
      · exact wr_succ hpre hH.lo hH.lt (.inr h)
      · refine .inr ?_
        rw [inRange_iff (by omega_only [hT, g2, g3])] at h
        rw [inRange_iff (by omega_only [g0, g2, g3]), g0]
        omega_only [h, hT, g2]
  refine ⟨hpc2, hH.lo, hH.lt, rsp_back (o := 0) (hsp1.trans (BitVec.add_zero _).symm) hsp2, ?_, ?_,
    (hcs2 .r12 rfl).trans ((reg_all hm1 k2 (q := .r12) (by simp)).trans hH.r12), ?_, ?_, ?_,
    (hW2 8 (by decide)).trans ((hW1 8 (by decide)).trans (by rw [w82]; exact hl08)), ?_, ?_, hcf2, ?_, hfr'⟩
  · rw [hcs2 .rbx rfl, reg_of hm1 bx2]
    show BinOp.apply .sub .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rbx = _ from hH.rbx]
    rfl
  · rw [hcs2 .rbp rfl, reg_of hm1 bp2]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568) (E.regs .rbp) = _
    rw [show E.regs .rbp = _ from hH.rbp, rbp_eval]
  · rw [hcs2 .r13 rfl, reg_of hm1 r132]
    show BinOp.apply .sub .W64 (E.regs .r13) (E.regs .r12) = _
    rw [hr13, hr12]
    rfl
  · rw [hcs2 .r14 rfl, reg_of hm1 r142]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 2048) (E.regs .r14) = _
    rw [hr14, addN]
    congr 1
    omega
  · rw [hcs2 .r15 rfl, reg_of hm1 r152]
    exact (eval_ptr (sz := 24) rfl 0).trans (BitVec.add_zero _)
  · rw [hW2 16 (by decide), hW1 16 (by decide), w162]
    show BinOp.apply .add .W64 (E.regs .r8) (E.load 0 8 8) = _
    rw [show E.regs .r8 = _ from hH.r8, hl08]
    simp only [BinOp.apply, low_W64, ext_W64, outA]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    rw [Nat.mul_succ]
    omega
  · rw [hW2 24 (by decide), hW1 24 (by decide), w242]
    show BinOp.apply .add .W64 (E.regs .rdi) (BitVec.ofNat 64 65536) = _
    rw [show E.regs .rdi = _ from hH.rdi, addN, Nat.mul_succ, Nat.add_comm]
  · -- The digests: the earlier chunks' kept, chunk `i`'s from `hash_many`.
    intro i' h1 h2 t ht j hj
    rcases Nat.lt_or_ge i' i with hlt | hge
    · have hc := cnt_full hpre hH.lo hlt hH.lt
      rw [hc] at ht
      have pK' := pK_chunk hpre h1 (by have := hH.lt; omega)
      rw [hc] at pK'
      have hq : wd m * i' + t + 1 ≤ wd m * i := by
        have : wd m * (i' + 1) ≤ wd m * i := Nat.mul_le_mul_left _ hlt
        rw [Nat.mul_succ] at this
        omega
      have eAt : ∀ {b j : Nat}, b < 8 → j < 4 → (outA m i' t + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b).toNat =
          (pptr m).toNat + 32 * (wd m * i' + t) + 8 * j + b := fun {b j} hb hj => by
        have e1 : (outA m i' t).toNat = (pptr m).toNat + 32 * (wd m * i' + t) := by
          unfold outA; rw [toNat_add_ofNat _ _ (by omega)]
        have e2 : (outA m i' t + BitVec.ofNat 64 (8 * j)).toNat = (pptr m).toNat + 32 * (wd m * i' + t) + 8 * j := by
          rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
        rw [toNat_add_ofNat _ _ (by rw [e2]; omega), e2]
      rw [hfr2.word fun b hb h => ?_, hfw.word fun b hb h => ?_]
      · exact hH.done i' h1 hlt t (by rw [hc]; exact ht) j hj
      · have eA : (outA m i' t + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b).toNat =
            (pptr m).toNat + 32 * (wd m * i' + t) + 8 * j + b := eAt hb hj
        rw [inRange_iff (by omega_only [g0, g2, g3]), eA, g0] at h
        omega_only [h, pK', c2, hq, hb, hj, ht, pn, g0]
      · unfold HashMany.Wr at h
        rw [hn, show HashMany.outOf st1.data = outA m i 0 from hout] at h
        have eA : (outA m i' t + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b).toNat =
            (pptr m).toNat + 32 * (wd m * i' + t) + 8 * j + b := eAt hb hj
        have eO : (outA m i 0).toNat = (pptr m).toNat + 32 * (wd m * i) := by
          unfold outA; rw [toNat_add_ofNat _ _ (by omega), Nat.add_zero]
        rcases h with h | h
        · rw [inRange_iff (by rw [eO]; omega), eA, eO] at h
          omega_only [h, hq, hb, hj]
        · rw [inRange_iff (by omega_only [hT, g2, g3]), eA, hT] at h
          omega_only [h, pK', c2, hq, hb, hj, ht, g0, pn]
    · have hei : i' = i := by omega
      subst hei
      have hd := hdone t (by rw [hn]; exact ht) j hj
      rw [show HashMany.outOf st1.data = outA m i' 0 from hout] at hd
      have ea : outA m i' 0 + BitVec.ofNat 64 (32 * t + 8 * j) = outA m i' t + BitVec.ofNat 64 (8 * j) := by
        unfold outA
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [← ea, hd]
      unfold HashMany.fin HashMany.inp
      rw [show HashMany.stOf st1.data = tbl zL from hst, show HashMany.datOf st1.data = _ from hdat,
        show HashMany.lenOf st1.data = 64 from by unfold HashMany.lenOf; rw [reg_of hm1 dx2]; rfl]
      have ein : cptr m + BitVec.ofNat 64 (65536 * i') + BitVec.ofNat 64 (t * 64) = inA m i' t := by
        unfold inA
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [ein, HashMany.finalAt_congr hfd (fun o ho => notWr hpre hs hpre.zP hpre.zK hpre.zNw o ho)
        fun o ho => ?_]
      have eI : (inA m i' t).toNat = (cptr m).toNat + (65536 * i' + 64 * t) := by
        unfold inA; rw [toNat_add_ofNat _ _ (by omega)]
      rw [show inA m i' t + BitVec.ofNat 64 o = cptr m + BitVec.ofNat 64 (65536 * i' + 64 * t + o) by
        unfold inA; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact notWr hpre hs hpre.cP hpre.cK hpre.cNw _ (by omega)

end

end

end X86.Pilot.NC24.R
