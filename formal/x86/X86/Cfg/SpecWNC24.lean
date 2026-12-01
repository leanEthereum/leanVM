module

public import X86.Cfg.SpecWNC24Kit

/-!
# `MerkleTree::from_leaves`' pool task, every step's writes confined

The pilot's `entryStep`, `callStep` (`hash_many` confined to chunk `i`'s parents and its stack), `backStep`,
`spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.NC24

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

/-- **The entry**: the return for an empty range, else the head of chunk `s`. -/
theorem entryStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Hd k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hwf := ee_wf hpre
  have hm : Match (EE m m) SE m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (b80 m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have es : (m.regs.get64 .rsi).toNat = sOf m := rfl
  have ee : (m.regs.get64 .rdx).toNat = eOf m := rfl
  have ld : ∀ o, o + 8 ≤ 32 → (EE m m).load 1 o 8 = word m.dmem (envOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.eMap ho
  ok_split wE_ok with s0cs s0sp s0ww s0r e1bx e1di e1bp e1sp e18 e112 e113 e114 e115 m8 m32 m40 m48 m56 m64 m72
    e1ww e1r
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 80) rfl (by decide) (covB hpre)) rfl hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hle : eOf m ≤ sOf m := (rng hc.1).mp rfl
    have hk := hm'.kept hwf
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (by rw [b80]) hpc', exit_rsp hm' rfl s0sp (b88 m),
      fun i h1 h2 => absurd h2 (by omega), ?_, hm'.calleeSaved s0cs, hk, hm'.df⟩
    refine (hm'.sameOutside_within hwf s0ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => .inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    unfold InRange
    unfold NoWrap at fn
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · have hlt : sOf m < eOf m := Nat.lt_of_not_le fun h => absurd ((rng hc.1).mpr h) (by decide)
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := chunk hpre (Nat.le_refl _) hlt
    simp only [Stop.Ok] at hpc'
    have hk := hm'.kept hwf
    have hw16 : word m.dmem (envOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (wd m) := word_ofNat _ _
    have hw24 : word m.dmem (envOf m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (plen m) := word_ofNat _ _
    have hwd : wd m < 2 ^ 64 := BitVec.isLt _
    have hpl : plen m < 2 ^ 64 := BitVec.isLt _
    have hsl : sOf m < 2 ^ 64 := BitVec.isLt _
    have hel : eOf m < 2 ^ 64 := BitVec.isLt _
    have p64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
    have hmul : (BinOp.apply .mul .W64 (BitVec.ofNat 64 (wd m)) (m.regs.get64 .rsi)).toNat = wd m * sOf m := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [es, Nat.mod_eq_of_lt hwd, Nat.mod_eq_of_lt (by omega)]
    have hfr : SameOutside m.dmem st'.data.dmem (Wr m (sOf m)) :=
      (hm'.sameOutside_within hwf e1ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        unfold NoWrap at fn
        rcases hp with rfl | rfl <;>
        · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at h1 h2
          unfold InRange
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
          omega)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rbx _ e1bx).trans ?_, (hm'.regs .rbp _ e1bp).trans ?_,
      (hm'.regs .rdi _ e1di).trans ?_, (hm'.regs .r8 _ e18).trans ?_,
      (hm'.regs .r12 _ e112).trans ((ld 16 (by decide)).trans hw16), (hm'.regs .r13 _ e113).trans ?_,
      (hm'.regs .r14 _ e114).trans ?_, (hm'.regs .r15 _ e115).trans ((ld 0 (by decide)).trans (by
        rw [add_ofNat_zero]; rfl)), (hm'.regs .rsp _ e1sp).trans (eval_ptr rfl 8), ?_,
      cf_entry hpre hm' e1r m32 m40 m48 m56 m64 m72 e1ww, fun i h1 h2 => absurd h2 (by omega), hfr⟩
    · show BinOp.apply .sub .W64 (m.regs.get64 .rdx) (m.regs.get64 .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), BitVec.toNat_ofNat, ee, es]
      try simp only [p64]
      omega
    · show BinOp.apply .sub .W64 (BitVec.ofNat 64 2048) (BinOp.apply .shl .W64 (m.regs.get64 .rsi)
        (BitVec.ofNat 64 11)) = _
      rw [shl_ofNat _ rfl, es]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 16) = _
      rw [shl_ofNat _ rfl, es]
    · show BinOp.apply .add .W64 ((EE m m).load 1 8 8)
        (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 ((EE m m).load 1 16 8) (m.regs.get64 .rsi))
          (BitVec.ofNat 64 5)) = _
      rw [ld 8 (by decide), ld 16 (by decide), hw16, shl_ofNat _ rfl, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 2 ^ 5 * (wd m * sOf m) = 32 * (wd m * sOf m + 0) by omega]
      rfl
    · show BinOp.apply .sub .W64 ((EE m m).load 1 24 8)
        (BinOp.apply .mul .W64 ((EE m m).load 1 16 8) (m.regs.get64 .rsi)) = _
      rw [ld 24 (by decide), ld 16 (by decide), hw16, hw24]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have hm2 : (BitVec.ofNat 64 (wd m) * m.regs.get64 .rsi).toNat = wd m * sOf m := by
        simpa only [BinOp.apply, low_W64, ext_W64] using hmul
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm2, BitVec.toNat_ofNat]; try simp only [p64]; omega), hm2,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      try simp only [p64]
      omega
    · show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 11) = _
      rw [shl_ofNat _ rfl, es]
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 8) (by decide), m8]
      show BinOp.apply .shl .W64 ((EE m m).load 1 16 8) (BitVec.ofNat 64 5) = _
      rw [ld 16 (by decide), hw16, shl_ofNat _ rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwd]

end

end

end X86.Pilot.NC24

namespace X86.Pilot.NC24

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

/-- **A chunk**: the checks, `hash_many` of its child pairs into its parents, the state at directive 57. -/
theorem callStepW {k : Nat} (hp : Placed code k) (hhm : SpecW (Labels.label hmL) HashMany.Pre HashMany.Wt HashMany.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : Hd k m i st) :
    Eventually (wstep (Wt m)) (AtB k m i) st := by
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
  refine walk_thenW hp wH hwf (by walk_ret)
    (allWithin_box wH wH_w (r := 0) (lo := 0) (hi := 80) rfl (by decide) (covB hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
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
  have pK := hpre.pK
  unfold Apart at pK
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
  refine CallFrame.stepW hcf1 hpc1 hhm (pre_of hD) (fun p h => hmWin hpre hH.lo hH.lt hT p
      (by simp only [HashMany.Wt, hn, show HashMany.outOf st1.data = outA m i 0 from hout] at h; exact h))
        (X := HashMany.Wr st1.data (HashMany.nOf st1.data))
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
        omega_only [h, pK, c2, hq, hb, hj, pn, g0]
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
          omega_only [h, pK, c2, hq, hb, hj, g0, pn]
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

end X86.Pilot.NC24

namespace X86.Pilot.NC24

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

/-- **The loop's test**: the next chunk's head, or the exit. -/
theorem backStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hB : AtB k m i st) : Eventually (wstep (Wt m)) (fun st' => Hd k m (i + 1) st' ∨ Ret m st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hB.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 88)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hx : 0 < eOf m - i := by have := hB.lt; omega
  have he : eOf m < 2 ^ 64 := BitVec.isLt _
  have hrbx : (E.regs .rbx).toNat = eOf m - i - 1 := by
    rw [show E.regs .rbx = _ from hB.rbx, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  ok_split wB_ok with k0 di0 r80 sp0 m0 p1 sp1 m1
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_cov wB wB_w (fun _ h => by simp at h)) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : i + 1 < eOf m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0)) =
          true := hc.1
      rw [andZ, eqN, hrbx] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.zero_mod] at h
      omega
    obtain ⟨a, -⟩ := hpre.ch (i + 1) (by have := hB.lo; omega) hlt
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m0
    simp only [Stop.Ok] at hpc'
    refine ⟨hpc', by have := hB.lo; omega, hlt, ?_, (reg_all hm' k0 (q := .rbp) (by simp)).trans hB.rbp,
      (reg_of hm' di0).trans ((load_eq (r := 0) rfl fm (by decide)).trans hB.w24),
      (reg_of hm' r80).trans ((load_eq (r := 0) rfl fm (by decide)).trans hB.w16),
      (reg_all hm' k0 (q := .r12) (by simp)).trans hB.r12, ?_, (reg_all hm' k0 (q := .r14) (by simp)).trans hB.r14,
      (reg_all hm' k0 (q := .r15) (by simp)).trans hB.r15, (reg_of hm' sp0).trans (eval_ptr (sz := 88) rfl 8),
      by rw [hd]; exact hB.w8, ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hk⟩,
      by rw [hd]; exact hB.done, by rw [hd]; exact hB.fr⟩
    · rw [reg_all hm' k0 (q := .rbx) (by simp)]
      apply BitVec.eq_of_toNat_eq
      rw [hrbx, lt64 (by omega)]
      omega
    · rw [reg_all hm' k0 (q := .r13) (by simp), show E.regs .r13 = _ from hB.r13]
      apply BitVec.eq_of_toNat_eq
      have hw : wd m < 2 ^ 64 := BitVec.isLt _
      have hp : plen m < 2 ^ 64 := BitVec.isLt _
      have : wd m * (i + 1) = wd m * i + wd m := Nat.mul_succ _ _
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · have heq : i + 1 = eOf m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0)) =
          false := hc.1
      rw [andZ, eqN, hrbx] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod] at h
      have := hB.lt
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m1
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (hB.cf.words (80, word m.dmem (rspOf m)) (by simp [ws]))
      hpc', exit_rsp hm' rfl sp1 (b88 m), ?_, ?_, exit_saved hm' rfl fm p1 (pops_words hB.cf)
        fun q hq hn => (pops_all q hq hn).elim, by rw [hd]; exact hk, hm'.df.trans hB.cf.df⟩
    · rw [hd, ← heq]; exact hB.done
    · rw [hd, ← heq]; exact hB.fr

/-- **The contract**: placed anywhere, given `hash_many`'s, the task writes every chunk's parents. -/
theorem specW {k : Nat} (hp : Placed code k) (hhm : SpecW (Labels.label hmL) HashMany.Pre HashMany.Wt HashMany.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryStepW hp hpre) fun st h => ?_
  rcases h with hH | hr
  · exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m)
      (fun n st => ∃ i, n = eOf m - i ∧ Hd k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.bindW (callStepW hp hhm hpre st hH) fun st' hB =>
        Eventually.monoW (backStepW hp hpre st' hB) fun _ h => h.elim
          (fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩) .inl)
      ⟨sOf m, rfl, hH⟩
  · exact .done _ hr

end

end

end X86.Pilot.NC24
