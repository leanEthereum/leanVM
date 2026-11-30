module

public import X86.Pilot.PairValuesWitArith
public import X86.Pilot.Memset

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): `Witness`'s start (36 to 53, 245, 155 or 261)

`e36`: `n_blocks` nonzero (the trap refuted from `WitPre.nb0`); past the segments, the rows zeroed by `memset` (to
155) or none (to the tail); a written block (to 53) or a padding block (to 245).
-/

namespace X86.Pilot.PairValuesWit

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesWitArith
open X86.Pilot.PairValuesCongr (word_keepW rows_el Xo)

@[expose] public section

variable [XHost]

theorem e36 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At36 k m st) :
    Eventually (stepX) (fun st' => C261 k m st' ∨ B155 k m st' ∨ At53 k m st' ∨ At245 k m st') st := by
  have hb := hA.base
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hW := hpre.wit hA.tab
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1⟩ := hpre.src.part0 hk (n' := 48) (by decide) (by decide)
  obtain ⟨m2, n2⟩ := hW.lay.part0 hk (n' := 16) (by decide) (by decide)
  obtain ⟨m3, n3⟩ := hW.hdr.part0 hk (n' := 56) (by decide) (by decide)
  have a12 : Apart (srcP m) 48 (layP m) 16 := by have := hW.sl; unfold Apart at this ⊢; omega
  have a13 : Apart (srcP m) 48 (l0 m) 56 := by have := hW.sh; unfold Apart at this ⊢; omega
  let E := Env.ofMachine st.data [(F0 m, 5664), (srcP m, 48), (layP m, 16), (l0 m, 56)] (fun _ => 0)
    (Host.addrOf (k + 155)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, ⟨m3, n3⟩, trivial⟩
    (List.Pairwise.cons (by simp [hpre.src.f0 hpre (n' := 48) (by decide), hW.lay.f0 hpre (n' := 16) (by decide),
      hW.hdr.f0 hpre (n' := 56) (by decide)]) (List.Pairwise.cons (by simp [a12, a13])
      (List.pairwise_pair.mpr hW.lh)))
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664), (srcP m, 48), (layP m, 16), (l0 m, 56)])
    (ret := (Host.addrOf (k + 155)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664, 48, 16, 56] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hr0, trivial⟩ trivial trivial trivial
  have hlay : E.load 1 8 8 = layP m := (load_eq (r := 1) rfl m1 (by decide)).trans (word_keepW hfr0 hpre hpre.src
    (by decide))
  have hl0 : E.load 2 0 8 = l0 m := by
    rw [load_eq (r := 2) rfl m2 (by decide), word_keepW hfr0 hpre hW.lay (a := 0) (by decide), BitVec.add_zero]
    rfl
  have hm : Match E S36 st.data := by
    refine (((hm0.withAlign hal).withAlias ?_).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r10 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := srcP m) (n := 48) rfl, hA.r10]
      exact (BitVec.add_zero _).symm
    · show E.load 1 8 8 = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := layP m) (n := 16) rfl, hlay]
      exact (BitVec.add_zero _).symm
    · show E.load 2 0 8 = E.base 3 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := l0 m) (n := 56) rfl, hl0]
      exact (BitVec.add_zero _).symm
  have hL3 : ∀ o, o + 8 ≤ 56 → E.load 3 o 8 = lw m o := fun o ho =>
    (load_eq (r := 3) rfl m3 ho).trans (word_keepW hfr0 hpre hW.hdr ho)
  have hL3' : ∀ o, o + 8 ≤ 56 → (Sym.load 3 o 8).eval E = lw m o := hL3
  have hr9 : E.regs .r9 = m.regs.get64 .r9 := hA.regs .r9 (by simp)
  have hlg : (E.load 3 24 8).toNat % 64 = lg m := by
    rw [hL3 24 (by decide)]
    exact lg_word (hW.hdr.map.shift (by decide))
  have h9 := lg_ge hW.nb0
  have hrcx : E.regs .rcx = m.regs.get64 .rcx := hA.regs .rcx (by simp)
  have hnb : nbS.eval E = BitVec.ofNat 64 (nb m) := nb_eval E hlg
  have hseg : segS.eval E = BitVec.ofNat 64 (seg m) := by
    rw [seg_eval E hlg h9, hrcx]
    unfold seg
    rw [nb_pow hW.nb0]
    rfl
  have hgi : gS.eval E = BitVec.ofNat 64 (gI m) := by
    rw [g_eval E hlg h9, hrcx]
    unfold gI
    rw [nb_pow hW.nb0]
    rfl
  have hsl : seg m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (m.regs.get64 .rcx).isLt
  have hgl : gI m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (m.regs.get64 .rcx).isLt
  have hsegs : ∀ b, (SBool.not (.cmp .ult .W64 segS (.load 3 40 8))).eval E = b →
      (b = true ↔ segs m ≤ seg m) := by
    intro b hb
    rw [← hb, nult_eval, hseg, hL3' 40 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl]
    unfold segs
    simp
  have hwrt : ∀ b, (SBool.not (.cmp .ult .W64 gS (.load 3 48 8))).eval E = b → (b = true ↔ wrt m ≤ gI m) := by
    intro b hb
    rw [← hb, nult_eval, hgi, hL3' 48 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgl]
    unfold wrt
    simp
  have hrows : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.reg .r9)) (.lit 0)).eval E = b →
      (b = true ↔ rowsN m = 0) := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r9) (E.regs .r9)) (BitVec.ofNat 64 0) = true ↔ _
    rw [X86.Cfg.andZ, hr9]
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    unfold rowsN
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      exact BitVec.eq_of_toNat_eq h
  ok_split w36b_ok with bhsp bhbp bh14 bhww bhrg bh32 bh64 bhv
  ok_split w36c_ok with chsp chcs chdi chsi chdx chww chrg ch32 ch64
  ok_split w36d_ok with dhsp dhbp dhkp dhdx dhax dhdi dh8 dhmem
  refine walk_then hp w36 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr (.inr ?_))),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr (.inl ?_))), trivial⟩
  · -- `n_blocks` zero
    have h : (SBool.cmp .eq .W64 nbS (.lit 0)).eval E = true := hc.1
    have h' : CmpOp.apply .eq .W64 (nbS.eval E) (BitVec.ofNat 64 0) = true := h
    rw [hnb] at h'
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h'
    have := congrArg BitVec.toNat h'
    have hnl : nb m < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.pow_lt_pow_right (by decide) (by unfold lg; omega))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] at this
    exact absurd (by omega) hW.nb0
  · -- past the segments, no rows
    have hr := (hrows _ hc.1).mp rfl
    have hle := (hsegs _ hc.2.1).mp rfl
    have hw := f0_same hpre hm' hwf rfl bhww (by decide)
    have hrg0 : w36.S1.regions[0]? = some 5664 := by rw [bhrg]; rfl
    refine ⟨hpc', Base.step hpre hb (hw.mono fun _ h => .inl h) (rsp_fb hm' rfl bhsp) (X86.Cfg.reg_of hm' bhbp)
      (hm'.kept hwf) hm'.df (fwd_keep hm' hwf rfl m0 hrg0 (by decide) bh32)
      (fwd_keep hm' hwf rfl m0 hrg0 (by decide) bh64), (X86.Cfg.reg_of hm' bh14).trans hA.r14,
      fun j hj c hc => ?_, ⟨fun ht => absurd ht hA.tab, fun _ _ i hi => absurd hi (by omega),
      fun _ hs => absurd hle (by omega), fun _ hs => absurd hle (by omega)⟩⟩
    have hx := beq_iff_eq.mp (List.all_eq_true.mp bhv (2 * j + c) (List.mem_range.mpr (by omega)))
    rw [fwd_walk hm' hwf rfl hrg0 (by omega), show 32 + (96 + 16 * j + 8 * c) = 128 + 8 * (2 * j + c) by omega, hx]
    unfold V
    rw [ite_eq_right hA.tab, ite_eq_left hle]
    rfl
  · -- past the segments: `memset`
    have hr : rowsN m ≠ 0 := fun h => by
      have := (hrows _ hc.1).mpr h
      exact absurd this (by decide)
    have hle := (hsegs _ hc.2.1).mp rfl
    have hw := f0_same hpre hm' hwf rfl chww (by decide)
    have hrg0 : w36.S2.regions[0]? = some 5664 := by rw [chrg]; rfl
    have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
    obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
    have hsp' := hpre.sp
    have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' chsp).trans (eval_ptr rfl 24)
    obtain ⟨hzm, hzn, hzt⟩ := zone_map hpre hk1
    obtain ⟨hrz, hrl⟩ := rows_zone hpre
    have hzeq : Memset.zone st'.data = FB m - BitVec.ofNat 64 48 := by
      apply BitVec.eq_of_toNat_eq
      unfold Memset.zone
      rw [hzt, hsp1, BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat]
      omega
    have hdst : Memset.dst st'.data = rowsP m :=
      (X86.Cfg.reg_of hm' chdi).trans ((load_eq (r := 0) rfl m0 (by decide)).trans ((f0_fwd m _ 0).trans hb.c0))
    have hlen : Memset.len st'.data = 16 * rowsN m := by
      show (st'.data.regs.get64 .rdx).toNat = _
      rw [X86.Cfg.reg_of hm' chdx]
      show (BinOp.apply .shl .W64 (E.regs .r9) (BitVec.ofNat 64 4)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [hr9]
      unfold rowsN at hrl ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hbyte : Memset.byte st'.data = 0 := by
      unfold Memset.byte
      rw [show reg st'.data .rsi = BitVec.ofNat 64 0 from X86.Cfg.reg_of hm' chsi]
      decide
    have hP : Memset.Pre st'.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdst, hlen]
        exact hpre.rMap.of_kept hk1
      · rw [hdst, hlen]
        exact hpre.rNw
      · rw [hzeq]
        exact hzm
      · rw [hzeq]
        exact hzn
      · rw [hdst, hlen, hzeq]
        exact hrz
      · rw [hsp1, toNat_add_ofNat _ _ (by omega)]
        have := f0_al hpre
        omega
      · exact hm'.df.trans (hb.fix.df.trans hpre.df)
    refine call_leaf (env := E) hpc' hms hP fun st2 hpc2 hsp2 hq => .done _ (.inr (.inl ?_))
    obtain ⟨hz2, -, hf2, hsv2⟩ := hq
    rw [hdst, hlen, hbyte] at hz2
    rw [hdst, hlen, hzeq] at hf2
    have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      (hsv2.1 r hr).trans (X86.Cfg.reg_cs hm' chcs hr)
    refine ⟨hpc2, Base.step hpre hb ((hw.trans hf2).mono fun p h => h.elim (fun h => .inl h) fun h =>
        h.elim (fun h => .inr (.inr h)) fun h => .inl (zone_wl hpre h))
      (hsp2.trans (by rw [hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]; exact f0_add m)) (hcs .rbp rfl)
      (fun p h => hsv2.2.1 p (hm'.kept hwf p h)) (hsv2.2.2.trans hm'.df)
      ((ms_keep hpre hf2 (by decide)).trans (fwd_keep hm' hwf rfl m0 hrg0 (by decide) ch32))
      ((ms_keep hpre hf2 (by decide)).trans (fwd_keep hm' hwf rfl m0 hrg0 (by decide) ch64)), hA.tab, hle,
      (hcs .r14 rfl).trans hA.r14, fun i hi h hh => ?_⟩
    exact word_zero_of hz2 ((hpre.rMap.of_kept hk1).of_kept hsv2.2.1) (by omega)
  · -- a padding block
    have hge := (hwrt _ hc.1).mp rfl
    have hlt : seg m < segs m := by
      have := hsegs _ hc.2.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf dhmem
    refine ⟨hpc', Base.step hpre hb (SameOutside.of_eq hd _) (rsp_fb hm' rfl dhsp) (X86.Cfg.reg_of hm' dhbp)
      (hm'.kept hwf) hm'.df (by unfold fwd; rw [hd]) (by unfold fwd; rw [hd]), hA.tab, hlt, hge,
      (X86.Cfg.reg_all hm' dhkp (by simp)).trans (hA.regs .r9 (by simp)),
      (X86.Cfg.reg_all hm' dhkp (by simp)).trans hA.r10, (X86.Cfg.reg_all hm' dhkp (by simp)).trans hA.r14,
      (X86.Cfg.reg_of hm' dhdx).trans hseg⟩
  · -- a written block
    have hgt : gI m < wrt m := by
      have := hwrt _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hlt : seg m < segs m := by
      have := hsegs _ hc.2.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf dhmem
    exact ⟨hpc', Base.step hpre hb (SameOutside.of_eq hd _) (rsp_fb hm' rfl dhsp) (X86.Cfg.reg_of hm' dhbp)
      (hm'.kept hwf) hm'.df (by unfold fwd; rw [hd]) (by unfold fwd; rw [hd]), ⟨hA.tab, hlt, hgt⟩,
      (X86.Cfg.reg_all hm' dhkp (by simp)).trans (hA.regs .rsi (by simp)),
      (X86.Cfg.reg_all hm' dhkp (by simp)).trans hA.r10, (X86.Cfg.reg_all hm' dhkp (by simp)).trans hA.r14,
      (X86.Cfg.reg_of hm' dh8).trans hlay, (X86.Cfg.reg_of hm' dhdi).trans hl0, (X86.Cfg.reg_of hm' dhax).trans hgi,
      (X86.Cfg.reg_of hm' dhdx).trans hseg⟩

end

end X86.Pilot.PairValuesWit
