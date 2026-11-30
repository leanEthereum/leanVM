module

public import X86.Pilot.PairValuesCalls
public import X86.Pilot.PairValuesEntry
public import X86.Pilot.PairValuesShort
public import X86.Pilot.Memcpy

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a padding block (245 to 258) and the entry step

`e245`: the segment's padding (its two slice checks traps, refuted from `PadPre`), its rows copied by `memcpy`.
`s0`: the entry's five walks composed.
-/

namespace X86.Pilot.PairValuesPad

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs
open X86.Pilot.PairValuesCongr (word_keepW)

@[expose] public section

variable [XHost]

theorem e245 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At245 k m st) : Eventually (stepX) (B258 k m) st := by
  have hb := hA.base
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hP := hpre.pad hA.tab hA.lt hA.ge
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1⟩ := hpre.src.part0 hk (n' := 48) (by decide) (by decide)
  obtain ⟨mE, nE, aE, hEt⟩ := X86.Pilot.PairValuesShort.padE_ok hpre hA.tab hA.lt hA.ge hk
  have hlt := hP.lt
  have hsp := hP.sp
  have pnw := hP.arr.nw
  have nEn := nE
  unfold Apart at hsp aE
  unfold NoWrap at nEn pnw
  have e16 : (padE m + BitVec.ofNat 64 16).toNat = (padE m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have e8 : (padE m + BitVec.ofNat 64 8).toNat = (padE m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(F0 m, 5664), (srcP m, 48), (padE m + BitVec.ofNat 64 16, 8),
    (padE m + BitVec.ofNat 64 8, 8)] (fun _ => 0) (Host.addrOf (k + 258)).toBitVec
  have a01 : Apart (F0 m) 5664 (srcP m) 48 := hpre.src.f0 hpre (n' := 48) (by decide)
  have a02 : Apart (F0 m) 5664 (padE m + BitVec.ofNat 64 16) 8 := by unfold Apart; rw [e16]; omega
  have a03 : Apart (F0 m) 5664 (padE m + BitVec.ofNat 64 8) 8 := by unfold Apart; rw [e8]; omega
  have a12 : Apart (srcP m) 48 (padE m + BitVec.ofNat 64 16) 8 := by unfold Apart; rw [e16]; omega
  have a13 : Apart (srcP m) 48 (padE m + BitVec.ofNat 64 8) 8 := by unfold Apart; rw [e8]; omega
  have a23 : Apart (padE m + BitVec.ofNat 64 16) 8 (padE m + BitVec.ofNat 64 8) 8 := by
    unfold Apart; rw [e8, e16]; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩,
    ⟨mE.shift (o := 16) (n' := 8) (by decide), nE.shift (o := 16) (n' := 8) (by decide) (by decide)⟩,
    ⟨mE.shift (o := 8) (n' := 8) (by decide), nE.shift (o := 8) (n' := 8) (by decide) (by decide)⟩, trivial⟩
    (List.Pairwise.cons (by simp [a01, a02, a03]) (List.Pairwise.cons (by simp [a12, a13])
      (List.pairwise_pair.mpr a23)))
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664), (srcP m, 48), (padE m + BitVec.ofNat 64 16, 8),
    (padE m + BitVec.ofNat 64 8, 8)]) (ret := (Host.addrOf (k + 258)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664, 48, 8, 8] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hr0, trivial⟩ trivial trivial trivial
  have hpad : E.load 1 32 8 = padP m :=
    (load_eq (r := 1) rfl m1 (by decide)).trans (word_keepW hfr0 hpre hpre.src (by decide))
  have hmul : BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 56) = BitVec.ofNat 64 (56 * seg m) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rdx = BitVec.ofNat 64 (seg m) from hA.rdx, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hpE : BinOp.apply .add .W64 (E.load 1 32 8) (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 56)) =
      padE m := by
    rw [hmul, hpad]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hpE' : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 56)) (E.load 1 32 8) =
      padE m := by
    rw [hmul, hpad]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have hm : Match E S245 st.data := by
    refine (((hm0.withAlign hal).withAlias ?_).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r10 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := srcP m) (n := 48) rfl, hA.r10]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 32 8) (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 56)) =
        E.base 2 + BitVec.ofInt 64 (-16)
      rw [Env.base_eq (b := padE m + BitVec.ofNat 64 16) (n := 8) rfl, hpE, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 56)) (E.load 1 32 8) =
        E.base 3 + BitVec.ofInt 64 (-8)
      rw [Env.base_eq (b := padE m + BitVec.ofNat 64 8) (n := 8) rfl, hpE', BitVec.add_assoc,
        show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  have hseg : (E.regs .rdx).toNat = seg m := by
    rw [show E.regs .rdx = BitVec.ofNat 64 (seg m) from hA.rdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hW : ∀ o, o + 8 ≤ 56 → word st.data.dmem (padE m + BitVec.ofNat 64 o) =
      word m.dmem (padE m + BitVec.ofNat 64 o) := fun o ho => by
    unfold padE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_keepW hfr0 hpre hP.arr (by omega)
  have hr9 : E.regs .r9 = m.regs.get64 .r9 := hA.r9
  ok_split w245_ok with hsp1 hkp hdi hsi hdx hbx hww hrg h32 h64
  refine walk_then hp w245 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- the segment past the padding
    have h : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.load 1 40 8))).eval E = true := hc.1
    rw [nult_eval] at h
    have h' := of_decide_eq_true h
    rw [show (Sym.load 1 40 8).eval E = sw m 40 from (load_eq (r := 1) rfl m1 (by decide)).trans
      (word_keepW hfr0 hpre hpre.src (by decide)), show ((Sym.reg .rdx).eval E).toNat = seg m from hseg] at h'
    unfold padN at hlt
    omega
  · -- the padding's length
    have h : (SBool.not (.cmp .eq .W64 (.reg .r9) (.load 2 0 8))).eval E = true := hc.1
    rw [neq_eval] at h
    have hl : (Sym.load 2 0 8).eval E = word m.dmem (padE m + BitVec.ofNat 64 16) := by
      rw [← hW 16 (by decide)]
      have := load_eq (r := 2) (m := st.data) (R := [(F0 m, 5664), (srcP m, 48), (padE m + BitVec.ofNat 64 16, 8),
        (padE m + BitVec.ofNat 64 8, 8)]) (vars := fun _ => 0) (ret := (Host.addrOf (k + 258)).toBitVec) rfl
        (mE.shift (o := 16) (n' := 8) (by decide)) (off := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this
    have hne : m.regs.get64 .r9 ≠ word m.dmem (padE m + BitVec.ofNat 64 16) := by
      intro he
      rw [show (Sym.reg .r9).eval E = m.regs.get64 .r9 from hr9, hl, he] at h
      simp at h
    exact (hne (BitVec.eq_of_toNat_eq hP.len.symm)).elim
  · -- `memcpy`
    have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
    have hw := f0_same hpre hm' hwf rfl hww (by decide)
    have hrg0 : w245.S2.regions[0]? = some 5664 := by rw [hrg]; rfl
    have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
      (hfr0.trans hw).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
    obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
    have hsp' := hpre.sp
    have hspA : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp1).trans (eval_ptr rfl 24)
    obtain ⟨hzm, hzn, hzt⟩ := zone_map hpre hk1
    obtain ⟨hrz, hrl⟩ := rows_zone hpre
    have hR := hP.rows
    have hzeq : Memcpy.zone st'.data = FB m - BitVec.ofNat 64 48 := by
      apply BitVec.eq_of_toNat_eq
      unfold Memcpy.zone
      rw [hzt, hspA, BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat]
      omega
    have hdst : Memcpy.dst st'.data = rowsP m :=
      (X86.Cfg.reg_of hm' hdi).trans ((load_eq (r := 0) rfl m0 (by decide)).trans ((f0_fwd m _ 0).trans hb.c0))
    have hsrc : Memcpy.src st'.data = pvP m := by
      refine (X86.Cfg.reg_of hm' hsi).trans ?_
      have := load_eq (r := 3) (m := st.data) (R := [(F0 m, 5664), (srcP m, 48), (padE m + BitVec.ofNat 64 16, 8),
        (padE m + BitVec.ofNat 64 8, 8)]) (vars := fun _ => 0) (ret := (Host.addrOf (k + 258)).toBitVec) rfl
        (mE.shift (o := 8) (n' := 8) (by decide)) (off := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans (hW 8 (by decide))
    have hlen : Memcpy.len st'.data = 16 * rowsN m := by
      show (st'.data.regs.get64 .rdx).toNat = _
      rw [X86.Cfg.reg_of hm' hdx]
      show (BinOp.apply .shl .W64 (E.regs .r9) (BitVec.ofNat 64 4)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [hr9]
      unfold rowsN at hrl ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hPre : Memcpy.Pre st'.data := by
      have hrr := hR.r
      have hrk := hR.k
      have hrn := hR.nw
      unfold Apart at hrr hrk
      unfold NoWrap at hrn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdst, hlen]; exact hpre.rMap.of_kept hk1
      · rw [hdst, hlen]; exact hpre.rNw
      · rw [hsrc, hlen]; exact hR.map.of_kept hk1
      · rw [hsrc, hlen]; exact hR.nw
      · rw [hdst, hsrc, hlen]; unfold Apart; omega
      · rw [hzeq]; exact hzm
      · rw [hzeq]; exact hzn
      · rw [hdst, hlen, hzeq]; exact hrz
      · rw [hsrc, hlen, hzeq]; unfold Apart; rw [hzt]; omega
      · rw [hspA, toNat_add_ofNat _ _ (by omega)]
        have := f0_al hpre
        omega
      · exact hm'.df.trans (hb.fix.df.trans hpre.df)
    refine call_leaf (env := E) hpc' hmc hPre fun st2 hpc2 hsp2 hq => .done _ ?_
    obtain ⟨hbytes, -, hf2, hsv2⟩ := hq
    rw [hdst, hsrc, hlen] at hbytes
    rw [hdst, hlen, hzeq] at hf2
    have hcs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => (hsv2.1 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
        (X86.Cfg.reg_all hm' hkp hr)
    have hsp3 : rspOf st2.data = FB m := by
      rw [hsp2, hspA, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact f0_add m
    have hw2 : SameOutside st.data.dmem st2.data.dmem (Wf m) :=
      (hw.trans hf2).mono fun p h => h.elim (fun h => .inl h) fun h =>
        h.elim (fun h => .inr (.inr h)) fun h => .inl (zone_wl hpre h)
    refine ⟨hpc2, Base.step hpre hb hw2 hsp3 (hcs .rbp (by simp)) (fun p h => hsv2.2.1 p (hm'.kept hwf p h))
      (hsv2.2.2.trans hm'.df) ((ms_keep hpre hf2 (by decide)).trans (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h32))
      ((ms_keep hpre hf2 (by decide)).trans (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h64)), hA.tab, hA.lt,
      hA.ge, (hcs .r14 (by simp)).trans hA.r14, (hsv2.1 .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans hpE'),
      fun i hi h hh => ?_⟩
    unfold el padRow el
    rw [word_of_bytesOf hbytes (hR.map.of_kept hk1) ((hpre.rMap.of_kept hk1).of_kept hsv2.2.1) (by omega)]
    exact word_keepW hfr1 hpre hR (by omega)

/-- **The entry step** (`S0`): the pushes, the tag, `Table`'s checks, `Witness`'s block, and the calls of `memset`,
`Layer::state` and `memcpy`. -/
theorem s0 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hls : Spec (Labels.label X86.Pilot.PairValuesCalls.lsL) LayerState.Pre LayerState.Post) : S0 k := fun m hpre =>
  Eventually.bind (X86.Pilot.PairValuesEntry.e0 hp hpre) fun st1 h1 =>
    Eventually.bind (X86.Pilot.PairValuesEntry.e10 hp hpre st1 h1) fun st2 h2 => by
      rcases h2 with h2 | h2 | h2
      · exact .done _ (.inl h2)
      · exact .done _ (.inr (.inr (.inr (.inr h2))))
      · refine Eventually.bind (X86.Pilot.PairValuesWit.e36 hp hms hpre st2 h2) fun st3 h3 => ?_
        rcases h3 with h3 | h3 | h3 | h3
        · exact .done _ (.inl h3)
        · exact .done _ (.inr (.inl h3))
        · exact Eventually.mono (X86.Pilot.PairValuesCalls.e53 hp hls hpre st3 h3) fun _ h4 =>
            .inr (.inr (.inr (.inl h4)))
        · exact Eventually.mono (e245 hp hmc hpre st3 h3) fun _ h4 => .inr (.inr (.inl h4))

end

end X86.Pilot.PairValuesPad
