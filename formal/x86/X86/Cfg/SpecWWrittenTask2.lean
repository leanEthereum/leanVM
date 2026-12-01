module

public import X86.Cfg.SpecWWrittenTask

/-!
# The written-row task, every step's writes confined: the divisions, the lanes, the rows and the contract
-/

namespace X86.Pilot.WrittenTask

open X86.Sym X86.Code.F.New_call_9b5348ec

@[expose] public section

section
variable [XHostV]

/-- **Past `memset`**: no lanes, the buffer stays zero; else the row range by two divisions, the lane loop's head. -/
theorem midW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : AS k m i st) : Eventually (wstep (Wt m)) (fun st' => AD k m i st' ∨ TH k m i 0 st') st := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hge := hA.ge; have hlt := hA.lt; have heB := hpre.eB
  have hwf := wf_EM hpre hA.fix
  have hm := match_EM hpre hA
  have hc := caps_EM hpre hA.fix
  have hmF := hpre.kMap.of_kept hA.fix.kept
  have hL : ∀ o, o + 8 ≤ 65680 → (Sym.load 0 o 8).eval (EM m st.data) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sp0, mem0⟩, di1⟩, cx1⟩, ax1⟩, dx1⟩, sp1⟩, lm1⟩, ww1⟩ := hok
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).eval (EM m st.data) =
    b →
      (b = true ↔ nN m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, show (EM m st.data).load 2 0 8 = _ from hc.n]
    unfold nN
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wM wM_w rfl (by decide) (covF hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No lanes.
    have h0 := (hz _ hc1.1).mp rfl
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    refine ⟨hpc1, hge, hlt, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 48), by rw [hd]; exact hA.w56,
      loc_step hA.loc fun o _ => by rw [hd], fix_of_dmem hA.fix hd hm1.df, by rw [hd]; exact hA.done,
      fun o ho => by rw [hd, hA.buf o ho]; simp [expOf, h0]⟩
  · -- The row range.
    have hn0 : nN m ≠ 0 := fun h => absurd ((hz _ hc1.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdi1 : d1.regs.get64 .rdi = nW m := (hm1.regs .rdi _ di1).trans hc.n
    obtain ⟨S1', hS1'⟩ := Option.isSome_iff_exists.mp wM_d
    have hdp1 : (divD .W64 .rdi :: code.drop 45).IsInfixAt Host.prog (k + 44) :=
      List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 45).IsInfixAt code 44 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bindW (div_okW rfl hdp1 hwf hm1 hS1' ?_ ?_
      (written_box (r := 0) (lo := 0) (hi := 65672) ww1 rfl (by decide) (covF hpre))) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dx1]; rfl
    · rw [get_low, hdi1, low_W64]; exact hn0
    have hst1 : S1 = S1' := by
      show (divState .W64 .rdi (leafState (run code jumps [44, 96] 29 SM) 1 SM)).getD SM = S1'
      rw [lM1, hS1']; rfl
    have hm2' : Match (EM m st.data) S1 d2 := by rw [hst1]; exact hm2
    have hok1 := wD1_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok1
    obtain ⟨⟨⟨ax2, dx2⟩, r132⟩, di2⟩ := hok1
    refine walk_thenW hp wD1 hwf (by walk_ret)
      (allWithin_box (r := 0) (lo := 0) (hi := 65672) wD1 wD1_w rfl (by decide) (covF hpre)) hpc2 hm2'
        ⟨fun ⟨d3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    have hdi3 : d3.regs.get64 .rdi = nW m := (hm3.regs .rdi _ di2).trans hc.n
    obtain ⟨S2', hS2'⟩ := Option.isSome_iff_exists.mp wD1_d
    have hdp2 : (divD .W64 .rdi :: code.drop 49).IsInfixAt Host.prog (k + 48) :=
      List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 49).IsInfixAt code 48 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bindW (div_okW rfl hdp2 hwf hm3 hS2' ?_ ?_
      (written_box (r := 0) (lo := 0) (hi := 65672) wD1_s0 rfl (by decide) (covF hpre))) fun ⟨d4, pc4⟩ ⟨hm4, hpc4⟩ => ?_
    · rw [hm3.getR dx2]; rfl
    · rw [get_low, hdi3, low_W64]; exact hn0
    have hst2 : S2 = S2' := by
      show (divState .W64 .rdi (leafState (run code jumps [48] 45 S1) 0 S1)).getD SM = S2'
      rw [lD1, hS2']; rfl
    have hok2 := wD2_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax5, dx5⟩, r135⟩, cx5⟩, r115⟩, bp5⟩, r155⟩, di5⟩, r85⟩, r95⟩, sp5⟩, lm5⟩, ww5⟩, rr5⟩ := hok2
    refine walk_thenW hp wD2 hwf (by walk_ret)
      (allWithin_box (r := 0) (lo := 0) (hi := 65672) wD2 wD2_w rfl (by decide) (covF hpre)) hpc4
        (by rw [hst2]; exact hm4)
      ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ (.inr ?_), trivial⟩
    have hi4 : 4096 * i + 4096 < 2 ^ 64 := by omega
    have hnl : nN m < 2 ^ 64 := (nW m).isLt
    have hwv : wS.eval (EM m st.data) = BitVec.ofNat 64 (4096 * i) := by
      show BinOp.apply .shl .W64 ((Sym.load 0 56 8).eval _) (BitVec.ofNat 64 12) = _
      rw [hL 56 (by decide), hA.w56]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 12) = 12 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
    have hw4 : w4S.eval (EM m st.data) = BitVec.ofNat 64 (4096 * i + 4096) := by
      show BinOp.apply .add .W64 (wS.eval _) (BitVec.ofNat 64 4096) = _
      rw [hwv]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    have hq1 : q1S.eval (EM m st.data) = BitVec.ofNat 64 (4096 * i / nN m) := by
      show BinOp.apply .udiv .W64 (wS.eval _) ((Sym.load 2 0 8).eval _) = _
      rw [hwv, hc.n]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp only [Width.bits]; omega),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by simp only [Width.bits]; omega))]
      rfl
    have hceil : ceilS.eval (EM m st.data) = BitVec.ofNat 64 (cdiv (4096 * i + 4096) (nN m)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .udiv .W64 (w4S.eval _) ((Sym.load 2 0 8).eval _))
        (BitVec.ofNat 64 18446744073709551615)) (if (SBool.cmp .ult .W64 (.bin .umod .W64 w4S (.load 2 0 8))
          (.lit 1)).eval (EM m st.data) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      have hcnd : (SBool.cmp .ult .W64 (.bin .umod .W64 w4S (.load 2 0 8)) (.lit 1)).eval (EM m st.data) =
          decide ((4096 * i + 4096) % nN m = 0) := by
        show (low .W64 (BinOp.apply .umod .W64 (w4S.eval _) ((Sym.load 2 0 8).eval _))).ult
          (low .W64 (BitVec.ofNat 64 1)) = _
        rw [hw4, hc.n]
        simp only [low_W64, BinOp.apply, ext_W64, BitVec.ult, BitVec.toNat_umod, BitVec.toNat_ofNat, Width.bits,
          Nat.mod_eq_of_lt hi4]
        rw [show (nW m).toNat = nN m from rfl]
        exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
      rw [hcnd, hw4, hc.n]
      have hq : (4096 * i + 4096) / nN m < 2 ^ 64 - 1 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      apply BitVec.eq_of_toNat_eq
      unfold cdiv
      by_cases h0 : (4096 * i + 4096) % nN m = 0 <;>
        simp only [h0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
          BitVec.toNat_sub, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi4,
          show (nW m).toNat = nN m from rfl] <;> omega
    have hf5 : SameOutside st.data.dmem st5.data.dmem (InRange (F m + BitVec.ofNat 64 55) (56 - 55)) :=
      hm5.sameOutside_range hwf ww5 (r := 0) (sz := 65680) (lo := 55) (hi := 56) rfl (hpre.kNw.mono (by decide))
        (by decide)
    have hb55 : wordN st5.data.dmem (F m + BitVec.ofNat 64 55) 1 = lmB m := by
      have hr := hm5.read hwf (r := 0) (o := 55) (n := 1) (sz := 65680) (by rw [rr5]; rfl) (by decide) (by decide)
      rw [lm5, Env.base_eq (b := F m) (n := 65680) rfl] at hr
      unfold wordN
      rw [hr, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 ((Sym.load 3 0 8).eval _)
        (UnOp.apply .trunc .W8 ((Sym.load 4 0 1).eval _)))) = _
      rw [lm_eval _ _ (by rw [hc.lm]; exact wordN1_lt hpre.lmMap), hc.lm]
    refine ⟨hpc5, ⟨hge, hlt, by omega, (hm5.regs .rsp _ sp5).trans (eval_ptr rfl 48),
      by rw [hf5.word fun j hj => by range_omega]; exact hA.w56, hb55, loc_step hA.loc (keeps_of hpre hf5 (by decide)),
      fix_step hA.fix hf5 (frame_in hpre hf5 (by decide)) (hm5.kept hwf) hm5.df,
      done_step hA.done (slots_of hpre hf5 (by decide) (Nat.le_of_lt hlt)), (hm5.regs .rdi _ di5).trans hc.n,
      (hm5.regs .rcx _ cx5).trans hwv, (hm5.regs .r13 _ r135).trans hq1, (hm5.regs .rax _ ax5).trans hceil,
      (hm5.regs .rdx _ dx5).trans hc.c32, (hm5.regs .r11 _ r115).trans hc.c40, (hm5.regs .rbp _ bp5).trans hc.c24,
      (hm5.regs .r9 _ r95).trans hc.c16, (hm5.regs .r8 _ r85).trans hc.c8⟩, by omega,
      (hm5.regs .r15 _ r155).trans rfl, fun o ho => ?_⟩
    rw [hf5.word fun j hj => by range_omega, hA.buf o ho]
    simp

/-! ### The row loop's arithmetic -/

/-- **A lane's start**: its lane index, its first row. -/
theorem tturnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hH : TH k m i t st) : Eventually (wstep (Wt m)) (RH k m i t (4096 * i / nN m)) st := by
  have hfx := hH.lc.fix
  have hn := hH.lc.n0
  have hwf : (ET m st.data).WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hfx.kept, hpre.kNw⟩,
    ⟨hpre.lcMap.of_kept hfx.kept, hpre.lcNw⟩, ⟨hpre.nlMap.of_kept hfx.kept, hpre.nlNw⟩,
    ⟨hpre.rwMap.of_kept hfx.kept, hpre.rwNw⟩, trivial⟩ (by simp [hpre.klc, hpre.knl, hpre.krw, hpre.lcnl, hpre.lcrw,
      hpre.nlrw])
  have hl1 : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval (ET m st.data) = word m.dmem (lcA m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.lcMap.of_kept hfx.kept) ho).trans
      (rdW hpre hfx hpre.klc hpre.olc hpre.lcNw ho)
  have hm : Match (ET m st.data) ST st.data := by
    have h0 : Match (ET m st.data) (init [65680, 24, 8, 8] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.lc.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := lcA m) (n := 24) rfl]
      exact hH.lc.r8.trans (BitVec.add_zero _).symm
    · rw [hl1 8 (by decide), Env.base_eq (b := nlA m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · rw [hl1 16 (by decide), Env.base_eq (b := rwA m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r12a, bxa⟩, kpa⟩, mema⟩, spa⟩, spb⟩, r12b⟩, bxb⟩, kpb⟩, memb⟩ := hok
  have hC := cdiv_lt hpre hH.lc.lt
  have hfirst := lt_cdiv (y := 4096 * i) (A := 4096 * i + 4096) hn (by omega)
  have hempty : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .r13) (.reg .rax))).eval (ET m st.data) = b →
      b = false := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [show (Sym.reg .r13).eval (ET m st.data) = _ from hH.lc.r13,
      show (Sym.reg .rax).eval (ET m st.data) = _ from hH.lc.rax, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Nat.div_le_self (4096 * i) (nN m); simp only [Width.bits]; omega),
      Nat.mod_eq_of_lt hC] at hb
    rw [← hb]
    simp [hfirst]
  have hlm : ∀ b : Bool, (SBool.cmp .eq .W8 (.load 0 55 1) (.lit 0)).eval (ET m st.data) = b → (b = true ↔ lmB m = 0) :=
    by
    intro b hb
    simp only [SBool.eval, CmpOp.apply] at hb
    rw [show (Sym.load 0 55 1).eval (ET m st.data) = _ from load_eqN (r := 0) rfl (hpre.kMap.of_kept hfx.kept)
      (by decide), hH.lc.b55] at hb
    rw [← hb, beq_iff_eq]
    have hb256 := wordN1_lt hpre.lmMap
    unfold lmB at hb256 ⊢
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [low, low, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
      simp only [Width.bits, Sym.eval, BitVec.toNat_ofNat] at this
      rw [show (0 : BitVec 64).toNat = 0 from rfl]
      omega
    · intro h; rw [h]; rfl
  have common : ∀ (S : SState) (st' : MachineState), Match (ET m st.data) S st'.data → S.mem = [] →
      (.r15 :: loopL).all (fun q => S.reg q == some (.reg q)) = true → S.reg .rsp = some (.ptr 0 48) → LC m i st' ∧
      st'.data.regs.get64 .r15 = BitVec.ofNat 64 t ∧
        (∀ o < 4096, word st'.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) =
        if Dn m i t (4096 * i / nN m) o then valOf m i o else 0) := by
    intro S st' hm' hmem hkp hsp
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨lc_of hH.lc hd hm'.df (fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q
      (List.mem_cons_of_mem _ hq)))) ((hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 48).trans hH.lc.rsp.symm)),
      (hm'.regs .r15 _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .r15 (List.mem_cons_self)))).trans hH.r15,
      fun o ho => ?_⟩
    rw [hd, hH.buf o ho]
    simp only [dn_first]
  refine walk_thenW hp wT hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wT wT_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hempty _ hc.2.1) (by decide)
  · exact absurd (hempty _ hc.2.1) (by decide)
  · have h0 := (hlm _ hc.2.1).mp rfl
    obtain ⟨hL, h15, hbuf⟩ := common _ st' hm' mema kpa spa
    refine ⟨hpc', hL, hH.tl, Nat.le_refl _, hfirst, h15, ?_, (hm'.regs .rbx _ bxa).trans hH.lc.r13, hbuf⟩
    rw [hm'.regs .r12 _ r12a, show (Sym.reg .r15).eval (ET m st.data) = _ from hH.r15]
    simp [laneOf, h0]
  · exact absurd (hempty _ hc.2.1) (by decide)
  · exact absurd (hempty _ hc.2.1) (by decide)
  · have h0 : lmB m ≠ 0 := fun h => absurd ((hlm _ hc.2.1).mpr h) (by decide)
    obtain ⟨hL, h15, hbuf⟩ := common _ st' hm' memb kpb spb
    refine ⟨hpc', hL, hH.tl, Nat.le_refl _, hfirst, h15, ?_, (hm'.regs .rbx _ bxb).trans hH.lc.r13, hbuf⟩
    rw [hm'.regs .r12 _ r12b]
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Sym.load 2 0 8).eval _) (UnOp.apply .not .W64
      (st.data.regs.get64 .r15))) ((Sym.load 3 0 8).eval _) = _
    rw [show (Sym.load 2 0 8).eval (ET m st.data) = nl2 m from (load_eq (r := 2) rfl (hpre.nlMap.of_kept hfx.kept)
        (by decide)).trans (by rw [BitVec.add_zero]; exact rdW0 hpre hfx hpre.knl hpre.onl hpre.nlNw (by decide)),
      show (Sym.load 3 0 8).eval (ET m st.data) = rw2 m from (load_eq (r := 3) rfl (hpre.rwMap.of_kept hfx.kept)
        (by decide)).trans (by rw [BitVec.add_zero]; exact rdW0 hpre hfx hpre.krw hpre.orw hpre.rwNw (by decide)),
      hH.r15]
    simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, laneOf, h0, ↓reduceIte, not_add]

/-- **A row's word written**: the message word at lane `t`'s row `r` into buffer word `o`; then the next row, lane
or the fill's end. -/
theorem rwriteW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t r o : Nat} (st1 : MachineState)
    (hL : LC m i st1) (hpc : st1.pc = Host.addrOf (k + 79)) (ht : t < nN m) (hrlo : 4096 * i / nN m ≤ r)
    (hrhi : r < cdiv (4096 * i + 4096) (nN m)) (h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 t)
    (h12 : st1.data.regs.get64 .r12 = laneOf m t) (hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 r)
    (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 o) (ho : o < 4096) (hxy : 4096 * i + o = nN m * r + t)
    (hbuf : ∀ o' < 4096, word st1.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o')) =
      if Dn m i t r o' then valOf m i o' else 0) :
    Eventually (wstep (Wt m)) (fun st' => RH k m i t (r + 1) st' ∨ TH k m i (t + 1) st' ∨ AD k m i st') st1 := by
  have hn := hL.n0; have hlt := hL.lt; have hge := hL.ge
  have hlr := (lane_row (y := 4096 * i + o) hn ht).mpr hxy
  have hib : (idxOf m t r).toNat < (msgL m).toNat := by
    have := hpre.ib (by omega) i hge hlt o ho
    rwa [hlr.1, hlr.2] at this
  have hC := cdiv_lt hpre hlt
  have hnl : nN m < 2 ^ 64 := (nW m).isLt
  have k0 := hpre.kNw; have m0 := hpre.mNw
  unfold NoWrap at k0 m0
  have hkst : Kept m.dmem st1.data.dmem := hL.fix.kept
  have hmM : Mapped m.dmem (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 := hpre.mMap.shift (by omega)
  have hmN : NoWrap (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 := hpre.mNw.shift (by omega) (by decide)
  have a2 : Apart (roA m) 8 (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 :=
    hpre.rom.part hpre.roNw hpre.mNw (o := 8 * (idxOf m t r).toNat) (m := 8) (by omega) (by decide) (by decide)
  have a3 : Apart (roA m) 8 (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    hpre.kro.symm.part hpre.roNw hpre.kNw (o := 88 + 8 * o) (m := 8) (by omega) (by decide) (by decide)
  have a4 : Apart (stA m) 8 (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 :=
    hpre.stm.part hpre.stNw hpre.mNw (o := 8 * (idxOf m t r).toNat) (m := 8) (by omega) (by decide) (by decide)
  have a5 : Apart (stA m) 8 (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    hpre.kst.symm.part hpre.stNw hpre.kNw (o := 88 + 8 * o) (m := 8) (by omega) (by decide) (by decide)
  have a6 : Apart (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    hpre.km.symm.shift hpre.mNw hpre.kNw (o := 8 * (idxOf m t r).toNat) (m := 8) (o' := 88 + 8 * o) (m' := 8)
      (by omega) (by omega) (by decide) (by decide)
  have hmT : Mapped st1.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    (hpre.kMap.shift (o := 88 + 8 * o) (n' := 8) (by omega)).of_kept hkst
  have hnT : NoWrap (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 := hpre.kNw.shift (o := 88 + 8 * o) (n' := 8) (by omega)
    (by decide)
  have hwf : (ER m st1.data t r o).WF := Env.wf_of ⟨⟨hpre.roMap.of_kept hkst, hpre.roNw⟩,
    ⟨hpre.stMap.of_kept hkst, hpre.stNw⟩, ⟨hmM.of_kept hkst, hmN⟩, ⟨hmT, hnT⟩, trivial⟩
    (by simp [hpre.rost, a2, a3, a4, a5, a6])
  have hrows : (Sym.load 0 0 8).eval (ER m st1.data t r o) = rowsW m := by
    show (ER m st1.data t r o).load 0 0 8 = _
    rw [load_eq (r := 0) rfl (hpre.roMap.of_kept hkst) (by decide), BitVec.add_zero]
    exact rdW0 hpre hL.fix hpre.kro hpre.oro hpre.roNw (by decide)
  have hstr : (Sym.load 1 0 8).eval (ER m st1.data t r o) = strW m := by
    show (ER m st1.data t r o).load 1 0 8 = _
    rw [load_eq (r := 1) rfl (hpre.stMap.of_kept hkst) (by decide), BitVec.add_zero]
    exact rdW0 hpre hL.fix hpre.kst hpre.ost hpre.stNw (by decide)
  have hval : (Sym.load 2 0 8).eval (ER m st1.data t r o) = valOf m i o := by
    show (ER m st1.data t r o).load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hmM.of_kept hkst) (by decide), BitVec.add_zero,
      rdW hpre hL.fix hpre.km hpre.om hpre.mNw (by omega)]
    unfold valOf
    rw [hlr.1, hlr.2]
  have hidx : idxS.eval (ER m st1.data t r o) = idxOf m t r := by
    show BinOp.apply .add .W64 (st1.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
      (BinOp.apply .sub .W64 ((Sym.load 0 0 8).eval _) (BitVec.ofNat 64 1)) (st1.data.regs.get64 .rbx))
      ((Sym.load 1 0 8).eval _)) = _
    rw [h12, hbx, hrows, hstr]
    simp only [BinOp.apply, low_W64, ext_W64, idxOf]
    rw [BitVec.add_comm]
    rfl
  have hm : Match (ER m st1.data t r o) SR st1.data := by
    have h0 : Match (ER m st1.data t r o) (init [8, 8, 8, 8] []) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := roA m) (n := 8) rfl]
      exact hL.rdx.trans (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := stA m) (n := 8) rfl]
      exact hL.r11.trans (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st1.data.regs.get64 .r9) (BinOp.apply .mul .W64 (idxS.eval _) (BitVec.ofNat 64 8)) = _
      rw [hidx, hL.r9, Env.base_eq (b := msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (st1.data.regs.get64 .rsp) (BinOp.apply .mul .W64
        (st1.data.regs.get64 .rsi) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 40) = _
      rw [show st1.data.regs.get64 .rsp = _ from hL.rsp, hsi,
        Env.base_eq (b := F m + BitVec.ofNat 64 (88 + 8 * o)) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
  have hok := wR2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hall, bx1⟩, kp1⟩, r152⟩, kp2⟩ := hok
  have hS : ∀ S ∈ [wR2.S1, wR2.S2], loadSym S.mem 3 0 8 = .load 2 0 8 ∧ writesWithin S [(3, 0, 8)] = true ∧
      S.regions = [8, 8, 8, 8] ∧ S.reg .rsp = some (.reg .rsp) := fun S hS => by
    have h := List.all_eq_true.mp hall S hS
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  -- What the write leaves.
  have aft : ∀ (S : SState) (st' : MachineState), Match (ER m st1.data t r o) S st'.data →
      S ∈ [wR2.S1, wR2.S2] → (∀ o' < 4096, word st'.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o')) =
        if Dn m i t (r + 1) o' then valOf m i o' else 0) ∧
      SameOutside st1.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 (88 + 8 * o)) 8) ∧
      rspOf st'.data = rspOf st1.data := by
    intro S st' hm' hmem
    obtain ⟨hw, hww, hr, hsp⟩ := hS S hmem
    have hf : SameOutside st1.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 (88 + 8 * o) + BitVec.ofNat 64 0)
        (8 - 0)) :=
      hm'.sameOutside_range hwf hww (r := 3) (sz := 8) (lo := 0) (hi := 8) rfl hnT (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    refine ⟨fun o' ho' => ?_, hf, hm'.regs .rsp _ hsp⟩
    by_cases heq : o' = o
    · subst heq
      have hd : Dn m i t (r + 1) o' := dn_succ.mpr (.inr hlr)
      rw [show F m + BitVec.ofNat 64 (88 + 8 * o') = F m + BitVec.ofNat 64 (88 + 8 * o') + BitVec.ofNat 64 0 by
        rw [BitVec.add_zero], hm'.word hwf (r := 3) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw, hval]
      simp only [hd, ↓reduceIte]
    · have hd : Dn m i t (r + 1) o' ↔ Dn m i t r o' := by
        rw [dn_succ, lane_row hn ht]
        omega
      rw [hf.word fun j hj => by range_omega, hbuf o' ho']
      simp only [hd]
  have hreg : ∀ (S : SState) (st' : MachineState) (l : List Reg64), Match (ER m st1.data t r o) S st'.data →
      l.all (fun q => S.reg q == some (.reg q)) = true → ∀ q ∈ l, st'.data.regs.get64 q = st1.data.regs.get64 q :=
    fun S st' l hm' hk q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))
  have hnR := nextR (E := ER m st1.data t r o) hbx hL.rax hC hrhi
  have hnT := nextT (E := ER m st1.data t r o) h15 (hL.rdi.trans (nW_eq m)) hnl ht
  refine walk_thenW hp wR2 hwf (by walk_ret)
    (allWithin_box (r := 3) (lo := 0) (hi := 8) wR2 wR2_w rfl (by decide)
      (fun a h1 h2 => covF hpre a (by rw [f_off hpre (by omega)] at h1; omega)
        (by rw [f_off hpre (by omega)] at h2; omega))) hpc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rbp))).eval (ER m st1.data t r o) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [hidx, show (Sym.reg .rbp).eval (ER m st1.data t r o) = _ from hL.rbp] at h
    exact h hib
  · have hr1 := (hnR _ hc.1).mp rfl
    obtain ⟨hbuf', hf, hsp⟩ := aft _ st' hm' (by simp)
    refine ⟨hpc', lc_buf hpre hL ho hf (hm'.kept hwf) hm'.df (fun q hq => hreg _ _ _ hm' kp1 q (by simp [hq])) hsp,
      ht, by omega, hr1, (hreg _ _ _ hm' kp1 .r15 (by simp)).trans h15, (hreg _ _ _ hm' kp1 .r12 (by simp)).trans h12,
      (hm'.regs .rbx _ bx1).trans (add1_eval hbx), hbuf'⟩
  · have ht1 := (hnT _ hc.1).mp rfl
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    obtain ⟨hbuf', hf, hsp⟩ := aft _ st' hm' (by simp)
    exact to_TH hpc' (lc_buf hpre hL ho hf (hm'.kept hwf) hm'.df (fun q hq => hreg _ _ _ hm' kp2 q (by simp [hq])) hsp)
      (by omega) (by omega) ((hm'.regs .r15 _ r152).trans (add1_eval h15)) hbuf'
  · have ht1 : ¬t + 1 ≠ nN m := fun h => absurd ((hnT _ hc.1).mpr h) (by decide)
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    obtain ⟨hbuf', hf, hsp⟩ := aft _ st' hm' (by simp)
    exact to_AD hpc' (lc_buf hpre hL ho hf (hm'.kept hwf) hm'.df (fun q hq => hreg _ _ _ hm' kp2 q (by simp [hq])) hsp)
      (by omega) (by omega) hbuf'

theorem rturnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t r : Nat} (st : MachineState)
    (hH : RH k m i t r st) :
    Eventually (wstep (Wt m)) (fun st' => RH k m i t (r + 1) st' ∨ TH k m i (t + 1) st' ∨ AD k m i st') st := by
  have hL := hH.lc
  have hn := hL.n0; have ht := hH.tl; have hrhi := hH.rhi; have hlt := hL.lt; have hrlo := hH.rlo
  have heB := hpre.eB
  have hC := cdiv_lt hpre hlt
  have hnr := mul_le_of_lt_cdiv hrhi
  have hnl : nN m < 2 ^ 64 := (nW m).isLt
  have hx : nN m * r + t < 2 ^ 64 := by omega
  have hw : 4096 * i < 2 ^ 64 := by omega
  have hrl : r < 2 ^ 64 := by omega
  let E := Env.ofMachine st.data [] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match E (init []) st.data := match_nil st.data
  have hrdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 (nN m) := hL.rdi.trans (nW_eq m)
  have hskip := skip_val (E := E) hH.r15 hH.rbx hrdi hL.rcx hrl hnl hx hw
  have hok := wR1_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨bx0, kp0⟩, mem0⟩, r151⟩, kp1⟩, mem1⟩, si2⟩, kp2⟩, mem2⟩ := hok
  have hreg : ∀ (S : SState) (st' : MachineState) (l : List Reg64), Match E S st'.data →
      l.all (fun q => S.reg q == some (.reg q)) = true → ∀ q ∈ l, st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun S st' l hm' hk q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))
  have hsk : (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E = true →
      ∀ o < 4096, (Dn m i t (r + 1) o ↔ Dn m i t r o) := by
    intro h o ho
    rw [show (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E =
      !(SBool.cmp .eq .W8 skipS (.lit 0)).eval E from rfl,
      hskip] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [dn_succ, lane_row hn ht]
    omega
  have hnR := nextR (E := E) hH.rbx hL.rax hC hrhi
  have hnT := nextT (E := E) hH.r15 hrdi hnl ht
  refine walk_thenW hp wR1 hwf (by walk_ret)
    (allWithin_cov wR1 wR1_nil nofun) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hr1 := (hnR _ hc.1).mp rfl
    have hs := hsk hc.2.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mem0
    refine ⟨hpc', lc_of hL hd hm'.df (fun q hq => hreg _ _ _ hm' kp0 q (by simp [hq]))
      (hreg _ _ _ hm' kp0 .rsp (by simp)), ht, by omega, hr1, (hreg _ _ _ hm' kp0 .r15 (by simp)).trans hH.r15,
      (hreg _ _ _ hm' kp0 .r12 (by simp)).trans hH.r12, (hm'.regs .rbx _ bx0).trans (add1_eval hH.rbx),
      fun o ho => by rw [hd, hH.buf o ho]; simp only [hs o ho]⟩
  · have ht1 := (hnT _ hc.1).mp rfl
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    have hs := hsk hc.2.2.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mem1
    exact to_TH (t := t) (r := r) hpc' (lc_of hL hd hm'.df (fun q hq => hreg _ _ _ hm' kp1 q (by simp [hq]))
      (hreg _ _ _ hm' kp1 .rsp (by simp))) (by omega) (by omega) ((hm'.regs .r15 _ r151).trans (add1_eval hH.r15))
      (fun o ho => by rw [hd, hH.buf o ho]; simp only [hs o ho])
  · have ht1 : ¬t + 1 ≠ nN m := fun h => absurd ((hnT _ hc.1).mpr h) (by decide)
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    have hs := hsk hc.2.2.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mem1
    exact to_AD (t := t) (r := r) hpc' (lc_of hL hd hm'.df (fun q hq => hreg _ _ _ hm' kp1 q (by simp [hq]))
      (hreg _ _ _ hm' kp1 .rsp (by simp))) (by omega) (by omega)
      (fun o ho => by rw [hd, hH.buf o ho]; simp only [hs o ho])
  · simp only [Stop.Ok] at hpc1
    subst hpc1
    have hP : 4096 * i ≤ nN m * r + t ∧ nN m * r + t - 4096 * i < 4096 := by
      have h : (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E = false := hc1.1
      rw [show (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E =
        !(SBool.cmp .eq .W8 skipS (.lit 0)).eval E from rfl,
        hskip] at h
      simpa using h
    have hd : d1.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem2
    have hsi : d1.regs.get64 .rsi = BitVec.ofNat 64 (nN m * r + t - 4096 * i) := by
      rw [hm1.regs .rsi _ si2]
      show BinOp.apply .sub .W64 (sumS.eval E) ((Sym.reg .rcx).eval E) = _
      rw [sum_eval (E := E) hH.r15 hH.rbx hrdi hrl hnl hx, show (Sym.reg .rcx).eval E = _ from hL.rcx]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    exact rwriteW hp hpre ⟨d1, Host.addrOf (k + 79)⟩
      (lc_of hL hd hm1.df (fun q hq => hreg _ _ _ hm1 kp2 q (by simp [hq]))
      (hreg _ _ _ hm1 kp2 .rsp (by simp))) rfl ht hH.rlo hrhi ((hreg _ _ _ hm1 kp2 .r15 (by simp)).trans hH.r15)
      ((hreg _ _ _ hm1 kp2 .r12 (by simp)).trans hH.r12) ((hreg _ _ _ hm1 kp2 .rbx (by simp)).trans hH.rbx) hsi
      (by omega) (by omega) (fun o ho => by rw [hd]; exact hH.buf o ho)

/-- A lane's rows, to the next lane or the fill's end. -/
theorem rloopW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t r : Nat} (st : MachineState)
    (hH : RH k m i t r st) : Eventually (wstep (Wt m)) (fun st' => TH k m i (t + 1) st' ∨ AD k m i st') st :=
  Sym.loop (tr := wstep (Wt m)) (Q := fun st' => TH k m i (t + 1) st' ∨ AD k m i st')
    (fun n st => ∃ r, n = cdiv (4096 * i + 4096) (nN m) - r ∧ RH k m i t r st)
    (fun _ st ⟨r, hn, hH⟩ => Eventually.monoW (rturnW hp hpre st hH) fun st' h =>
      h.elim (fun h => .inr ⟨cdiv (4096 * i + 4096) (nN m) - (r + 1), by have := hH.rhi; omega, r + 1, rfl, h⟩) .inl)
    ⟨r, rfl, hH⟩

/-- The lanes, to the fill's end. -/
theorem tloopW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hH : TH k m i t st) : Eventually (wstep (Wt m)) (AD k m i) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := AD k m i) (fun n st => ∃ t, n = nN m - t ∧ TH k m i t st)
    (fun _ st ⟨t, hn, hH⟩ => Eventually.bindW (tturnW hp hpre st hH) fun st1 h1 =>
      Eventually.monoW (rloopW hp hpre st1 h1) fun st' h =>
        h.elim (fun h => .inr ⟨nN m - (t + 1), by have := hH.tl; omega, t + 1, rfl, h⟩) .inl)
    ⟨t, rfl, hH⟩

/-- **An item**: zeroed, filled, copied out. -/
theorem itemW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData} (hpre : Pre m) {i : Nat}
    (st : MachineState) (hH : IH k m i st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ IH k m (i + 1) st') st :=
  Eventually.bindW (toSetW hp hms hpre st hH) fun st1 h1 =>
    Eventually.bindW (Eventually.bindW (midW hp hpre st1 h1) fun st2 h2 =>
      h2.elim (fun h => .done _ h) (tloopW hp hpre st2)) fun st3 h3 => copyW hp hmc hpre st3 h3

/-- **The contract**: placed anywhere, the task writes each item of its range into its slot. -/
theorem specW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 65680), (clOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hpre.kc])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 65672).trans (f_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sp0, cs0⟩, ww0⟩, rr0⟩, sp1⟩, r151⟩, l56⟩, l64⟩, l72⟩, l80⟩, push1⟩, ww1⟩, rr1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hframe0 : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(0, 48, 65672)] = true →
      SameOutside m.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 48) (65672 - 48)) := fun S st' hm' hww =>
    hm'.sameOutside_range hwf hww (r := 0) (sz := 65680) (lo := 48) (hi := 65672) rfl (hpre.kNw.mono (by decide))
      (by decide)
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wA wA_w rfl (by decide) (covF hpre)) rfl hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hframe0 _ st' hm' ww0
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 65672 8).eval E) := hpc'
    refine ⟨by rw [hpc0, show (Sym.load 0 65672 8).eval E = E.load 0 65672 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), f_add]; rfl,
      (hm'.regs .rsp _ sp0).trans ((eval_ptr rfl 65680).trans (by rw [← f_add m, BitVec.add_assoc]; rfl)),
      fun i h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide) (hpre.kNw.mono (by decide))
        (by decide)), hm'.calleeSaved cs0, hm'.kept hwf, hm'.df⟩
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := hframe0 _ st' hm' ww1
    have hw1 : ∀ o, o + 8 ≤ 65680 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 65680) (by rw [rr1]; rfl) rfl ho
    have hl1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl hpre.cMap ho
    have hH : IH k m (sOf m) st' := by
      refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 48),
        (hm'.regs .r15 _ r151).trans (eval_ptr rfl 88), ?_, ⟨?_, ?_, ?_, fun p hp' => ?_⟩,
        ⟨hf.mono fun p h => .inr (h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)), hm'.kept hwf, hm'.df⟩,
        fun i' h1 h2 => absurd h2 (by omega)⟩
      · rw [hw1 56 (by decide), l56]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
      · rw [hw1 64 (by decide), l64, hl1 0 (by decide), BitVec.add_zero]; rfl
      · rw [hw1 72 (by decide), l72, hl1 8 (by decide)]; rfl
      · rw [hw1 80 (by decide), l80]; rfl
      · rw [hw1 p.2 (by have := push_off p hp'; omega), beq_iff_eq.mp (List.all_eq_true.mp push1 p hp')]; rfl
    exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ IH k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (itemW hp hms hmc hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, hH⟩

end

end

end X86.Pilot.WrittenTask
