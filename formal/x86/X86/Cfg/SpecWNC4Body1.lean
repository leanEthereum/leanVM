module

public import X86.Cfg.SpecWNC4Steps3
public import X86.Cfg.SpecWNC4BodyWalks
public import X86.Cfg.SpecWLayerState
public import X86.Pilot.NC4BodyStage1

/-!
# `skip::sums`' fold body, every step's writes confined: the zeroing loop, `Layer::state`, `memset`
-/

namespace X86.Pilot.NC4BodySteps1

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1

@[expose] public section

section
variable [XHostV]

/-- **The task's head**: the zero source, the zeroing loop's first row. -/
theorem zstep0W {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat}
    (st : MachineState) (hT : T48 k c m i j st) : Eventually (X86.wstep (Wt m)) (Z61 k c m i j 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hT.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SZ0 st.data := by match_auto using [SZ0, fr] [hI.rsp, hI.fx.rbp]
  ok_split wZ0_ok with f0 rax0 kp0 z0 ww0 rg0
  unfold kp at kp0
  walk_leavesW hp wZ0 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) wZ0 wZ0_w rfl (by decide) (covF hpre)) hT.pc
    hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym wZ0.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg0]; rfl) rfl ho
  refine .done _ ⟨hpc', bk_keep hpre (t48_bk hT) hf1 (limF_bw g1 (by decide) (by decide) (by decide) (by decide))
    (by reg_auto [hI.rsp]) (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf),
    by reg_auto [hT.r8], by decide, by rw [Nat.mul_zero]; reg_auto [], fun x hx => ?_,
    fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp z0 x (List.mem_range.mpr hx))]
  rfl

/-- **A row of the zeroing loop**: the next row's head, or 81 after the last. -/
theorem zturnW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j t : Nat}
    (st : MachineState) (hZ : Z61 k c m i j t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => Z61 k c m i j (t + 1) st' ∨ V81 k c m i j st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hZ.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have ht := hZ.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmF0 : Mapped st.data.dmem (F m) 58592 := mapped_sub hmF hnF (by omega) (by omega)
  have hrow : (F m + BitVec.ofNat 64 (58592 + 256 * t)).toNat = (F m).toNat + (58592 + 256 * t) :=
    f_add hpre (by omega)
  have hmR : Mapped st.data.dmem (F m + BitVec.ofNat 64 (58592 + 256 * t)) 256 :=
    mapped_sub hmF hnF (by omega) (by omega)
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 58592), (SA m, 56), (F m + BitVec.ofNat 64 (58592 + 256 * t), 256)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hal : rowS.eval E = E.base 2 + BitVec.ofInt 64 (-58560) := by
    rw [show BitVec.ofInt 64 (-58560) = BitVec.ofInt 64 ((18446744073709493056 : Nat) : Int) by decide]
    apply alias_nat rfl
    have hax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (256 * t) := hZ.rax
    show (BinOp.apply .add .W64 ((Sym.ptr 0 32).eval E) ((Sym.reg .rax).eval E)).toNat = _
    have hp32 : (Sym.ptr 0 32).eval E = F m + BitVec.ofNat 64 32 := eval_ptr rfl 32
    rw [hp32, hax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, f_add hpre (by omega), BitVec.toNat_ofNat, hrow]
    omega
  have hm : Match E SZ st.data := by
    have h0 : Match E (init [58592, 56, 256] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]) st.data := by
      match_auto [hI.rsp, hI.fx.rbp]
    exact ((h0.withAlign (by apply align_nat rfl; omega)).withAlias hal).withAlign (by apply align_nat rfl; omega)
  have e1 : (256#64 + BitVec.ofNat 64 (256 * t)).toNat = 256 * (t + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  ok_split wZ_ok with f0 rax0 kp0 z0 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  -- what both leaves give
  have post : ∀ st' : MachineState, Match E wZ.S0 st'.data →
      Bk c m i j st' ∧ st'.data.regs.get64 .r8 = BitVec.ofNat 64 j ∧
        st'.data.regs.get64 .rax = BitVec.ofNat 64 (256 * (t + 1)) ∧ Z32 m st'.data.dmem 6752 ∧
        ∀ t' < t + 1, Z32 m st'.data.dmem (58592 + 256 * t') := by
    intro st' hm'
    have hf1 := frR hm' hwf ww0 (r := 2) (b := F m + BitVec.ofNat 64 (58592 + 256 * t)) (sz := 256) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(2, 0, 256)], (F m + BitVec.ofNat 64 (58592 + 256 * t)).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (F m + BitVec.ofNat 64 (58592 + 256 * t)).toNat + q.2.2) →
        (F m).toNat + 58592 + 256 * t ≤ p.toNat ∧ p.toNat < (F m).toNat + 58592 + 256 * t + 256 := by
      rintro p ⟨q, hq, a, b⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      rw [hrow] at a b
      exact ⟨by simp only at a; omega, by simp only at b; omega⟩
    have hkp : ∀ o, o + 8 ≤ 58592 + 256 * t → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega
    refine ⟨bk_keep hpre hB hf1 (fun p hp => by have := hX p hp; unfold Bw Lo Cs; omega) (by reg_auto [hI.rsp])
      (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf), by reg_auto [hZ.r8],
      by reg_auto [hZ.rax], fun x hx => (hkp _ (by omega)).trans (hZ.src x hx), fun t' ht' x hx => ?_⟩
    rcases Nat.lt_or_ge t' t with h | h
    · exact (hkp _ (by omega)).trans (hZ.rows t' h x hx)
    · obtain rfl : t' = t := by omega
      rw [fw_split, hm'.word hwf (r := 2) (sz := 256) (by rw [rg0]; rfl) rfl (o := 8 * x) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp z0 x (List.mem_range.mpr hx))]
      show E.load 0 (6752 + 8 * x) 8 = 0
      rw [load_eq rfl hmF0 (by omega)]
      exact hZ.src x hx
  walk_leavesW hp wZ hwf
    (allWithin_box (r := 2) (lo := 0) (hi := 256) wZ wZ_w rfl (by decide)
      (fun a h1 h2 => covF hpre a (by omega) (by omega))) hZ.pc hm []
  · have hlt : t + 1 < 130 := by leaf_nat hc [hZ.rax]
    obtain ⟨h1, h2, h3, h4, h5⟩ := post st' hm'
    exact .done _ (.inl ⟨hpc', h1, h2, hlt, h3, h4, h5⟩)
  · have heq : t = 129 := by leaf_nat hc [hZ.rax]
    obtain ⟨h1, h2, -, -, h5⟩ := post st' hm'
    exact .done _ (.inr ⟨hpc', h1, h2, fun t' ht' => h5 t' (by omega)⟩)

end

end

end X86.Pilot.NC4BodySteps1

namespace X86.Pilot.NC4BodySteps3

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2

@[expose] public section

section
variable [XHostV]

/-- **The call to `Layer::state`**, from the call leaf with the task's quotient `q` and remainder `r`. -/
theorem vcallW {k : Nat} (hls : SpecW (Labels.label lsL) LayerState.Pre LayerState.Wt LayerState.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP1 m) {i j : Nat} (ht : TP m j) {st : MachineState}
    (hV : V81 k c m i j st) {E : Env}
    (hE : E = Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec)
    (hwf : E.WF) {S : SState} {q r : Sym} (hok : vOk S q r = true) {st3 : MachineState} (hm3 : Match E S st3.data)
    (hpc3 : Stop.Ok E k st3 (.call lsL 110)) (hq : q.eval E = sg m j) (hr : r.eval E = gb m j) :
    Eventually (X86.wstep (Wt m)) (R110 k c m i j) st3 := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hV.bk
  have hI := hB.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hjl : j < 2 ^ 64 := Nat.lt_trans hB.lt (hiV m i).isLt
  unfold vOk at hok
  ok_split hok with hc hdi hsi hdx hcx kp12 h64 h72 ww rg
  unfold callOk at hc
  ok_split hc with hsp hbp
  unfold kp at kp12
  have hf3 := frW hm3 hwf ww (m := m) (sz := 92032) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hmL : Mapped st.data.dmem (lyP m) 16 := hb.lMap.of_kept hk
  have hl0 := rdW hpre hle hI.dn.frame hb.lNw hb.lK hb.lO (o := 0) (by decide)
  have hl8 := rdW hpre hle hI.dn.frame hb.lNw hb.lK hb.lO (o := 8) (by decide)
  rw [BitVec.add_zero] at hl0
  have hdi3 : st3.data.regs.get64 .rdi = wtP m := by
    rw [reg_of hm3 hdi, show (Sym.load 3 0 8).eval _ = Env.load _ 3 0 8 from rfl, load_eq rfl hmL (by decide),
      BitVec.add_zero, hl0]; rfl
  have hsi3 : st3.data.regs.get64 .rsi = stp m := by
    rw [reg_of hm3 hsi, show (Sym.load 3 8 8).eval _ = Env.load _ 3 8 8 from rfl, load_eq rfl hmL (by decide),
      hl8]; rfl
  have hD3 := dn_keep hpre hle hI.dn hf3 (limF_lo g1 (by decide))
  obtain ⟨hP, hblk⟩ := ls_pre hpre hb ht hle hD3.frame (hk.trans hk3) hdi3 hsi3 ((reg_of hm3 hdx).trans hq)
    ((reg_of hm3 hcx).trans hr) hsp3
  have hF3 := fx_keep hpre hI.fx hf3 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp3 hm3.df hk3
  refine CallFrame.stepW hF3.cf hpc3 hls hP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st4 hpc4 hsp4 hq hcf4 hcs4 => .done _ ?_
  obtain ⟨hax, -, hd4, -⟩ := hq
  have hf4 : SameOutside st.data.dmem st4.data.dmem (limF m [(0, 24, 32), (0, 64, 80)]) := fun p hp => by
    rw [hd4]; exact hf3 p hp
  have h34 : ∀ o, fw m st4.data.dmem o = fw m st3.data.dmem o := fun o => by unfold fw; rw [hd4]
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st4.data.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec) := fun o ho =>
    (h34 o).trans (hm3.word hwf (r := 0) (sz := 92032) (by rw [rg]; rfl) rfl ho)
  have hr8 : (Sym.reg .r8).eval (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec) =
    BitVec.ofNat 64 j := hV.r8
  refine ⟨hpc4, bk_keep hpre hB hf4 (limF_bw g1 (by decide) (by decide) (by decide) (by decide))
    (rsp_back hsp3 hsp4) (by rw [hcs4 .r12 rfl]; reg_auto [hI.r12]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
    (hcf4.df.trans hI.fx.cf.df.symm) (by rw [hd4]; exact hk3), by rw [hax, hblk], ?_, ?_, fun t' ht' x hx => ?_⟩
  · rw [hW 64 (by decide), h64]
    val_auto [hV.r8]
  · rw [hW 72 (by decide), h72]
    exact hr8
  · rw [h34, fw_keep hpre hf3 (by omega) fun p ⟨q, hq, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at a b <;> omega]
    exact hV.rows t' ht' x hx

end

end

end X86.Pilot.NC4BodySteps3

namespace X86.Pilot.NC4BodySteps4

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodySteps3

@[expose] public section

section
variable [XHostV]

/-- **`layer.task(j)`**: from 81 back from `Layer::state` at 110. -/
theorem vstepW {k : Nat} (hp : Placed code k)
  (hls : SpecW (Labels.label lsL) LayerState.Pre LayerState.Wt LayerState.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP1 m) {i j : Nat} (ht : TP m j) (st : MachineState)
    (hV : V81 k c m i j st) : Eventually (X86.wstep (Wt m)) (R110 k c m i j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hV.bk
  have hI := hB.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC := hb.fMap.of_kept hk
  have hmL := hb.lMap.of_kept hk
  have hmW := hb.wMap.of_kept hk
  have hc0 := rdW hpre hle hI.dn.frame hb.fNw hb.fK hb.fO (o := 0) (by decide)
  have hl0 := rdW hpre hle hI.dn.frame hb.lNw hb.lK hb.lO (o := 0) (by decide)
  have hw16 := rdW hpre hle hI.dn.frame hb.wNw hb.wK hb.wO (o := 16) (by decide)
  have nC := hb.fNw
  have nL := hb.lNw
  have nW := hb.wNw
  have aC := hb.fK
  have aL := hb.lK
  have aW := hb.wK
  have aCL := hb.fl
  have aCW := hb.fwt
  have aLW := hb.lw
  rw [NoWrap] at hnF hnS nC nL nW
  unfold Apart at aC aL aW aCL aCW aLW
  pre_facts hpre
  let E := Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SV st.data := by
    have h0 : Match E (init [92032, 56, 40, 16, 56] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]) st.data := by
      match_auto [hI.rsp, hI.fx.rbp]
    have h1 := (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withAlias
      (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c32)
    exact (h1.withAlias
      (alias_ld rfl hmC (by decide) rfl (hc0.trans (by rw [BitVec.add_zero]; rfl)))).withAlias
      (alias_ld rfl hmL (by decide) rfl (hl0.trans (by rw [BitVec.add_zero]; rfl)))
  have hhd : (Sym.load 4 16 8).eval E = hd m := by
    rw [show (Sym.load 4 16 8).eval E = E.load 4 16 8 from rfl, load_eq rfl hmW (by decide), hw16]; rfl
  have hr8 : (Sym.reg .r8).eval E = BitVec.ofNat 64 j := hV.r8
  have hjl : j < 2 ^ 64 := Nat.lt_trans hB.lt (hiV m i).isLt
  have hj : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  ok_split wV_ok with ax1 ax2 cx1 cx2 dx1 dx2 mm1 mm2
  ok_split wV_dx with dl1 dl2
  walk_leavesW hp wV hwf (allWithin_cov wV wV_nil nofun) hV.pc hm [] as st1 hm1 hc1 hpc1
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 4 16 8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [hhd] at h
    exact absurd (andz h) hb.hdPos
  · -- `DIV` at 32 bits
    have h1 : BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.reg .r8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.reg .r8).eval E)
          ((Sym.load 4 16 8).eval E)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc1.1
      simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
    rw [hr8, hhd] at h1
    obtain ⟨hx, hy⟩ := Block.lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d32
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W32 .rcx :: b14.drop 4).IsInfixAt Host.prog (k + 101) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W32 .rcx :: b14.drop 4).IsInfixAt b14 3 from ⟨[], rfl⟩)
        b14_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx1).trans hhd
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (written_none mm1)) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl1]; rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      have := hb.hdPos
      rw [Nat.mod_eq_of_lt hy]
      exact fun h0 => this (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W32 .rcx (leafState (run code jumps [94, 101] 81 SV) 1 SV)).getD SV = S' := by
      rw [lV1, hS']; rfl
    walk_leavesW hp wV32 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) wV32 wV32_w rfl (by decide) (covF hpre))
      hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcallW hls hpre hb ht hV rfl hwf wV32_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 ((Sym.reg .r8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [hr8, hhd, Block.div32 hx hy]; rfl
    · show BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 ((Sym.reg .r8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [hr8, hhd, mod32 hx hy]; rfl
  · -- `DIV` at 64 bits
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d64
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W64 .rcx :: b12.drop 3).IsInfixAt Host.prog (k + 94) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b12.drop 3).IsInfixAt b12 2 from ⟨[], rfl⟩)
        b12_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx2).trans hhd
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (written_none mm2)) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl2]; rfl
    · rw [get_low, hcx, low_W64]
      exact fun h0 => hb.hdPos (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W64 .rcx (leafState (run code jumps [94, 101] 81 SV) 2 SV)).getD SV = S' := by
      rw [lV2, hS']; rfl
    walk_leavesW hp wV64 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) wV64 wV64_w rfl (by decide) (covF hpre))
      hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcallW hls hpre hb ht hV rfl hwf wV64_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W64 ((Sym.reg .r8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hr8, hhd]; rfl
    · show BinOp.apply .umod .W64 ((Sym.reg .r8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hr8, hhd]; rfl

end

end

end X86.Pilot.NC4BodySteps4

namespace X86.Pilot.NC4BodySteps5

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4Steps2 X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1
open X86.Pilot.NC4BodySteps2

@[expose] public section

section
variable [XHostV]

/-- **`memset` of `extended`**: from 110 to 117. -/
theorem lstepW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
  {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP1 m) {i j : Nat} (st : MachineState) (hR : R110 k c m i j st) :
    Eventually (X86.wstep (Wt m)) (M117 k c m i j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hR.bk
  have hI := hB.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmC := hb.fMap.of_kept hk
  have hc8 := rdW hpre hle hI.dn.frame hb.fNw hb.fK hb.fO (o := 8) (by decide)
  have nC := hb.fNw
  have aC := hb.fK
  rw [NoWrap] at hnF hnS nC
  unfold Apart at aC
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (fcP m, 40)] (fun _ => 0) (Host.addrOf (k + 117)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SL st.data := by
    have h0 : Match E (init [92032, 56, 40] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]) st.data := by
      match_auto [hI.rsp, hI.fx.rbp]
    exact (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withAlias
      (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c32)
  ok_split wL_ok with hc hdi hsi hdx h13 hkp h136 hww hrg
  unfold kp at hkp
  walk_leavesW hp wL hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) wL wL_w rfl (by decide) (covF hpre)) hR.pc hm
    [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrdi : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 6752 := by reg_auto []
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 6752 := hrdi
  have hlen : Memset.len st1.data = 51840 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hz := zoneP hpre
  have hP : Memset.Pre st1.data := by
    pre_auto hk1 [hdst, hlen, hzone, hsp1]
    all_goals first
      | exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
      | (rw [NoWrap, hz]; omega)
      | (rw [Apart, hz, f_add hpre (by decide)]; omega)
      | (rw [f_add hpre (by decide)]; omega)
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      (F m).toNat + 6752 ≤ p.toNat ∧ p.toNat < (F m).toNat + 58592 ∨
        (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := fun p h => by
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · rw [inRange_iff (by rw [f_add hpre (by omega)]; omega), f_add hpre (by omega)] at h; omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega
  have hXb : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Bw m p := fun p h => by have := hX p h; unfold Bw Lo Cs; omega
  refine CallFrame.stepW (env := E) hF1.cf hpc1 hms hP
    (fun p h => loW hpre (by have := hX p h; have := gp hpre; unfold Lo; omega)) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoid hpre fun p hp => (hXb p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem
      (fun p => limF m [(0, 24, 32), (0, 136, 144)] p ∨ (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨
        InRange (Memset.zone st1.data) 40 p)) := (hf1.trans hq.2.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hw : ∀ o, (144 ≤ o ∧ o + 8 ≤ 6752 ∨ 58592 ≤ o ∧ o + 8 ≤ 92032 ∨ 40 ≤ o ∧ o + 8 ≤ 136) →
      fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho => fw_keep hpre hf2 (by omega) fun p hp => by
    rcases hp with ⟨q, hq, a, b⟩ | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at a b <;> omega
    · have := hX p hp; omega
  have hW136 : fw m st2.data.dmem 136 = blkT m j := by
    rw [fw_keep hpre hq.2.2.1 (by omega) fun p hp => by have := hX p hp; omega]
    unfold fw
    rw [hm1.word hwf (r := 0) (sz := 92032) (by rw [hrg]; rfl) rfl (o := 136) (by decide), h136]
    exact hR.rax
  refine ⟨hpc2, bk_keep hpre hB hf2 (fun p hp => hp.elim (limF_bw g1 (by decide) (by decide) (by decide)
    (by decide) p) (hXb p)) (rsp_back hsp1 hsp2) (by rw [hcs2 .r12 rfl]; reg_auto [hI.r12])
    (by rw [hcs2 .rbp rfl]; exact hrbp1) (hcf2.df.trans hI.fx.cf.df.symm) hk2, ?_,
    (hw 64 (by omega)).trans hR.w64, (hw 72 (by omega)).trans hR.w72, hW136,
    fun t' ht' x hx => (hw _ (by omega)).trans (hR.rows t' ht' x hx), fun w hw' => ?_⟩
  · rw [hcs2 .r13 rfl, reg_of hm1 h13, show (Sym.load 2 8 8).eval E = E.load 2 8 8 from rfl,
      load_eq rfl hmC (by decide), hc8]; rfl
  · have hmA : Mapped st2.data.dmem (Memset.dst st1.data) (Memset.len st1.data) := by
      rw [hdst, hlen]; mapped_auto hk2
    have hb0 : Memset.byte st1.data = 0 := by
      unfold Memset.byte reg; rw [reg_of hm1 hsi, show (Sym.lit 0).eval E = 0 from rfl]; decide
    have hz0 := hq.1
    rw [hb0] at hz0
    have h0 := word_zero_of (o := 8 * w) hz0 hmA (by rw [hlen]; omega)
    rw [hdst, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
    exact h0

end

end

end X86.Pilot.NC4BodySteps5
