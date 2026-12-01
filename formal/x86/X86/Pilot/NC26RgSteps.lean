module

public import X86.Pilot.NC26
public import X86.Pilot.NC26RgLay
public import X86.Pilot.NC26RgDefs

/-!
# `New_call_26` keeping the registry's invariant

`RS m d`: when the entry has `Alloc.RegInv`, every registry entry of `d` is the entry's. The entry and the loop's test
are walks in the stack (`rs_frame`), each task's `layers` restores the registry (`LayPostRg`). `entryRg`, `callRg`,
`backRg`: `entryStep`, `callStep`, `backStep` with `RS`; `specRg`: the contract with `NC26.PostRg`.
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_7e7516b8 X86.Pilot.NC26Walks
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Every registry entry as at the entry when the entry has `RegInv`. -/
def RS (m d : MachineData) : Prop := RegInv m.dmem → ∀ q, live d.dmem q = live m.dmem q

/-- Writes in the stack keep `RS`. -/
theorem rs_frame {m d d' : MachineData} (hpre : Pre m) (hs : RS m d)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange (K m) (stack + 272) q)) : RS m d' := by
  intro r q
  have hA : Apart base size (K m) (stack + 272) := (hpre.kG.mono (by omega) (Nat.le_refl _)).symm
  rw [live_congr fun i hi => hf _ fun hin => not_inRange_of_apart hA base_nw (hpre.kNw.mono (by omega)) hi hin]
  exact hs r q

/-- **The entry**, with `RS`. -/
theorem entryRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (Hd k m (sOf m) st ∨ Ret m st) ∧ RS m st.data) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hwf := ee_wf hpre
  have hm : Match (EE m m) SE m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (b80 m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have es : (m.regs.get64 .rsi).toNat = sOf m := rfl
  have ee : (m.regs.get64 .rdx).toNat = eOf m := rfl
  have ld : ∀ o, o + 8 ≤ 48 → (EE m m).load 1 o 8 = word m.dmem (envOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.env.map ho
  ok_split wE_ok with s0cs s0sp s0ww s0r e1ax e1bx e1bp e1sp e18 e113 e115 m8 m16 m24 m32 m40 m48 m56 m64 m72
    e1ww e1r
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ⟨.inr ?_, ?_⟩,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ⟨.inl ?_, ?_⟩, trivial⟩
  · have hle : eOf m ≤ sOf m := (rng hc.1).mp rfl
    have hk := hm'.kept hwf
    have hfr := fr_entry hpre hm' (by decide) s0ww
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (by rw [b80]) hpc', exit_rsp hm' rfl s0sp (b88 m),
      fun i h1 h2 => absurd h2 (by omega), hfr.mono fun _ h => .inr (.inl h),
      rk_frame hpre (fun _ _ => rfl) hfr, hm'.calleeSaved s0cs, hk, hm'.df⟩
  · exact rs_frame hpre (fun _ _ => rfl) (fr_entry hpre hm' (by decide) s0ww)
  · have hlt : sOf m < eOf m := Nat.lt_of_not_le fun h => absurd ((rng hc.1).mpr h) (by decide)
    have hc0 := cs_pos hpre
    have hfu := hpre.full
    have hcs : cs m * sOf m + cs m ≤ tot m := by
      have := Nat.mul_le_mul_left (cs m) (show sOf m + 1 ≤ eOf m from hlt)
      rw [Nat.mul_succ] at this
      omega
    simp only [Stop.Ok] at hpc'
    have hk := hm'.kept hwf
    have hfr := fr_entry hpre hm' (by decide) e1ww
    have hw32 : word m.dmem (envOf m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (cs m) := word_ofNat _ _
    have hw40 : word m.dmem (envOf m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (tot m) := word_ofNat _ _
    have hcl : cs m < 2 ^ 64 := BitVec.isLt _
    have htl : tot m < 2 ^ 64 := BitVec.isLt _
    have hsl : sOf m < 2 ^ 64 := BitVec.isLt _
    have p64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
    have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 (cs m)) (m.regs.get64 .rsi) =
        BitVec.ofNat 64 (cs m * sOf m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [es, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt (by omega_only [hcs, htl])]
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ e1ax).trans ?_,
      (hm'.regs .rbx _ e1bx).trans ((ld 32 (by decide)).trans hw32), (hm'.regs .r8 _ e18).trans ?_,
      (hm'.regs .rbp _ e1bp).trans (ld 8 (by decide)), (hm'.regs .r13 _ e113).trans ?_,
      (hm'.regs .r15 _ e115).trans ?_, (hm'.regs .rsp _ e1sp).trans (eval_ptr rfl 8), ?_, ?_, ?_,
      cf_entry hpre hm' e1r m32 m40 m48 m56 m64 m72 e1ww, fun i h1 h2 => absurd h2 (by omega),
      hfr.mono fun _ h => .inr (.inl h), rk_frame hpre (fun _ _ => rfl) hfr⟩
    · show m.regs.get64 .rsi = _
      rw [← es, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show BinOp.apply .sub .W64 ((EE m m).load 1 40 8)
        (BinOp.apply .mul .W64 ((EE m m).load 1 32 8) (m.regs.get64 .rsi)) = _
      rw [ld 40 (by decide), ld 32 (by decide), hw40, hw32, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have e1 : (BitVec.ofNat 64 (cs m * sOf m)).toNat = cs m * sOf m := lt64 (by omega_only [hcs, htl])
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e1, lt64 htl]; omega), e1, lt64 htl,
        lt64 (n := tot m - cs m * sOf m) (by omega_only [htl])]
    · show BinOp.apply .shl .W64 ((EE m m).load 1 32 8) (BitVec.ofNat 64 4) = _
      rw [ld 32 (by decide), hw32]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      rw [Nat.mod_eq_of_lt hcl]
      omega
    · show BinOp.apply .add .W64 ((EE m m).load 1 24 8) (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((EE m m).load 1 32 8) (m.regs.get64 .rsi)) (BitVec.ofNat 64 4)) = _
      rw [ld 24 (by decide), ld 32 (by decide), hw32, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      rw [Nat.mod_eq_of_lt (show cs m * sOf m < 2 ^ 64 by omega_only [hcs, htl]), Nat.mul_comm]
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 8) (by decide), m8]
      show (EE m m).load 1 0 8 = _
      rw [ld 0 (by decide), BitVec.add_zero]
      rfl
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 16) (by decide), m16]
      show (EE m m).load 1 16 8 = _
      rw [ld 16 (by decide)]
      rfl
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 24) (by decide), m24]
      rfl
  · exact rs_frame hpre (fun _ _ => rfl) (fr_entry hpre hm' (by decide) e1ww)

/-- **A task**, with `RS`. -/
theorem callRg {k : Nat} (hp : Placed code k) (hly : Spec (Labels.label layL) Lay.Pre LayPostRg)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : Hd k m t st) (hrs : RS m st.data) :
    Eventually (stepX) (fun st' => AtB k m t st' ∧ RS m st'.data) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hH.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have hte : t ≤ eOf m := Nat.le_of_lt hH.lt
  have hc0 := cs_pos hpre
  have hcs : cs m * t + cs m ≤ tot m := by
    have := Nat.mul_le_mul_left (cs m) (show t + 1 ≤ eOf m from hH.lt)
    have := hpre.full
    rw [Nat.mul_succ] at *
    omega
  have htl : tot m < 2 ^ 64 := BitVec.isLt _
  have hel : eOf m < 2 ^ 64 := BitVec.isLt _
  have hnrl : nr m < 2 ^ 64 := BitVec.isLt _
  have hcl : cs m < 2 ^ 64 := BitVec.isLt _
  have hwf := eh_wf hpre hk k
  let E := EH m st.data k
  have nm := hpre.nrA.map.of_kept hk
  have lm := hpre.lay.map.of_kept hk
  have hl1 : E.load 1 0 8 = BitVec.ofNat 64 (nr m) := by
    rw [load_eq (r := 1) rfl nm (by decide), BitVec.add_zero, ap_word0 hpre hpre.nrA hte hH.fr (by omega)]
    exact word_ofNat _ _
  have hl2 : E.load 2 0 8 = word m.dmem (layP m) := by
    rw [load_eq (r := 2) rfl lm (by decide), BitVec.add_zero, ap_word0 hpre hpre.lay hte hH.fr (by omega)]
  have h0 : Match E (init [88, 8, 8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      trivial
  have hm : Match E SH st.data := by
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 16 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hH.w16, Env.base_eq (b := nrP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show reg st.data .rbp = _
      rw [hH.rbp, Env.base_eq (b := layP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  ok_split wH_ok with h0sp d1dx d1si d1sp d1mem
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 0 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
      true := hc.1
    rw [andZ, eqN, hl1, lt64 hnrl] at h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at h
    exact absurd h (Nat.pos_iff_ne_zero.mp hpre.nr0)
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hsi1 : d1.regs.get64 .rsi = BitVec.ofNat 64 (nr m) := (hm1.regs .rsi _ d1si).trans hl1
  obtain ⟨S1', hS1'⟩ := Option.isSome_iff_exists.mp wH_d
  have hdp1 : (divD .W64 .rsi :: code.drop 39).IsInfixAt Host.prog (k + 38) :=
    List.IsInfixAt.trans (show (divD .W64 .rsi :: code.drop 39).IsInfixAt code 38 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp1 hwf hm1 hS1' ?_ ?_) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => ?_
  · rw [hm1.getR d1dx]; rfl
  · rw [get_low, hsi1, low_W64, lt64 hnrl]; exact Nat.pos_iff_ne_zero.mp hpre.nr0
  have hst1 : SD = S1' := by
    show (divState .W64 .rsi (leafState (run code jumps cuts 26 SH) 1 SH)).getD SH = S1'
    rw [lH1, hS1']; rfl
  have hm2' : Match E SD d2 := by rw [hst1]; exact hm2
  ok_split wD_ok with k3 dx3 si3 di3 cx3 sp3 r83 r123 r143 ra3 w83 w163 w243 ww3 rg3
  refine walk_then hp wD hwf (by walk_ret) hpc2 hm2' ⟨fun st1 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  -- The call.
  have hfw : SameOutside st.data.dmem st1.data.dmem (fun q => (B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 8) :=
    (frR hm3 hwf ww3 (r := 0) rfl rfl).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      exact ⟨by omega, by omega⟩
  have hfK : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (K m) (stack + 272) q) :=
    hfw.mono fun q h => by
      rw [inRange_iff (by omega_only [g0, g2, g3])]
      omega_only [h, g0, g1, g2]
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm3.kept hwf)
  have hsp1 : rspOf st1.data = B m := (reg_of hm3 sp3).trans ((eval_ptr (sz := 88) rfl 0).trans (BitVec.add_zero _))
  have hfd : SameOutside m.dmem st1.data.dmem (Wr m t) := (hH.fr.trans hfK).mono fun q h => h.elim id (.inr ∘ .inl)
  have hrax : E.regs .rax = BitVec.ofNat 64 t := hH.rax
  have hA : Args m t st1.data := by
    refine ⟨hH.lo, hH.lt, (reg_of hm3 di3).trans ((load_eq (r := 0) rfl fm (by decide)).trans hH.w8),
      (reg_of hm3 si3).trans hH.r15, (reg_of hm3 dx3).trans ?_, (reg_of hm3 cx3).trans hl2, (reg_of hm3 r83).trans ?_,
      hsp1, hm3.df.trans (hH.cf.df.trans hpre.df), hk1, hfd⟩
    · exact minS_eval hH.rbx hH.r8 hcl (by omega_only [htl]) (by omega)
    · show BinOp.apply .udiv .W64 (E.regs .rax) (E.load 1 0 8) = _
      rw [hrax, hl1]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, lt64 (by omega_only [hH.lt, hel]), lt64 hnrl]
      exact (lt64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega_only [hH.lt, hel]))).symm
  have hcf1 : CallFrame m (B m) (ws m) st1.data := CallFrame.walk1 hH.cf hm3 hwf ww3 (r := 0) rfl rfl rfl
  have hrk1 : RegKept m st1.data := rk_frame hpre hH.rk hfK
  have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval E :=
    fun o ho => hm3.word hwf (r := 0) (sz' := 88) (by rw [rg3]; rfl) rfl ho
  have hB : ∀ o, o < 88 → (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, ho])
  refine CallFrame.step hcf1 hpc3 hly (layPre hpre hA) (X := fun q => Lay.InRuns st1.data q ∨ Lay.Fr st1.data q)
    (fun _ hq => ⟨hq.1.1.2.2.1, hq.1.1.2.2.2⟩) (fun q hq j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨?_, ?_⟩
  · have ho : 32 ≤ q.1 ∧ q.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    have e := hB (q.1 + j) (by omega)
    exact frNot hpre hA (by omega) (by omega) hx
  obtain ⟨⟨⟨hruns, -, hfr2, -⟩, hrk2⟩, -⟩ := hq
  have hW2 : ∀ o, o + 8 ≤ 88 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st1.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => hfr2.word fun j hj h => by
      rw [← add_ofNat_add] at h
      have e := hB (o + j) (by omega)
      exact frNot hpre hA (by omega) (by omega) h
  have hn1 := hA.nOf
  have hl0 : ∀ o, o + 8 ≤ 88 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fm ho
  have hL1 := hA.LOf hpre
  refine ⟨hpc2, hH.lo, hH.lt, (hcs2 .rbx rfl).trans ((reg_all hm3 k3 (q := .rbx) (by simp)).trans hH.rbx), ?_,
    (hcs2 .rbp rfl).trans ((reg_all hm3 k3 (q := .rbp) (by simp)).trans hH.rbp),
    (hcs2 .r13 rfl).trans ((reg_all hm3 k3 (q := .r13) (by simp)).trans hH.r13), ?_,
    (hcs2 .r15 rfl).trans ((reg_all hm3 k3 (q := .r15) (by simp)).trans hH.r15),
    rsp_back (o := 0) (hsp1.trans (BitVec.add_zero _).symm) hsp2,
    (hW2 8 (by decide)).trans ((hW1 8 (by decide)).trans (by rw [w83]; exact (hl0 8 (by decide)).trans hH.w8)),
    (hW2 16 (by decide)).trans ((hW1 16 (by decide)).trans (by rw [w163]; exact (hl0 16 (by decide)).trans hH.w16)),
    (hW2 24 (by decide)).trans ((hW1 24 (by decide)).trans (by rw [w243]; exact (hl0 24 (by decide)).trans hH.w24)),
    hcf2, ?_, (hfd.trans hfr2).mono fun q h => ?_, fun q hq => (hrk2 q (hk1 q hq)).trans (hrk1 q hq)⟩
  · refine (hcs2 .r12 rfl).trans ((reg_of hm3 r123).trans ?_)
    show UnOp.apply .neg .W64 (BinOp.apply .sub .W64 (E.regs .rbx) (E.regs .r8)) = _
    rw [show E.regs .rbx = _ from hH.rbx, show E.regs .r8 = _ from hH.r8]
    simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    have e1 : cs m * (t + 1) = cs m * t + cs m := Nat.mul_succ _ _
    rw [BitVec.toNat_neg, BitVec.toNat_sub, lt64 hcl, lt64 (n := tot m - cs m * t) (by omega_only [htl]),
      lt64 (n := tot m - cs m * (t + 1)) (by omega_only [htl])]
    simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
    omega_only [e1, hcs, htl, hcl]
  · refine (hcs2 .r14 rfl).trans ((reg_of hm3 r143).trans ?_)
    show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 1) = _
    rw [hrax, addN]
  · -- The runs: the earlier tasks' kept, task `t`'s from `layers`.
    intro t' h1 h2 j hj w hw
    rcases Nat.lt_or_ge t' t with hlt | hge
    · have hk' : cs m * t' + j < cs m * t := by
        have := Nat.mul_le_mul_left (cs m) (show t' + 1 ≤ t from hlt)
        rw [Nat.mul_succ] at this
        omega
      have hk1' : cs m * sOf m ≤ cs m * t' + j := Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
      have hk2' : cs m * t' + j < cs m * eOf m := Nat.lt_of_lt_of_le hk' (cs_mono hte)
      have r := hpre.runs _ hk1' hk2'
      have hl : rl m (cs m * t' + j) = rl m (cs m * t') := hpre.lenEq t' h1 (by omega) j hj
      have rN := r.nw
      unfold NoWrap at rN
      have eA : ∀ i < 8, (rp m (cs m * t' + j) + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) =
          rp m (cs m * t' + j) + BitVec.ofNat 64 (8 * w + i) := fun i _ => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hfr2.word fun i hi h => ?_, hfw.word fun i hi h => ?_]
      · exact hH.done t' h1 hlt j hj w hw
      · rw [eA i hi] at h
        have e2 : (rp m (cs m * t' + j) + BitVec.ofNat 64 (8 * w + i)).toNat =
            (rp m (cs m * t' + j)).toNat + (8 * w + i) := toNat_add_ofNat _ _ (by omega_only [rN, hw, hl, hi])
        have rk := r.ks
        unfold Apart at rk
        rw [e2] at h
        omega_only [h, rk, g0, g1, g2, hw, hi, hl]
      · rw [eA i hi] at h
        rcases h with ⟨jj, hjj, hin⟩ | hG | hW | hn
        · rw [hn1] at hjj
          obtain ⟨k1, k2⟩ := hA.kIn hjj
          rw [hA.rpD hpre hjj, ← hA.len hpre hjj] at hin
          exact not_inRange_of_apart (hpre.disj _ _ hk1' hk2' k1 k2 (by omega)) r.nw (hpre.runs _ k1 k2).nw
            (by omega) hin
        · exact not_inRange_of_apart r.g r.nw base_nw (by omega) hG
        · rw [show Lay.W st1.data = K m from hA.wK hpre] at hW
          exact not_inRange_of_apart (r.ks.mono (Nat.le_refl _) (by omega)) r.nw (hpre.kNw.mono (by omega))
            (by omega) hW
        · have := (r.map.of_kept hk1) _ (show 8 * w + i < 8 * rl m (cs m * t' + j) by omega)
          rw [hn] at this
          exact absurd this (by decide)
    · have he : t' = t := by omega
      subst he
      have := hruns j (by rw [hn1]; exact hj) w (by rw [hL1]; exact hw)
      rwa [hA.rpD hpre hj, out_eq hpre hA hj hw] at this
  · rcases h with h | h | h | h | h
    · exact wr_mono (Nat.le_succ t) h
    · rcases h with ⟨jj, hjj, hin⟩
      rw [hn1] at hjj
      obtain ⟨k1, k2⟩ := hA.kIn hjj
      rw [hA.rpD hpre hjj, hL1, ← hpre.lenEq t hH.lo hH.lt jj hjj] at hin
      refine .inl ⟨cs m * t + jj, k1, ?_, hin⟩
      rw [Nat.mul_succ]
      omega
    · exact .inr (.inr (.inl h))
    · rw [show Lay.W st1.data = K m from hA.wK hpre] at h
      exact .inr (.inl (h.mono (by omega)))
    · refine .inr (.inr (.inr ?_))
      cases hq : m.dmem.get? q with
      | none => rfl
      | some v =>
        have := hk1 q (by rw [hq]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  · intro r q
    have hs1 : ∀ q, live st1.data.dmem q = live m.dmem q := fun q => (rs_frame hpre hrs hfK r q)
    exact (hq.2 (Reg0Alloc.regInv_same r hs1 hk1) q).trans (hs1 q)

/-- **The loop's test**, with `RS`. -/
theorem backRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hB : AtB k m t st) (hrs : RS m st.data) :
    Eventually (stepX) (fun st' => (Hd k m (t + 1) st' ∨ Ret m st') ∧ RS m st'.data) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hB.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 88)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hel : eOf m < 2 ^ 64 := BitVec.isLt _
  have hte : t + 1 ≤ eOf m := hB.lt
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 (eOf m) :=
    (load_eq (r := 0) rfl fm (by decide)).trans (hB.w24.trans (by rw [eOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]))
  have hcond : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.load 0 24 8) (.reg .r14))).eval E = b →
      (b = true ↔ t + 1 ≠ eOf m) := by
    intro b hb
    have h : (!CmpOp.apply .eq .W64 (E.load 0 24 8) (E.regs .r14)) = b := hb
    rw [hl24, show E.regs .r14 = _ from hB.r14, eqN, lt64 hel, lt64 (by omega_only [hte, hel])] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  ok_split wB_ok with k0 ax0 sp0 r80 r150 m0 p1 sp1 m1
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ⟨.inl ?_, ?_⟩,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ⟨.inr ?_, ?_⟩, trivial⟩
  · have hlt : t + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m0
    simp only [Stop.Ok] at hpc'
    refine ⟨hpc', by have := hB.lo; omega, hlt, (reg_of hm' ax0).trans hB.r14,
      (reg_all hm' k0 (q := .rbx) (by simp)).trans hB.rbx, (reg_of hm' r80).trans hB.r12,
      (reg_all hm' k0 (q := .rbp) (by simp)).trans hB.rbp, (reg_all hm' k0 (q := .r13) (by simp)).trans hB.r13,
      (reg_of hm' r150).trans ?_, (reg_of hm' sp0).trans (eval_ptr (sz := 88) rfl 8),
      by rw [hd]; exact hB.w8, by rw [hd]; exact hB.w16, by rw [hd]; exact hB.w24,
      ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hk⟩,
      by rw [hd]; exact hB.done, by rw [hd]; exact hB.fr, fun q hq => by
        rw [show live st'.data.dmem = live st.data.dmem by rw [hd]]; exact hB.rk q hq⟩
    show BinOp.apply .add .W64 (E.regs .r13) (E.regs .r15) = _
    rw [show E.regs .r13 = _ from hB.r13, show E.regs .r15 = _ from hB.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    rw [Nat.mul_succ]
    omega
  · exact fun r q => by rw [Match.dmem_eq hm' hwf m0]; exact hrs r q
  · have heq : t + 1 = eOf m := by
      have := hcond _ hc.1
      exact Decidable.byContradiction fun hne => absurd (this.mpr hne) (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m1
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (hB.cf.words (80, word m.dmem (rspOf m)) (by simp [ws]))
      hpc', exit_rsp hm' rfl sp1 (b88 m), ?_, ?_, fun q hq => ?_, exit_saved hm' rfl fm p1 (pops_words hB.cf)
        fun q hq hn => (pops_all q hq hn).elim, by rw [hd]; exact hk, hm'.df.trans hB.cf.df⟩
    · rw [hd, ← heq]; exact hB.done
    · rw [hd, ← heq]; exact hB.fr
    · rw [show live st'.data.dmem = live st.data.dmem by rw [hd]]; exact hB.rk q hq
  · exact fun r q => by rw [Match.dmem_eq hm' hwf m1]; exact hrs r q

/-- **The contract keeping `RegInv`**: placed anywhere, given `layers`' restoring the registry. -/
theorem specRg {k : Nat} (hp : Placed code k) (hly : Spec (Labels.label layL) Lay.Pre LayPostRg) :
    Spec (Host.addrOf k) Pre PostRg := by
  intro m hpre
  have fin : ∀ st, Ret m st → RS m st.data → PostRg m st.data := fun st hR hs =>
    ⟨hR.2.2, fun r => Reg0Alloc.regInv_same r (hs r) hR.2.2.2.2.2.2.1⟩
  refine Eventually.bind (entryRg hp hpre) fun st ⟨h, hs⟩ => ?_
  rcases h with hH | hr
  · refine Eventually.mono (Sym.loop (Q := fun st => Ret m st ∧ RS m st.data)
      (fun n st => ∃ t, n = eOf m - t ∧ Hd k m t st ∧ RS m st.data)
      (fun _ st ⟨t, hn, hH, hs⟩ => Eventually.bind (callRg hp hly hpre st hH hs) fun st' ⟨hB, hs'⟩ =>
        Eventually.mono (backRg hp hpre st' hB hs') fun _ ⟨h, hs''⟩ => h.elim
          (fun hH' => .inr ⟨eOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH', hs''⟩) fun h => .inl ⟨h, hs''⟩)
      ⟨sOf m, rfl, hH, hs⟩) fun st ⟨hR, hs⟩ => ⟨hR.1, hR.2.1, fin st hR hs⟩
  · exact .done _ ⟨hr.1, hr.2.1, fin st hr hs⟩

end

end

end X86.Pilot.NC26
