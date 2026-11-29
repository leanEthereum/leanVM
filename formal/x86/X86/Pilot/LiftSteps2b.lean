module

public import X86.Pilot.LiftSteps2
public import X86.Sym.Div
import all X86.Pilot.LiftWalks
public meta import X86.Code.F.New_call_31
public meta import X86.Sym

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a run's start

From a run's head (`AtD`, directive 228): `wD1` to the `DIV` by `|eq_lo|` (`div_ok`, the divisor nonzero by
`Pre.loNZ`), then `wD2` from the quotient and remainder in an environment holding `eq_hi[q]`: `e_hi`, `&eq_lo[lo]`
and the run's length `min(bl - lo, len - done)` (`r13S_eval`). The traps (`q` past `eq_hi`, the sums' bounds) and the
empty run's exits are refuted, since a run is never empty (`run_pos`). Also what a step keeps of `RF` and `JW`.
-/

namespace X86.Pilot.LiftSteps2b

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2

@[expose] public section

theorem udivN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem umodN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .umod .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem addCN {a b : Nat} (h : a + b < 2 ^ 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [CmpOp.apply, low_W64, BitVec.unsigned]
  rw [bne_eq_false_iff_eq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
  omega

/-- `x > y` refuted from `x <= y` as numbers. -/
theorem gtF [Labels] {E : Env} {x y : Sym} {a b : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a ≤ b) :
    (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E = false := by
  simp only [SBool.eval, hx, hy, ultN ha hb, eqN ha hb]
  rcases Nat.lt_or_eq_of_le hab with h | h
  · simp [h]
  · simp [h]

/-- A walk keeps the frame words `L` its ranges miss. -/
theorem walk_keepL [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hR : R[0]? = some (G m, 2816)) {L : List Nat}
    (hl : L.all (fun o => avOk lim o (o + 8) && decide (o + 8 ≤ 2816)) = true) :
    ∀ o ∈ L, fwd m st'.data.dmem o = fwd m d.dmem o := fun o ho => by
  have h := List.all_eq_true.mp hl o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact walk_avoid hm hwf hw hR h.1 (Nat.le_refl _) (Nat.le_refl _) h.2

/-- The frame words of `RF`. -/
def rfW : List Nat := [40, 56, 80, 88, 112, 120, 144, 152, 160, 168, 176, 184, 224, 256]

/-- The frame words of `JW`. -/
def jwW : List Nat := [64, 192, 288, 320]

theorem wD1_ds : (divState .W64 .r9 wD1.S0).map (fun S => S.reg .rax ==
    some (.bin .udiv .W64 (.bin .add .W64 (.reg .rax) (.load 0 56 8)) (.reg .r9)) &&
    S.reg .rdx == some (.bin .umod .W64 (.bin .add .W64 (.reg .rax) (.load 0 56 8)) (.reg .r9)) &&
    S.reg .r14 == some (.reg .rax) && S.reg .rsp == some (.ptr 0 32) &&
    kp S [.rbx, .rbp, .r8, .r9, .r12, .r13, .r15] && S.mem == []) = some true := by decide +kernel

theorem wD1_some : (divState .W64 .r9 wD1.S0).isSome = true := by decide +kernel

section
variable [Host]

omit [Host] in
theorem rf_keep {m : MachineData} {h i : Nat} {st st' : MachineState} (hR : RF m h i st)
    (hk : ∀ o ∈ rfW, fwd m st'.data.dmem o = fwd m st.data.dmem o)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : RF m h i st' :=
  ⟨hR.lt, hR.ne, (hk 56 (by simp [rfW])).trans hR.w56, (hk 88 (by simp [rfW])).trans hR.w88,
    (hk 144 (by simp [rfW])).trans hR.w144, (hk 152 (by simp [rfW])).trans hR.w152,
    (hk 160 (by simp [rfW])).trans hR.w160, (hk 168 (by simp [rfW])).trans hR.w168,
    (hk 176 (by simp [rfW])).trans hR.w176, (hk 184 (by simp [rfW])).trans hR.w184,
    (hk 224 (by simp [rfW])).trans hR.w224, (hk 256 (by simp [rfW])).trans hR.w256, h12.trans hR.r12,
    ⟨(hk 40 (by simp [rfW])).trans hR.rw.w40, (hk 80 (by simp [rfW])).trans hR.rw.w80,
      (hk 112 (by simp [rfW])).trans hR.rw.w112, (hk 120 (by simp [rfW])).trans hR.rw.w120⟩⟩

omit [Host] in
theorem jw_keep {m : MachineData} {h i done j : Nat} {st st' : MachineState} (hJ : JW m h i done j st)
    (hk : ∀ o ∈ jwW, fwd m st'.data.dmem o = fwd m st.data.dmem o)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) : JW m h i done j st' :=
  ⟨hJ.dl, hJ.jl, hbx.trans hJ.rbx, h13.trans hJ.r13, h14.trans hJ.r14, (hk 64 (by simp [jwW])).trans hJ.w64,
    (hk 192 (by simp [jwW])).trans hJ.w192, (hk 288 (by simp [jwW])).trans hJ.w288,
    (hk 320 (by simp [jwW])).trans hJ.w320⟩

omit [Host] in
/-- A run is never empty. -/
theorem run_pos {m : MachineData} {h i done : Nat} (hz : eqLoN m i ≠ 0) (hd : done < lenN m h i) :
    0 < runN m h i done := by
  unfold runN
  have := Nat.mod_lt (startN m h i + done) (Nat.pos_of_ne_zero hz)
  omega

/-- The part's indices are below `2 ^ 64`. -/
theorem sv_lt {m : MachineData} (hpre : Pre m) {h i done : Nat} {st : MachineState} (hi : i < ringsN m)
    (hR : RF m h i st) (hd : done < lenN m h i) : startN m h i + done < 2 ^ 64 := by
  have := start_len hR.ne
  have := hpre.rEnd i hi
  omega

/-! ## The run's start -/

/-- The run's tests: `q` past `eq_hi`, `done + run` carries, `done + run > len`, `lo + run > bl`, an empty run. -/
def cQ : SBool := .not (.cmp .ult .W64 (.reg .rax) (.load 0 184 8))
def cC : SBool := .cmp .addC .W64 (.reg .r14) r13S
def cL : SBool := .and (.not (.cmp .ult .W64 dnS (.reg .r8))) (.not (.cmp .eq .W64 dnS (.reg .r8)))
def cB : SBool := .and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdx) r13S) (.reg .r9)))
  (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) r13S) (.reg .r9)))
def cR0 : SBool := .cmp .eq .W64 (.bin .and .W64 r13S r13S) (.lit 0)

/-- The environment after the `DIV`: the frame, `eq_hi[q]`. -/
theorem envD2 {m : MachineData} (hpre : Pre m) {i q : Nat} (hi : i < ringsN m) (hq : q < eqHiN m i) {d : MachineData}
    (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = G m + BitVec.ofNat 64 32) (h144 : fwd m d.dmem 144 = eqHiP m i)
    (hax : d.regs.get64 .rax = BitVec.ofNat 64 q) :
    (Env.ofMachine d [(G m, 2816), (eqHiP m i + BitVec.ofNat 64 (16 * q), 16)] (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine d [(G m, 2816), (eqHiP m i + BitVec.ofNat 64 (16 * q), 16)] (fun _ => 0) 0) SD2 d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hmem : (eqHiP m i, 16 * eqHiN m i) ∈ varObjs m := vRing hi (by simp)
  have hO := hpre.var _ hmem
  have hT : Apart (eqHiP m i) (16 * eqHiN m i) (T m) 2920 := vSep hpre hmem (by simp [fixedObjs])
  have o1 : 16 * q + 16 ≤ 16 * eqHiN m i := by omega
  have m1 := part_ok hO.1 hO.2 hk (b := eqHiP m i + BitVec.ofNat 64 (16 * q)) (n := 16)
    (by rw [part_nat hO.2 o1 (by decide)]; omega) (by rw [part_nat hO.2 o1 (by decide)]; omega)
  have a1 := Apart.part (g_apart hpre hT) (mapG0 hpre hk).2 hO.2 o1 (by decide) (by decide)
  refine ⟨Env.wf_of ⟨mapG0 hpre hk, m1, trivial⟩ (by simp [a1]), ?_⟩
  have h0 : Match (Env.ofMachine d [(G m, 2816), (eqHiP m i + BitVec.ofNat 64 (16 * q), 16)] (fun _ => 0) 0)
      (init [2816, 16] [(.rsp, .ptr 0 32)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  show BinOp.apply .add .W64 ((Sym.load 0 144 8).eval _) (BinOp.apply .shl .W64 (d.regs.get64 .rax)
    (BitVec.ofNat 64 4)) = _
  rw [ldG rfl (mapG0 hpre hk).1 (by decide), h144, hax, shl4N,
    Env.base_eq (b := eqHiP m i + BitVec.ofNat 64 (16 * q)) (n := 16) rfl, ofInt0]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **A run's start**: the `DIV`, `e_hi`, `&eq_lo[lo]`, the run's length; its element 0. -/
theorem dStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done : Nat} (st : MachineState)
    (hD : AtD k m h i done st) : Eventually (step1 Host.exe) (AtJ k m h i done 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hD.base
  have hb := hD.blk
  have hk := hB.cf.kept
  have hrf := hD.rf
  have hi := hrf.lt
  have hdl := hD.dl
  have hz := hpre.loNZ i hi
  have hsv : startN m h i + done < 2 ^ 64 := sv_lt hpre hi hrf hdl
  have hsl := start_len hrf.ne
  have hq := q_lt (hpre.lenB i hi) hrf.ne hdl
  have hrun := run_pos hz hdl
  have hbl : eqLoN m i < 2 ^ 64 := (rgW m i 16).isLt
  have hrE := hpre.rEnd i hi
  have hlen : lenN m h i < 2 ^ 64 := by omega
  have hmod := Nat.mod_lt (startN m h i + done) (Nat.pos_of_ne_zero hz)
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  ok_split wD1_0 with s0sp s0ax s0dx s014 s0kp s0mem s0rg
  refine walk_then hp wD1 hwf (by walk_ret) hD.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wD1_some
  have hds := wD1_ds
  rw [hS'] at hds
  simp only [Option.map_some, Option.some.injEq] at hds
  ok_split hds with d_ax d_dx d_14 d_sp d_kp d_mem
  have hdp : (divD .W64 .r9 :: b31.drop 6).IsInfixAt Host.prog (k + 233) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .r9 :: b31.drop 6).IsInfixAt b31 5 from ⟨[], rfl⟩)
      b31_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  have h9 : d1.regs.get64 .r9 = rgW m i 16 := (kp_reg hm1 s0kp .r9 (by simp)).trans hD.r9
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [hm1.getR (show wD1.S0.getR (.low .rdx .W64) = some (.lit 0) from s0dx)]
    rfl
  · rw [get_low, low_W64, h9]
    exact hz
  -- The machine after the `DIV`.
  have hd2 : st2.data.dmem = st.data.dmem := Match.dmem_eq hm2 hwf d_mem
  have hsum : BinOp.apply .add .W64 (st.data.regs.get64 .rax) ((Sym.load 0 56 8).eval E) =
      BitVec.ofNat 64 (startN m h i + done) := by
    rw [hD.rax, hL0 56 (by decide), hrf.w56, addN, Nat.add_comm]
  have hr9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (eqLoN m i) := hD.r9.trans (toN _)
  have r2ax : st2.data.regs.get64 .rax = BitVec.ofNat 64 ((startN m h i + done) / eqLoN m i) := by
    rw [hm2.regs .rax _ d_ax]
    show BinOp.apply .udiv .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) ((Sym.load 0 56 8).eval E))
      (st.data.regs.get64 .r9) = _
    rw [hsum, hr9, udivN hsv hbl]
  have r2dx : st2.data.regs.get64 .rdx = BitVec.ofNat 64 ((startN m h i + done) % eqLoN m i) := by
    rw [hm2.regs .rdx _ d_dx]
    show BinOp.apply .umod .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) ((Sym.load 0 56 8).eval E))
      (st.data.regs.get64 .r9) = _
    rw [hsum, hr9, umodN hsv hbl]
  have r2_14 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 done := (hm2.regs .r14 _ d_14).trans hD.rax
  have r2_9 : st2.data.regs.get64 .r9 = BitVec.ofNat 64 (eqLoN m i) := (kp_reg hm2 d_kp .r9 (by simp)).trans hr9
  have r2_8 : st2.data.regs.get64 .r8 = BitVec.ofNat 64 (lenN m h i) :=
    (kp_reg hm2 d_kp .r8 (by simp)).trans hD.r8
  have r2sp : rspOf st2.data = G m + BitVec.ofNat 64 32 := (hm2.regs .rsp _ d_sp).trans (eval_ptr rfl 32)
  have hk2 : Kept m.dmem st2.data.dmem := by rw [hd2]; exact hk
  let q := (startN m h i + done) / eqLoN m i
  obtain ⟨hwf2, hm2'⟩ := envD2 hpre hi hq hk2 r2sp (by rw [fwd_dmem hd2]; exact hrf.w144) r2ax
  let E2 := Env.ofMachine st2.data [(G m, 2816), (eqHiP m i + BitVec.ofNat 64 (16 * q), 16)] (fun _ => 0) 0
  have hmG2 := (mapG0 hpre hk2).1
  have hL20 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E2 = fwd m st.data.dmem o := fun o ho =>
    (ldG rfl hmG2 ho).trans (fwd_dmem hd2 o)
  have hmem : (eqHiP m i, 16 * eqHiN m i) ∈ varObjs m := vRing hi (by simp)
  have hL21 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E2 = word m.dmem (eqHiP m i + BitVec.ofNat 64 (16 * q + o)) :=
    fun o ho => ldPart hpre (Nat.le_of_lt hb.lt) (by rw [hd2]; exact hb.frame) hk2 (r := 1) rfl
      (hpre.var _ hmem).1 (hpre.var _ hmem).2 (vSep hpre hmem (by simp [fixedObjs]))
      (vSep hpre hmem (by simp [fixedObjs])) (by omega) ho
  have e13 : r13S.eval E2 = BitVec.ofNat 64 (runN m h i done) :=
    r13S_eval r2_9 r2dx r2_8 r2_14 (Nat.le_of_lt hmod) (Nat.le_of_lt hdl) hbl hlen
  have e184 : (Sym.load 0 184 8).eval E2 = BitVec.ofNat 64 (eqHiN m i) :=
    (hL20 184 (by decide)).trans (hrf.w184.trans (toN _))
  have hrunL : runN m h i done ≤ lenN m h i - done := Nat.min_le_right _ _
  have hrunB : runN m h i done ≤ eqLoN m i - (startN m h i + done) % eqLoN m i := Nat.min_le_left _ _
  have e14 : (Sym.reg .r14).eval E2 = BitVec.ofNat 64 done := r2_14
  have eax : (Sym.reg .rax).eval E2 = BitVec.ofNat 64 q := r2ax
  have edx : (Sym.reg .rdx).eval E2 = BitVec.ofNat 64 ((startN m h i + done) % eqLoN m i) := r2dx
  have edn : dnS.eval E2 = BitVec.ofNat 64 (done + runN m h i done) := by
    show BinOp.apply .add .W64 ((Sym.reg .r14).eval E2) (r13S.eval E2) = _
    rw [e13, e14, addN]
  have fQ : cQ.eval E2 = false := by
    show (!CmpOp.apply .ult .W64 ((Sym.reg .rax).eval E2) ((Sym.load 0 184 8).eval E2)) = false
    rw [eax, e184, ultN (a := q) (b := eqHiN m i) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsv) (rgW m i 40).isLt]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact hq
  have fC : cC.eval E2 = false := by
    show CmpOp.apply .addC .W64 ((Sym.reg .r14).eval E2) (r13S.eval E2) = false
    rw [e13, e14, addCN (by omega)]
  have fL : cL.eval E2 = false := gtF edn r2_8 (by omega) hlen (by omega)
  have fB : cB.eval E2 = false := gtF (show (Sym.bin .add .W64 (.reg .rdx) r13S).eval E2 = _ by
    show BinOp.apply .add .W64 ((Sym.reg .rdx).eval E2) (r13S.eval E2) = _
    rw [e13, edx, addN]) r2_9 (by omega) hbl (by omega)
  have fR : cR0.eval E2 = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (r13S.eval E2) (r13S.eval E2)) (BitVec.ofNat 64 0) = false
    rw [e13, eqz (show runN m h i done < 2 ^ 64 by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have hpc2' : st2.pc = Host.addrOf (k + 234) := hpc2
  ok_split wD2_6 with s6sp s6bx s613 s614 s6kp s664 s6192 s6288 s6320 s6ww s6rg
  refine walk_then hp wD2 hwf2 (by walk_ret) hpc2' hm2' ⟨
    fun st' ⟨_, hc, _⟩ => absurd (fQ.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fC.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fL.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fB.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fR.symm.trans hc.2.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fR.symm.trans hc.2.2.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fR.symm.trans hc.2.2.1) (by decide),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  -- The run's element 0.
  have hf := walk_lw hm' hwf2 s6ww rfl (by decide)
  rw [hd2] at hf
  have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wD2.S6.mem 0 o 8).eval E2 :=
    fun o ho => hm'.word hwf2 (r := 0) (sz := 2816) (by rw [s6rg]; rfl) rfl ho
  have hkeep := walk_keepL hm' hwf2 s6ww rfl (L := rfW) (by decide)
  have hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (kp_reg hm' s6kp .rbp (by simp)).trans (kp_reg hm2 d_kp .rbp (by simp))
  have hdf : st'.data.df = st.data.df := hm'.df.trans hm2.df
  have hkk : Kept st.data.dmem st'.data.dmem := by rw [← hd2]; exact hm'.kept hwf2
  have e160 : (Sym.load 0 160 8).eval E2 = G m + BitVec.ofNat 64 (736 + 16 * (loN m h i - 64 * h)) :=
    (hL20 160 (by decide)).trans hrf.w160
  have e152 : (Sym.load 0 152 8).eval E2 = eqLoP m i := (hL20 152 (by decide)).trans hrf.w152
  refine ⟨hpc', ⟨hdl, hrun, hm'.regs .rbx _ s6bx, (hm'.regs .r13 _ s613).trans e13, ?_, ?_, ?_, ?_, ?_⟩,
    rf_keep hrf (fun o ho => (hkeep o ho).trans (fwd_dmem hd2 o))
      ((kp_reg hm' s6kp .r12 (by simp)).trans (kp_reg hm2 d_kp .r12 (by simp))), fun x hx w hw' => ?_,
    blk_keep hpre hb hf fun p h => lw_T hpre h,
    base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s6sp).trans (eval_ptr rfl 32)) hrbp hdf hkk⟩
  · rw [hm'.regs .r14 _ s614]
    show BinOp.apply .add .W64 ((Sym.load 0 160 8).eval E2) (BinOp.apply .shl .W64 (st2.data.regs.get64 .r14)
      (BitVec.ofNat 64 4)) = _
    rw [e160, r2_14, shl4N]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]
    congr 2
    omega
  · refine (hw 64 (by decide)).trans ?_
    rw [s664]
    exact edn
  · refine (hw 192 (by decide)).trans ?_
    rw [s6192]
    show BinOp.apply .add .W64 ((Sym.load 0 152 8).eval E2) (BinOp.apply .shl .W64 (st2.data.regs.get64 .rdx)
      (BitVec.ofNat 64 4)) = _
    rw [e152, r2dx, shl4N]
    simp only [BinOp.apply, low_W64, ext_W64]
  · exact (hw 288 (by decide)).trans (by rw [s6288]; exact hL21 8 (by decide))
  · exact (hw 320 (by decide)).trans (by rw [s6320, hL21 0 (by decide), Nat.add_zero])
  · rw [walk_out hm' hwf2 s6ww rfl (by decide) (outw_dmem hd2 hD.out) x hx w hw', Nat.add_zero]

end

end

end X86.Pilot.LiftSteps2b
