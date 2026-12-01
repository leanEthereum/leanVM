module

public import X86.Pilot.LiftSteps2
public import X86.Sym.Div
import all X86.Pilot.LiftWalks
public meta import X86.Code.F.New_call_95ffed1d
public meta import X86.Sym

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a run's start

From a run's head (`AtD`, directive 228): `wD1` to the `DIV` by `|eq_lo|` (`div_ok`, the divisor nonzero by
`Pre.loNZ`), then `wD2` from the quotient and remainder in an environment holding `eq_hi[q]`: `e_hi`, `&eq_lo[lo]`
and the run's length `min(bl - lo, len - done)` (`r13S_eval`). The traps (`q` past `eq_hi`, the sums' bounds) and the
empty run's exits are refuted, since a run is never empty (`run_pos`). Also what a step keeps of `RF` and `JW`.
-/

namespace X86.Pilot.LiftSteps2b

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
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

theorem wD1_some : (divState .W64 .r9 wD1.S0).isSome = true := by decide +kernel

section
variable [XHostV]

omit [XHostV] in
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

omit [XHostV] in
theorem jw_keep {m : MachineData} {h i done j : Nat} {st st' : MachineState} (hJ : JW m h i done j st)
    (hk : ∀ o ∈ jwW, fwd m st'.data.dmem o = fwd m st.data.dmem o)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) : JW m h i done j st' :=
  ⟨hJ.dl, hJ.jl, hbx.trans hJ.rbx, h13.trans hJ.r13, h14.trans hJ.r14, (hk 64 (by simp [jwW])).trans hJ.w64,
    (hk 192 (by simp [jwW])).trans hJ.w192, (hk 288 (by simp [jwW])).trans hJ.w288,
    (hk 320 (by simp [jwW])).trans hJ.w320⟩

omit [XHostV] in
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

end

end

end X86.Pilot.LiftSteps2b
