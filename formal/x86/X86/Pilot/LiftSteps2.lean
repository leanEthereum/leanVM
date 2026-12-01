module

public import X86.Pilot.LiftSteps1c
public import X86.Pilot.LiftSteps1e

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the rings' heads

Past the patterns, no ring (to the copy-out) or the first ring's head (`r0Step`: `wR0`); a ring's head (`rStep`: `wR`)
to the next ring or the copy-out when its part of the block is empty (`ringAcc_empty`), else to the first run with
`add_chunk`'s words in the frame; its traps (the length's borrow, a length of 65 or more, a part past
`|eq_lo| |eq_hi|`, `eq_lo` empty) refuted from the precondition (`ring_vals`).
-/

namespace X86.Pilot.LiftSteps2

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c
  X86.Pilot.LiftSteps1e

@[expose] public section

/-- The ring head's tests: an empty part, another ring (after `x`, the ring's address), the length's borrow, a length
of at least 65, `start + len` past `|eq_lo| |eq_hi|`, `eq_lo` empty. -/
def cEm : SBool := .not (.cmp .ult .W64 loS hiS)
def cNR (x : Sym) : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 88) x) (.load 0 112 8))
def cBw : SBool := .cmp .ult .W64 (.bin .sub .W64 hiS (.load 0 80 8)) (.bin .sub .W64 loS (.load 0 80 8))
def c65 : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 hiS (.load 0 80 8)) (.lit 65))
def sumS : Sym := .bin .add .W64 lenS startS
def prS : Sym := .bin .mul .W64 (.load 1 40 8) (.load 1 16 8)
def cSL : SBool := .and (.not (.cmp .ult .W64 sumS prS)) (.not (.cmp .eq .W64 sumS prS))
def cZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)

/-- The ring head's tests as numbers: `lo = max(a, b)`, `hi = min(a + 64, b + l)`. -/
theorem ring_vals [Labels] {E : Env} {a b l bl eh : Nat} (h80 : E.load 0 80 8 = BitVec.ofNat 64 a)
    (h72 : E.load 1 72 8 = BitVec.ofNat 64 b) (h80' : E.load 1 80 8 = BitVec.ofNat 64 l)
    (h120 : E.load 0 120 8 = BitVec.ofNat 64 (a + 64)) (h16 : E.load 1 16 8 = BitVec.ofNat 64 bl)
    (h40 : E.load 1 40 8 = BitVec.ofNat 64 eh) (ha : a + 64 < 2 ^ 64) (hb : b < 2 ^ 64) (hbl' : b + l < 2 ^ 64)
    (hbl : bl < 2 ^ 64) :
    cEm.eval E = !decide (max a b < min (a + 64) (b + l)) ∧
      (max a b < min (a + 64) (b + l) → (min (a + 64) (b + l) - max a b) + (max a b - b) ≤ eh * bl →
        eh * bl < 2 ^ 64 → bl ≠ 0 →
        cBw.eval E = false ∧ c65.eval E = false ∧ cSL.eval E = false ∧ cZ.eval E = false) := by
  have e1 := loS_eval h80 h72 (by omega) hb
  have e2 := hiS_eval h120 h72 h80' ha hbl'
  refine ⟨?_, fun hne hle hpr hz => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [cEm, SBool.eval, e1, e2, ultN (show max a b < 2 ^ 64 by omega) (show min (a + 64) (b + l) < 2 ^ 64 by
      omega)]
  · simp only [cBw, SBool.eval, Sym.eval, e1, e2, h80, subN (show a ≤ min (a + 64) (b + l) by omega)
      (show min (a + 64) (b + l) < 2 ^ 64 by omega), subN (show a ≤ max a b by omega) (show max a b < 2 ^ 64 by omega),
      ultN (show min (a + 64) (b + l) - a < 2 ^ 64 by omega) (show max a b - a < 2 ^ 64 by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  · simp only [c65, SBool.eval, Sym.eval, e2, h80, subN (show a ≤ min (a + 64) (b + l) by omega)
      (show min (a + 64) (b + l) < 2 ^ 64 by omega),
      ultN (show min (a + 64) (b + l) - a < 2 ^ 64 by omega) (show 65 < 2 ^ 64 by decide)]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  · have e3 := lenS_eval h80 h72 h80' h120 (by omega) hb ha hbl' hne
    have e4 := startS_eval h80 h72 (by omega) hb
    simp only [cSL, sumS, prS, SBool.eval, Sym.eval, e3, e4, h40, h16, addN, mulN,
      ultN (show min (a + 64) (b + l) - max a b + (max a b - b) < 2 ^ 64 by omega) hpr,
      eqN (show min (a + 64) (b + l) - max a b + (max a b - b) < 2 ^ 64 by omega) hpr]
    rcases Nat.lt_or_eq_of_le hle with h | h
    · simp [h]
    · simp [h]
  · simp only [cZ, SBool.eval, Sym.eval, h16, eqz hbl]
    simp [hz]

section
variable [XHostV]

/-! ## A ring's entry -/

theorem ringA_nat {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < ringsN m) :
    (ringA m i).toNat = (rvP m).toNat + 88 * i := by
  have h0 := (fxV hpre).2
  unfold NoWrap at h0
  unfold ringA
  rw [toNat_add_ofNat _ _ (by
    have : 88 * i + 88 ≤ 88 * ringsN m := by omega
    omega)]

theorem ringA_ok {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < ringsN m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (ringA m i) 88 ∧ NoWrap (ringA m i) 88 := by
  have e := ringA_nat hpre hi
  have : 88 * i + 88 ≤ 88 * ringsN m := by omega
  exact part_ok (fxV hpre).1 (fxV hpre).2 hk (by omega) (by omega)

/-- A word of ring `i`'s entry read through a walk's environment. -/
theorem ldRing [Labels] {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Fr m h)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r i : Nat} (hi : i < ringsN m) (hr : R[r]? = some (ringA m i, 88))
    {o : Nat} (ho : o + 8 ≤ 88) : (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = rgW m i o :=
  ldPart hpre hh hf hk hr (fxV hpre).1 (fxV hpre).2 (sep hpre).kV.symm (sep hpre).oV.symm
    (by have : 88 * i + 88 ≤ 88 * ringsN m := by omega
        omega) ho

omit [XHostV] in
theorem ring_add (m : MachineData) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 88) (ringA m i) = ringA m (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold ringA
  rw [show 88 * (i + 1) = 88 * i + 88 by omega, ← offA, BitVec.add_comm (BitVec.ofNat 64 88)]

/-- The test for the rings' end. -/
theorem ring_end {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < ringsN m) :
    CmpOp.apply .eq .W64 (ringA m (i + 1)) (rvP m + BitVec.ofNat 64 (88 * ringsN m)) = decide (i + 1 = ringsN m) := by
  have h0 := (fxV hpre).2
  unfold NoWrap at h0
  have := (rvP m).isLt
  have h1 : 88 * (i + 1) ≤ 88 * ringsN m := by omega
  simp only [CmpOp.apply, low_W64]
  unfold ringA
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, pat_iff this h0 h1 (by omega)]
  constructor
  · intro he
    omega
  · intro he
    rw [he]

/-- The rings' test: another ring after the one `x` holds. -/
theorem cond_ring {m : MachineData} (hpre : Pre m) {E : Env} {i : Nat} (hi : i < ringsN m) {x : Sym}
    (hx : x.eval E = ringA m i) (h112 : E.load 0 112 8 = rvP m + BitVec.ofNat 64 (88 * ringsN m)) (b : Bool)
    (hb : (cNR x).eval E = b) : b = true ↔ i + 1 < ringsN m := by
  simp only [cNR, SBool.eval, Sym.eval] at hb
  rw [hx, h112, ring_add, ring_end hpre hi] at hb
  rw [← hb]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-! ## Past the patterns -/

/-! ## A ring's head -/

/-- The environment at ring `i`'s head: the frame, the ring's entry. -/
theorem envR {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < ringsN m) {st : MachineState} (hB : Base m st)
    (hdx : st.data.regs.get64 .rdx = ringA m i) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2816), (ringA m i, 88)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 2816), (ringA m i, 88)] (fun _ => 0) ret) SR st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := sep hpre
  have hk := hB.cf.kept
  have hRa := ringA_ok hpre hi hk
  have a1 : Apart (G m) 2816 (ringA m i) 88 := by
    have := Apart.part (g_apart hpre hs.kV.symm) (mapG0 hpre hk).2 (fxV hpre).2 (o := 88 * i) (m := 88)
      (by omega) (by decide) (by decide)
    exact this
  refine ⟨Env.wf_of ⟨mapG0 hpre hk, hRa, trivial⟩ (by simp [a1]), ?_⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 2816), (ringA m i, 88)] (fun _ => 0) ret)
      (init [2816, 88] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  rw [Env.base_eq (b := ringA m i) (n := 88) rfl, ofInt0]
  exact hdx

end

end

end X86.Pilot.LiftSteps2
