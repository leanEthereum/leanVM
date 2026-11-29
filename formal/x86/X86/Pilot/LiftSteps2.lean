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

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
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
variable [Host]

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

omit [Host] in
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

/-- **The rings' start**: none (to the copy-out), or the first ring's head with the loop's words. -/
theorem r0Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState)
    (hR : AtR0 k m h st) : Eventually (step1 Host.exe) (fun st' => AtR k m h 0 st' ∨ AtE k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hb := hR.blk
  have hk := hB.cf.kept
  have hs := sep hpre
  have hH := fxH hpre
  let E := Env.ofMachine st.data [(G m, 2816), (ringsP m, 24)] (fun _ => 0) 0
  have a1 := g_apart hpre hs.kH.symm
  have hwf : E.WF := Env.wf_of ⟨mapG0 hpre hk, ⟨hH.1.of_kept hk, hH.2⟩, trivial⟩ (by simp [E, a1])
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval E = word m.dmem (ringsP m + BitVec.ofNat 64 o) := fun o ho =>
    loadIn hpre (Nat.le_of_lt hb.lt) hb.frame hk (r := 1) rfl hH.1 hH.2 hs.kH.symm hs.oH.symm ho
  have hm : Match E SR0 st.data := by
    have h0 : Match E (init [2816, 24] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    rw [hL0 72 (by decide), hB.cst.c72, Env.base_eq (b := ringsP m) (n := 24) rfl, ofInt0]
  have h16 : E.load 1 16 8 = BitVec.ofNat 64 (ringsN m) := (hL1 16 (by decide)).trans (toN _)
  have hrn : ringsN m < 2 ^ 64 := (word m.dmem (ringsP m + BitVec.ofNat 64 16)).isLt
  have h40 : E.load 0 40 8 = BitVec.ofNat 64 h := (hL0 40 (by decide)).trans hR.w40
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ ringsN m = 0) := by
    intro b hb'
    simp only [SBool.eval, Sym.eval, h16, eqz hrn] at hb'
    rw [← hb', decide_eq_true_iff]
  ok_split wR0_0 with s0sp s014 s0kp s0mem s0rg
  ok_split wR0_1 with s1sp s114 s1dx s1kp s180 s1112 s1120 s1ww s1rg
  refine walk_then hp wR0 hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No rings.
    have h0 := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (hm'.regs .r14 _ s014).trans h40, (fwd_dmem hd 40).trans hR.w40, fun x hx w hw => ?_,
      blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    unfold liftW
    rw [h0, fwd_dmem hd]
    exact hR.out x hx w hw
  · -- The first ring.
    have h0 : ringsN m ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wR0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', by omega, ?_, (hm'.regs .r14 _ s114).trans h40, ⟨?_, ?_, ?_, ?_⟩,
      walk_out hm' hwf s1ww rfl (by decide) hR.out, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .rdx _ s1dx, hL1 8 (by decide)]
      unfold ringA rvP
      rw [Nat.mul_zero, BitVec.add_zero]
    · rw [walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 80) (by decide) (Nat.le_refl _) (by decide) (by decide)]
      exact hR.w40
    · exact (hw 80 (by decide)).trans (by rw [s180]; exact h64_eval h40)
    · exact (hw 112 (by decide)).trans (by rw [s1112]; exact ringEnd_eval (hL1 8 (by decide)) h16)
    · refine (hw 120 (by decide)).trans ?_
      rw [s1120]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (h64.eval E) = _
      rw [h64_eval h40, addN, Nat.add_comm]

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

/-- **Ring `i`'s head**: an empty part, the next ring or the copy-out; else the first run (`done = 0`). -/
theorem rStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i : Nat} (st : MachineState)
    (hR : AtR k m h i st) :
    Eventually (step1 Host.exe) (fun st' => AtR k m h (i + 1) st' ∨ AtE k m h st' ∨ AtD k m h i 0 st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hb := hR.blk
  have hk := hB.cf.kept
  have hi := hR.lt
  have hhE : h ≤ eOf m := Nat.le_of_lt hb.lt
  have heB := hpre.eB
  have hhe := hb.lt
  obtain ⟨hwf, hm⟩ := envR hpre hi hB hR.rdx 0
  let E := Env.ofMachine st.data [(G m, 2816), (ringA m i, 88)] (fun _ => 0) 0
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 88 → (Sym.load 1 o 8).eval E = rgW m i o :=
    fun o ho => ldRing hpre hhE hb.frame hk hi rfl ho
  have h80 : E.load 0 80 8 = BitVec.ofNat 64 (64 * h) := (hL0 80 (by decide)).trans hR.rw.w80
  have h120 : E.load 0 120 8 = BitVec.ofNat 64 (64 * h + 64) := (hL0 120 (by decide)).trans hR.rw.w120
  have h112 : E.load 0 112 8 = rvP m + BitVec.ofNat 64 (88 * ringsN m) := (hL0 112 (by decide)).trans hR.rw.w112
  have h72 : E.load 1 72 8 = BitVec.ofNat 64 (rOff m i) := (hL1 72 (by decide)).trans (toN _)
  have h80' : E.load 1 80 8 = BitVec.ofNat 64 (rLen m i) := (hL1 80 (by decide)).trans (toN _)
  have h16 : E.load 1 16 8 = BitVec.ofNat 64 (eqLoN m i) := (hL1 16 (by decide)).trans (toN _)
  have h40 : E.load 1 40 8 = BitVec.ofNat 64 (eqHiN m i) := (hL1 40 (by decide)).trans (toN _)
  have h64 : E.load 1 64 8 = BitVec.ofNat 64 (tabN m i) := (hL1 64 (by decide)).trans (toN _)
  have hb' : rOff m i < 2 ^ 64 := (rgW m i 72).isLt
  have hbl : eqLoN m i < 2 ^ 64 := (rgW m i 16).isLt
  have hEnd := hpre.rEnd i hi
  have hv := ring_vals h80 h72 h80' h120 h16 h40 (by omega) hb' hEnd hbl
  have hlenB := hpre.lenB i hi
  have hpr := hpre.rProd i hi
  have hz := hpre.loNZ i hi
  -- A nonempty part refutes the traps.
  have traps : loN m h i < hiN m h i →
      cBw.eval E = false ∧ c65.eval E = false ∧ cSL.eval E = false ∧ cZ.eval E = false := fun hne => by
    have hsl := start_len hne
    unfold startN lenN at hsl
    unfold loN hiN at hne hsl
    exact hv.2 hne (by have := Nat.mul_comm (eqHiN m i) (eqLoN m i); omega)
      (by rw [Nat.mul_comm (eqHiN m i)]; exact hpr) hz
  have ne_of : ∀ b, cEm.eval E = b → b = false → loN m h i < hiN m h i := fun b hb1 hb2 => by
    rw [hv.1, hb2] at hb1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hb1
    exact hb1
  have em_of : ∀ b, cEm.eval E = b → b = true → hiN m h i ≤ loN m h i := fun b hb1 hb2 => by
    rw [hv.1, hb2] at hb1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hb1
    exact hb1
  have hcr := cond_ring hpre (E := E) hi (x := .reg .rdx) hR.rdx h112
  ok_split wR_0 with s0sp s0dx s0kp s088 s0ww s0rg
  ok_split wR_5 with s5sp s5ax s5r8 s5r9 s5r12 s5kp s556 s588 s5144 s5152 s5160 s5168 s5176 s5184 s5224 s5256 s5ww
    s5rg
  -- An empty part: what the next ring's head and the copy-out share.
  have empty : ∀ st' : MachineState, Match E wR.S0 st'.data → hiN m h i ≤ loN m h i →
      OutW m st'.data.dmem (ringAcc m h (i + 1)) ∧ Blk m h st' ∧ Base m st' ∧ RW m h st'.data.dmem := by
    intro st' hm' hle
    have hf := walk_lw hm' hwf s0ww rfl (by decide)
    have av : ∀ o, (o + 8 ≤ 88 ∨ 96 ≤ o) → o + 8 ≤ 2816 → fwd m st'.data.dmem o = fwd m st.data.dmem o :=
      fun o h1 h2 => walk_one hm' hwf s0ww rfl (by decide) (by decide) h1 h2
    refine ⟨fun x hx w hw => ?_, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s0kp .rbp (by simp)) hm'.df (hm'.kept hwf),
      ⟨(av 40 (.inl (by decide)) (by decide)).trans hR.rw.w40, (av 80 (.inl (by decide)) (by decide)).trans hR.rw.w80,
        (av 112 (.inr (by decide)) (by decide)).trans hR.rw.w112,
        (av 120 (.inr (by decide)) (by decide)).trans hR.rw.w120⟩⟩
    rw [av _ (.inr (by omega)) (by omega), ringAcc_empty hle hx]
    exact hR.out x hx w hw
  refine walk_then hp wR hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.1 rfl)).1.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.2.1 rfl)).2.1.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.2.2.1 rfl)).2.2.1.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.2.2.2.1 rfl)).2.2.2.symm.trans hc.1) (by decide),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- An empty part, the next ring.
    have hle := em_of _ hc.2.1 rfl
    have hn := (hcr _ hc.1).mp rfl
    obtain ⟨hout, hblk, hbase, hrw⟩ := empty st' hm' hle
    refine ⟨hpc', hn, ?_, (kp_reg hm' s0kp .r14 (by simp)).trans hR.r14, hrw, hout, hblk, hbase⟩
    rw [hm'.regs .rdx _ s0dx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (st.data.regs.get64 .rdx) = _
    rw [hR.rdx, ring_add]
  · -- An empty part, the copy-out.
    have hle := em_of _ hc.2.1 rfl
    have hn : i + 1 = ringsN m := by
      have := hcr _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
      omega
    obtain ⟨hout, hblk, hbase, hrw⟩ := empty st' hm' hle
    refine ⟨hpc', (kp_reg hm' s0kp .r14 (by simp)).trans hR.r14, hrw.w40, ?_, hblk, hbase⟩
    unfold liftW
    rw [← hn]
    exact hout
  · -- A part: the first run.
    have hne := ne_of _ hc.2.2.2.2.1 rfl
    have hf := walk_lw hm' hwf s5ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wR.S5.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s5rg]; rfl) rfl ho
    have hsl := start_len hne
    have hlo : loN m h i - 64 * h < 64 := by unfold loN hiN at *; omega
    have e3 : lenS.eval E = BitVec.ofNat 64 (lenN m h i) :=
      lenS_eval h80 h72 h80' h120 (by omega) hb' (by omega) hEnd hne
    have av : ∀ o, (o = 40 ∨ o = 80 ∨ o = 112 ∨ o = 120) → fwd m st'.data.dmem o = fwd m st.data.dmem o := by
      intro o ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact walk_avoid hm' hwf s5ww rfl (lo := 40) (hi := 48) (by decide) (Nat.le_refl _) (by decide) (by decide)
      · exact walk_avoid hm' hwf s5ww rfl (lo := 80) (hi := 88) (by decide) (Nat.le_refl _) (by decide) (by decide)
      · exact walk_avoid hm' hwf s5ww rfl (lo := 112) (hi := 128) (by decide) (Nat.le_refl _) (by decide) (by decide)
      · exact walk_avoid hm' hwf s5ww rfl (lo := 112) (hi := 128) (by decide) (by decide) (by decide) (by decide)
    refine ⟨hpc', by unfold lenN; omega, hm'.regs .rax _ s5ax, (hm'.regs .r8 _ s5r8).trans e3,
      (hm'.regs .r9 _ s5r9).trans (hL1 16 (by decide)), ⟨hi, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ⟨(av 40 (by simp)).trans hR.rw.w40, (av 80 (by simp)).trans hR.rw.w80, (av 112 (by simp)).trans hR.rw.w112,
          (av 120 (by simp)).trans hR.rw.w120⟩⟩, ?_, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s5sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s5kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · exact (hw 56 (by decide)).trans (by rw [s556]; exact startS_eval h80 h72 (by omega) hb')
    · exact (hw 88 (by decide)).trans (by rw [s588]; exact hR.rdx)
    · exact (hw 144 (by decide)).trans (by rw [s5144]; exact hL1 32 (by decide))
    · exact (hw 152 (by decide)).trans (by rw [s5152]; exact hL1 8 (by decide))
    · exact (hw 160 (by decide)).trans (by rw [s5160]; exact outS_eval h80 h72 (by omega) hb' (eval_ptr rfl 32) hlo)
    · exact (hw 168 (by decide)).trans (by rw [s5168]; exact hL1 16 (by decide))
    · exact (hw 176 (by decide)).trans (by rw [s5176]; exact e3)
    · exact (hw 184 (by decide)).trans (by rw [s5184]; exact hL1 40 (by decide))
    · exact (hw 224 (by decide)).trans (by rw [s5224]; exact hL1 56 (by decide))
    · exact (hw 256 (by decide)).trans (by rw [s5256]; exact hL1 64 (by decide))
    · exact (hm'.regs .r12 _ s5r12).trans (rowsS_eval h64 (rgW m i 64).isLt)
    · intro x hx w hw'
      rw [walk_out hm' hwf s5ww rfl (by decide) hR.out x hx w hw', Nat.add_zero, ringTo_lo]

end

end

end X86.Pilot.LiftSteps2
