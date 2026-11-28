/-
  LeanVM.Guest.Emit.CtlSim

  The soundness walk's step lemmas for the emitter's control statements: an `ite` and a `match`.
-/

module

public import LeanVM.Guest.Emit.RunSim
public import LeanVM.Guest.Local.MatchSound

/-!
# Branches

**`ite`** (`stmtSim_ite`). It is lowered (`emitS`) to `SET bd (pc tB)`, `JUMP c bd fp`, the
zero block, then, the nonzero block not empty, `SET ed (pc tJ)`, `JUMP one ed fp` and the nonzero
block at `tB`. The join is at `tJ`, or at `tB` when the nonzero block is empty. The run passes the
`SET`, so `fp[bd]` is the nonzero block's pc. The `JUMP` then falls through into the zero block, or
goes to `tB` in the same frame (the scope's cells, `ScopeHolds`). Each block's claim (`BlockSim`)
gives its semantics under the continuation of the run at the join: the zero block's end jumps there,
the nonzero block's falls through. The emitter's tests (`need`) of `tB` and `tJ` passed, since the
code agrees (`need_of`).

**`match`** (`stmtSim_match`). It is lowered to `SET jn (pc tJ)`, the slot read
`DEREF x (base + first) en`, `JUMP one en fp`, then the arms, each but the last ending with
`JUMP one jn fp`. With the selector `fp[x] = g^e`, `e` below the arms' number (`SelOk`), the slot
read is slot `first + e` of the tables. That slot is arm `e`'s obligation, filed when the emitter
entered the arm (`arm_at`), and it holds (`Agrees`, `SlotHolds`), so the run lands at arm `e`'s
start. The arm's claim gives its semantics (`holdsArms_of`) under the continuation of the run at
the join.

`SelOk` is the selector's bound as a premise. Today's local pass checks it itself (`LCert.ctlOk`'s
`Check.boundOk` on the facts its certificate names at the anchor), so the emitter's checks need
their own test for it. `PlumbSim` is the run through a statement's plumbing, the atoms track's
lemma, a premise until it lands.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

@[expose] public section

namespace Ctl

/-! ## The scope through the emitter's steps -/

theorem sc_freshW (c : ℕ) (st : Emit.St) : (freshW c st).sc = st.sc := by
  unfold freshW; cases bit st.may c <;> rfl

theorem sc_rdC (c : ℕ) (st : Emit.St) : (rdC c st).sc = st.sc := by
  unfold rdC; cases bit st.must c <;> rfl

theorem sc_freshL : ∀ (cs : List ℕ) (st : Emit.St), (freshL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (sc_freshL cs (freshW c st)).trans (sc_freshW c st)

theorem sc_rdL : ∀ (cs : List ℕ) (st : Emit.St), (rdL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (sc_rdL cs (rdC c st)).trans (sc_rdC c st)

theorem sc_eff (i : EInstr) (st : Emit.St) : (eff i st).sc = st.sc := by
  cases i with
  | xor => simp only [eff, wArith]; split <;> first | rfl | exact sc_freshW _ _
  | mul => simp only [eff, wArith]; split <;> first | rfl | exact sc_freshW _ _
  | set => simp only [eff, wSet]; cases bit st.may _ <;> cases availSet st.sc _ _ <;> rfl
  | deref o1 o2 o3 m =>
    cases m
    · simp only [eff, wDeref]; cases bit (rdC o1 st).must o3 <;> cases bit (rdC o1 st).may o3 <;> exact sc_rdC _ _
    · exact sc_rdC _ _
    · exact sc_rdC _ _
  | slot x f d =>
    simp only [eff, wDeref]; cases bit (rdC x st).must d <;> cases bit (rdC x st).may d <;> exact sc_rdC _ _
  | jump => simp only [eff]; rw [sc_rdC, sc_rdC, sc_rdC]
  | keccak => simp only [eff]; rw [sc_freshL, sc_rdL]
  | fail => rfl

theorem sc_put (i : EInstr) (st : Emit.St) : (put i st).sc = st.sc := sc_eff i st

theorem sc_need (b : Bool) (w : ℕ) (st : Emit.St) : (need b w st).sc = st.sc := by
  unfold need; cases b <;> rfl

theorem need_true' (w : ℕ) (st : Emit.St) : need true w st = st := rfl

/-! ## Agreement at an emitted instruction -/

/-- The offset invariant along growth. -/
theorem _root_.LeanVM.Guest.EmitFacts.Grows.pc_len {st st' : Emit.St} (hg : Grows st st') (h : st.pc = st.out.length) :
    st'.pc = st'.out.length := by
  obtain ⟨new, h1, h2, -⟩ := hg
  rw [h2, h1, h, List.length_append]; omega

/-- A test the code agrees past passed. -/
theorem need_of {E : Env} {b : Bool} {w : ℕ} {st st' : Emit.St} (ha : Agrees E st') (hg : Grows (need b w st) st') :
    b = true := by
  cases b
  · exact absurd List.mem_cons_self ((ha.of_grows hg).no_fail w)
  · rfl

/-- **The code at a pushed instruction.** -/
theorem code_push {E : Env} {i : EInstr} {st st' : Emit.St} (ha : Agrees E st') (hg : Grows (push i st) st')
    (hpc : st.pc = st.out.length) : ∃ ins, E.code[st.pc]? = some ins ∧ instrOk E.X ins i = true := by
  exact (ha.of_grows hg).1 st.pc i (by simp [push, hpc])

/-- **The code at an emitted instruction.** -/
theorem code_put {E : Env} {i : EInstr} {st st' : Emit.St} (ha : Agrees E st') (hg : Grows (put i st) st')
    (hpc : st.pc = st.out.length) : ∃ ins, E.code[st.pc]? = some ins ∧ instrOk E.X ins i = true := by
  have hk := keeps_eff i st
  have := code_push ha hg (by rw [hk.1, hk.2.1]; exact hpc)
  rwa [hk.2.1] at this

theorem pc_put (i : EInstr) (st : Emit.St) : (put i st).pc = st.pc + 1 := by
  simp only [put, push, (keeps_eff i st).2]

theorem out_put (i : EInstr) (st : Emit.St) : (put i st).out = i :: st.out := by
  simp only [put, push, (keeps_eff i st).1]

theorem pc_inv_put {i : EInstr} {st : Emit.St} (h : st.pc = st.out.length) : (put i st).pc = (put i st).out.length := by
  rw [pc_put, out_put, List.length_cons, h]

/-! ## What the code's instruction is -/

theorem instrOk_jump {X : Emit.Ctx} {ins : OffsetInstruction} {a b c : ℕ}
    (h : instrOk X ins (.jump a b c) = true) : ins = .jump a b c := by
  cases ins <;> simp_all [instrOk]

theorem instrOk_slot {X : Emit.Ctx} {ins : OffsetInstruction} {x f d : ℕ}
    (h : instrOk X ins (.slot x f d) = true) : ins = .deref x (X.tblBase + f) d .cell := by
  cases ins with
  | deref o1 o2 o3 m =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hm⟩ := h
    cases m <;> simp [modeEq] at hm ⊢
  | _ => simp [instrOk] at h

/-- `gpOk`: the bits are `g^e`. -/
theorem gpOk_sound {X : Emit.Ctx} (hp : X.pows.Ok) {k0 e : ℕ} (h : gpOk X k0 e = true) :
    OffsetInstruction.immediateWord k0 0 = ofK (addressOfIndex e) := by
  unfold gpOk at h
  cases hb : Nat.beq k0 1
  · rw [hb] at h
    cases hf : X.pows.find k0 with
    | none => rw [hf] at h; cases h
    | some x =>
      rw [hf] at h
      obtain rfl := Nat.eq_of_beq_eq_true h
      exact imm_of_ofBits (PowTree.find_ok hp hf)
  · rw [hb] at h
    obtain rfl := Nat.eq_of_beq_eq_true hb
    obtain rfl := Nat.eq_of_beq_eq_true h
    rw [imm_one, gpow_zero', ofK_one]

/-- A `SET` of a function offset. -/
theorem instrOk_setPc {X : Emit.Ctx} (hp : X.pows.Ok) {ins : OffsetInstruction} {o t : ℕ}
    (h : instrOk X ins (.set o (.pc t)) = true) :
    ∃ k0, ins = .set o k0 0 ∧ OffsetInstruction.immediateWord k0 0 = ofK (addressOfIndex (X.entry + t)) := by
  cases ins with
  | set o' k0 k1 =>
    simp only [instrOk, immOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl, hg⟩ := h
    exact ⟨k0, rfl, gpOk_sound hp hg⟩
  | _ => simp [instrOk] at h

/-! ## The run through them -/

/-- **A `SET` of a function offset that the run passes.** -/
theorem run_setPc {E : Env} (hE : EnvOk E) {w k o t : ℕ} {ins : OffsetInstruction}
    (hw : E.code[w]? = some ins) (hok : instrOk E.X ins (.set o (.pc t)) = true)
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + w), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ CellIs E.L E.fp o (.gp (E.X.entry + t)) ∧
      SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + w + 1), E.fp⟩ := by
  obtain ⟨k0, rfl, hk0⟩ := instrOk_setPc hE.pows hok
  obtain ⟨k', rfl, hO, hs'⟩ := step_plain hE.fetch hw rfl hs
  refine ⟨k', rfl, ?_, hs'⟩
  have := hO _ hw
  show E.L.read _ = _
  rw [Sym.val, ← hk0]
  exact this

/-- **A `JUMP` on the one cell to a known function offset**, in the frame. -/
theorem run_jumpOne {E : Env} (hE : EnvOk E) {w k o d f t : ℕ} {ins : OffsetInstruction}
    (hw : E.code[w]? = some ins) (hok : instrOk E.X ins (.jump o d f) = true)
    (ho : CellIs E.L E.fp o (.gp 0)) (hd : CellIs E.L E.fp d (.gp (E.X.entry + t)))
    (hf : CellIs E.L E.fp f (.fpg 0))
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + w), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + t), E.fp⟩ := by
  obtain rfl := instrOk_jump hok
  obtain ⟨k', rfl, -, hs'⟩ := jump_next hE.fetch hw ho hd hf hs
  exact ⟨k', rfl, hs'⟩

/-- **A branch's `JUMP`**: its condition in `K`; the run falls through on `0`, else goes to the
known function offset, in the frame. -/
theorem run_branch {E : Env} (hE : EnvOk E) {w k c d f t : ℕ} {ins : OffsetInstruction}
    (hw : E.code[w]? = some ins) (hok : instrOk E.X ins (.jump c d f) = true)
    (hd : CellIs E.L E.fp d (.gp (E.X.entry + t))) (hf : CellIs E.L E.fp f (.fpg 0))
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + w), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ IsInK (wd E.L E.fp c) ∧
      (wd E.L E.fp c = 0 → SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + w + 1), E.fp⟩) ∧
      (wd E.L E.fp c ≠ 0 → SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + t), E.fp⟩) := by
  obtain rfl := instrOk_jump hok
  obtain ⟨k', c0, d0, f0, rfl, -, hc, hd', hf', hcK, -, -, hs'⟩ := step_jump hE.fetch hw hs
  rw [wd_of hc]
  refine ⟨k', rfl, hcK, fun h0 ↦ by simpa [h0] using hs', fun h0 ↦ ?_⟩
  simp only [h0, ↓reduceIte] at hs'
  have hr := regs_next hd hf hd' hf'
  simp only [Exec.Kind.Regs] at hr
  rwa [hr] at hs'

end Ctl

/-! ## The plumbing step, a premise until B1's lands -/

/-- The run through a statement's plumbing (B1's plumbing step). -/
def PlumbSim (E : Env) : Prop :=
  ∀ ps st k, Sim E st k → Agrees E (plumbs ps st) → ∃ k', Sim E (plumbs ps st) k'

theorem sim_pop {E : Env} {st : Emit.St} {k : ℕ} (h : Sim E st k) : Sim E (pop st).2 k := by
  unfold pop
  split
  · exact h
  · exact ⟨h.le, h.safe, h.scope, h.pc⟩

/-- A state with another's offset and output, its own scope holding. -/
theorem Sim.keep {E : Env} {st st' : Emit.St} {k : ℕ} (h : Sim E st k) (hpc : st'.pc = st.pc) (ho : st'.out = st.out)
    (hsc : ScopeHolds E st'.sc) : Sim E st' k :=
  ⟨h.le, hpc ▸ h.safe, hsc, by rw [hpc, ho]; exact h.pc⟩

theorem ready_parts {X : Emit.Ctx} {sc : Scope} (h : ready X sc = true) : has sc.one = true ∧ has (fpOf X sc) = true := by
  simpa [ready] using h

open Ctl in
/-- **An `ite`'s step**: its blocks' claims give its own. -/
theorem stmtSim_ite {E : Env} {Kn : Prop} (hE : EnvOk E) (hP : PlumbSim E)
    {c : Core.V} {z n : List Core.Stmt} (hz : BlockSim E Kn z) (hn : BlockSim E Kn n) :
    StmtSim E Kn (.ite c z n) := by
  intro st k hKn hS hAg N hN
  simp only [Env.S, emitS] at hAg hN
  generalize hp : pop st = p at hAg hN
  obtain ⟨s, st0⟩ := p
  dsimp only at hAg hN
  have hS0 : Sim E st0 k := by have := sim_pop hS; rwa [hp] at this
  have hP1 := hP s.pre st0 k hS0
  have h1 := grows_plumbs s.pre st0
  generalize plumbs s.pre st0 = st1 at h1 hP1 hAg hN
  have hpc1 : st1.pc = st1.out.length := h1.pc_len hS0.pc
  cases hc : s.cells with
  | nil => simp only [hc] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 34)
  | cons bd cs =>
  cases ht : s.tgts with
  | nil => simp only [hc, ht] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 34)
  | cons tB ts =>
  simp only [hc, ht] at hAg hN
  -- the head: `SET bd (pc tB)`, `JUMP c bd fp`
  have g2 : Grows (need (ready E.X st1.sc) 30 st1)
      (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc)) (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1))) :=
    ((Grows.refl _).put _).put _
  have hA0 := grows_emitL E.X E.loc E.fs E.np z
    (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc)) (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1)))
  generalize hAe : emitL E.X E.loc E.fs E.np z
    (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc)) (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1))) = sA
    at hAg hN hA0
  -- what every case reads off the head, from the state `sA` past the zero block agreeing
  have head : Agrees E sA → ready E.X st1.sc = true ∧ ∃ k1, Sim E st1 k1 ∧
      IsInK (E.σ c) ∧ (E.σ c = 0 → ∃ k2, Sim E (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc))
        (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1))) k2) ∧
      (E.σ c ≠ 0 → ∃ k2, k2 ≤ E.Kb ∧
        SafeReached guestProgram E.L k2 ⟨addressOfIndex (E.X.entry + tB), E.fp⟩) := by
    intro hAA
    have gA := g2.trans hA0
    have hrd : ready E.X st1.sc = true := need_of hAA gA
    obtain ⟨k1, hS1⟩ := hP1 (hAA.of_grows (((grows_need _ _ st1).trans g2).trans hA0))
    have e1 : need (ready E.X st1.sc) 30 st1 = st1 := by rw [hrd]; rfl
    rw [e1] at gA hA0 ⊢
    refine ⟨hrd, k1, hS1, ?_⟩
    have gS : Grows (put (.set bd (.pc tB)) st1) sA := ((Grows.refl _).put _).trans hA0
    obtain ⟨i1, hw1, hok1⟩ := code_put hAA gS hpc1
    obtain ⟨i2, hw2, hok2⟩ := code_put hAA hA0 (pc_inv_put hpc1)
    rw [pc_put] at hw2
    obtain ⟨hone, hfp⟩ := ready_parts hrd
    obtain ⟨ka, rfl, hbd, hsa⟩ := run_setPc hE hw1 hok1 hS1.safe
    rw [Nat.add_assoc] at hsa
    obtain ⟨kb, rfl, hK, h0, hnz⟩ := run_branch hE hw2 hok2 hbd (hS1.scope.fp hfp) hsa
    have hle := hS1.le
    refine ⟨hK, fun h0' ↦ ⟨kb, by omega, ?_, ?_, ?_⟩, fun h0' ↦ ⟨kb, by omega, hnz h0'⟩⟩
    · rw [pc_put, pc_put, show E.X.entry + (st1.pc + 1 + 1) = E.X.entry + (st1.pc + 1) + 1 by omega]
      exact h0 h0'
    · rw [sc_put, sc_put]; exact hS1.scope
    · exact pc_inv_put (pc_inv_put hpc1)
  have g1A : Grows st1 sA := ((grows_need _ _ st1).trans g2).trans hA0
  cases hne : n.isEmpty with
  | true =>
    rw [hne] at hAg hN
    dsimp only at hAg hN
    have hAA : Agrees E sA := hAg.of_grows (((Grows.refl sA).need _ _).trans (keeps_join2 _ _ _).grows)
    have htB : Nat.beq sA.pc tB = true := need_of hAg (keeps_join2 _ _ _).grows
    have e2 : need (Nat.beq sA.pc tB) 31 sA = sA := by rw [htB]; rfl
    rw [e2] at hN
    obtain ⟨-, k1, hS1, hK, hz0, hnz⟩ := head hAA
    obtain rfl : n = [] := List.isEmpty_iff.mp hne
    refine ⟨hK, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨k2, hS2⟩ := hz0 h0
      refine hz _ k2 hKn hS2 (by simp only [Env.B]; rw [hAe]; exact hAA) N fun k' hk' ↦ ?_
      simp only [Env.B] at hk'
      rw [hAe] at hk'
      exact hN k' (hk'.keep rfl rfl hS1.scope)
    · obtain ⟨k2, hle2, hs2⟩ := hnz h0
      rw [← Nat.eq_of_beq_eq_true htB] at hs2
      exact hN k2 ⟨hle2, hs2, hS1.scope, g1A.pc_len hpc1⟩
  | false =>
    cases cs with
    | nil => rw [hne] at hAg; dsimp only at hAg; exact absurd List.mem_cons_self (hAg.no_fail 33)
    | cons ed cs' =>
    cases ts with
    | nil => rw [hne] at hAg; dsimp only at hAg; exact absurd List.mem_cons_self (hAg.no_fail 33)
    | cons tJ ts' =>
    rw [hne] at hAg hN
    dsimp only at hAg hN
    have gA' : Grows sA (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA)) :=
      ((Grows.refl _).put _).put _
    have hB0 := grows_emitL E.X E.loc E.fs E.np n (fork st1.sc
      (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc)) (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1)))
      (need (Nat.beq (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA)).pc tB) 31
        (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA))))
    generalize hBe : emitL E.X E.loc E.fs E.np n (fork st1.sc
      (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc)) (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1)))
      (need (Nat.beq (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA)).pc tB) 31
        (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA)))) = sB at hAg hN hB0
    have hAB : Agrees E sB := hAg.of_grows (((Grows.refl sB).need _ _).trans (keeps_join2 _ _ _).grows)
    have htJ : Nat.beq sB.pc tJ = true := need_of hAg (keeps_join2 _ _ _).grows
    have e2 : need (Nat.beq sB.pc tJ) 32 sB = sB := by rw [htJ]; rfl
    rw [e2] at hN
    have htB := need_of hAB ((keeps_fork _ _ _).grows.trans hB0)
    have e3 : need (Nat.beq (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA)).pc tB) 31
        (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA)) =
        put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA) := by rw [htB]; rfl
    rw [e3] at hBe hB0
    have gAB : Grows sA sB := (gA'.trans (keeps_fork _ _ _).grows).trans hB0
    have hAA : Agrees E sA := hAB.of_grows gAB
    obtain ⟨hrd, k1, hS1, hK, hz0, hnz⟩ := head hAA
    obtain ⟨hone, hfp⟩ := ready_parts hrd
    have hBpc : sB.pc = sB.out.length := (g1A.trans gAB).pc_len hpc1
    refine ⟨hK, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨k2, hS2⟩ := hz0 h0
      refine hz _ k2 hKn hS2 (by simp only [Env.B]; rw [hAe]; exact hAA) N fun k' hk' ↦ ?_
      simp only [Env.B] at hk'
      rw [hAe] at hk'
      obtain ⟨i1, hw1, hok1⟩ := code_put hAB ((((Grows.refl _).put _).trans (keeps_fork _ _ _).grows).trans hB0) hk'.pc
      obtain ⟨i2, hw2, hok2⟩ := code_put hAB ((keeps_fork _ _ _).grows.trans hB0) (pc_inv_put hk'.pc)
      rw [pc_put] at hw2
      obtain ⟨ka, rfl, hed, hsa⟩ := run_setPc hE hw1 hok1 hk'.safe
      rw [Nat.add_assoc] at hsa
      obtain ⟨kb, rfl, hsb⟩ := run_jumpOne hE hw2 hok2 (hS1.scope.one hone) hed (hS1.scope.fp hfp) hsa
      rw [← Nat.eq_of_beq_eq_true htJ] at hsb
      exact hN kb ⟨by have := hk'.le; omega, hsb, hS1.scope, hBpc⟩
    · obtain ⟨k2, hle2, hs2⟩ := hnz h0
      rw [← Nat.eq_of_beq_eq_true htB] at hs2
      have hSB : Sim E (fork st1.sc
          (put (.jump (cellOf E.loc c) bd (fpOf E.X st1.sc)) (put (.set bd (.pc tB)) (need (ready E.X st1.sc) 30 st1)))
          (put (.jump st1.sc.one ed (fpOf E.X st1.sc)) (put (.set ed (.pc tJ)) sA))) k2 :=
        ⟨hle2, hs2, hS1.scope, (g1A.trans gA').pc_len hpc1⟩
      refine hn _ k2 hKn hSB (by simp only [Env.B]; rw [hBe]; exact hAB) N fun k' hk' ↦ ?_
      simp only [Env.B] at hk'
      rw [hBe] at hk'
      exact hN k' (hk'.keep rfl rfl hS1.scope)

/-! ## `match` -/

/-- The state arm `i` of a `match`'s arms starts from, past the state `st` the last arm (or the
table jump) left: the branch point's scope and written cells, its offset filed for slot `first + i`. -/
def armIn (sc0 : Scope) (ent : Emit.St) (first i : ℕ) (st : Emit.St) : Emit.St :=
  { fork sc0 ent st with tbl := (first + i, Imm.pc st.pc) :: st.tbl }

/-- **Arm `e` of a `match`'s arms** from arm `j` on, emitted from `st`: the state `st'` it starts
past, its end followed by its exit jump to the join (not the last arm) or the arms' end (the
last). -/
theorem arm_at (X : Emit.Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (sc0 : Scope) (ent : Emit.St) :
    ∀ (arms : List (List Core.Stmt)) (j : ℕ) (st : Emit.St) (e : ℕ) (he : e < arms.length),
    ∃ st', Grows st st' ∧
      (e + 1 < arms.length → Grows (put (.jump one jn fpc) (emitL X loc fs np arms[e] (armIn sc0 ent first (j + e) st')))
        (emitArms X loc fs np first jn one fpc sc0 ent j arms st)) ∧
      (e + 1 = arms.length → Keeps (emitL X loc fs np arms[e] (armIn sc0 ent first (j + e) st'))
        (emitArms X loc fs np first jn one fpc sc0 ent j arms st))
  | [], _, _, e, he => absurd he (Nat.not_lt_zero _)
  | a :: as, j, st, e, he => by
    simp only [emitArms]
    cases e with
    | zero =>
      refine ⟨st, Grows.refl st, ?_⟩
      cases has : as.isEmpty with
      | true =>
        have := List.isEmpty_iff.mp has
        subst this
        exact ⟨fun h ↦ absurd h (by simp), fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
      | false =>
        have hne : as ≠ [] := fun h ↦ by simp [h] at has
        refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by simp; exact hne)⟩
        exact (grows_emitArms X loc fs np first jn one fpc sc0 ent (j + 1) as _).trans (Keeps.grows ⟨rfl, rfl, rfl⟩)
    | succ e =>
      have he' : e < as.length := by simpa using he
      have has : as.isEmpty = false := by
        cases as with
        | nil => simp at he'
        | cons _ _ => rfl
      rw [has]
      dsimp only
      have g0 : Grows st (put (.jump one jn fpc) (emitL X loc fs np a (armIn sc0 ent first (j + 0) st))) :=
        ((((keeps_fork sc0 ent st).grows).trans (grows_tbl (fork sc0 ent st) _ ⟨[_], rfl⟩)).trans
          (grows_emitL X loc fs np a _)).put _
      obtain ⟨st', hg, h1, h2⟩ := arm_at X loc fs np first jn one fpc sc0 ent as (j + 1) _ e he'
      rw [show j + 1 + e = j + (e + 1) by omega] at h1 h2
      refine ⟨st', g0.trans hg, fun hl ↦ ?_, fun hl ↦ ?_⟩
      · simp only [List.getElem_cons_succ]
        exact (h1 (by simpa using hl)).trans (Keeps.grows ⟨rfl, rfl, rfl⟩)
      · simp only [List.getElem_cons_succ]
        exact (h2 (by simpa using hl)).trans ⟨rfl, rfl, rfl⟩

/-- **The selector-bound premise** of a `match` or a dispatch `s` on `x` into `n` arms: from a state
the run simulates, the code agreeing past `s`, the selector's word is `g^e`, `e < n`. -/
def SelOk (E : Env) (Kn : Prop) (s : Core.Stmt) (x : Core.V) (n : ℕ) : Prop :=
  ∀ st k, Kn → Sim E st k → Agrees E (E.S s st) → ∃ e < n, CellIs E.L E.fp (cellOf E.loc x) (.gp e)

/-- A table read by a selector `g^e`: the slot `base + e`'s word. -/
theorem slot_read {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc xc base en e a : ℕ}
    (h : Guest.Holds L pc fp (.deref xc base en .cell)) (hx : CellIs L fp xc (.gp e))
    (hs : L.read (addressOfIndex (base + e)) = some (ofK (addressOfIndex a))) : CellIs L fp en (.gp a) := by
  obtain ⟨pv, v3, hp, -, h3, hv⟩ := h
  unfold CellIs at hx ⊢
  obtain rfl := Option.some.inj (hp.symm.trans hx)
  rw [Sym.val, limb_ofK0, addressOfIndex, addressOfIndex, ← pow_add, Nat.add_comm, ← addressOfIndex] at hv
  rw [h3, Sym.val]
  exact congrArg some (Option.some.inj (hv.symm.trans hs))

/-- `HoldsArms` from the arm the selector picks. -/
theorem holdsArms_of {C : Core.CallRel} {rd : Core.Reader} {σ : Core.Val} {x : Core.V} {N : Prop}
    {kret : List E → Prop} :
    ∀ (arms : List (List Core.Stmt)) (j e : ℕ) (he : e < arms.length), σ x = ofK (addressOfIndex (j + e)) →
      Core.Stmt.HoldsList C rd σ arms[e] N kret → Core.Stmt.HoldsArms C rd σ x j arms N kret
  | [], _, _, he, _, _ => absurd he (Nat.not_lt_zero _)
  | a :: as, j, 0, _, hx, h => .inl ⟨by simpa using hx, h⟩
  | a :: as, j, e + 1, he, hx, h => .inr (holdsArms_of as (j + 1) e (by simpa using he)
      (by rw [show j + 1 + e = j + (e + 1) by omega]; exact hx) (by simpa using h))

open Ctl in
/-- **A `match`'s step**: its arms' claims, and its selector bounded by the arms' number, give its
own. -/
theorem stmtSim_match {E : Env} {Kn : Prop} (hE : EnvOk E) (hP : PlumbSim E) {x : Core.V}
    {arms : List (List Core.Stmt)} (hsel : SelOk E Kn (.match_ x arms) x arms.length)
    (ha : ∀ a ∈ arms, BlockSim E Kn a) : StmtSim E Kn (.match_ x arms) := by
  intro st k hKn hS hAg N hN
  obtain ⟨e, he, hx⟩ := hsel st k hKn hS hAg
  simp only [Env.S, emitS] at hAg hN
  generalize hp : pop st = p at hAg hN
  obtain ⟨s, st0⟩ := p
  dsimp only at hAg hN
  have hS0 : Sim E st0 k := by have := sim_pop hS; rwa [hp] at this
  have hP1 := hP s.pre st0 k hS0
  have h1 := grows_plumbs s.pre st0
  generalize plumbs s.pre st0 = st1 at h1 hP1 hAg hN
  have hpc1 : st1.pc = st1.out.length := h1.pc_len hS0.pc
  cases hc : s.cells with
  | nil => simp only [hc] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 42)
  | cons jn cs =>
  cases cs with
  | nil => simp only [hc] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 42)
  | cons en cs' =>
  cases ht : s.tgts with
  | nil => simp only [hc, ht] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 42)
  | cons tJ ts =>
  simp only [hc, ht] at hAg hN
  have g2 : Grows (need (ready E.X st1.sc) 40 st1) (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) :=
    (((Grows.refl _).put _).put _).put _
  have hE0 := grows_emitArms E.X E.loc E.fs E.np s.tbl jn st1.sc.one (fpOf E.X st1.sc) st1.sc
    (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) 0 arms
    (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1))))
  obtain ⟨ste, hge, hnl, hl⟩ := arm_at E.X E.loc E.fs E.np s.tbl jn st1.sc.one (fpOf E.X st1.sc) st1.sc
    (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) arms 0
    (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) e he
  have hAe := grows_emitL E.X E.loc E.fs E.np arms[e] (armIn st1.sc (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) s.tbl (0 + e) ste)
  generalize emitArms E.X E.loc E.fs E.np s.tbl jn st1.sc.one (fpOf E.X st1.sc) st1.sc
    (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) 0 arms
    (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) (need (ready E.X st1.sc) 40 st1)))) = sE
    at hAg hN hE0 hnl hl
  -- the arms' end, the join
  have hAE : Agrees E sE := hAg.of_grows ((keeps_withSc sE st1.sc).grows.need _ _)
  have htJ : Nat.beq sE.pc tJ = true := need_of hAg (Grows.refl _)
  have e2 : need (Nat.beq sE.pc tJ) 41 { sE with sc := st1.sc } = { sE with sc := st1.sc } := by rw [htJ]; rfl
  rw [e2] at hN
  have hrd : ready E.X st1.sc = true := need_of hAE (g2.trans hE0)
  obtain ⟨hone, hfp⟩ := ready_parts hrd
  obtain ⟨k1, hS1⟩ := hP1 (hAE.of_grows (((grows_need _ _ st1).trans g2).trans hE0))
  have e1 : need (ready E.X st1.sc) 40 st1 = st1 := by rw [hrd]; rfl
  rw [e1] at hE0 hge hAe hnl hl
  have hg1E : Grows st1 sE := ((((Grows.refl st1).put _).put _).put _).trans hE0
  have hEpc : sE.pc = sE.out.length := hg1E.pc_len hpc1
  -- the arm's end comes before the arms' end
  have hAs : Grows (emitL E.X E.loc E.fs E.np arms[e] (armIn st1.sc (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) st1))) s.tbl (0 + e) ste)) sE := by
    by_cases h : e + 1 < arms.length
    · exact ((Grows.refl _).put _).trans (hnl h)
    · exact (hl (by omega)).grows
  -- the head: `SET jn (pc tJ)`, the slot read, `JUMP one en fp`
  obtain ⟨i1, hw1, hok1⟩ := code_put hAE ((((Grows.refl _).put _).put _).trans hE0) hpc1
  obtain ⟨i2, hw2, hok2⟩ := code_put hAE (((Grows.refl _).put _).trans hE0) (pc_inv_put hpc1)
  obtain ⟨i3, hw3, hok3⟩ := code_put hAE hE0 (pc_inv_put (pc_inv_put hpc1))
  rw [pc_put] at hw2
  rw [pc_put, pc_put] at hw3
  obtain ⟨ka, rfl, hjn, hsa⟩ := run_setPc hE hw1 hok1 hS1.safe
  rw [Nat.add_assoc] at hsa
  obtain rfl := instrOk_slot hok2
  obtain ⟨kb, rfl, hO, hsb⟩ := step_plain hE.fetch hw2 rfl hsa
  have hslot := hO _ hw2
  -- the slot holds the arm's offset
  have hmem : (s.tbl + (0 + e), Imm.pc ste.pc) ∈ sE.tbl := by
    obtain ⟨-, -, -, t, ht⟩ := hAe.trans hAs
    rw [ht]
    simp [armIn, fork]
  obtain ⟨pc, hpc, hrd'⟩ := hAE.2 _ hmem
  simp only [slotTgt, Option.some.injEq] at hpc
  subst hpc
  rw [show E.X.tblBase + (s.tbl + (0 + e)) = E.X.tblBase + s.tbl + e by omega] at hrd'
  have hen := slot_read hslot hx hrd'
  rw [show E.X.entry + (st1.pc + 1) + 1 = E.X.entry + (st1.pc + 1 + 1) by omega] at hsb
  obtain ⟨kc, rfl, hsc⟩ := run_jumpOne hE hw3 hok3 (hS1.scope.one hone) hen (hS1.scope.fp hfp) hsb
  have hle := hS1.le
  -- the arm
  have hSIn : Sim E (armIn st1.sc (put (.jump st1.sc.one en (fpOf E.X st1.sc))
      (put (.slot (cellOf E.loc x) s.tbl en) (put (.set jn (.pc tJ)) st1))) s.tbl (0 + e) ste) kc :=
    ⟨by omega, hsc, hS1.scope, (((((Grows.refl st1).put _).put _).put _).trans hge).pc_len hpc1⟩
  have hσ : E.σ x = ofK (addressOfIndex (0 + e)) := by
    rw [Nat.zero_add]; exact wd_cellIs hx
  refine holdsArms_of arms 0 e he hσ (ha _ (List.getElem_mem he) _ kc hKn hSIn (hAE.of_grows hAs) N fun k' hk' ↦ ?_)
  by_cases hlast : e + 1 < arms.length
  · obtain ⟨i4, hw4, hok4⟩ := code_put hAE (hnl hlast) hk'.pc
    obtain ⟨kd, rfl, hsd⟩ := run_jumpOne hE hw4 hok4 (hS1.scope.one hone) hjn (hS1.scope.fp hfp) hk'.safe
    rw [← Nat.eq_of_beq_eq_true htJ] at hsd
    exact hN kd ⟨by have := hk'.le; omega, hsd, hS1.scope, hEpc⟩
  · obtain ⟨ho, hpc', -⟩ := hl (by omega)
    exact hN k' (hk'.keep hpc' ho hS1.scope)

end

end LeanVM.Guest.EmitFacts
