/-
  LeanVM.Guest.Emit.CtlSim

  The soundness walk's step lemmas for the emitter's control statements: an `ite` and a `match`.
-/

module

import LeanVM.Guest.Emit.AtomSim
import LeanVM.Guest.Emit.CallSim
import LeanVM.Guest.Local.Base
public import LeanVM.Guest.Emit.RunSim
import LeanVM.Parameters.Field

/-!
# Branches

**`ite`** (`stmtSim_ite`). It is lowered (`emitS`) to `SET bd (pc tB)`, `JUMP c bd fp`, the
zero block, then, the nonzero block not empty, `SET ed (pc tJ)`, `JUMP one ed fp` and the nonzero
block at `tB`. The join is at `tJ`, or at `tB` when the nonzero block is empty. The run passes the
plumbing (`sim_plumbsS`) and the `SET`, so `fp[bd]` is the nonzero block's pc. The `JUMP` then falls
through into the zero block, or goes to `tB` in the same frame (the site's `fp` cell, which the
scope checks, `ScopeHolds.fpOk`). Each block's claim (`BlockSim`) gives its semantics under the
continuation of the run at the join: the zero block's end jumps there, the nonzero block's falls
through. The emitter's tests (`need`) of `tB` and `tJ` passed, since the code agrees (`need_true`).

**`match`** (`stmtSim_match`). Unchained, it is lowered to `SET jn (pc tJ)`, the slot read
`DEREF x (base + first) en`, `JUMP one en fp`, then the arms. Entered by the previous `match`'s
chain (`form` bit `2`), it has none of these: the run is at an arm's end of that `match`, about to
read the slot of the selector and table the chain names and jump (`ChainAt`). Either way the
emitter tested the selector's bound (`selOk`, or `selChain` where a chain enters, need `46`), so
`fp[x] = g^e` with `e` below the arms' number (`ScopeHolds.sel`, `ScopeHolds.selChain`, from
`selOk_sound`, the function's precondition bounds and the known bounds on memory),
and the slot read is slot `first + e` of the tables. That slot is arm `e`'s obligation, filed when
the emitter entered the arm (`arm_at`, `arm_atC`), and it holds (`Agrees`, `SlotHolds`), so the run
lands at arm `e`'s start (`ArmsIn`). The arm's claim gives its semantics (`holdsArms_of`) under the
continuation of the run at the arm's end: unchained, a jump to the join or the last arm's fall
through to it (`arms_join`); chained into the next `match` (`form` bit `1`), the next table jump,
the run then where the post-state's chain says (`arms_chain`).
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

@[expose] public section

namespace Ctl

/-! ## The emitter's steps: scope, chain, offsets -/

theorem sc_put_set (o : ℕ) (k : Imm) (st : Emit.St) : (put (.set o k) st).sc = st.sc := eff_sc _ _
theorem sc_put_jump (a b c : ℕ) (st : Emit.St) : (put (.jump a b c) st).sc = st.sc := eff_sc _ _

theorem sc_need (b : Bool) (w : ℕ) (st : Emit.St) : (need b w st).sc = st.sc := by
  unfold need; cases b <;> rfl

theorem chain_need (b : Bool) (w : ℕ) (st : Emit.St) : (need b w st).chain = st.chain := by
  unfold need; cases b <;> rfl

theorem pc_inv_put {i : EInstr} {st : Emit.St} (h : st.pc = st.out.length) : (put i st).pc = (put i st).out.length := by
  rw [put_pc, put_out, List.length_cons, h]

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
    (hs : SafeReached guestProgram E.L E.free k ⟨addressOfIndex (E.X.entry + w), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ CellIs E.L E.fp o (.gp (E.X.entry + t)) ∧
      SafeReached guestProgram E.L E.free k' ⟨addressOfIndex (E.X.entry + w + 1), E.fp⟩ := by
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
    (hs : SafeReached guestProgram E.L E.free k ⟨addressOfIndex (E.X.entry + w), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ SafeReached guestProgram E.L E.free k' ⟨addressOfIndex (E.X.entry + t), E.fp⟩ := by
  obtain rfl := instrOk_jump hok
  obtain ⟨k', rfl, -, hs'⟩ := jump_next (free := E.free) hE.fetch hw ho hd hf hs
  exact ⟨k', rfl, hs'⟩

/-- **A branch's `JUMP`**: its condition in `K`; the run falls through on `0`, else goes to the
known function offset, in the frame. -/
theorem run_branch {E : Env} (hE : EnvOk E) {w k c d f t : ℕ} {ins : OffsetInstruction}
    (hw : E.code[w]? = some ins) (hok : instrOk E.X ins (.jump c d f) = true)
    (hd : CellIs E.L E.fp d (.gp (E.X.entry + t))) (hf : CellIs E.L E.fp f (.fpg 0))
    (hs : SafeReached guestProgram E.L E.free k ⟨addressOfIndex (E.X.entry + w), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ IsInK (wd E.L E.fp c) ∧
      (wd E.L E.fp c = 0 → SafeReached guestProgram E.L E.free k' ⟨addressOfIndex (E.X.entry + w + 1), E.fp⟩) ∧
      (wd E.L E.fp c ≠ 0 → SafeReached guestProgram E.L E.free k' ⟨addressOfIndex (E.X.entry + t), E.fp⟩) := by
  obtain rfl := instrOk_jump hok
  obtain ⟨k', c0, d0, f0, rfl, -, hc, hd', hf', hcK, -, -, hs'⟩ := step_jump (free := E.free) hE.fetch hw hs
  rw [wd_of hc]
  refine ⟨k', rfl, hcK, fun h0 ↦ by simpa [h0] using hs', fun h0 ↦ ?_⟩
  simp only [h0, ↓reduceIte] at hs'
  have hr := regs_next hd hf hd' hf'
  simp only [Exec.Kind.Regs] at hr
  rwa [hr] at hs'

end Ctl

/-! ## The walk's facts the branches read -/

/-- The offset invariant along growth. -/
theorem Grows.pc_len {st st' : Emit.St} (hg : Grows st st') (h : st.pc = st.out.length) :
    st'.pc = st'.out.length := by
  obtain ⟨new, h1, h2, -⟩ := hg
  rw [h2, h1, h, List.length_append]; omega

/-- **A block's end, the code agreeing past it, has no chain pending** (`emitL`'s last test). -/
theorem blockEnd_chain {E : Env} : ∀ (ss : List Core.Stmt) (st st' : Emit.St), Agrees E st' →
    Grows (E.B ss st) st' → (E.B ss st).chain = []
  | [], st, st', ha, hg => by
    have hb := need_true ha ((grows_need _ 48 _).trans hg)
    show (need (fasOk st st.fas) 48 (need (st.chain.isEmpty && !st.tail) 45 st)).chain = []
    rw [Ctl.chain_need, need_eq hb]
    simp only [Bool.and_eq_true] at hb
    exact List.isEmpty_iff.mp hb.1
  | s :: ss, st, st', ha, hg => blockEnd_chain ss _ st' ha hg

/-- A block's end, by its statements. -/
theorem blockEnd_chain' {E : Env} {ss : List Core.Stmt} {st sA : Emit.St}
    (h : emitL E.X E.loc E.fs E.np ss st = sA) (ha : Agrees E sA) : sA.chain = [] := by
  have := blockEnd_chain (E := E) ss st sA ha (by simp only [Env.B]; rw [h]; exact Grows.refl _)
  simp only [Env.B] at this
  rwa [h] at this

theorem pop_chain (st : Emit.St) : (pop st).2.chain = st.chain := by
  unfold pop; cases st.sites <;> rfl

/-- A state with another's offset, output and chain, its own scope holding. -/
theorem Sim.keep {E : Env} {st st' : Emit.St} {k : ℕ} (h : Sim E st k) (hpc : st'.pc = st.pc) (ho : st'.out = st.out)
    (hc : st'.chain = st.chain) (hsc : ScopeHolds E st'.sc) : Sim E st' k := by
  refine ⟨h.le, ?_, hsc, by rw [hpc, ho]; exact h.pc⟩
  have := h.run
  unfold RunAt at this ⊢
  rw [hc, hpc]
  exact this

/-- The run at a state with no chain pending. -/
theorem Sim.mk' {E : Env} {st : Emit.St} {k : ℕ} (hle : k ≤ E.Kb) (hc : st.chain = [])
    (hs : SafeReached guestProgram E.L E.free k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩)
    (hsc : ScopeHolds E st.sc) (hpc : st.pc = st.out.length) : Sim E st k :=
  ⟨hle, RunAt.of_safe hc hs, hsc, hpc⟩

open Ctl in
/-- **An `ite`'s step**: its blocks' claims give its own. -/
theorem stmtSim_ite {E : Env} {Kn : Prop} (hE : EnvOk E)
    {c : Core.V} {z n : List Core.Stmt} (hz : BlockSim E Kn z) (hn : BlockSim E Kn n) :
    StmtSim E Kn (.ite c z n) := by
  intro st k hKn hS hAg N hN
  have hc0 : (st.chain.isEmpty && !st.tail) = true :=
    need_true hAg (grows_emitS E.X E.loc E.fs E.np (.ite c z n) _)
  have e0 : Emit.chainOk (.ite c z n) st = st := need_eq hc0
  have hch : st.chain = [] := by
    simp only [Bool.and_eq_true] at hc0; exact List.isEmpty_iff.mp hc0.1
  simp only [Env.S, e0, emitS] at hAg hN
  generalize hp : pop st = p at hAg hN
  obtain ⟨s, st0⟩ := p
  dsimp only at hAg hN
  have hS0 : Sim E st0 k := by have := sim_pop hS; rwa [hp] at this
  have hch0 : st0.chain = [] := by have := pop_chain st; rw [hp] at this; exact this.trans hch
  have hP1 : ∀ fin, Agrees E fin → Grows (plumbsS E.X s.pre st0) fin →
      ∃ k' ≤ k, Sim E (plumbsS E.X s.pre st0) k' ∧ (plumbsS E.X s.pre st0).chain = [] :=
    fun fin hag hg ↦ sim_plumbsS hE s.pre hS0 hch0 hag hg
  have h1 := grows_plumbsS E.X s.pre st0
  generalize plumbsS E.X s.pre st0 = st1 at h1 hP1 hAg hN
  have hpc1 : st1.pc = st1.out.length := h1.pc_len hS0.pc
  cases hc : s.cells with
  | nil => simp only [hc] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 34)
  | cons bd cs0 =>
  cases cs0 with
  | nil => simp only [hc] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 34)
  | cons fp cs =>
  cases ht : s.tgts with
  | nil => simp only [hc, ht] at hAg; exact absurd List.mem_cons_self (hAg.no_fail 34)
  | cons tB ts =>
  simp only [hc, ht] at hAg hN
  have g2 : Grows (need (fpOk E.X st1.sc fp) 30 st1)
      (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1))) :=
    ((Grows.refl _).put _).put _
  have hA0 := ((keeps_open1 _).grows.trans (grows_emitL E.X E.loc E.fs E.np z (open1
    (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))))).trans
    (keeps_nest (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))
      (emitL E.X E.loc E.fs E.np z (open1
        (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))))).grows
  generalize hAe : emitL E.X E.loc E.fs E.np z (open1
    (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))) = sZ
    at hAg hN hA0
  generalize hAn : nest (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB))
    (need (fpOk E.X st1.sc fp) 30 st1))) sZ = sA at hAg hN hA0
  have kZA : Keeps sZ sA := by rw [← hAn]; exact keeps_nest _ _
  have g1A : Grows st1 sA := ((grows_need _ _ st1).trans g2).trans hA0
  -- what every case reads off the head, from the state `sA` past the zero block agreeing
  have head : Agrees E sA → ∃ k1, Sim E st1 k1 ∧ st1.chain = [] ∧ CellIs E.L E.fp fp (.fpg 0) ∧
      IsInK (E.σ c) ∧ (E.σ c = 0 → ∃ k2, Sim E (open1 (put (.jump (cellOf E.loc c) bd fp)
        (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))) k2) ∧
      (E.σ c ≠ 0 → ∃ k2, k2 ≤ E.Kb ∧
        SafeReached guestProgram E.L E.free k2 ⟨addressOfIndex (E.X.entry + tB), E.fp⟩) := by
    intro hAA
    have hfp : fpOk E.X st1.sc fp = true := need_true hAA (g2.trans hA0)
    obtain ⟨k1, -, hS1, hc1⟩ := hP1 sA hAA g1A
    have e1 : need (fpOk E.X st1.sc fp) 30 st1 = st1 := need_eq hfp
    rw [e1] at hA0 ⊢
    have hfc := hS1.scope.fpOk hE hfp
    refine ⟨k1, hS1, hc1, hfc, ?_⟩
    have gS : Grows (put (.set bd (.pc tB)) st1) sA := ((Grows.refl _).put _).trans hA0
    obtain ⟨i1, hw1, hok1⟩ := agrees_put hAA gS hpc1
    obtain ⟨i2, hw2, hok2⟩ := agrees_put hAA hA0 (pc_inv_put hpc1)
    rw [put_pc] at hw2
    obtain ⟨ka, rfl, hbd, hsa⟩ := run_setPc hE hw1 hok1 (hS1.safe hc1)
    rw [Nat.add_assoc] at hsa
    obtain ⟨kb, rfl, hK, h0, hnz⟩ := run_branch hE hw2 hok2 hbd hfc hsa
    have hle := hS1.le
    have hc2 : (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) st1)).chain = [] := by
      rw [put_chain, put_chain]; exact hc1
    refine ⟨hK, fun h0' ↦ ⟨kb, Sim.mk' (by omega) hc2 ?_ ?_ ?_⟩, fun h0' ↦ ⟨kb, by omega, hnz h0'⟩⟩
    · show SafeReached _ _ _ _ ⟨addressOfIndex (E.X.entry + (put _ (put _ st1)).pc), _⟩
      rw [put_pc, put_pc, show E.X.entry + (st1.pc + 1 + 1) = E.X.entry + (st1.pc + 1) + 1 by omega]
      exact h0 h0'
    · show ScopeHolds E (put _ (put _ st1)).sc
      rw [sc_put_jump, sc_put_set]; exact hS1.scope
    · exact pc_inv_put (pc_inv_put hpc1)
  -- the zero block's claim, the run at its end giving `M`
  have zero : Agrees E sA → ∀ (M : Prop) k2, Sim E (open1 (put (.jump (cellOf E.loc c) bd fp)
      (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))) k2 → (∀ k', Sim E sZ k' → M) →
      HoldsListQ E.Q E.CR E.rd E.σ z M E.kret := fun hAA M k2 hS2 hM ↦
    hz _ k2 hKn hS2 (by simp only [Env.B]; rw [hAe]; exact hAA.of_grows kZA.grows) M fun k' hk' ↦ by
      simp only [Env.B] at hk'; rw [hAe] at hk'; exact hM k' hk'
  cases hne : n.isEmpty with
  | true =>
    rw [hne] at hAg hN
    dsimp only at hAg hN
    have hAA : Agrees E sA := hAg.of_grows (((Grows.refl sA).need _ _).trans (keeps_join2 _ _ _).grows)
    have htB : Nat.beq sA.pc tB = true := need_true hAg (keeps_join2 _ _ _).grows
    rw [need_eq htB] at hN
    have hcZ : sZ.chain = [] := blockEnd_chain' hAe (hAA.of_grows kZA.grows)
    obtain ⟨k1, hS1, -, -, hK, hz0, hnz⟩ := head hAA
    obtain rfl : n = [] := List.isEmpty_iff.mp hne
    refine ⟨hK, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨k2, hS2⟩ := hz0 h0
      exact zero hAA N k2 hS2 fun k' hk' ↦
        hN k' (hk'.keep kZA.2.1 kZA.1 kZA.2.2.2 hS1.scope)
    · obtain ⟨k2, hle2, hs2⟩ := hnz h0
      rw [← Nat.eq_of_beq_eq_true htB] at hs2
      exact hN k2 (Sim.mk' hle2 (kZA.2.2.2.trans hcZ) hs2 hS1.scope (g1A.pc_len hpc1))
  | false =>
    cases cs with
    | nil => rw [hne] at hAg; dsimp only at hAg; exact absurd List.mem_cons_self (hAg.no_fail 33)
    | cons ed cs' =>
    cases cs' with
    | nil => rw [hne] at hAg; dsimp only at hAg; exact absurd List.mem_cons_self (hAg.no_fail 33)
    | cons one cs'' =>
    cases ts with
    | nil => rw [hne] at hAg; dsimp only at hAg; exact absurd List.mem_cons_self (hAg.no_fail 33)
    | cons tJ ts' =>
    rw [hne] at hAg hN
    dsimp only at hAg hN
    have gA' : Grows sA (put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA))) :=
      (((Grows.refl _).need _ _).put _).put _
    generalize hA'e : put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) = sA'
      at hAg hN gA'
    have hB0 := ((keeps_open1 _).grows.trans (grows_emitL E.X E.loc E.fs E.np n (open1 (fork st1.sc
      (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))
      (need (Nat.beq sA'.pc tB) 31 sA'))))).trans (keeps_nest (fork st1.sc
      (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))
      (need (Nat.beq sA'.pc tB) 31 sA')) (emitL E.X E.loc E.fs E.np n (open1 (fork st1.sc
      (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))
      (need (Nat.beq sA'.pc tB) 31 sA'))))).grows
    generalize hBe : emitL E.X E.loc E.fs E.np n (open1 (fork st1.sc
      (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))
      (need (Nat.beq sA'.pc tB) 31 sA'))) = sN at hAg hN hB0
    generalize hBn : nest (fork st1.sc
      (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1)))
      (need (Nat.beq sA'.pc tB) 31 sA')) sN = sB at hAg hN hB0
    have kNB : Keeps sN sB := by rw [← hBn]; exact keeps_nest _ _
    have hAB : Agrees E sB := hAg.of_grows (((Grows.refl sB).need _ _).trans (keeps_join2 _ _ _).grows)
    have htJ : Nat.beq sB.pc tJ = true := need_true hAg (keeps_join2 _ _ _).grows
    rw [need_eq htJ] at hN
    have htB := need_true hAB ((keeps_fork _ _ _).grows.trans hB0)
    rw [need_eq htB] at hBe hB0 hBn
    have gAB : Grows sA sB := (gA'.trans (keeps_fork _ _ _).grows).trans hB0
    have hAA : Agrees E sA := hAB.of_grows gAB
    have g35 : Grows (need (holds st1.sc one 1) 35 sA) sA' := by
      rw [← hA'e]; exact ((Grows.refl _).put _).put _
    have hone : holds st1.sc one 1 = true := need_true hAB (g35.trans ((keeps_fork _ _ _).grows.trans hB0))
    obtain ⟨k1, hS1, hc1, hfc, hK, hz0, hnz⟩ := head hAA
    have hoc := hS1.scope.one hone
    have hBpc : sB.pc = sB.out.length := (g1A.trans gAB).pc_len hpc1
    have hcN : sN.chain = [] := blockEnd_chain' hBe (hAB.of_grows kNB.grows)
    have hcZ : sZ.chain = [] := blockEnd_chain' hAe (hAA.of_grows kZA.grows)
    have hcA' : sA'.chain = [] := by
      rw [← hA'e, put_chain, put_chain, chain_need]; exact kZA.2.2.2.trans hcZ
    refine ⟨hK, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨k2, hS2⟩ := hz0 h0
      refine zero hAA N k2 hS2 fun k' hk' ↦ ?_
      have hkA : Sim E sA k' := hk'.keep kZA.2.1 kZA.1 kZA.2.2.2 (by rw [← hAn]; exact hk'.scope)
      rw [need_eq hone] at hA'e
      subst hA'e
      obtain ⟨i1, hw1, hok1⟩ := agrees_put hAB ((((Grows.refl _).put _).trans (keeps_fork _ _ _).grows).trans hB0) hkA.pc
      obtain ⟨i2, hw2, hok2⟩ := agrees_put hAB ((keeps_fork _ _ _).grows.trans hB0) (pc_inv_put hkA.pc)
      rw [put_pc] at hw2
      obtain ⟨ka, rfl, hed, hsa⟩ := run_setPc hE hw1 hok1 (hkA.safe (kZA.2.2.2.trans hcZ))
      rw [Nat.add_assoc] at hsa
      obtain ⟨kb, rfl, hsb⟩ := run_jumpOne hE hw2 hok2 hoc hed hfc hsa
      rw [← Nat.eq_of_beq_eq_true htJ] at hsb
      exact hN kb (Sim.mk' (by have := hk'.le; omega) (kNB.2.2.2.trans hcN) hsb hS1.scope hBpc)
    · obtain ⟨k2, hle2, hs2⟩ := hnz h0
      rw [← Nat.eq_of_beq_eq_true htB] at hs2
      have hSB : Sim E (open1 (fork st1.sc
          (put (.jump (cellOf E.loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk E.X st1.sc fp) 30 st1))) sA')) k2 :=
        Sim.mk' hle2 hcA' hs2 hS1.scope ((g1A.trans gA').pc_len hpc1)
      refine hn _ k2 hKn hSB (by simp only [Env.B]; rw [hBe]; exact hAB.of_grows kNB.grows) N fun k' hk' ↦ ?_
      simp only [Env.B] at hk'
      rw [hBe] at hk'
      exact hN k' (hk'.keep kNB.2.1 kNB.1 kNB.2.2.2 hS1.scope)

/-! ## `match` -/

theorem chain_plumb1 (X : Emit.Ctx) (p : Plumb) (st : Emit.St) : (plumb1 X p st).chain = st.chain := by
  cases p with
  | const c k0 k1 => exact ((keeps_setAvail _ _ _).2.2.2).trans (put_chain _ _)
  | gp c e => exact ((keeps_setAvail _ _ _).2.2.2).trans (put_chain _ _)
  | selfFp q o =>
    show (put _ (put _ (freshW q st))).chain = _
    rw [put_chain, put_chain]; exact (keeps_freshW q st).2.2.2
  | fa src k p =>
    simp only [plumb1, emitFa]
    split
    · show (put _ (need _ _ st)).chain = _
      rw [put_chain, Ctl.chain_need]
    · rfl

theorem chain_plumbs (X : Emit.Ctx) : ∀ (ps : List Plumb) (st : Emit.St), (plumbs X ps st).chain = st.chain
  | [], _ => rfl
  | p :: ps, st => (chain_plumbs X ps (plumb1 X p st)).trans (chain_plumb1 X p st)

theorem chain_plumbsS (X : Emit.Ctx) (ps : List Plumb) (st : Emit.St) : (plumbsS X ps st).chain = st.chain := by
  show (need _ 54 (plumbs X ps st)).chain = _
  rw [Ctl.chain_need, chain_plumbs]

/-- The code holds an instruction before the offset of a state it has run to, when a later state
agrees: at `w`, so at the offset's predecessor. -/
theorem Agrees.pred_lt_code {E : Env} {st fin : Emit.St} (hag : Agrees E fin) (hg : Grows st fin)
    (hpc : st.pc = st.out.length) {w : ℕ} (hw : w < E.code.length) : Nat.pred st.pc < E.code.length := by
  rcases Nat.eq_zero_or_pos st.pc with h0 | h0
  · rw [h0]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hw
  · have hlen : Nat.pred st.pc < st.out.reverse.length := by
      rw [List.length_reverse, ← hpc]
      exact Nat.pred_lt (Nat.ne_of_gt h0)
    obtain ⟨ins, hins, -⟩ := (hag.of_grows hg).1 _ _ (List.getElem?_eq_getElem hlen)
    exact (List.getElem?_eq_some_iff.mp hins).1

/-- **A selector the test of a `match` a chain enters bounds** (`selChain`), the function's
precondition bounds and the bounds on memory known before the `match` holding. -/
theorem ScopeHolds.selChain {E : Env} (hE : EnvOk E) {sc : Scope} (h : ScopeHolds E sc)
    (hpre : BndHolds E.L E.fp E.X.pre) {pc : ℕ} (hmem : MemIf E.L E.fp (memsAt E.X (Nat.pred pc)))
    {xc n : ℕ} {w : List ℕ} (hs : Emit.selChain E.X sc pc xc n w = true) :
    ∃ e < n, CellIs E.L E.fp xc (.gp e) := by
  refine h.sel hE hpre hmem (w := w) ?_
  unfold Emit.selChain at hs
  unfold Emit.selOk
  rw [hs, Bool.true_or]

/-- The state arm `i` of a `match`'s arms starts from, past the state `st` the last arm (or the
table jump) left: the branch point's scope and written cells, its offset filed for slot `first + i`. -/
def armIn (sc0 : Scope) (ent : Emit.St) (first i : ℕ) (st : Emit.St) : Emit.St :=
  { fork sc0 ent st with tbl := (first + i, Imm.pc st.pc) :: st.tbl }

/-- **Arm `e` of a `match`'s arms** from arm `j` on, emitted from `st` (no chain pending), the code
agreeing past them: the state `st'` it starts past, no chain pending; its end followed by its exit
jump to the join (not the last arm) or the arms' end (the last). -/
theorem arm_at (E : Env) (first jn one fpc : ℕ) (sc0 : Scope) (ent : Emit.St) :
    ∀ (arms : List (List Core.Stmt)) (j : ℕ) (st : Emit.St) (e : ℕ) (he : e < arms.length),
    st.chain = [] → Agrees E (emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 ent j arms st) →
    ∃ st', Grows st st' ∧ st'.chain = [] ∧
      (e + 1 < arms.length → Grows (put (.jump one jn fpc) (nest (armIn sc0 ent first (j + e) st') (E.B arms[e] (open1 (armIn sc0 ent first (j + e) st')))))
        (emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 ent j arms st)) ∧
      (e + 1 = arms.length → Keeps (nest (armIn sc0 ent first (j + e) st') (E.B arms[e] (open1 (armIn sc0 ent first (j + e) st'))))
        (emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 ent j arms st))
  | [], _, _, e, he, _, _ => absurd he (Nat.not_lt_zero _)
  | a :: as, j, st, e, he, hc, hag => by
    simp only [emitArms] at hag ⊢
    cases has : as.isEmpty with
    | true =>
      obtain rfl : as = [] := List.isEmpty_iff.mp has
      obtain rfl : e = 0 := by simpa using he
      exact ⟨st, Grows.refl st, hc, fun h ↦ absurd h (by simp), fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
    | false =>
      simp only [has] at hag
      dsimp only at hag ⊢
      have hne : as ≠ [] := fun h ↦ by simp [h] at has
      have gR := grows_emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 ent (j + 1) as
        (put (.jump one jn fpc) (nest (armIn sc0 ent first (j + 0) st) (E.B a (open1 (armIn sc0 ent first (j + 0) st)))))
      have hagR := hag.of_grows (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)
      cases e with
      | zero =>
        exact ⟨st, Grows.refl st, hc, fun _ ↦ gR.trans (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩),
          fun h ↦ absurd h (by simp; exact hne)⟩
      | succ e =>
        have he' : e < as.length := by simpa using he
        have g0 : Grows st (put (.jump one jn fpc) (nest (armIn sc0 ent first (j + 0) st) (E.B a (open1 (armIn sc0 ent first (j + 0) st))))) :=
          (((((keeps_fork sc0 ent st).grows).trans (grows_tbl (fork sc0 ent st) _ ⟨[_], rfl⟩)).trans
            (keeps_open1 _).grows |>.trans (grows_emitL E.X E.loc E.fs E.np a _)).trans (keeps_nest _ _).grows).put _
        have hc0 : (put (.jump one jn fpc) (nest (armIn sc0 ent first (j + 0) st) (E.B a (open1 (armIn sc0 ent first (j + 0) st))))).chain = [] := by
          rw [put_chain]
          exact blockEnd_chain a _ _ hagR ((((keeps_nest _ _).grows).put _).trans gR)
        obtain ⟨st', hg, hc', h1, h2⟩ := arm_at E first jn one fpc sc0 ent as (j + 1) _ e he' hc0 hagR
        rw [show j + 1 + e = j + (e + 1) by omega] at h1 h2
        refine ⟨st', g0.trans hg, hc', fun hl ↦ ?_, fun hl ↦ ?_⟩
        · simp only [List.getElem_cons_succ]
          exact (h1 (by simpa using hl)).trans (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)
        · simp only [List.getElem_cons_succ]
          exact (h2 (by simpa using hl)).trans ⟨rfl, rfl, rfl, rfl⟩

/-- **Arm `e` of a chained `match`'s arms** (`nx = en2 :: xn :: nf :: r`): the state it starts past,
no chain pending; its end followed by the next `match`'s table jump. -/
theorem arm_atC (E : Env) (first jn one fpc en2 xn nf : ℕ) (r : List ℕ) (sc0 : Scope) (ent : Emit.St) :
    ∀ (arms : List (List Core.Stmt)) (j : ℕ) (st : Emit.St) (e : ℕ) (he : e < arms.length),
    st.chain = [] → Agrees E (emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 ent j arms st) →
    ∃ st', Grows st st' ∧ st'.chain = [] ∧
      Grows (put (.jump one en2 fpc) (put (.slot xn nf en2) (nest (armIn sc0 ent first (j + e) st') (E.B arms[e] (open1 (armIn sc0 ent first (j + e) st'))))))
        (emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 ent j arms st)
  | [], _, _, e, he, _, _ => absurd he (Nat.not_lt_zero _)
  | a :: as, j, st, e, he, hc, hag => by
    simp only [emitArms] at hag ⊢
    cases has : as.isEmpty with
    | true =>
      obtain rfl : as = [] := List.isEmpty_iff.mp has
      obtain rfl : e = 0 := by simpa using he
      exact ⟨st, Grows.refl st, hc, Grows.refl _⟩
    | false =>
      simp only [has] at hag
      have gR := grows_emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 ent (j + 1) as
        (put (.jump one en2 fpc) (put (.slot xn nf en2) (nest (armIn sc0 ent first (j + 0) st) (E.B a (open1 (armIn sc0 ent first (j + 0) st))))))
      have hagR := hag.of_grows (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)
      cases e with
      | zero => exact ⟨st, Grows.refl st, hc, gR.trans (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)⟩
      | succ e =>
        have he' : e < as.length := by simpa using he
        have g0 : Grows st (put (.jump one en2 fpc) (put (.slot xn nf en2) (nest (armIn sc0 ent first (j + 0) st) (E.B a (open1 (armIn sc0 ent first (j + 0) st)))))) :=
          ((((((keeps_fork sc0 ent st).grows).trans (grows_tbl (fork sc0 ent st) _ ⟨[_], rfl⟩)).trans
            (keeps_open1 _).grows |>.trans (grows_emitL E.X E.loc E.fs E.np a _)).trans (keeps_nest _ _).grows).put _).put _
        have hc0 : (put (.jump one en2 fpc) (put (.slot xn nf en2) (nest (armIn sc0 ent first (j + 0) st) (E.B a (open1 (armIn sc0 ent first (j + 0) st)))))).chain
            = [] := by
          rw [put_chain, put_chain]
          exact blockEnd_chain a _ _ hagR (((((keeps_nest _ _).grows).put _).put _).trans gR)
        obtain ⟨st', hg, hc', h1⟩ := arm_atC E first jn one fpc en2 xn nf r sc0 ent as (j + 1) _ e he' hc0 hagR
        rw [show j + 1 + e = j + (e + 1) by omega] at h1
        refine ⟨st', g0.trans hg, hc', ?_⟩
        simp only [List.getElem_cons_succ]
        exact h1.trans (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)

/-- A table read by a selector `g^e`: the slot `base + e`'s word. -/
theorem slot_read {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc xc base en e a : ℕ}
    (h : Guest.Holds L (fun _ ↦ 0) pc fp (.deref xc base en .cell)) (hx : CellIs L fp xc (.gp e))
    (hs : L.read (addressOfIndex (base + e)) = some (ofK (addressOfIndex a))) : CellIs L fp en (.gp a) := by
  obtain ⟨pv, v3, hp, -, h3, hv⟩ := h
  unfold CellIs at hx ⊢
  obtain rfl := Option.some.inj (hp.symm.trans hx)
  rw [Sym.val, limb_ofK0, addressOfIndex, addressOfIndex, ← pow_add, Nat.add_comm, ← addressOfIndex] at hv
  rw [h3, Sym.val]
  exact congrArg some (Option.some.inj (hv.symm.trans hs))

/-- `HoldsArms` from the arm the selector picks. -/
theorem holdsArms_of {Q : Prop} {C : Core.CallRel} {rd : Core.Reader} {σ : Core.Val} {x : Core.V} {N : Prop}
    {kret : List E → Prop} :
    ∀ (arms : List (List Core.Stmt)) (j e : ℕ) (he : e < arms.length), σ x = ofK (addressOfIndex (j + e)) →
      HoldsListQ Q C rd σ arms[e] N kret → HoldsArmsQ Q C rd σ x j arms N kret
  | [], _, _, he, _, _ => absurd he (Nat.not_lt_zero _)
  | a :: as, j, 0, _, hx, h => .inl ⟨by simpa using hx, h⟩
  | a :: as, j, e + 1, he, hx, h => .inr (holdsArms_of as (j + 1) e (by simpa using he)
      (by rw [show j + 1 + e = j + (e + 1) by omega]; exact hx) (by simpa using h))

/-- The facts at the arms' entry the arms' steps read: the arm `e` the selector picks, the run
landing at the offset its slot holds. -/
structure ArmsIn (E : Env) (sc0 : Scope) (first jn one fpc tJ : ℕ) (st2 : Emit.St) (e : ℕ) : Prop where
  scope : ScopeHolds E sc0
  jn : CellIs E.L E.fp jn (.gp (E.X.entry + tJ))
  one : CellIs E.L E.fp one (.gp 0)
  fp : CellIs E.L E.fp fpc (.fpg 0)
  chain : st2.chain = []
  pc : st2.pc = st2.out.length
  land : ∀ a, E.L.read (addressOfIndex (E.X.tblBase + (first + e))) = some (ofK (addressOfIndex (E.X.entry + a))) →
    ∃ kL, kL ≤ E.Kb ∧ SafeReached guestProgram E.L E.free kL ⟨addressOfIndex (E.X.entry + a), E.fp⟩

/-- **Landing in arm `e`**: its start state, past `ste`, the run there. -/
theorem ArmsIn.arm {E : Env} {sc0 : Scope} {first jn one fpc tJ : ℕ} {st2 : Emit.St} {e : ℕ}
    (hI : ArmsIn E sc0 first jn one fpc tJ st2 e) {ste fin : Emit.St} (hge : Grows st2 ste) (hce : ste.chain = [])
    (hag : Agrees E fin) (hg : Grows (armIn sc0 st2 first (0 + e) ste) fin) :
    ∃ kL, Sim E (open1 (armIn sc0 st2 first (0 + e) ste)) kL := by
  have hmem : (first + (0 + e), Imm.pc ste.pc) ∈ fin.tbl := by
    obtain ⟨-, -, -, t, ht⟩ := hg
    rw [ht]; simp [armIn, fork]
  obtain ⟨pc, hpc, hrd⟩ := hag.2 _ hmem
  simp only [slotTgt, Option.some.injEq] at hpc
  subst hpc
  rw [Nat.zero_add] at hrd
  obtain ⟨kL, hkL, hsL⟩ := hI.land ste.pc hrd
  exact ⟨kL, Sim.mk' hkL hce hsL hI.scope (hge.pc_len hI.pc)⟩

open Ctl in
/-- **A `match`'s arms ending at its join**: the run in arm `e`, the arm's claim gives its
semantics under the continuation of the run at the join, after the arms (`tJ`), in the branch
point's scope. -/
theorem arms_join {E : Env} (hE : EnvOk E) {Kn : Prop} (hKn : Kn) {arms : List (List Core.Stmt)}
    (ha : ∀ a ∈ arms, BlockSim E Kn a) {sc0 : Scope} {first jn one fpc tJ : ℕ} {st2 : Emit.St} {e : ℕ}
    (he : e < arms.length) (hI : ArmsIn E sc0 first jn one fpc tJ st2 e)
    (hAE : Agrees E (emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 st2 0 arms st2))
    (htJ : (emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 st2 0 arms st2).pc = tJ) {N : Prop}
    (hN : ∀ k', Sim E { emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 st2 0 arms st2 with sc := sc0 } k' → N) :
    HoldsListQ E.Q E.CR E.rd E.σ arms[e] N E.kret := by
  have hgE := grows_emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 st2 0 arms st2
  generalize hEe : emitArms E.X E.loc E.fs E.np first jn one fpc [] sc0 st2 0 arms st2 = sE at hAE htJ hN hgE
  have hat := fun e' (he' : e' < arms.length) ↦ arm_at E first jn one fpc sc0 st2 arms 0 st2 e' he' hI.chain
    (by rw [hEe]; exact hAE)
  rw [hEe] at hat
  obtain ⟨ste, hge, hce, hnl, hl⟩ := hat e he
  have hgIn := (((keeps_open1 _).grows.trans (grows_emitL E.X E.loc E.fs E.np arms[e]
    (open1 (armIn sc0 st2 first (0 + e) ste)))).trans (keeps_nest (armIn sc0 st2 first (0 + e) ste) _).grows)
  have hAs : Grows (nest (armIn sc0 st2 first (0 + e) ste) (E.B arms[e] (open1 (armIn sc0 st2 first (0 + e) ste)))) sE := by
    by_cases h : e + 1 < arms.length
    · exact ((Grows.refl _).put _).trans (hnl h)
    · exact (hl (by omega)).grows
  obtain ⟨kL, hSIn⟩ := hI.arm hge hce hAE (hgIn.trans hAs)
  -- the arms' end, the last arm's, has no chain pending
  have hEc : sE.chain = [] := by
    obtain ⟨stl, -, -, -, hll⟩ := hat (arms.length - 1) (by omega)
    have hk := hll (by omega)
    rw [hk.2.2.2]
    exact blockEnd_chain _ _ _ hAE ((keeps_nest _ _).grows.trans hk.grows)
  have hEpc : sE.pc = sE.out.length := hgE.pc_len hI.pc
  refine ha _ (List.getElem_mem he) _ kL hKn hSIn (hAE.of_grows ((keeps_nest _ _).grows.trans hAs)) N fun k' hk' ↦ ?_
  have hcA := blockEnd_chain _ _ _ hAE ((keeps_nest _ _).grows.trans hAs)
  have hkA : Sim E (nest (armIn sc0 st2 first (0 + e) ste) (E.B arms[e] (open1 (armIn sc0 st2 first (0 + e) ste)))) k' :=
    hk'.keep rfl rfl rfl hk'.scope
  by_cases hlast : e + 1 < arms.length
  · obtain ⟨i4, hw4, hok4⟩ := agrees_put hAE (hnl hlast) hkA.pc
    obtain ⟨kd, rfl, hsd⟩ := run_jumpOne hE hw4 hok4 hI.one hI.jn hI.fp (hkA.safe hcA)
    rw [← htJ] at hsd
    exact hN kd (Sim.mk' (by have := hk'.le; omega) hEc hsd hI.scope hEpc)
  · have hk := hl (by omega)
    exact hN k' (hkA.keep hk.2.1 hk.1 hk.2.2.2 hI.scope)

open Ctl in
/-- **A chained `match`'s arms** (`nx = en2 :: xn :: nf :: r`): the run in arm `e`, the arm's claim
gives its semantics under the continuation of the run at an arm's end jumping into the next
`match` (`ChainAt`). -/
theorem arms_chain {E : Env} {Kn : Prop} (hKn : Kn) {arms : List (List Core.Stmt)}
    (ha : ∀ a ∈ arms, BlockSim E Kn a) {sc0 : Scope} {first jn one fpc tJ en2 xn nf : ℕ} {r : List ℕ}
    {st2 : Emit.St} {e : ℕ} (he : e < arms.length) (hI : ArmsIn E sc0 first jn one fpc tJ st2 e)
    (hAE : Agrees E (emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 st2 0 arms st2))
    {N : Prop} (hN : ∀ k', Sim E { emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 st2 0 arms st2
      with sc := sc0, chain := [jn, fpc, one, tJ, xn, nf] } k' → N) :
    HoldsListQ E.Q E.CR E.rd E.σ arms[e] N E.kret := by
  have hgE := grows_emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 st2 0 arms st2
  generalize hEe : emitArms E.X E.loc E.fs E.np first jn one fpc (en2 :: xn :: nf :: r) sc0 st2 0 arms st2 = sE
    at hAE hN hgE
  have hat := arm_atC E first jn one fpc en2 xn nf r sc0 st2 arms 0 st2 e he hI.chain (by rw [hEe]; exact hAE)
  rw [hEe] at hat
  obtain ⟨ste, hge, hce, hend⟩ := hat
  have hgIn := (((keeps_open1 _).grows.trans (grows_emitL E.X E.loc E.fs E.np arms[e]
    (open1 (armIn sc0 st2 first (0 + e) ste)))).trans (keeps_nest (armIn sc0 st2 first (0 + e) ste) _).grows)
  have hAs := (((Grows.refl _).put (.slot xn nf en2)).put (.jump one en2 fpc)).trans hend
  obtain ⟨kL, hSIn⟩ := hI.arm hge hce hAE (hgIn.trans hAs)
  have hEpc : sE.pc = sE.out.length := hgE.pc_len hI.pc
  refine ha _ (List.getElem_mem he) _ kL hKn hSIn (hAE.of_grows ((keeps_nest _ _).grows.trans hAs)) N fun k' hk' ↦ ?_
  have hcA := blockEnd_chain _ _ _ hAE ((keeps_nest _ _).grows.trans hAs)
  have hkA : Sim E (nest (armIn sc0 st2 first (0 + e) ste) (E.B arms[e] (open1 (armIn sc0 st2 first (0 + e) ste)))) k' :=
    hk'.keep rfl rfl rfl hk'.scope
  obtain ⟨i1, hw1, hok1⟩ := agrees_put hAE (((Grows.refl _).put _).trans hend) hkA.pc
  obtain ⟨i2, hw2, hok2⟩ := agrees_put hAE hend (pc_inv_put hkA.pc)
  rw [put_pc] at hw2
  refine hN k' ⟨hk'.le, ?_, hI.scope, hEpc⟩
  unfold RunAt ChainAt
  exact ⟨_, en2, hkA.safe hcA, ⟨i1, hw1, hok1⟩, ⟨i2, hw2, hok2⟩, hI.jn, hI.one, hI.fp⟩

open Ctl in
/-- **A `match`'s step**: its arms' claims give its own, its selector bounded by the emitter's test
(`selOk`) and the function's precondition's bounds. -/
theorem stmtSim_match {E : Env} {Kn : Prop} (hE : EnvOk E) (hpre : Kn → BndHolds E.L E.fp E.X.pre)
    (hmem : Kn → ∀ pc < E.code.length, MemIf E.L E.fp (memsAt E.X pc))
    {x : Core.V} {arms : List (List Core.Stmt)} (ha : ∀ a ∈ arms, BlockSim E Kn a) :
    StmtSim E Kn (.match_ x arms) := by
  intro st k hKn hS hAg N hN
  have ht0 : (!st.tail) = true := need_true hAg (grows_emitS E.X E.loc E.fs E.np (.match_ x arms) _)
  have e0 : Emit.chainOk (.match_ x arms) st = st := need_eq ht0
  generalize hF : E.S (.match_ x arms) st = F at hAg hN
  simp only [Env.S, e0, emitS] at hF
  generalize hp : pop st = p at hF
  obtain ⟨s, st0⟩ := p
  dsimp only at hF
  have hS0 : Sim E st0 k := by have := sim_pop hS; rwa [hp] at this
  have h1 := grows_plumbsS E.X s.pre st0
  have hc1 := chain_plumbsS E.X s.pre st0
  have hPl : st0.chain = [] → ∀ fin, Agrees E fin → Grows (plumbsS E.X s.pre st0) fin →
      ∃ k' ≤ k, Sim E (plumbsS E.X s.pre st0) k' ∧ (plumbsS E.X s.pre st0).chain = [] :=
    fun hc fin hag hg ↦ sim_plumbsS hE s.pre hS0 hc hag hg
  generalize hst1 : plumbsS E.X s.pre st0 = st1 at h1 hF hc1 hPl
  have hpc1 : st1.pc = st1.out.length := h1.pc_len hS0.pc
  split at hF
  · rename_i v jn fp one tJ st2 hv
    -- the head: the selector bounded, the run landing in the arm it picks
    have head : ∀ fin, Agrees E fin → Grows st2 fin →
        ∃ e < arms.length, E.σ x = ofK (addressOfIndex e) ∧ ArmsIn E st1.sc s.tbl jn one fp tJ st2 e := by
      intro fin hag hg
      cases hb2 : Nat.beq (Nat.land s.form 2) 2 <;> rw [hb2] at hv <;>
        simp only [Bool.cond_true, Bool.cond_false] at hv
      · rcases hc : s.cells with _ | ⟨jn', _ | ⟨en, _ | ⟨fp', _ | ⟨one', cs⟩⟩⟩⟩ <;>
          rcases ht : s.tgts with _ | ⟨tJ', ts⟩ <;> simp only [hc, ht, reduceCtorEq] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := hv
        subst jn' fp' one' tJ' h5
        have g40 : Grows (need (fpOk E.X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1) fin :=
          ((((Grows.refl _).need _ _).put _).put _).put _ |>.trans hg
        have h40 := need_true hag g40
        simp only [Bool.and_eq_true] at h40
        obtain ⟨⟨hfpok, honeok⟩, hce⟩ := h40
        have hc1' : st1.chain = [] := List.isEmpty_iff.mp hce
        rw [need_eq (by simp only [Bool.and_eq_true]; exact ⟨⟨hfpok, honeok⟩, hce⟩ :
          (fpOk E.X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) = true)] at hg ⊢
        have h46 := need_true hag ((((Grows.refl _).put _).put _).put _ |>.trans hg)
        rw [need_eq h46] at hg ⊢
        obtain ⟨k1, hk1, hS1, -⟩ := hPl (hc1 ▸ hc1') fin hag ((((Grows.refl _).put _).put _).put _ |>.trans hg)
        have hfc := hS1.scope.fpOk hE hfpok
        have hoc := hS1.scope.one honeok
        obtain ⟨i1, hw1, hok1⟩ := agrees_put hag ((((Grows.refl _).put _).put _).trans hg) hpc1
        obtain ⟨e, he, hx⟩ := hS1.scope.sel hE (hpre hKn) (hmem hKn _ (List.getElem?_eq_some_iff.mp hw1).1) h46
        obtain ⟨i2, hw2, hok2⟩ := agrees_put hag (((Grows.refl _).put _).trans hg) (pc_inv_put hpc1)
        obtain ⟨i3, hw3, hok3⟩ := agrees_put hag hg (pc_inv_put (pc_inv_put hpc1))
        rw [put_pc] at hw2
        rw [put_pc, put_pc] at hw3
        obtain ⟨ka, rfl, hjn, hsa⟩ := run_setPc hE hw1 hok1 (hS1.safe hc1')
        rw [Nat.add_assoc] at hsa
        obtain rfl := instrOk_slot hok2
        obtain ⟨kb, rfl, hO, hsb⟩ := step_plain hE.fetch hw2 rfl hsa
        have hslot := hO _ hw2
        rw [show E.X.entry + (st1.pc + 1) + 1 = E.X.entry + (st1.pc + 1 + 1) by omega] at hsb
        refine ⟨e, he, wd_cellIs hx, hS1.scope, hjn, hoc, hfc, ?_, pc_inv_put (pc_inv_put (pc_inv_put hpc1)), ?_⟩
        · rw [put_chain, put_chain, put_chain]; exact hc1'
        · intro a hrd
          rw [show E.X.tblBase + (s.tbl + e) = E.X.tblBase + s.tbl + e by omega] at hrd
          obtain ⟨kc, rfl, hsc⟩ := run_jumpOne hE hw3 hok3 hoc (slot_read hslot hx hrd) hfc hsb
          exact ⟨kc, by have := hS1.le; omega, hsc⟩
      · -- entered by the previous `match`'s chain
        rcases hch : st1.chain with _ | ⟨jn', _ | ⟨fp', _ | ⟨one', _ | ⟨tJ', _ | ⟨xc, _ | ⟨nf, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
          simp only [hch, reduceCtorEq] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := hv
        subst jn' fp' one' tJ' h5
        have h46 := need_true hag hg
        rw [need_eq h46] at hg ⊢
        have h47 := need_true hag hg
        rw [need_eq h47] at hg ⊢
        have h43 := need_true hag hg
        rw [need_eq h43] at hg ⊢
        simp only [Bool.and_eq_true, Nat.beq_eq] at h43
        obtain ⟨hxc, htb⟩ := h43
        have hpre0 : s.pre = [] := List.isEmpty_iff.mp h47
        have g1f : Grows st1 fin := (Grows.congr (Grows.refl st1) (b := { st1 with chain := [] }) rfl rfl rfl).trans hg
        rw [hpre0] at hst1
        have e54 : plumbsS E.X [] st0 = need (fasOk st0 st0.fas) 54 st0 := rfl
        have g54 : Grows (need (fasOk st0 st0.fas) 54 st0) fin := by rw [← e54, hst1]; exact g1f
        have h54 := need_true hag g54
        obtain rfl : st1 = st0 := hst1.symm.trans (e54.trans (need_eq h54))
        have hrun := hS0.run
        unfold RunAt at hrun
        rw [hch] at hrun
        obtain ⟨w, en, hs, ⟨i1, hw1, hok1⟩, ⟨i2, hw2, hok2⟩, hjn, hoc, hfc⟩ := hrun
        have hpp := hag.pred_lt_code g1f hS0.pc (List.getElem?_eq_some_iff.mp hw1).1
        obtain ⟨e, he, hx⟩ := hS0.scope.selChain hE (hpre hKn) (hmem hKn _ hpp) h46
        obtain rfl := instrOk_slot hok1
        obtain ⟨kb, rfl, hO, hsb⟩ := step_plain hE.fetch hw1 rfl hs
        have hslot := hO _ hw1
        rw [Nat.add_assoc] at hsb
        refine ⟨e, he, by show wd _ _ (cellOf E.loc x) = _; rw [hxc]; exact wd_cellIs hx, hS0.scope, hjn, hoc, hfc,
          rfl, hS0.pc, ?_⟩
        intro a hrd
        rw [htb, show E.X.tblBase + (nf + e) = E.X.tblBase + nf + e by omega] at hrd
        obtain ⟨kc, rfl, hsc⟩ := run_jumpOne hE hw2 hok2 hoc (slot_read hslot hx hrd) hfc hsb
        exact ⟨kc, by have := hS0.le; omega, hsc⟩
    split at hF
    · -- the arms join
      subst hF
      have hAE := hAg.of_grows ((keeps_withSc _ st1.sc).grows.need _ _)
      have htJ := need_true hAg (Grows.refl _)
      rw [need_eq htJ] at hN
      obtain ⟨e, he, hσ, hI⟩ := head _ hAE (grows_emitArms _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      exact holdsArms_of arms 0 e he (by rw [Nat.zero_add]; exact hσ)
        (arms_join hE hKn ha he hI hAE (Nat.eq_of_beq_eq_true htJ) hN)
    · -- chained into the next `match`
      rename_i nx en2 xn nf r
      subst hF
      have hAE := hAg.of_grows (Grows.congr (Grows.refl _) rfl rfl rfl)
      obtain ⟨e, he, hσ, hI⟩ := head _ hAE (grows_emitArms _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      exact holdsArms_of arms 0 e he (by rw [Nat.zero_add]; exact hσ) (arms_chain hKn ha he hI hAE hN)
    · subst hF; exact absurd List.mem_cons_self (hAg.no_fail 44)
  · subst hF; exact absurd List.mem_cons_self (hAg.no_fail 42)

end

end LeanVM.Guest.EmitFacts
