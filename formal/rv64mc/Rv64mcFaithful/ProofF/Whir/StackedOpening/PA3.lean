import Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas
import Rv64mcFaithful.ProofF.Whir.StackedOpening.FailNone
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA2

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA3

  **A3** (labels 304 to 367, with the `Err` exits through 1311 and 1313 to `M`): a round's table read by
  `next_scalars(4)`, the grinding check, `alpha` and `beta` sampled.

  ## Main results

  * `a3_proof`: `A3Goal`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Transcript (SpongeAt)

/-! ## The Model -/

def smp (t : Model.TState) : Model.TState := { t with sponge := t.sponge.sample.2 }
theorem foldRound_run {c : E} {table : List E} {t0 t1 t2 : Model.TState}
    (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1)) (h2 : (Model.TM.grindCheck 7).run t1 = some ((), t2)) :
    (Model.foldRoundRust c).run t0 = some ((roundClaim c table t2.sponge.sample.1 (smp t2).sponge.sample.1,
      ⟨t2.sponge.sample.1, (smp t2).sponge.sample.1⟩), smp (smp t2)) := by
  unfold Model.foldRoundRust
  rw [StateT.run_bind, h1]
  show ((Model.TM.grindCheck 7 >>= fun _ => _).run t1) = _
  rw [StateT.run_bind, h2]
  rfl
open LeanVM.Protocol.Verifier (FoldRound)
theorem roundsRest_succ (logN : Nat) (config : Model.WhirConfigRust) (basis : List E → Option E)
    (level foldCount levelRate : Nat) (rest : List (Nat × Nat)) (s : Model.WhirLocals) (n : Nat) {c c' : E}
    (al : List E) (rs : List FoldRound) {r : FoldRound} {t0 t' : Model.TState}
    (h : (Model.foldRoundRust c).run t0 = some ((c', r), t')) :
    (roundsRest logN config basis level foldCount levelRate rest s (n + 1) c al rs).run t0 =
      (roundsRest logN config basis level foldCount levelRate rest s n c' (al ++ [r.alpha]) (rs ++ [r])).run t' := by
  unfold roundsRest
  generalize afterRounds logN config basis level foldCount levelRate rest s = K
  rw [Model.foldRoundsRust, StateT.run_bind, StateT.run_bind, StateT.run_bind, h]
  show (((Model.foldRoundsRust n c' (al ++ [r.alpha])).run t' >>= _) >>= _) = _
  simp only [List.append_assoc, List.singleton_append]
  rw [bind_assoc]
  refine congrArg (fun f => (Model.foldRoundsRust n c' (al ++ [r.alpha])).run t' >>= f) (funext fun p => ?_)
  obtain ⟨⟨c2, als, rds⟩, t2⟩ := p
  rfl

theorem then_some {α : Type} {m : Model.TM α} {F : Model.TState → Prop} {k : α → Model.TState → Prop}
    {t t' : Model.TState} {a : α} (hm : m.run t = some (a, t')) (hF : ¬ F t) : Then m F k t ↔ k a t' := by
  unfold Then
  constructor
  · rintro (h | ⟨a', t'', h1, h2⟩)
    · exact absurd h hF
    · rw [hm] at h1; cases h1; exact h2
  · exact fun h => .inr ⟨a, t', hm, h⟩

/-- A round that returned did not panic. -/
theorem not_roundFail {table : List E} {t0 t1 t2 : Model.TState}
    (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1)) (h2 : (Model.TM.grindCheck 7).run t1 = some ((), t2)) :
    ¬ roundFail t0 := by
  rintro (hf | ⟨tb, t1', h1', hg⟩)
  · rw [nextScalarsFail_none _ _ hf] at h1; cases h1
  · rw [h1] at h1'
    cases h1'
    rw [grindFail_none hg] at h2; cases h2

theorem left_succ {f j : Nat} (h : j < f) : f - j = f - (j + 1) + 1 := by omega

/-- **The rest after round `j`** (`Rest` at C3 to `RoundIn`'s). -/
theorem rest_a3 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {t0 t1 t2 : Model.TState}
    (hj : j < foldOf cfg ℓ) (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1))
    (h2 : (Model.TM.grindCheck 7).run t1 = some ((), t2)) (h : Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0) :
    Rest X (roundsRestOf X cfg sc ℓ s (j + 1) (roundClaim c table t2.sponge.sample.1 (smp t2).sponge.sample.1)
      (al ++ [t2.sponge.sample.1]) (rs ++ [⟨t2.sponge.sample.1, (smp t2).sponge.sample.1⟩])) (smp (smp t2)) := by
  unfold Rest roundsRestOf at *
  rw [h, left_succ hj, roundsRest_succ _ _ _ _ _ _ _ _ _ _ _ (foldRound_run h1 h2)]

/-- **The panic after round `j`**: the round returned, so its panic is false. -/
theorem prest_a3 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {t0 t1 t2 : Model.TState}
    (hj : j < foldOf cfg ℓ) (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1))
    (h2 : (Model.TM.grindCheck 7).run t1 = some ((), t2)) (h : PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0) :
    PRest X (roundsFailOf X cfg sc ℓ s (j + 1) (roundClaim c table t2.sponge.sample.1 (smp t2).sponge.sample.1)
      (al ++ [t2.sponge.sample.1]) (rs ++ [⟨t2.sponge.sample.1, (smp t2).sponge.sample.1⟩])) (smp (smp t2)) := by
  unfold PRest roundsFailOf at *
  rw [h, left_succ hj]
  exact then_some (foldRound_run h1 h2) (not_roundFail h1 h2)

/-- **`next_scalars(4)`'s `Err`**: the Model is `none` from C3. -/
theorem run_none_ns {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {t0 : Model.TState} (hj : j < foldOf cfg ℓ)
    (h1 : (Model.TM.nextScalars 4).run t0 = none) (h : Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0) :
    X.run = none := by
  unfold Rest roundsRestOf roundsRest at h
  rw [h, left_succ hj]
  generalize afterRounds X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ)
    ((pairsOf cfg).drop (ℓ + 1)) s = K
  have : (Model.foldRoundRust c).run t0 = none := by
    unfold Model.foldRoundRust; rw [StateT.run_bind, h1]; rfl
  rw [Model.foldRoundsRust, StateT.run_bind, StateT.run_bind, this]
  rfl

/-- **`next_scalars(4)`'s `Err` without its panic**: no panic from C3. -/
theorem nofail_ns {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {t0 : Model.TState} (hj : j < foldOf cfg ℓ)
    (h1 : (Model.TM.nextScalars 4).run t0 = none) (hf : ¬ nextScalarsFail 4 t0)
    (h : PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest roundsFailOf at h
  rw [h, left_succ hj]
  rintro (h' | ⟨a, t', ha, -⟩)
  · rcases h' with h' | ⟨tb, t1, h1', -⟩
    · exact hf h'
    · rw [h1] at h1'; cases h1'
  · unfold Model.foldRoundRust at ha
    rw [StateT.run_bind, h1] at ha
    cases ha

/-- **`grind_check(7)`'s `Err`**: the Model is `none` from C3. -/
theorem run_none_gr {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {table : List E} {t0 t1 : Model.TState}
    (hj : j < foldOf cfg ℓ) (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1))
    (h2 : (Model.TM.grindCheck 7).run t1 = none) (h : Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0) :
    X.run = none := by
  unfold Rest roundsRestOf roundsRest at h
  rw [h, left_succ hj]
  generalize afterRounds X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ)
    ((pairsOf cfg).drop (ℓ + 1)) s = K
  have : (Model.foldRoundRust c).run t0 = none := by
    unfold Model.foldRoundRust
    rw [StateT.run_bind, h1]
    show ((Model.TM.grindCheck 7 >>= fun _ => _).run t1) = _
    rw [StateT.run_bind, h2]
    rfl
  rw [Model.foldRoundsRust, StateT.run_bind, StateT.run_bind, this]
  rfl

/-- **`grind_check(7)`'s `Err` without its panic**: no panic from C3. -/
theorem nofail_gr {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {j : Nat} {c : E} {al : List E} {rs : List FoldRound} {table : List E} {t0 t1 : Model.TState}
    (hj : j < foldOf cfg ℓ) (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1))
    (h2 : (Model.TM.grindCheck 7).run t1 = none) (hf : ¬ grindFail 7 t1)
    (h : PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest roundsFailOf at h
  rw [h, left_succ hj]
  rintro (h' | ⟨a, t', ha, -⟩)
  · rcases h' with h' | ⟨tb, t1', h1', hg⟩
    · rw [nextScalarsFail_none _ _ h'] at h1; cases h1
    · rw [h1] at h1'; cases h1'; exact hf hg
  · unfold Model.foldRoundRust at ha
    rw [StateT.run_bind, h1] at ha
    change ((Model.TM.grindCheck 7 >>= fun _ => _).run t1) = _ at ha
    rw [StateT.run_bind, h2] at ha
    cases ha

/-- `next_scalars(4)`'s panic at round `j`'s head is the function's. -/
theorem stop_ns {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {t0 : Model.TState} (hj : j < foldOf cfg ℓ)
    (h : PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0) (hf : nextScalarsFail 4 t0) :
    vsoFail X.t X.d X.cs X.regs := by
  unfold PRest roundsFailOf at h
  rw [h, left_succ hj]
  exact .inl (.inl hf)

/-- `grind_check(7)`'s panic after `next_scalars(4)` returned is the function's. -/
theorem stop_gr {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {table : List E} {t0 t1 : Model.TState} (hj : j < foldOf cfg ℓ)
    (h : PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0)
    (h1 : (Model.TM.nextScalars 4).run t0 = some (table, t1)) (hf : grindFail 7 t1) :
    vsoFail X.t X.d X.cs X.regs := by
  unfold PRest roundsFailOf at h
  rw [h, left_succ hj]
  exact .inl (.inr ⟨table, t1, h1, hf⟩)

/-! ## The budget -/

/-- **The budget covers round `j`'s table**: `roundP (j + 1)` is within `vsoP`. -/
theorem a3_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ j na ng : Nat} (hOk : LvOk X cfg ℓ)
    (hj : j < foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum) (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    roundP X cfg ℓ (j + 1) + grownP na ng ≤ vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hm : (j + 1) * collectP 4 ≤ foldOf cfg ℓ * collectP 4 := Nat.mul_le_mul_right _ hj
  have hge : allocP (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) + (j + 1) * collectP 4 ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP]
    split_ifs
    · simp only [finalP, commonP]; omega
    · simp only [nonFinalP, commonP]; omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf, roundP] at hp hge ⊢
  linarith

/-- **The alphas so far are within `Σ folds`**: `aBefore ℓ + j < aBefore (ℓ + 1)`. -/
theorem a3_na {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ j : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hj : j < foldOf cfg ℓ) (hal : al.length = aBefore cfg ℓ + j) : al.length ≤ cfg.folds.sum := by
  have hl := hOk.2.2.2
  have h1 : aBefore cfg ℓ + foldOf cfg ℓ = (cfg.folds.take (ℓ + 1)).sum := by
    simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, Option.getD_some, List.take_add_one, List.sum_append,
      List.getElem?_eq_getElem hl, Option.toList_some, List.sum_singleton]
  have h2 : (cfg.folds.take (ℓ + 1)).sum ≤ cfg.folds.sum :=
    (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- **The glued claims so far are within `2 (L - 1)`.** -/
theorem a3_ng {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hgl : gl.length = 2 * ℓ) : gl.length ≤ 2 * (cfg.folds.length - 1) := by
  have := hOk.2.2.2
  omega

/-- **`next_scalars(4)` out of room: no room for `vsoP`** (the stop's disjunct). -/
theorem a3_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ j na ng : Nat} (hOk : LvOk X cfg ℓ)
    (hj : j < foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum) (hng : ng ≤ 2 * (cfg.folds.length - 1))
    (h : ¬ Room X.env.alloc (X.τ + (roundP X cfg ℓ j + grownP na ng)) (collectP 4)) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a3_budget hOk hj hna hng
  simp only [roundP] at hb
  rw [show (j + 1) * collectP 4 = j * collectP 4 + collectP 4 from Nat.succ_mul j _] at hb
  unfold Room at h ⊢
  simp only [roundP] at h
  omega

/-! ## The cuts inside the round -/

/-- **`Lv` but the transcript.** -/
def LvN (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (alphas : List E)
    (glued : List Model.GluedClaimRust) (root : List (BitVec 8)) (more : List Hole) (δ : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ glued, GluedFits X cfg ℓ alphas g) ∧
    ∃ bV bS bR bF bA bG, VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ alphas glued root bA bG ∧
    Hp X M (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more) (δ + grownP alphas.length glued.length)

theorem lv_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t : Model.TState}
    {r : Reg → Word} {M : MachineState} (h : LvN X cfg sc ℓ al gl root more δ r M) (hT : Tr X M t) :
    Lv X cfg sc ℓ al gl root more δ t r M := by
  obtain ⟨h1, h2, bV, bS, bR, bF, bA, bG, h3, h4, h5⟩ := h
  exact ⟨h1, h2, bV, bS, bR, bF, bA, bG, h3, h4, h5, hT⟩

/-- **After `next_scalars(4)`'s `Ok`** (label 309): the table `table` at `0x220` owning `bT`, the transcript at `t1`. -/
def N309 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 table bRd bT, (Model.TM.nextScalars 4).run t0 = some (table, t1) ∧
    Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0 ∧ PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0 ∧
    (j < foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ) ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) r M ∧ Tr X M t1 ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧ EVecAtH M (X.at_ 0x220) (table.map Model.limbs) bT ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + j ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    r .x27 = BitVec.ofNat 64 (foldOf cfg ℓ - j)

/-- **On the way to `M` with an `Err` word `w`**: the Model `none` without a panic, the level's frame, locals and
heap with `rounds` the function's last block, `rounds`' pointer in `0x178`, `x23` the allocator's static. -/
def ToM (X : Ctx) (w : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs ∧ w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
    ∃ cfg sc ℓ al gl root bRd δ f rs, LvN X cfg sc ℓ al gl root bRd δ r M ∧ RdAt X M f rs bRd ∧ RpAt X M ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap

/-- **After `next_scalars(4)`'s `Err`** (label 309): `ToM` with the slot's payload, the niche at `0x220`. -/
def N309e (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ToM X (M.getMem (X.at_ 0x228)) r M ∧ M.getMem (X.at_ 0x220) = 0xffffffffffffffff#64 ∧
    r .x24 = 0xffffffffffffffff#64


/-! ## Calls from the frame -/

theorem bottom_le_hi {l : HoleList} {live : List Hole} (hc : Canon l live) (hbt : l.bottom ≤ l.top) :
    l.bottom ≤ l.hi := by
  unfold HoleList.hi topOf
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp only [he, List.getLast?_nil]; exact hbt
  · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hc.hole last (by rw [he]; simp)
    split <;> simp only [Hole.stop] at * <;> omega

/-- **A call's top**: at most its entry's bound plus its drift, with or without room. -/
theorem hi_post {ae : AllocEnv} {h h' : LHeap} {live own live' : List Hole} {τ D : Nat} (hg : GhostOk ae h live)
    (hτ : h.list.hi ≤ τ) (hg' : GhostOk ae h' live') (hr : PostRel live own τ D live') (hbt : ae.bottom ≤ ae.top) :
    h'.list.hi ≤ τ + D := by
  have hb : ae.bottom ≤ τ := by
    have := bottom_le_hi hg.2.2.1 (by rw [hg.1, hg.2.1]; exact hbt)
    rw [hg.1] at this; omega
  by_cases hroom : τ + D ≤ ae.top
  · exact hr.hi_le hg hτ hg' hroom hb
  · have := hg'.2.2.1.hi_le_top
    rw [hg'.2.1] at this; omega

/-- **A frame slot no call from the frame writes**, outside the callee's own outputs. -/
theorem slot_kept {X : Ctx} {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {M m1 : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hk : ∀ a, ¬ HeapW X.env lv [] Out regs M a → m1.getMem a = M.getMem a) (h2 : regs .x2 = X.sp) {o : Nat}
    (ho : o < 0x380) (hout : ¬ Out regs M (X.at_ o)) : m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine hk _ fun hw => ?_
  unfold HeapW MayWriteH at hw
  have e := Ctx.at_toNat hlo hhi ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [h2] at hw
  rcases hw with h | h | h | ⟨h1, h3, -⟩
  · omega
  · exact hout h
  · omega
  · omega

/-- **A frame slot is outside the caller's transcript.** -/
theorem at_not_tr {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat}
    (ho : o < 0x380) : ¬ ((X.regs .x10).toNat ≤ (X.at_ o).toNat ∧
      (X.at_ o).toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize) := by
  have e := Ctx.at_toNat hlo hhi ho
  have hl := X.env.layout
  have hD := hP.1.2.1
  unfold DstOk at hD
  simp only [GenF.Layouts.Transcript.byteSize] at hD ⊢
  omega

/-- **`next_scalars`' write set from the frame** (slot `0x220`): a step's at the entry's top, or the transcript. -/
theorem nsW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x220) (h11 : regs .x11 = X.regs .x10)
    (hw : HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a) :
    StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize) := by
  have e := Ctx.at_toNat hlo hhi (o := 0x220) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  simp only [] at hw
  rw [h2, h10, h11] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl (.inl ⟨h.1, by omega⟩)
  · simp only [GenF.Layouts.ResultVecE.byteSize] at h; exact .inl (.inl ⟨by omega, by omega⟩)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- `M`'s slots `next_scalars(4)` keeps: every frame slot outside its `ResultVecE` at `0x220`. -/
theorem ns_slot {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x220) (h11 : regs .x11 = X.regs .x10) {o : Nat}
    (ho : o + 8 ≤ 0x380) (hs : o + 8 ≤ 0x220 ∨ 0x238 ≤ o) : m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine slot_kept hlo hhi hk h2 (by omega) ?_
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have e2 := Ctx.at_toNat hlo hhi (o := 0x220) (by omega)
  rintro (h | h)
  · rw [h10, e2] at h; simp only [GenF.Layouts.ResultVecE.byteSize] at h; omega
  · rw [h11] at h; exact at_not_tr hP hlo hhi (by omega) h


theorem roundP_succ (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ j : Nat) :
    roundP X cfg ℓ (j + 1) = roundP X cfg ℓ j + collectP 4 := by
  simp only [roundP]
  rw [show (j + 1) * collectP 4 = j * collectP 4 + collectP 4 from Nat.succ_mul j _]
  omega

/-- The slots `RF` and `RpAt` read are outside `next_scalars`' slot. -/
theorem rf_keep {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {M M' : MachineState} (h : RF X cfg ℓ M)
    (hs : ∀ o ∈ [0x78, 0x80, 0xc0, 0xa8, 0xc8], M'.getMem (X.at_ o) = M.getMem (X.at_ o)) : RF X cfg ℓ M' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  exact ⟨⟨hs.1.trans h1, hs.2.1.trans h2, hs.2.2.1.trans h3⟩, hs.2.2.2.1.trans h4, hs.2.2.2.2.trans h5⟩

theorem rp_keep {X : Ctx} {M M' : MachineState} (h : RpAt X M) (h1 : M'.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x178))
    (h2 : M'.getMem (X.at_ 0x298) = M.getMem (X.at_ 0x298)) : RpAt X M' := by
  unfold RpAt at *; rw [h1, h2, h]

/-- **After `next_scalars(4)`'s call** (label 309): `N309` on `Ok`, `N309e` on `Err`. -/
theorem r1_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {t' : Model.TState} {r r' regs : Reg → Word} {M m1 : MachineState}
    {bV bS bR bF bA bG bRd lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hj : j < foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ) (hOk : LvOk X cfg ℓ)
    (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd, b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (roundP X cfg ℓ j + grownP al.length s.glued.length))
    (hTr : Tr X M t') (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hrl : rs.length = j) (hRF : RF X cfg ℓ M)
    (hRp : RpAt X M) (hal : al.length = aBefore cfg ℓ + j)
    (hRest : Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t' ∧ PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t')
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x220) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (roundP X cfg ℓ j + grownP al.length s.glued.length)) (collectP (4#64 : Word).toNat) live' ∧
      match (Model.TM.nextScalars (4#64 : Word).toNat).run t' with
      | some (vs, t'') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          ResultVecEAt m1 (X.sp + 544#64) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
            BitVec.ofNat 64 (collectCap (4#64 : Word).toNat) ∧
          TranscriptAtH X.env m1 (X.regs .x10) t'' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ ResultVecEAt m1 (X.sp + 544#64) none [] ∧
          m1.getMem (X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail (4#64 : Word).toNat t')
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (rE : EReg r' .x22 .x20 c)
    (r27 : r' .x27 = BitVec.ofNat 64 (foldOf cfg ℓ - j)) :
    N309 X cfg sc ℓ s j c al rs r' m1 ∨ N309e X r' m1 := by
  simp only [show (4#64 : Word).toNat = 4 from rfl] at hpost
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd, b ∈ lv := fun b hb =>
    hperm.symm.subset (List.mem_append_left _ hb)
  have hk' : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M m1 := fun a ha =>
    hk a fun hw => ha (nsW hlo hhi h2 h10 h11 hw)
  have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x220 ∨ 0x238 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hs => ns_slot hP hlo hhi hk h2 h10 h11 ho hs
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x220 ∨ 0x238 ≤ o) := by decide
  obtain ⟨hV', hLc'⟩ := lvParts_keepT (r' := r') hlo hP hAt.1
    (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact hsub b (List.mem_append_left _ hb)
      · exact hlv b hb)
    (fun b hb => hfr b (List.mem_append_left _ hb)) hV hLc hk' (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2)
    r2 hc
  have hRd' : RdAt X m1 (foldOf cfg ℓ) rs bRd := RdAt.agree hRd (hsl _ (by decide) (by decide))
    (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide))
    (fun b hb => own_agreeT hAt.1 hlo' hlv hP.2.2.1 hk' (hsub b (List.mem_append_right _ hb))
      (hfr b (List.mem_append_right _ hb)))
  have hRF' : RF X cfg ℓ m1 := rf_keep hRF fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact hsl _ (by decide) (by decide)
  have hRp' : RpAt X m1 := rp_keep hRp (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide))
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have hhi2 := hi_post hAt.1 hhi' hA'.1 hpr hok.2.1
  rcases hrun : (Model.TM.nextScalars 4).run t' with _ | ⟨table, t1⟩ <;> simp only [hrun] at hm
  · obtain ⟨hp', ⟨-, htag⟩, hf0, hnf⟩ := hm
    right
    have e0 : X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = X.at_ 0x228 := by
      rw [show X.sp + 544#64 = X.at_ 0x220 from rfl, X.at_add]; rfl
    have e1 : X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset = X.at_ 0x220 := by
      rw [show X.sp + 544#64 = X.at_ 0x220 from rfl, X.at_add]; rfl
    rw [e0] at hf0
    rw [e1] at htag
    refine ⟨⟨run_none_ns hj.1 hrun hRest.1, nofail_ns hj.1 hrun hnf hRest.2, by rw [hf0]; decide, cfg, sc, ℓ, al,
      s.glued, s.currentRoot, bRd, roundP X cfg ℓ j + collectP 4, foldOf cfg ℓ, rs,
      ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV', hLc', h', live', hA', hp'.trans hperm, hfr, by omega⟩, hRd', hRp',
      rK.1⟩, htag, rK.2.1⟩
  · obtain ⟨bufs, hp', hfrs, hev, -, hT1, hq1⟩ := hm
    left
    refine ⟨t', t1, table, bRd, bufs, hrun, hRest.1, hRest.2, hj,
      ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV', hLc', h', live', hA', ?_, fun b hb => ?_, ?_⟩, ⟨hT1, hq1.trans hTr.2⟩,
      hRd', hev, hrl, hRF', hRp', hal, rK, rE, r27⟩
    · refine hp'.trans ((hperm.append_left bufs).trans (List.perm_iff_count.2 fun a => ?_))
      simp only [List.count_append]
      omega
    · rw [← List.append_assoc] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hfr b hb
      · exact fun hl => hfrs b hb (hlv b hl)
    · rw [roundP_succ]; omega

/-- **The table `next_scalars(4)` returned**: its header's words, its buffer of `cap ≥ 4` elements, its eight words
in a window and aligned. -/
theorem tbl_facts {X : Ctx} {top : Word} {m0 M : MachineState} {a : Word} {table : List E} {bT lv : List Hole}
    {h : LHeap} (hW : WindowsH X.env top m0) (hA : AllocAt X.env.alloc M h lv) (hsub : ∀ b ∈ bT, b ∈ lv)
    (hev : EVecAtH M a (table.map Model.limbs) bT) (hl : table.length = 4) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + 16#64) = 4#64 ∧ 4 ≤ cap ∧
      BodyAtH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) M cap (M.getMem (a + 8#64)) table bT ∧
      ∀ k, k < 8 → inWindow (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)) 8 = true ∧
        (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 ∧
        (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ X.env.alloc.top := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hev
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  simp only [List.length_map, hl] at hle hlen
  rw [hnil, List.append_nil] at hsub ⊢
  simp only [GenF.Layouts.E.byteSize] at hw hbuf ⊢
  refine ⟨cap, hcap, hlen, hle, ⟨by omega, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩,
    fun k hk => ?_⟩
  · have := (he k (by simpa using hk) (by rw [hebl]; simpa using hk)).1
    rw [hptr]
    simpa using this
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
    · omega
    · have hm := hA.1.2.2.1.mem (List.mem_append_right _ (hsub b (by simp)))
      have e1 := hA.1.1
      have e2 := hA.1.2.1
      have := le_alignSize (16 * cap)
      simp only [Hole.stop] at hm
      rw [hptr]
      have ht : (ptr + BitVec.ofNat 64 (8 * k)).toNat = ptr.toNat + 8 * k := toNat_add_ofNat (by omega)
      refine ⟨hW.heap (by rw [ht]; omega) (by rw [ht]; omega), by rw [ht]; omega, by rw [ht]; omega⟩

/-- An element of the table read from its two words. -/
theorem body_val {M : MachineState} {cap : Nat} {ptr : Word} {table : List E} {bT : List Hole}
    (h : BodyAtH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) M cap ptr table bT) {k : Nat}
    (hk : k < table.length) :
    M.getMem (ptr + BitVec.ofNat 64 (16 * k)) = (Model.limbs (table.getD k 0)).1 ∧
      M.getMem (ptr + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (table.getD k 0)).2 := by
  have e := h.2.2.2.2 k hk
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, add_add_ofNat,
    BitVec.add_zero] at e
  rw [List.getD_eq_getElem _ _ hk]
  exact ⟨by simpa using e.1, e.2⟩

/-! ## Stores to the frame -/

/-- A store to a frame slot keeps a word below the stack. -/
theorem sm_low {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {M : MachineState} {o : Nat} {q v : Word} (ho : o < 0x380)
    (hq : q.toNat < X.env.stackLimit.toNat) : (M.setMem (X.sp + BitVec.ofNat 64 o) v).getMem q = M.getMem q :=
  MachineState.getMem_setMem_ne fun h => by
    have e := Ctx.at_toNat hlo hhi ho
    unfold Ctx.at_ at e
    have := congrArg BitVec.toNat h
    omega

/-- A frame slot in the stack below the entry's top. -/
theorem at_stack {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o + 8 ≤ 0x380) :
    X.env.stackLimit.toNat ≤ (X.sp + BitVec.ofNat 64 o).toNat ∧
      (X.sp + BitVec.ofNat 64 o).toNat < (X.regs .x2).toNat := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  unfold Ctx.at_ at e
  omega

/-- **Stores to frame slots outside `lvSlots`** keep `LvN`, the transcript and the blocks of `more`. -/
theorem lvN_stores {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {t : Model.TState}
    {r r' : Reg → Word} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : LvN X cfg sc ℓ al gl root more δ r M) (hT : Tr X M t)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M')
    (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    LvN X cfg sc ℓ al gl root more δ r' M' ∧ Tr X M' t ∧
      ∀ b ∈ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  obtain ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi'⟩⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hk' : FrameW (StepW X.env lv (X.regs .x2)) M M' := hk.mono fun a ha => .inl ha
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hV', hLc', hT'⟩ := lvParts_keep (r' := r') hlo hae hP hAt
    (fun b hb => hperm.symm.subset (by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ hb)
      · exact List.mem_append_right _ hb)) hV hLc hT hk' hsl h2 hc
  have hA' : AllocAt X.env.alloc M' g lv := allocAt_keep hAt hk fun a ha => ⟨by omega, by omega⟩
  exact ⟨⟨h1, h2', bV, bS, bR, bF, bA, bG, hV', hLc', ⟨g, lv, hA', hperm, hfr, hhi'⟩⟩, hT',
    fun b hb => blk_agree hAt hlo' hk' (hperm.symm.subset (by simp [hb]))⟩

/-- **A table's buffer kept** where its block agrees. -/
theorem body_agree {M M' : MachineState} {cap : Nat} {ptr : Word} {table : List E} {bT : List Hole}
    (h : BodyAtH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) M cap ptr table bT)
    (hb : ∀ b ∈ bT, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    BodyAtH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) M' cap ptr table bT :=
  BodyAtH.agree h (by decide) hb fun p x hp ha he => by
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
    exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- **The allocator kept by a call that writes only its stack and the caller's transcript** (`StackW`'s write set):
the transcript lies outside the free holes and the static data. -/
theorem allocAt_callW {X : Ctx} {g : LHeap} {lv : List Hole} {M M' : MachineState} (hAt : AllocAt X.env.alloc M g lv)
    (hlv : ∀ b ∈ X.live, b ∈ lv) (hOT : OffFree X.env X.live (X.regs .x10) GenF.Layouts.Transcript.byteSize)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M') :
    AllocAt X.env.alloc M' g lv := by
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  refine Auto.allocAt_frame hAt hk fun a ha => ?_
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h2 hOT
    rcases hOT with h | ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
    · omega
    · exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
    · have hm := hAt.1.2.2.1.mem (List.mem_append_right _ (hlv b hb))
      have e1 := hAt.1.1
      have e2 := hAt.1.2.1
      simp only [Hole.stop] at hm
      exact Auto.keepA_live hAt.1 (by omega) (hlv b hb) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **`Lv`'s parts but the transcript kept by such a call**, and the blocks of `more`. -/
theorem lvN_callW {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hN : LvN X cfg sc ℓ al gl root more δ r M)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    LvN X cfg sc ℓ al gl root more δ r' M' ∧ ∀ b ∈ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  obtain ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi'⟩⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hOT := hP.2.2.1
  have hk' : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M' :=
    hk.mono fun a ha => ha.elim (fun h => .inl (.inl h)) .inr
  obtain ⟨hV', hLc'⟩ := lvParts_keepT hlo hP hAt.1 (fun b hb => hperm.symm.subset (by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ hb)
      · exact List.mem_append_right _ hb)) (fun b hb => hfr b (List.mem_append_left _ hb)) hV hLc hk' hsl h2 hc
  exact ⟨⟨h1, h2', bV, bS, bR, bF, bA, bG, hV', hLc', ⟨g, lv, allocAt_callW hAt hlv hOT hk, hperm, hfr, hhi'⟩⟩,
    fun b hb => own_agreeT hAt.1 hlo' hlv hOT hk' (hperm.symm.subset (by simp [hb])) (hfr b (by simp [hb]))⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}


/-- **Before `grind_check(7)`** (label 337): the table read, its `Vec` in `0x1c0`, `0x118` (`RoundIn`'s), `u0` in
`0x1e0`, `0x1e8`, `w`, `c0`, `c1` in registers, `f - j` in `0x1b8`. -/
def N337 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 table bRd bT, (Model.TM.nextScalars 4).run t0 = some (table, t1) ∧
    Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0 ∧ PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0 ∧
    (j < foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ) ∧ table.length = 4 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) r M ∧ Tr X M t1 ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧
    SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + j ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧ EReg r .x19 .x21 (table.getD 1 0) ∧ EReg r .x26 .x18 (table.getD 2 0) ∧
    EReg r .x8 .x9 (table.getD 3 0) ∧ M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j)


theorem fw_store {P : Word → Prop} {M M' : MachineState} {q v : Word} (h : FrameW P M M') (hq : P q) :
    FrameW P M (M'.setMem q v) := fun a ha => by
  rw [MachineState.getMem_setMem_ne fun e => ha (by subst e; exact hq)]
  exact h a ha

/-- The slots `N337` adds to `N309`'s, which `Lv`, `RdAt`, `RF` and `RpAt` do not read. -/
def a3Slots : List Nat := [0x1c0, 0x1b8, 0x1e0, 0x1e8, 0x118]

/-- **`N337` from the state after the loads and the stores** of labels 309 to 336. -/
theorem n337_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {t0 t1 : Model.TState} {table : List E} {bRd bT : List Hole}
    {cap : Nat} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hrun : (Model.TM.nextScalars 4).run t0 = some (table, t1))
    (hRs : Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0) (hPRs : PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0)
    (hj : j < foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ) (htl : table.length = 4)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) r M) (hTr : Tr X M t1)
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hrl : rs.length = j) (hRF : RF X cfg ℓ M) (hRp : RpAt X M)
    (hal : al.length = aBefore cfg ℓ + j)
    (hcap : M.getMem (X.at_ 0x220) = BitVec.ofNat 64 cap)
    (hbody : BodyAtH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) M cap (M.getMem (X.at_ 0x228))
      table bT)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ∉ a3Slots → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (w1c0 : M2.getMem (X.at_ 0x1c0) = M.getMem (X.at_ 0x220))
    (w118 : M2.getMem (X.at_ 0x118) = M.getMem (X.at_ 0x228))
    (w1b8 : M2.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j))
    (w1e0 : M2.getMem (X.at_ 0x1e0) = (Model.limbs (table.getD 0 0)).1)
    (w1e8 : M2.getMem (X.at_ 0x1e8) = (Model.limbs (table.getD 0 0)).2)
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (rE : EReg r' .x22 .x20 c) (r1 : EReg r' .x19 .x21 (table.getD 1 0))
    (r3 : EReg r' .x26 .x18 (table.getD 2 0)) (r4 : EReg r' .x8 .x9 (table.getD 3 0)) :
    N337 X cfg sc ℓ s j c al rs r' M2 := by
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ a3Slots := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) r2 hc
  have sl : ∀ o, o + 8 ≤ 0x380 → o ∉ a3Slots → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  refine ⟨t0, t1, table, bRd, bT, hrun, hRs, hPRs, hj, htl, hN', hT',
    RdAt.agree hRd (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun b hb => hag b (List.mem_append_left _ hb)), ⟨cap, by rw [w1c0, hcap], trivial, ?_⟩, hrl,
    rf_keep hRF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide),
    rp_keep hRp (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)), hal, rK, rE, ⟨w1e0, w1e8⟩, r1, r3, r4,
    w1b8⟩
  rw [w118]
  exact body_agree hbody fun b hb => hag b (List.mem_append_right _ hb)

-- The symbolic run through `next_scalars`' contract at the call.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
theorem a3_r1 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k309 : ∀ r M, N309 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 618 r M)
    (k309e : ∀ r M, N309e X r M → AtV p i Q ret top rest 618 r M) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) (hC : C3At X cfg sc ℓ s j c al rs t' r M) : AtV p i Q ret top rest 608 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hj, ⟨bRd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩, hTr⟩, hRd⟩, hrl, hRF,
    ⟨k23, k24, k25⟩, ⟨e22, e20⟩, e27, hRp, hal, hgl, hRest⟩ := hC
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hts := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    exact tslot_of (o := 0x220) (n := 24) hP hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
      (by rw [hx2]; omega) (by rw [hx2]; omega) (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 (And.intro e20 e27)))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [618] with [hL]
    using [F.hNs t' X.bs lv [] (X.τ + (roundP X cfg ℓ j + grownP al.length s.glued.length))]
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hts.1
  · exact hts.2.1.1
  · exact hts.2.1.2.2.1
  · exact hts.2.1.2.2.2
  · exact hts.2.2.1
  · exact hts.2.2.2.1
  · exact hts.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.2
  · exact ⟨g, hAt, by simp, hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (4#64 : Word).toNat = 4 from rfl] at hs
    rcases hs with hr | hf
    · exact hS fr st r' m' ⟨h10, .inl (a3_room hOk hj (a3_na hOk hj hal) (a3_ng hOk hgl) hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (stop_ns hj hRest.2 hf)⟩ ha
  · have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
      have hwf := hW.winFacts
      unfold WinFacts at hwf
      have := F.al
      rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
      have hwf := hW.winFacts
      unfold WinFacts at hwf
      rw [hx2]; omega
    rcases r1_post hP hlo hhi2 ⟨hj, hgl⟩ hOk hG hV hLc hAt hperm hfr hhi hTr hRd hrl hRF hRp hal hRest rfl rfl rfl
      hret1_14 hret1_17 hret1_16 (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
      ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x20 ..⟩ (Tactic.rf_get_x27 ..) with h | h
    · exact k309 _ _ h
    · exact k309e _ _ h

-- The symbolic run through the table's reads and the stores of labels 309 to 336.
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
theorem a3_r2 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k337 : ∀ r M, N337 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 674 r M) (r : Reg → Word)
    (M : MachineState) (hC : N309 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 618 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, table, bRd, bT, hrun, hRs, hPRs, hj, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩, hTr, hRd, hev, hrl, hRF, hRp, hal, ⟨k23, k24, k25⟩, ⟨e22, e20⟩, e27⟩ := hC
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hWM : WindowsH X.env top M := hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htl : table.length = 4 := Model.Returns.nextScalars 4 t0 table t1 hrun
  obtain ⟨cap, hcap, hlen, hc4, hbody, hwin⟩ := tbl_facts hW hAt
    (fun b hb => hperm.symm.subset (by simp [hb])) hev htl
  have e8 : X.at_ 0x220 + 8#64 = X.sp + 552#64 := by
    unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
  have e16 : X.at_ 0x220 + 16#64 = X.sp + 560#64 := by
    unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
  rw [e8] at hwin hbody
  rw [e16] at hlen
  have w0 := hwin 0 (by decide)
  have w1 := hwin 1 (by decide)
  have w2 := hwin 2 (by decide)
  have w3 := hwin 3 (by decide)
  have w4 := hwin 4 (by decide)
  have w5 := hwin 5 (by decide)
  have w6 := hwin 6 (by decide)
  have w7 := hwin 7 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3 w4 w5 w6 w7
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 (And.intro e20 e27)))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [674]
  · exfalso
    rw [show X.sp + 544#64 = X.at_ 544 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    simp only [GenF.Layouts.E.byteSize] at this
    omega
  · exact w0.1
  · exact w1.1
  · exact w2.1
  · exact w3.1
  · exact w4.1
  · exact w5.1
  · exact w6.1
  · exact w7.1
  · have hae := F.hae
    have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have hal16 := F.al
    have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
    refine k337 _ _ (n337_of hlo hae hP hrun hRs hPRs hj htl
      ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩ hTr hRd hrl hRF hRp hal hcap hbody
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · exact fw_store (fw_store (fw_store (fw_store (fw_store (fun _ _ => rfl)
        (at_stack hlo hhi2 (o := 448) (by decide))) (at_stack hlo hhi2 (o := 440) (by decide)))
        (at_stack hlo hhi2 (o := 480) (by decide))) (at_stack hlo hhi2 (o := 488) (by decide)))
        (at_stack hlo hhi2 (o := 280) (by decide))
    · intro o ho hn
      simp only [a3Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      unfold Ctx.at_
      rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega)]
    · simp only [MachineState.code_setMem]
    all_goals
      obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
      have q0 := w0.2.2
      have q1 := w1.2.2
      have q2 := w2.2.2
      have q3 := w3.2.2
      have q4 := w4.2.2
      have q5 := w5.2.2
      have q6 := w6.2.2
      have q7 := w7.2.2
      replace q0 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q0) af3
      replace q1 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q1) af3
      replace q2 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q2) af3
      replace q3 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q3) af3
      replace q4 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q4) af3
      replace q5 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q5) af3
      replace q6 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q6) af3
      replace q7 : _ < X.env.stackLimit.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (by decide)) q7) af3
      have b0 := body_val hbody (k := 0) (by omega)
      have b1 := body_val hbody (k := 1) (by omega)
      have b2 := body_val hbody (k := 2) (by omega)
      have b3 := body_val hbody (k := 3) (by omega)
      simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at b0 b1 b2 b3
      simp (disch := first | decide | assumption | omega) only [Ctx.at_, sm_off, sm_low hlo hhi2,
        MachineState.getMem_setMem_eq, Kp, EReg, Tactic.rf_get_x2, Tactic.rf_get_x8, Tactic.rf_get_x9,
        Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
        Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, b0.1, b0.2, b1.1, b1.2, b2.1,
        b2.2, b3.1, b3.2, and_self]
  all_goals (rw [hlen] at hc; exact absurd hc (by decide))

/-- **`M` from `ToM`**: the word in `x22`, `rounds`' pointer loaded from `0x178`. -/
theorem mAt_toM {X : Ctx} {w : Word} {r r' : Reg → Word} {M : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : ToM X w r M) (h2 : r' .x2 = X.sp)
    (h23 : r' .x23 = r .x23) (h22 : r' .x22 = w) (h21 : r' .x21 = M.getMem (X.at_ 0x178)) : MAt X r' M := by
  obtain ⟨hrun, hnf, hw, cfg, sc, ℓ, al, gl, root, bRd, δ, f, rs,
    ⟨-, -, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, -, -⟩⟩, hRd, hRp, h23'⟩ := h
  exact mAt_of hP.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨⟨h2, hV.1.2⟩, hV.2⟩ hLc hAt hperm hRd (h21.trans hRp) (h23.trans h23')
    ⟨fun he => (hw (h22 ▸ he)).elim, fun _ => hrun, fun _ => hnf⟩

set_option rv_sym.heap true in
/-- **A3's `Err` exit after `next_scalars(4)`** (labels 309 to 312, 1311, 1312, 1325): to `M`. -/
theorem a3_r2e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kM : ∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) (r : Reg → Word) (M : MachineState)
    (hC : N309e X r M) : AtV p i Q ret top rest 618 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hT, h220, h24⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := by
    obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩ := hT
    exact hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hR := And.intro h2 h24
  unfold AtV
  rv_introT hR
  have hWM : WindowsH X.env top M := F.win.after (by
    obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩ := hT
    exact hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  rv_symTH hp stop [626, 2652]
  · exact kM _ _ (mAt_toM hP hT (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x21 ..))
  · exact absurd h220 hc

/-- **After `grind_check(7)`'s `Ok`** (label 342): `N337`'s facts with the transcript at `t2`. -/
def N342 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 t2 table bRd bT, (Model.TM.nextScalars 4).run t0 = some (table, t1) ∧
    (Model.TM.grindCheck 7).run t1 = some ((), t2) ∧
    Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0 ∧ PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0 ∧
    (j < foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ) ∧ table.length = 4 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) r M ∧ Tr X M t2 ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧
    SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + j ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧ EReg r .x19 .x21 (table.getD 1 0) ∧ EReg r .x26 .x18 (table.getD 2 0) ∧
    EReg r .x8 .x9 (table.getD 3 0) ∧ M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j)

/-- **After `grind_check(7)`'s `Err`** (label 1313): the word in `x10`, the Model `none` without a panic, the table's
`Vec` still owned. -/
def E1313 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs ∧ r .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
    ∃ cfg sc ℓ al gl root bRd bT δ f rs table, LvN X cfg sc ℓ al gl root (bRd ++ bT) δ r M ∧
    RdAt X M f rs bRd ∧ RpAt X M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ table.length = 4 ∧
    SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT

/-- **A frame slot kept by a call writing its stack below `X.sp` and the caller's transcript.** -/
theorem callW_slot {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    {M M' : MachineState} (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    {o : Nat} (ho : o < 0x380) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have e := Ctx.at_toNat hlo hhi ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  exact hk _ fun h => h.elim (fun h => by omega) (at_not_tr hP hlo hhi ho)

/-- **The round's state kept by such a call**: `LvN`, `rounds`, the table's `Vec`, every frame slot. -/
theorem round_callW {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {bRd bT : List Hole} {δ f : Nat}
    {rs : List FoldRound} {table : List E} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hN : LvN X cfg sc ℓ al gl root (bRd ++ bT) δ r M) (hRd : RdAt X M f rs bRd)
    (hV : SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    LvN X cfg sc ℓ al gl root (bRd ++ bT) δ r' M' ∧ RdAt X M' f rs bRd ∧
      SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M' 0x1c0 0x118 none table bT ∧
      ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have sl : ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => callW_slot hP hlo hhi hk ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  obtain ⟨hN', hag⟩ := lvN_callW hlo hP hN (hk.mono fun a ha => ha.elim (fun h => .inl ⟨h.1, by omega⟩) .inr)
    (fun o ho => sl o (by simp only [lvSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) h2 hc
  refine ⟨hN', RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide))
    (fun b hb => hag b (List.mem_append_left _ hb)), ?_, sl⟩
  refine SlotsVecH.agree hV (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
    (fun b hb => hag b (List.mem_append_right _ hb)) fun p x hp ha he => ?_
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
  exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
    (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

set_option rv_sym.heap true in
/-- **`grind_check(7)`** (labels 337 to 341): to `N342`, `E1313` or the stop. -/
theorem a3_r3 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k342 : ∀ r M, N342 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 684 r M)
    (k1313 : ∀ r M, E1313 X r M → AtV p i Q ret top rest 2626 r M) (r : Reg → Word)
    (M : MachineState) (hC : N337 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 674 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, table, bRd, bT, hrun, hRs, hPRs, hj, htl, hN, hTr, hRd, hV, hrl, hRF, hRp, hal, ⟨k23, k24, k25⟩,
    ⟨e22, e20⟩, hu0, ⟨e19, e21⟩, ⟨e26, e18⟩, ⟨e8, e9⟩, h1b8⟩ := hC
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hVF, -⟩ := id hN
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hFr.1
  have hpre := trPre_of hP hTr (by rw [hx2]; omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  have hR := And.intro h2 (And.intro k25 (And.intro k24 k23))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [684, 2626] with [hL] using [F.hGr t1 X.bs]
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hpre.1
  · exact hpre.2.2.1
  · exact hpre.2.2.2
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hf⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (7#64 : Word).toNat = 7 from rfl] at hf
    exact hS fr st r' m' ⟨h10, .inr (stop_gr hj.1 hPRs hrun hf)⟩ ha
  all_goals
    rw [show (7#64 : Word).toNat = 7 from rfl] at hret1_16
    obtain ⟨hN', hRd', hV', sl⟩ := round_callW hP hlo hhi2 hN hRd hV hret1_14 (Tactic.rf_get_x2 ..) hret1_17
    rcases hgg : (Model.TM.grindCheck 7).run t1 with _ | ⟨⟨⟩, t2⟩ <;> rw [hgg] at hret1_16
  · exact k1313 _ _ ⟨run_none_gr hj.1 hrun hgg hRs, nofail_gr hj.1 hrun hgg hret1_16.2 hPRs,
      fun h => GrindCheckC.err_ne_ok hret1_16.1 ((Tactic.rf_get_x10 ..).symm.trans h), cfg, sc, ℓ, al, s.glued,
      s.currentRoot, bRd, bT, _, _, rs, table, hN', hRd', rp_keep hRp (sl _ (by decide)) (sl _ (by decide)),
      Tactic.rf_get_x23 .., htl, hV'⟩
  · exact absurd (hret1_16.1.trans (by decide)) hc
  · exact absurd (hc.trans (by decide)) (GrindCheckC.err_ne_ok hret1_16.1)
  · exact k342 _ _ ⟨t0, t1, t2, table, bRd, bT, hrun, hgg, hRs, hPRs, hj, htl, hN',
      ⟨hret1_16.2.1, hret1_16.2.2.trans hTr.2⟩, hRd', hV', hrl,
      rf_keep hRF (fun o ho => sl o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)),
      rp_keep hRp (sl _ (by decide)) (sl _ (by decide)), hal,
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩,
      ⟨(Tactic.rf_get_x22 ..).trans e22, (Tactic.rf_get_x20 ..).trans e20⟩,
      ⟨(sl _ (by decide)).trans hu0.1, (sl _ (by decide)).trans hu0.2⟩,
      ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩,
      ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩,
      ⟨(Tactic.rf_get_x8 ..).trans e8, (Tactic.rf_get_x9 ..).trans e9⟩, (sl _ (by decide)).trans h1b8⟩

/-- **A frame slot is outside the write set of a step whose stack top is `X.sp`.** -/
theorem slot_nW {X : Ctx} {lv : List Hole} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) : ¬ StepW X.env lv X.sp (X.at_ o) := by
  have e := Ctx.at_toNat hlo hhi ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  unfold StepW MayWriteH
  rintro (h | h | h | ⟨h1, h2, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- **`M` after the table's free** (labels 1314 to 1325): the allocator without the table's block, the level's frame,
locals and `rounds` kept. -/
theorem mAt_dealloc {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {bV bS bR bF bA bG bRd : List Hole} {b : Hole}
    {lv : List Hole} {g' : LHeap} {f : Nat} {rs : List FoldRound} {r r' : Reg → Word} {M M2 : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]) ++ X.live))
    (hfr : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]), c ∉ X.live)
    (hRd : RdAt X M f rs bRd) (hRp : RpAt X M) (hA2 : AllocAt X.env.alloc M2 g' (lv.erase b))
    (hk : FrameW (fun a => StepW X.env (lv.erase b) X.sp a ∨ a = BitVec.ofNat 64 X.env.alloc.heap) M M2)
    (hc : M2.code = M.code) (h2 : r' .x2 = X.sp) (h21 : r' .x21 = M2.getMem (X.at_ 0x178))
    (h23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (hR : Res X (r' .x22) M2) : MAt X r' M2 := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpe : (lv.erase b).Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live) := by
    have h3 : (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ [b]) ++ X.live).Perm
        (b :: (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live)) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_middle (l₁ := bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd) (a := b) (l₂ := X.live))
    have h4 := h3.erase b
    rw [List.erase_cons_head] at h4
    exact (hperm.erase b).trans h4
  have hlv : ∀ c ∈ X.live, c ∈ lv.erase b := fun c hc => hpe.symm.subset (List.mem_append_right _ hc)
  have hk' : FrameW (fun a => StepW X.env (lv.erase b) (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M2 := hk.mono fun a ha => .inl (by
    rcases ha with h | rfl
    · unfold StepW MayWriteH at h ⊢
      rcases h with h | h | h | h
      · exact .inl ⟨h.1, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl ⟨by rw [hAd], by rw [hAd]; omega⟩)))
  have sl : ∀ o, o < 0x380 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hk _ fun h => by
    rcases h with h | h
    · exact slot_nW hlo hhi ho h
    · have e := Ctx.at_toNat hlo hhi ho
      have := congrArg BitVec.toNat h
      omega
  obtain ⟨hV', hLc'⟩ := lvParts_keepT hlo hP hA2.1 (fun c hc => hpe.symm.subset (by
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact List.mem_append_right _ hc)) (fun c hc => hfr c (List.mem_append_left _ hc)) hV hLc hk'
    (fun o ho => sl o (by simp only [lvSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) h2 hc
  have hRd' := RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) fun c hc =>
    own_agreeT hA2.1 hlo' hlv hP.2.2.1 hk' (hpe.symm.subset (by simp [hc]))
      (hfr c (by simp [hc]))
  exact mAt_of hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hV' hLc' hA2 hpe hRd'
    (h21.trans (rp_keep hRp (sl _ (by decide)) (sl _ (by decide)))) h23 hR

-- The symbolic run through the table's `deallocate` and the frame back to `M`.
set_option maxHeartbeats 550000 in
set_option rv_sym.heap true in
/-- **A3's `Err` exit after `grind_check(7)`** (labels 1313 to 1325): the table freed, to `M`. -/
theorem a3_r3e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kM : ∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) (r : Reg → Word) (M : MachineState)
    (hC : E1313 X r M) : AtV p i Q ret top rest 2626 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hrn, hnf, hw, cfg, sc, ℓ, al, gl, root, bRd, bT, δ, f, rs, table, hN, hRd, hRp, h23, htl, hV⟩ := hC
  obtain ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩⟩ := hN
  obtain ⟨cap, hcap, -, hlen, hcl, hpl, hbuf, -⟩ := hV
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hWM : WindowsH X.env top M := hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [htl] at hlen
  simp only [GenF.Layouts.E.byteSize] at hpl hbuf
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hb : b ∈ lv := hperm.symm.subset (by simp)
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  have hc16 : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hcl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hR := And.intro h2 h23
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2652] with [hL] using [hgD]
  · exfalso
    rw [show X.sp + 448#64 = X.at_ 448 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
    simp at this
    omega
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact ⟨hA⟩
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hba.symm
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [show X.sp + 448#64 = X.at_ 448 from rfl, hcap, hc16, hbs]
  · refine kM _ _ (mAt_dealloc hP hlo hhi2 hae hVF hLc hperm hfr hRd hRp hret1_18.get (fun a ha => ?_)
      (by simp only [MachineState.code_setMem]; exact hret1_19) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x23 ..) ⟨fun he => (hw ((Tactic.rf_get_x22 ..).symm.trans he)).elim, fun _ => hrn,
        fun _ => hnf⟩)
    simp only [not_or] at ha
    rw [MachineState.getMem_setMem_ne ha.2]
    exact hret1_14 a ha.1

/-- **What the round keeps from label 346 to 368**: the Model's steps of the table read and the grinding check, the
level's parts with `rounds` and the table, the round's slots (`RoundIn`'s), `x24`, `x25` and the table's `w`, `c0`. -/
def RB (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (t0 t1 t2 : Model.TState) (table : List E) (r : Reg → Word)
    (M : MachineState) : Prop :=
  (Model.TM.nextScalars 4).run t0 = some (table, t1) ∧ (Model.TM.grindCheck 7).run t1 = some ((), t2) ∧
    Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t0 ∧ PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t0 ∧
    (j < foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ) ∧ table.length = 4 ∧
    (∃ bRd bT, LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧
      SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT) ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ al.length = aBefore cfg ℓ + j ∧ ESl X M 0x1d0 0x1c8 c ∧
    ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧ M.getMem (X.at_ 0x178) = (Model.limbs (table.getD 3 0)).2 ∧
    M.getMem (X.at_ 0x190) = (Model.limbs (table.getD 3 0)).1 ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x25 = X.regs .x10 ∧ EReg r .x19 .x21 (table.getD 1 0) ∧ EReg r .x26 .x18 (table.getD 2 0)

/-- **Before sampling `alpha`** (label 346): the transcript at `t2`. -/
def N346 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 t2 table, RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M ∧ Tr X M t2

/-- **`alpha` from `duplex`** (label 352): no challenge waits, the tag cleared. -/
def N352 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 t2 table, RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M ∧ Tr X M t2 ∧ t2.sponge.ground = none

/-- **`beta` from `duplex`** (label 363): `alpha` sampled into `x8`, `x27`, no challenge waits. -/
def N363 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 t2 table, RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M ∧ Tr X M (smp t2) ∧
    (smp t2).sponge.ground = none ∧ EReg r .x8 .x27 t2.sponge.sample.1

/-- **`RB` kept by a call writing its stack below `X.sp` and the caller's transcript.** -/
theorem rb_callW {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {t0 t1 t2 : Model.TState} {table : List E} {r r' : Reg → Word}
    {M M' : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h : RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) (h24 : r' .x24 = 0xffffffffffffffff#64)
    (h25 : r' .x25 = X.regs .x10) (h19 : EReg r' .x19 .x21 (table.getD 1 0))
    (h26 : EReg r' .x26 .x18 (table.getD 2 0)) : RB X cfg sc ℓ s j c al rs t0 t1 t2 table r' M' := by
  obtain ⟨h1, hg, hRs, hPRs, hj, htl, ⟨bRd, bT, hN, hRd, hV⟩, hrl, hRF, hal, ⟨c1, c2⟩, ⟨u1, u2⟩, w1, w2, w3, -, -,
    -, -⟩ := h
  obtain ⟨hN', hRd', hV', sl⟩ := round_callW hP hlo hhi hN hRd hV hk h2 hc
  exact ⟨h1, hg, hRs, hPRs, hj, htl, ⟨bRd, bT, hN', hRd', hV'⟩, hrl,
    rf_keep hRF (fun o ho => sl o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)), hal,
    ⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2⟩, ⟨(sl _ (by decide)).trans u1,
    (sl _ (by decide)).trans u2⟩, (sl _ (by decide)).trans w1, (sl _ (by decide)).trans w2,
    (sl _ (by decide)).trans w3, h24, h25, h19, h26⟩

/-- **C3a from `RB`** with the transcript after both samples and `alpha`, `beta` in their registers. -/
theorem c3a_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {t0 t1 t2 : Model.TState} {table : List E} {r : Reg → Word}
    {M : MachineState} (h : RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M) (hT : Tr X M (smp (smp t2)))
    (ha : EReg r .x8 .x27 t2.sponge.sample.1) (hb : EReg r .x23 .x9 (smp t2).sponge.sample.1) :
    C3aAt X cfg sc ℓ s j c al rs table t2.sponge.sample.1 (smp t2).sponge.sample.1 (smp (smp t2)) r M := by
  obtain ⟨h1, hg, hRs, hPRs, hj, htl, ⟨bRd, bT, hN, hRd, hV⟩, hrl, hRF, hal, hc, hu, w1, w2, w3, k24, k25,
    e19, e26⟩ := h
  exact ⟨⟨hj.1, htl, ⟨bRd, bT, lv_of hN hT, hRd, hV⟩, hrl, hRF, hc, hu, w1, w3, hal, hj.2, rest_a3 hj.1 h1 hg hRs,
    prest_a3 hj.1 h1 hg hPRs⟩, ha, hb, e19, e26, w2, k24, k25⟩

/-- **`N346` from `N342`'s state after the stores** of labels 342 to 345. -/
theorem n346_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {j : Nat}
    {c : E} {al : List E} {rs : List FoldRound} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : N342 X cfg sc ℓ s j c al rs r M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ∉ [0x178, 0x190, 0x1d0, 0x1c8] → M2.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : M2.code = M.code) (w178 : M2.getMem (X.at_ 0x178) = r .x9) (w190 : M2.getMem (X.at_ 0x190) = r .x8)
    (w1d0 : M2.getMem (X.at_ 0x1d0) = r .x22) (w1c8 : M2.getMem (X.at_ 0x1c8) = r .x20) (h2 : r' .x2 = X.sp)
    (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21)
    (h26 : r' .x26 = r .x26) (h18 : r' .x18 = r .x18) : N346 X cfg sc ℓ s j c al rs r' M2 := by
  obtain ⟨t0, t1, t2, table, bRd, bT, hrun, hgr, hRs, hPRs, hj, htl, hN, hTr, hRd, hV, hrl, hRF, -, hal,
    ⟨-, k24, k25⟩, ⟨e22, e20⟩, ⟨u1, u2⟩, ⟨e19, e21⟩, ⟨e26, e18⟩, ⟨e8, e9⟩, h1b8⟩ := h
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ [0x178, 0x190, 0x1d0, 0x1c8] := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) h2 hc
  have sl : ∀ o, o + 8 ≤ 0x380 → o ∉ [0x178, 0x190, 0x1d0, 0x1c8] → M2.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    hsl
  refine ⟨t0, t1, t2, table, ⟨hrun, hgr, hRs, hPRs, hj, htl, ⟨bRd, bT, hN',
    RdAt.agree hRd (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun b hb => hag b (List.mem_append_left _ hb)), ?_⟩, hrl,
    rf_keep hRF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide) (by decide),
    hal, ⟨w1d0.trans e22, w1c8.trans e20⟩, ⟨(sl _ (by decide) (by decide)).trans u1,
      (sl _ (by decide) (by decide)).trans u2⟩, w178.trans e9, w190.trans e8,
    (sl _ (by decide) (by decide)).trans h1b8, h24.trans k24, h25.trans k25, ⟨h19.trans e19, h21.trans e21⟩,
    ⟨h26.trans e26, h18.trans e18⟩⟩, hT'⟩
  refine SlotsVecH.agree hV (by decide) (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
    (fun o h => by cases h) (fun b hb => hag b (List.mem_append_right _ hb)) fun p x hp ha he => ?_
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he hp ha ⊢
  exact ⟨(agree_word ha (k := 0) (by omega) (by omega) (by omega)).trans he.1,
    (agree_word ha (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

set_option rv_sym.heap true in
/-- **The round's slots** (labels 342 to 345): to `N346`. -/
theorem a3_r4a1 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k346 : ∀ r M, N346 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 692 r M) (r : Reg → Word)
    (M : MachineState) (hC : N342 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 684 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hW := F.win
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hp := F.hp
  have h2 : r .x2 = X.sp := by
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩ := hC
    exact hV.1.1
  have hWM : WindowsH X.env top M := hW.after (by
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩ := hC
    exact hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  unfold AtV
  rv_introT h2
  rv_symTH hp stop [692]
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  refine k346 _ _ (n346_of hlo F.hae hP hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x25 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x18 ..))
  · exact fw_store (fw_store (fw_store (fw_store (fun _ _ => rfl)
      (at_stack hlo hhi2 (o := 376) (by decide))) (at_stack hlo hhi2 (o := 400) (by decide)))
      (at_stack hlo hhi2 (o := 464) (by decide))) (at_stack hlo hhi2 (o := 456) (by decide))
  · intro o ho hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    unfold Ctx.at_
    rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
      sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega)]
  · simp only [MachineState.code_setMem]
  all_goals simp (disch := omega) only [Ctx.at_, sm_off, MachineState.getMem_setMem_eq]

/-- **The caller's transcript's place** (`TranscPre`'s `DstOk`, its sponge's alignment): on the caller's stack, or in
the heap, below the static data. -/
theorem tr_win {X : Ctx} {top : Word} {m : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) :
    (X.regs .x10).toNat % 8 = 0 ∧
    (top.toNat ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 360 ≤ X.env.stackLimit.toNat) ∧
    (X.regs .x10).toNat + 360 ≤ 0xc0000000 ∧ (top.toNat ≤ (X.regs .x10).toNat ∨
      (0x10000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 360 ≤ 0x78000000 ∧
        (X.regs .x10).toNat + 360 ≤ X.env.staticLo.toNat)) := by
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsa := (TranscriptStep.sponge0 hP.1.1).aligned
  simp only [Layouts.Sponge.byteAlign] at hsa
  have hd := hP.1.2.1
  unfold DstOk at hd
  rw [hx2] at hd
  simp only [GenF.Layouts.Transcript.byteSize] at hd
  omega

/-- **The proof's blocks lie apart from the caller's transcript.** -/
theorem tr_bs {X : Ctx} {M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t) :
    ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x10).toNat ∨
      (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := fun b hb => by
  have h1 := hP.1.2.2.2 b hb
  have := hT.1.proof.heap b hb
  unfold InHeapB at this
  unfold Apart at h1
  have hl := X.env.layout
  have := X.env.stackLimit.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- **The tag cleared where no challenge waits** keeps `Tr`. -/
theorem tr_clear {X : Ctx} {M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t)
    (hg : t.sponge.ground = none) : Tr X (M.setMem (X.regs .x10) 0#64) t := by
  have hn := hT.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  refine ⟨hT.1.take_none (tr_bs hP hT) hg, Eq.trans ?_ hT.2⟩
  unfold proofAddr
  rw [MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at this
    simp only [GenF.Layouts.Transcript.proof] at this
    omega]

/-- **The waiting challenge taken**: its limbs at `0x8`, `0x10`, the transcript at `smp t` after the tag's store. -/
theorem tr_take {X : Ctx} {M : MachineState} {t : Model.TState} {e : E}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t)
    (hg : t.sponge.ground = some e) :
    M.getMem (X.regs .x10 + 8#64) = (Model.limbs t.sponge.sample.1).1 ∧
    M.getMem (X.regs .x10 + 16#64) = (Model.limbs t.sponge.sample.1).2 ∧
    Tr X (M.setMem (X.regs .x10) 0#64) (smp t) ∧ (smp t).sponge.ground = none := by
  have hn := hT.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  obtain ⟨-, h8, h16, hT'⟩ := hT.1.sample_take (tr_bs hP hT) hg
  refine ⟨h8, h16, ⟨hT', Eq.trans ?_ hT.2⟩, by simp only [smp, Proof.Transcript.Sample.sample_some hg]⟩
  unfold proofAddr
  rw [MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at this
    simp only [GenF.Layouts.Transcript.proof] at this
    omega]

/-- A store to the transcript's first word is inside the transcript. -/
theorem fw_tr {X : Ctx} {M : MachineState} {v : Word} :
    FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M
      (M.setMem (X.regs .x10) v) := fun a ha =>
  MachineState.getMem_setMem_ne fun e => ha (.inr (by subst e; simp only [GenF.Layouts.Transcript.byteSize]; omega))

set_option rv_sym.heap true in
/-- **`alpha`'s tag** (labels 346 to 351): to `N352` without a challenge waiting, `N363` with one. -/
theorem a3_r4a2 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k352 : ∀ r M, N352 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 704 r M)
    (k363 : ∀ r M, N363 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 726 r M) (r : Reg → Word)
    (M : MachineState) (hC : N346 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 692 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, t2, table, hRB, hTr⟩ := hC
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hW := F.win
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hp := F.hp
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨_, _, _, _, _, _, ⟨_, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩, -, -, -, -, -, -, -, -, k24, k25,
    ⟨e19, e21⟩, ⟨e26, e18⟩⟩ := id hRB
  have h2 : r .x2 = X.sp := hV.1.1
  have hWM : WindowsH X.env top M := hW.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA := tr_win hP hW hx2
  have hbs := tr_bs hP hTr
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  have hR := And.intro h2 k25
  unfold AtV
  rcases hTr.1.ground_cases with ⟨hg, g0⟩ | ⟨e, hg, g0, g8, g16⟩
  · rv_introT hR
    rv_symTH hp stop [704, 726]
    · rw [g0] at hc; exact absurd hc (by decide)
    · exact k352 _ _ ⟨t0, t1, t2, table, rb_callW hP hlo hhi2 hRB fw_tr (Tactic.rf_get_x2 ..)
        (by simp only [MachineState.code_setMem]) ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
        ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
        ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩,
        tr_clear hP hTr hg, hg⟩
  · rv_introT hR
    rv_symTH hp stop [704, 726]
    · obtain ⟨t8, t16, hT', hg'⟩ := tr_take hP hTr hg
      exact k363 _ _ ⟨t0, t1, t2, table, rb_callW hP hlo hhi2 hRB fw_tr (Tactic.rf_get_x2 ..)
        (by simp only [MachineState.code_setMem]) ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
        ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
        ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩, hT', hg',
        ⟨(Tactic.rf_get_x8 ..).trans t8, (Tactic.rf_get_x27 ..).trans t16⟩⟩
    · rw [g0] at hc; exact absurd hc (by decide)

/-- **`duplex` from the frame on the caller's transcript** where no challenge waits: the challenge in lanes `0`, `1`
and the transcript at `smp t`. -/
theorem tr_duplex {X : Ctx} {top : Word} {m M m1 : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) (hsp : X.sp.toNat ≤ top.toNat) (hT : Tr X M t) (hg : t.sponge.ground = none)
    (hs : SpongeAt m1 (X.regs .x10) t.sponge.duplex)
    (hf : FrameW (StackW X.env X.sp fun a => (X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize) M m1) :
    m1.getMem (X.regs .x10 + 24#64) = (Model.limbs t.sponge.sample.1).1 ∧
    m1.getMem (X.regs .x10 + 32#64) = (Model.limbs t.sponge.sample.1).2 ∧ Tr X m1 (smp t) := by
  have hA := tr_win hP hW hx2
  have hn := hT.1.nowrap
  have hR := hP.1.2.2.1
  rw [← hT.2] at hR
  unfold ReadOk at hR
  have hl := X.env.layout
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hn hR ⊢
  have e328 : (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x10).toNat + 328 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have hpa : proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10) := hf _ fun h => by
    simp only [StackW, GenF.Layouts.Sponge.byteSize] at h
    rw [e328] at h
    omega
  have hx := congrArg BitVec.toNat hx2
  have hT1 := hT.1.of_duplex (tr_bs hP hT) hs hf (by simp only [GenF.Layouts.Transcript.byteSize]; omega) (by
    rcases hR with h | ⟨-, h | h⟩
    · simp at h
    · exact .inl (by simp only [GenF.Layouts.Proof.byteSize]; omega)
    · exact .inr (by omega))
  obtain ⟨h24, h32, hT2⟩ := hT1.sample_squeeze hg
  exact ⟨h24, h32, hT2, hpa.trans hT.2⟩

/-- **`duplex`'s arguments from the frame**: the sponge at the transcript, writable from `X.sp`. -/
theorem dx_pre {X : Ctx} {top : Word} {m M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) (hsp : X.sp.toNat ≤ top.toNat) (hT : Tr X M t) :
    SpongeAt M (X.regs .x10) t.sponge ∧ DstOk X.env X.sp (X.regs .x10) GenF.Layouts.Sponge.byteSize := by
  have hA := tr_win hP hW hx2
  have hd := hP.1.2.1
  rw [hx2] at hd
  refine ⟨TranscriptStep.sponge0 hT.1, ?_⟩
  unfold DstOk at hd ⊢
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize] at hd ⊢
  omega

/-- **`alpha` from `duplex`** (label 355): lanes `0`, `1` hold it, the transcript at `smp t2`. -/
def N355 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 t2 table, RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M ∧ Tr X M (smp t2) ∧
    M.getMem (X.regs .x10 + 24#64) = (Model.limbs t2.sponge.sample.1).1 ∧
    M.getMem (X.regs .x10 + 32#64) = (Model.limbs t2.sponge.sample.1).2

/-- **`beta` from `duplex`** (label 366): `alpha` in `x8`, `x27`, `beta` in lanes `0`, `1`, the transcript at
`smp (smp t2)`. -/
def N366 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 t2 table, RB X cfg sc ℓ s j c al rs t0 t1 t2 table r M ∧ Tr X M (smp (smp t2)) ∧
    EReg r .x8 .x27 t2.sponge.sample.1 ∧
    M.getMem (X.regs .x10 + 24#64) = (Model.limbs (smp t2).sponge.sample.1).1 ∧
    M.getMem (X.regs .x10 + 32#64) = (Model.limbs (smp t2).sponge.sample.1).2

/-- `duplex`'s frame inside the caller's stack and transcript. -/
theorem dx_frame {X : Ctx} {M m1 : MachineState}
    (hf : FrameW (StackW X.env X.sp fun a => (X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize) M m1) :
    FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M m1 :=
  hf.mono fun a h => by
    simp only [StackW, GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at h ⊢
    omega

set_option rv_sym.heap true in
/-- **`alpha`'s `duplex`** (labels 352 to 354): to `N355`. -/
theorem a3_r4a3 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k355 : ∀ r M, N355 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 710 r M) (r : Reg → Word)
    (M : MachineState) (hC : N352 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 704 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, t2, table, hRB, hTr, hg⟩ := hC
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hW := F.win
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨_, _, _, _, _, _, ⟨_, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩, -, -, -, -, -, -, -, -, k24, k25,
    ⟨e19, e21⟩, ⟨e26, e18⟩⟩ := id hRB
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hpre := dx_pre hP hW hx2 (by omega) hTr
  have hR := And.intro h2 k25
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [710] with [hL] using [F.hDx t2.sponge]
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hpre.1
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  obtain ⟨l24, l32, hT'⟩ := tr_duplex hP hW hx2 (by omega) hTr hg hret1_16 hret1_14
  exact k355 _ _ ⟨t0, t1, t2, table, rb_callW hP hlo hhi2 hRB (dx_frame hret1_14) (Tactic.rf_get_x2 ..) hret1_17
    ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
    ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
    ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩,
    hT', l24, l32⟩

set_option rv_sym.heap true in
/-- **`alpha` read, `beta`'s tag** (labels 355 to 362): to `N363` or C3a. -/
theorem a3_r4a4 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k363 : ∀ r M, N363 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 726 r M)
    (k368 : ∀ table alpha beta t' r M, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M →
      AtV p i Q ret top rest 736 r M) (r : Reg → Word)
    (M : MachineState) (hC : N355 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 710 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, t2, table, hRB, hTr, l24, l32⟩ := hC
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hW := F.win
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hp := F.hp
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨_, _, _, _, _, _, ⟨_, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩, -, -, -, -, -, -, -, -, k24, k25,
    ⟨e19, e21⟩, ⟨e26, e18⟩⟩ := id hRB
  have h2 : r .x2 = X.sp := hV.1.1
  have hWM : WindowsH X.env top M := hW.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA := tr_win hP hW hx2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  have hR := And.intro h2 k25
  unfold AtV
  rcases hTr.1.ground_cases with ⟨hg, g0⟩ | ⟨e, hg, g0, g8, g16⟩
  · rv_introT hR
    rv_symTH hp stop [726, 736]
    · rw [g0] at hc; exact absurd (by decide) hc
    · exact k363 _ _ ⟨t0, t1, t2, table, rb_callW hP hlo hhi2 hRB fw_tr (Tactic.rf_get_x2 ..)
        (by simp only [MachineState.code_setMem]) ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
        ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
        ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩,
        tr_clear hP hTr hg, hg, ⟨(Tactic.rf_get_x8 ..).trans l24, (Tactic.rf_get_x27 ..).trans l32⟩⟩
  · rv_introT hR
    rv_symTH hp stop [726, 736]
    · obtain ⟨t8, t16, hT', -⟩ := tr_take hP hTr hg
      exact k368 _ _ _ _ _ _ (c3a_of (rb_callW hP hlo hhi2 hRB fw_tr (Tactic.rf_get_x2 ..)
        (by simp only [MachineState.code_setMem]) ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
        ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
        ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩) hT'
        ⟨(Tactic.rf_get_x8 ..).trans l24, (Tactic.rf_get_x27 ..).trans l32⟩
        ⟨(Tactic.rf_get_x23 ..).trans t8, (Tactic.rf_get_x9 ..).trans t16⟩)
    · rw [g0] at hc; exact absurd hc (by decide)

set_option rv_sym.heap true in
/-- **`beta`'s `duplex`** (labels 363 to 365): to `N366`. -/
theorem a3_r4b1 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k366 : ∀ r M, N366 X cfg sc ℓ s j c al rs r M → AtV p i Q ret top rest 732 r M) (r : Reg → Word)
    (M : MachineState) (hC : N363 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 726 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, t2, table, hRB, hTr, hg, ⟨e8, e27⟩⟩ := hC
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hW := F.win
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨_, _, _, _, _, _, ⟨_, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩, -, -, -, -, -, -, -, -, k24, k25,
    ⟨e19, e21⟩, ⟨e26, e18⟩⟩ := id hRB
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hpre := dx_pre hP hW hx2 (by omega) hTr
  have hR := And.intro h2 k25
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [732] with [hL] using [F.hDx (smp t2).sponge]
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hpre.1
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  obtain ⟨l24, l32, hT'⟩ := tr_duplex hP hW hx2 (by omega) hTr hg hret1_16 hret1_14
  exact k366 _ _ ⟨t0, t1, t2, table, rb_callW hP hlo hhi2 hRB (dx_frame hret1_14) (Tactic.rf_get_x2 ..) hret1_17
    ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
    ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
    ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩,
    hT', ⟨(Tactic.rf_get_x8 ..).trans e8, (Tactic.rf_get_x27 ..).trans e27⟩,
    l24, l32⟩

set_option rv_sym.heap true in
/-- **`beta` read** (labels 366, 367): to C3a. -/
theorem a3_r4b2 (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs (hH : Hyp env p i L n need X Q ret top)
    (k368 : ∀ table alpha beta t' r M, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M →
      AtV p i Q ret top rest 736 r M) (r : Reg → Word)
    (M : MachineState) (hC : N366 X cfg sc ℓ s j c al rs r M) : AtV p i Q ret top rest 732 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t0, t1, t2, table, hRB, hTr, ⟨e8, e27⟩, l24, l32⟩ := hC
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hW := F.win
  have hroom := F.room
  have hp := F.hp
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨_, _, _, _, _, _, ⟨_, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩, -, -, -, -, -, -, -, -, k24, k25,
    ⟨e19, e21⟩, ⟨e26, e18⟩⟩ := id hRB
  have h2 : r .x2 = X.sp := hV.1.1
  have hWM : WindowsH X.env top M := hW.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA := tr_win hP hW hx2
  have hR := And.intro h2 k25
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [736]
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    have := F.al
    rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [hx2]; omega
  exact k368 _ _ _ _ _ _ (c3a_of (rb_callW hP hlo hhi2 hRB (fun _ _ => rfl) (Tactic.rf_get_x2 ..) rfl
    ((Tactic.rf_get_x24 ..).trans k24) (Tactic.rf_get_x25 ..)
    ⟨(Tactic.rf_get_x19 ..).trans e19, (Tactic.rf_get_x21 ..).trans e21⟩
    ⟨(Tactic.rf_get_x26 ..).trans e26, (Tactic.rf_get_x18 ..).trans e18⟩) hTr
    ⟨(Tactic.rf_get_x8 ..).trans e8, (Tactic.rf_get_x27 ..).trans e27⟩
    ⟨(Tactic.rf_get_x23 ..).trans l24, (Tactic.rf_get_x9 ..).trans l32⟩)

/-- **A3**: the round's pieces chained from C3 at 304 to C3a at 368, or to `M` at 1326. -/
theorem a3_proof : A3Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s j c al rs hH k368 kM t' r M hC
  have k366 := a3_r4b2 X Q ret top rest cfg sc ℓ s j c al rs hH k368
  have k363 := a3_r4b1 X Q ret top rest cfg sc ℓ s j c al rs hH k366
  have k355 := a3_r4a4 X Q ret top rest cfg sc ℓ s j c al rs hH k363 k368
  have k352 := a3_r4a3 X Q ret top rest cfg sc ℓ s j c al rs hH k355
  have k346 := a3_r4a2 X Q ret top rest cfg sc ℓ s j c al rs hH k352 k363
  have k342 := a3_r4a1 X Q ret top rest cfg sc ℓ s j c al rs hH k346
  have k337 := a3_r3 X Q ret top rest cfg sc ℓ s j c al rs hH k342 (a3_r3e X Q ret top rest hH kM)
  exact a3_r1 X Q ret top rest cfg sc ℓ s j c al rs hH (a3_r2 X Q ret top rest cfg sc ℓ s j c al rs hH k337)
    (a3_r2e X Q ret top rest hH kM) t' r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a3_proof
