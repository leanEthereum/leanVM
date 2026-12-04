import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15L

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15I

  **A15's interface** (labels 1466 to 1487, 1686 to 1718): the states where A15's segments meet, after each of the
  final level's reads (`N1473`, `N1686` on `Ok`, `N1473e`, `N1484e`, `N1699e`, `N1714e` on `Err`; after the
  queries and `merkle` on `Ok` the parts run on through their own states), the Model's rest after each read (`afterGr`, `afterQ` and their panics), the budget (`a15_budget`), and the
  drops' state (`B15`: the level's frame, `rounds`, the subspace and `folded`) with its free (`b15_free`) and its
  exits to `D1` and `D2` (`d1_of15`, `d2_of15`). Declarations live in the namespace `A15`.

  ## Main definitions

  * `fb`, `fbf`, `afterGr`, `afterGrFail`, `afterQ`, `afterQFail`, `F15`, `B15`
  * `N1473`, `N1473e`, `N1686`, `N1484e`, `N1699e`, `N1714e`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail)

/-- **A fact the executor's `omega` does not read** (as `PA8a`'s `Hid`). -/
inductive Hid (P : Prop) : Prop
  | mk : P → Hid P

theorem Hid.get {P : Prop} (h : Hid P) : P := by cases h; assumption

/-- `andI[h₁, …, hₙ]`: the facts' conjunction, right-nested. -/
syntax "andI[" term,+ "]" : term

macro_rules
  | `(andI[$x]) => `($x)
  | `(andI[$x, $xs,*]) => `(And.intro $x andI[$xs,*])

/-! ## The Model -/

section Model

variable (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
  (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust)

/-- `folded`'s count, `2^μ + f`. -/
abbrev nF : Nat := 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ

/-- C11's rest (`finalBody`). -/
abbrev fb : Model.TM Unit :=
  finalBody cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
    (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))

/-- C11's panic. -/
abbrev fbf : Model.TState → Prop :=
  finalBodyFail cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
    (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))

/-- `finalBody` after the queries: `merkle`, then `afterMerkleOf`. -/
def afterQ (fo : List E) (qs : List (BitVec 64)) : Model.TM Unit := do
  let ws ← Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))
  afterMerkleOf X cfg sc ℓ s c al rs sub ⟨fo, qs, ws⟩

/-- `afterQ`'s panic. -/
def afterQFail (fo : List E) (qs : List (BitVec 64)) : Model.TState → Prop :=
  Then (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ)))
    (fun _ => False) fun ws => afterMerkleFailOf X cfg sc ℓ s c al rs sub ⟨fo, qs, ws⟩

/-- `finalBody` after the grind: the queries, then `afterQ`. -/
def afterGr (fo : List E) : Model.TM Unit := do
  let qs ← Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)
  afterQ X cfg sc ℓ s c al rs sub fo qs

/-- `afterGr`'s panic. -/
def afterGrFail (fo : List E) : Model.TState → Prop :=
  Then (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)) (fun _ => False)
    fun qs => afterQFail X cfg sc ℓ s c al rs sub fo qs

end Model

section Steps

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust}

theorem ns_nofail {n : Nat} {t t' : Model.TState} {v : List E} (h : (Model.TM.nextScalars n).run t = some (v, t')) :
    ¬ nextScalarsFail n t := fun hf => by rw [nextScalarsFail_none _ _ hf] at h; cases h

theorem gr_nofail {t t' : Model.TState} (h : (Model.TM.grindCheck 17).run t = some ((), t')) : ¬ grindFail 17 t :=
  fun hf => by rw [grindFail_none hf] at h; cases h

/-- **The rest after `folded` and the grind.** -/
theorem rest_gr {t0 t1 t2 : Model.TState} {fo : List E}
    (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1))
    (h2 : (Model.TM.grindCheck 17).run t1 = some ((), t2)) (h : Rest X (fb X cfg sc ℓ s c al rs sub) t0) :
    Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t2 := by
  unfold Rest at *
  rw [h]
  unfold fb finalBody
  rw [StateT.run_bind, h1]
  dsimp only [Bind.bind, Option.bind]
  change (Model.TM.grindCheck 17 >>= _).run t1 = _
  rw [StateT.run_bind, h2]
  rfl

/-- **The panic after `folded` and the grind.** -/
theorem prest_gr {t0 t1 t2 : Model.TState} {fo : List E}
    (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1))
    (h2 : (Model.TM.grindCheck 17).run t1 = some ((), t2)) (h : PRest X (fbf X cfg sc ℓ s c al rs sub) t0) :
    PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t2 := by
  unfold PRest at *
  rw [h]
  unfold fbf finalBodyFail
  rw [then_some h1 (ns_nofail h1), then_some h2 (gr_nofail h2)]
  rfl

/-- **`folded`'s `Err`**: the Model `none` from C11. -/
theorem run_none_ns {t0 : Model.TState} (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = none)
    (h : Rest X (fb X cfg sc ℓ s c al rs sub) t0) : X.run = none := by
  unfold Rest at h
  rw [h]
  unfold fb finalBody
  rw [StateT.run_bind, h1]
  rfl

theorem nofail_ns {t0 : Model.TState} (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = none)
    (hf : ¬ nextScalarsFail (nF X cfg ℓ al) t0) (h : PRest X (fbf X cfg sc ℓ s c al rs sub) t0) :
    ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold fbf finalBodyFail
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact hf h'
  · rw [h1] at ha; cases ha

theorem stop_ns {t0 : Model.TState} (hf : nextScalarsFail (nF X cfg ℓ al) t0)
    (h : PRest X (fbf X cfg sc ℓ s c al rs sub) t0) : vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  exact .inl hf

/-- **The grind's `Err`**: the Model `none` from C11. -/
theorem run_none_gr {t0 t1 : Model.TState} {fo : List E}
    (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1))
    (h2 : (Model.TM.grindCheck 17).run t1 = none) (h : Rest X (fb X cfg sc ℓ s c al rs sub) t0) :
    X.run = none := by
  unfold Rest at h
  rw [h]
  unfold fb finalBody
  rw [StateT.run_bind, h1]
  dsimp only [Bind.bind, Option.bind]
  change (Model.TM.grindCheck 17 >>= _).run t1 = _
  rw [StateT.run_bind, h2]
  rfl

theorem nofail_gr {t0 t1 : Model.TState} {fo : List E}
    (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1))
    (h2 : (Model.TM.grindCheck 17).run t1 = none) (hf : ¬ grindFail 17 t1)
    (h : PRest X (fbf X cfg sc ℓ s c al rs sub) t0) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold fbf finalBodyFail
  rw [then_some h1 (ns_nofail h1)]
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact hf h'
  · rw [h2] at ha; cases ha

theorem stop_gr {t0 t1 : Model.TState} {fo : List E}
    (h1 : (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1)) (hf : grindFail 17 t1)
    (h : PRest X (fbf X cfg sc ℓ s c al rs sub) t0) : vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold fbf finalBodyFail
  rw [then_some h1 (ns_nofail h1)]
  exact .inl hf

/-- **The rest after the queries.** -/
theorem rest_q {t t' : Model.TState} {fo : List E} {qs : List (BitVec 64)}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = some (qs, t'))
    (h : Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t) : Rest X (afterQ X cfg sc ℓ s c al rs sub fo qs) t' := by
  unfold Rest at *
  rw [h]
  unfold afterGr
  rw [StateT.run_bind, h1]
  rfl

theorem prest_q {t t' : Model.TState} {fo : List E} {qs : List (BitVec 64)}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = some (qs, t'))
    (h : PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t) :
    PRest X (afterQFail X cfg sc ℓ s c al rs sub fo qs) t' := by
  unfold PRest at *
  rw [h]
  unfold afterGrFail
  exact then_some h1 id

theorem none_q {t : Model.TState} {fo : List E}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = none)
    (h : Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t) (hp : PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t) :
    X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold Rest at h
  unfold PRest at hp
  refine ⟨?_, ?_⟩
  · rw [h]
    unfold afterGr
    rw [StateT.run_bind, h1]
    rfl
  · rw [hp]
    unfold afterGrFail
    rintro (h' | ⟨a, t', ha, -⟩)
    · exact h'
    · rw [h1] at ha; cases ha

/-- **The rest after `merkle`.** -/
theorem rest_m {t t' : Model.TState} {fo : List E} {qs : List (BitVec 64)} {ws : List (List (BitVec 64))}
    (h1 : (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))).run t =
      some (ws, t'))
    (h : Rest X (afterQ X cfg sc ℓ s c al rs sub fo qs) t) :
    Rest X (afterMerkleOf X cfg sc ℓ s c al rs sub ⟨fo, qs, ws⟩) t' := by
  unfold Rest at *
  rw [h]
  unfold afterQ
  rw [StateT.run_bind, h1]
  rfl

theorem prest_m {t t' : Model.TState} {fo : List E} {qs : List (BitVec 64)} {ws : List (List (BitVec 64))}
    (h1 : (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))).run t =
      some (ws, t'))
    (h : PRest X (afterQFail X cfg sc ℓ s c al rs sub fo qs) t) :
    PRest X (afterMerkleFailOf X cfg sc ℓ s c al rs sub ⟨fo, qs, ws⟩) t' := by
  unfold PRest at *
  rw [h]
  unfold afterQFail
  exact then_some h1 id

theorem none_m {t : Model.TState} {fo : List E} {qs : List (BitVec 64)}
    (h1 : (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))).run t =
      none)
    (h : Rest X (afterQ X cfg sc ℓ s c al rs sub fo qs) t)
    (hp : PRest X (afterQFail X cfg sc ℓ s c al rs sub fo qs) t) :
    X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold Rest at h
  unfold PRest at hp
  refine ⟨?_, ?_⟩
  · rw [h]
    unfold afterQ
    rw [StateT.run_bind, h1]
    rfl
  · rw [hp]
    unfold afterQFail
    rintro (h' | ⟨a, t', ha, -⟩)
    · exact h'
    · rw [h1] at ha; cases ha

end Steps

/-! ## The budget -/

/-- The budget at C11: `Sub`'s. -/
abbrev P0 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length)

/-- **The budget covers the final level's reads**: `freadsP` and the growth so far are within `vsoP`. -/
theorem a15_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (heq : ℓ = cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) : freadsP X cfg ℓ al + grownP na ng ≤ vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : commonP (foldOf cfg ℓ) (X.logN - al.length) +
      collectP (2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ) + allocP (8 * cfg.queries.getD ℓ 0) +
      merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0) ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP, ← heq, ↓reduceIte, finalP, ← hal]
    omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf, freadsP] at hp hge ⊢
  linarith

/-- **A call out of room past a budget within `vsoP`: no room for `vsoP`.** -/
theorem room_of {X : Ctx} {δ P : Nat} (hb : δ + P ≤ vsoP X.logN X.rate X.cs)
    (h : ¬ Room X.env.alloc (X.τ + δ) P) : ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  unfold Room at h ⊢
  omega

theorem a15_na {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) : al.length ≤ cfg.folds.sum := by
  have hl := hOk.2.2.2
  have h1 : aBefore cfg ℓ + foldOf cfg ℓ = (cfg.folds.take (ℓ + 1)).sum := by
    simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, Option.getD_some, List.take_add_one, List.sum_append,
      List.getElem?_eq_getElem hl, Option.toList_some, List.sum_singleton]
  have h2 : (cfg.folds.take (ℓ + 1)).sum ≤ cfg.folds.sum :=
    (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- **A read of the final level out of room** past the reads before it: no room for `vsoP`. -/
theorem a15_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    {δ P : Nat} (hOk : LvOk X cfg ℓ) (heq : ℓ = cfg.folds.length - 1)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hgl : gl.length = 2 * ℓ)
    (hP : δ + P ≤ freadsP X cfg ℓ al)
    (h : ¬ Room X.env.alloc (X.τ + (δ + grownP al.length gl.length)) P) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a15_budget hOk heq hal (a15_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  omega

/-! ## The queries' count is a word -/

theorem q_window : ∀ logN < 31, ∀ r < 5, (match LeanVM.Parameters.Whir.ladder logN r with
    | none => true
    | some ls => ls.all fun l => decide (l.queries < 2 ^ 64)) = true := by
  decide +kernel

/-- **Every level's query count is below `2^64`.** -/
theorem queries_lt {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (hOk : LvOk X cfg ℓ) :
    cfg.queries.getD ℓ 0 < 2 ^ 64 := by
  obtain ⟨hd, -, -, hl⟩ := hOk
  rw [Model.deriveConfigRust_eq] at hd
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 hd
  have hA : LeanVM.Parameters.Whir.Admissible X.logN X.rate := by
    by_contra hA
    rw [LeanVM.Parameters.Whir.ladder, ite_eq_right hA] at hls
    cases hls
  have hA' := hA
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.maxLogStack at hA'
  have hb := q_window X.logN (by omega) X.rate (by omega)
  rw [hls] at hb
  simp only [List.all_eq_true, decide_eq_true_eq] at hb
  simp only [Model.configOf, List.getD_eq_getElem?_getD, List.getElem?_map] at hl ⊢
  rcases h : ls[ℓ]? with _ | l
  · simp
  · simpa using hb l (List.mem_of_getElem? h)

/-! ## The drops' state -/

/-- **What the final level's `Err` exits free**: the level's frame (`LvE`), `rounds` (`bRd`), the subspace (`bSub`),
`folded` (its capacity in `0x128`, its pointer in `x24`, owning `bFo`), the blocks `more`; `JAt`, `RpAt`, the
allocator's static in `x23`. -/
def B15 (X : Ctx) (more : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ cfg sc ℓ al gl root δ f rs sub bRd bSub bFo, ∃ (fo : List E) (cap : Nat),
    LvE X cfg sc ℓ al gl root (bRd ++ bSub ++ bFo ++ more) δ r M ∧ RdAt X M f rs bRd ∧
    SubspaceAtH M (X.at_ 0x220) sub bSub ∧ M.getMem (X.at_ 0x128) = BitVec.ofNat 64 cap ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M cap (r .x24) fo bFo ∧ JAt X M ∧ RpAt X M ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap

theorem b15_regs {X : Ctx} {more : List Hole} {r r' : Reg → Word} {M : MachineState} (h : B15 X more r M)
    (h2 : r' .x2 = X.sp) (h24 : r' .x24 = r .x24) (h23 : r' .x23 = r .x23) : B15 X more r' M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, hN, hRd, hS, hc, hB, hJ, hRp, e23⟩ := h
  obtain ⟨h1, hg, bV, bS, bR, bF, bA, bG, hV, hLc, hHp⟩ := hN
  exact ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap,
    ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hV.1.2⟩, hV.2⟩, hLc, hHp⟩, hRd, hS, hc, h24 ▸ hB, hJ, hRp, h23.trans e23⟩

theorem b15_fr {X : Ctx} {more : List Hole} {r : Reg → Word} {M : MachineState} (h : B15 X more r M) :
    r .x2 = X.sp ∧ M.code = X.m.code ∧ X.env.Static M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, hN, -, -, -, -, -, -, e23⟩ := h
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := hN
  exact ⟨hV.1.1, hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e23⟩

/-- **`B15` after a free** of its first block `b`: as `b8_free`. -/
theorem b15_free {X : Ctx} {b : Hole} {rest : List Hole} {r : Reg → Word} {M : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : B15 X (b :: rest) r M) :
    ∃ g lv, AllocAt X.env.alloc M g lv ∧ b ∈ lv ∧ ∀ (m1 : MachineState) (g' : LHeap) (w : Word) (r2 : Reg → Word),
      (∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a) →
      AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b) → m1.code = M.code →
      r2 .x2 = X.sp → r2 .x24 = r .x24 → r2 .x23 = r .x23 →
      B15 X rest r2 (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) ∧
        (∀ o, o < 0x380 → (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
        ∀ c ∈ rest, Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8) (c.addr + c.size) := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, hN, hRd, hS, hc, hB, hJ, hRp, h23⟩ := h
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi'⟩⟩ :=
    lvE_perm hN (more' := b :: (bRd ++ bSub ++ bFo ++ rest)) List.perm_middle
  refine ⟨g, lv, hA, hperm.mem_iff.2 (by simp), fun m1 g' w r2 hk hA2 hcd h2 h24' h23' => ?_⟩
  obtain ⟨hN', hsl, hag⟩ := lvE_free hlo hhi hae hP hOk hGF hVF hLc hA hperm hfr hhi' hk hA2 hcd h2
  have ag : ∀ c ∈ bRd ++ bSub ++ bFo, Agree M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) (c.addr / 8 * 8)
      (c.addr + c.size) := fun c hc => hag c (List.mem_append_left _ hc)
  obtain ⟨j1, j2, j3⟩ := hJ
  refine ⟨⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, hN',
    RdAt.agree hRd (hsl _ (by decide)) (hsl _ (by decide)) (hsl _ (by decide)) (fun c hc => ag c (by simp [hc])),
    sub_keep hS (fun q hq => hsl q (by simp at hq; omega)) (fun c hc => ag c (by simp [hc])),
    (hsl _ (by decide)).trans hc,
    h24' ▸ BodyAtH.agree hB (by decide) (fun c hc => ag c (by simp [hc])) eel_keep,
    ⟨by rw [hsl _ (by decide), hsl _ (by decide), j1], by rw [hsl _ (by decide), hsl _ (by decide), j2],
      by rw [hsl _ (by decide), hsl _ (by decide), j3]⟩,
    rp_keep hRp (hsl _ (by decide)) (hsl _ (by decide)), h23'.trans h23⟩, hsl,
    fun c hc => hag c (List.mem_append_right _ hc)⟩

open _root_.Rv64mc.ProofF.StackedOpening (vecBlocks blkS blkJ blocks) in
/-- **`D1` from `B15` with nothing left to free**: `folded`'s capacity (nonzero) in `x13`, its pointer in `x11`. -/
theorem d1_of15 {X : Ctx} {r : Reg → Word} {M : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : B15 X [] r M)
    (h13 : r .x13 = M.getMem (X.at_ 0x128)) (h11 : r .x11 = r .x24) (hne : r .x13 ≠ 0#64)
    (h18 : r .x18 = M.getMem (X.at_ 0x40)) (h21 : r .x21 = M.getMem (X.at_ 0x298)) (hw : ErrW X (r .x9)) :
    D1At X r M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, hN, hRd, hS, hc, hB, hJ, -, h23⟩ := h
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, -, -⟩⟩ := hN
  have e := sub_blocks8 hS hJ h18
  obtain ⟨-, -, hend, hbuf, -⟩ := hB
  have eFo : vecBlocks (r .x13) (r .x11) (r .x13 <<< 4) = bFo := by
    rw [h13, h11, hc]
    exact vecBlocks_buf (sh := 4) (by simp only [GenF.Layouts.E.byteSize] at hend; omega) hbuf
  obtain ⟨hD, hGl⟩ := dr_of8 (pre := bFo ++ bSub) hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hV hLc hAt (hperm.trans
    (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.append_nil]; omega)) hRd h21 h23
    ⟨fun he => (hw.2.2 he).elim, fun _ => hw.1, fun _ => hw.2.1⟩
  refine ⟨r .x8, r .x22, ?_, hGl, hne⟩
  rw [← List.append_assoc (blkS _ _ _ _ _), e, eFo, ← List.append_assoc]
  exact hD

open _root_.Rv64mc.ProofF.StackedOpening (vecBlocks blkS blkJ blocks) in
/-- **`D2` from `B15` with nothing left to free** and `folded`'s capacity zero. -/
theorem d2_of15 {X : Ctx} {r : Reg → Word} {M : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : B15 X [] r M)
    (h0 : M.getMem (X.at_ 0x128) = 0#64)
    (h18 : r .x18 = M.getMem (X.at_ 0x40)) (h21 : r .x21 = M.getMem (X.at_ 0x298)) (hw : ErrW X (r .x9)) :
    D2At X r M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, hN, hRd, hS, hc, hB, hJ, -, h23⟩ := h
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, -, -⟩⟩ := hN
  have e := sub_blocks8 hS hJ h18
  obtain ⟨-, hcl, -, hbuf, -⟩ := hB
  have hc0 : cap = 0 := ofNat_ne0 hcl (hc.symm.trans h0)
  subst hc0
  have eFo : bFo = [] := by
    rcases hbuf with ⟨-, rfl⟩ | ⟨hpos, -⟩ <;> first | rfl | simp at hpos
  subst eFo
  obtain ⟨hD, hGl⟩ := dr_of8 (pre := bSub) hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hV hLc hAt (hperm.trans
    (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.append_nil])) hRd h21 h23
    ⟨fun he => (hw.2.2 he).elim, fun _ => hw.1, fun _ => hw.2.1⟩
  refine ⟨r .x8, r .x22, ?_, hGl⟩
  rw [← List.append_assoc, e]
  exact hD

/-! ## Calls with their slot in the frame (as `PA8a`'s) -/

/-- **The write set of a call with an `n`-byte slot at `o`**, from the frame: a step's at the entry's top, or the
caller's transcript. -/
theorem slotW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word} {o n : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o + n ≤ 0x380) (hn : 0 < n) (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o)
    (h11 : regs .x11 = X.regs .x10)
    (hw : HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a) :
    StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize) := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  simp only [] at hw
  rw [h2, h10, h11] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl (.inl ⟨h.1, by omega⟩)
  · exact .inl (.inl ⟨by omega, by omega⟩)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **A frame slot outside a call's `n`-byte slot at `o`** is kept by it. -/
theorem slotK {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState} {o n : Nat}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o + n ≤ 0x380) (hn : 0 < n)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o) (h11 : regs .x11 = X.regs .x10) {q : Nat}
    (hq : q + 8 ≤ 0x380) (hs : q + 8 ≤ o ∨ o + n ≤ q) : m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
  refine slot_kept hlo hhi hk h2 (by omega) ?_
  have e := Ctx.at_toNat hlo hhi (o := q) (by omega)
  have e2 := Ctx.at_toNat hlo hhi (o := o) (by omega)
  rintro (h | h)
  · rw [h10, e2] at h; omega
  · rw [h11] at h; exact at_not_tr hP hlo hhi (by omega) h

/-- **After a transcript method's call with its slot at `o`** (`n` bytes, top bound `τ + δ + G`, drift `D`): the
level's frame (`LvN`) with the blocks `bufs` the call made in use (the top now `δ + D`), every frame slot outside the
slot kept, the blocks of `more` kept. -/
theorem call_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ D o n : Nat}
    {r r' regs : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o + n ≤ 0x318) (hn : 0 < n) (hs : 0x2a0 ≤ o) (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ gl, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hAt : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (δ + grownP al.length gl.length))
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ o) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (r2 : r' .x2 = X.sp) {h' : LHeap} {live' bufs : List Hole}
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hpr : PostRel lv [] (X.τ + (δ + grownP al.length gl.length)) D live')
    (hlv' : live'.Perm (bufs ++ lv)) (hfrs : ∀ b ∈ bufs, b ∉ lv) :
    LvN X cfg sc ℓ al gl root (more ++ bufs) (δ + D) r' m1 ∧
      (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ o ∨ o + n ≤ q) → m1.getMem (X.at_ q) = M.getMem (X.at_ q)) ∧
      ∀ b ∈ more, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size) := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, b ∈ lv := fun b hb =>
    hperm.symm.subset (List.mem_append_left _ hb)
  have hk' : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M m1 := fun a ha =>
    hk a fun hw => ha (slotW hlo hhi (by omega) hn h2 h10 h11 hw)
  have hsl : ∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ o ∨ o + n ≤ q) → m1.getMem (X.at_ q) = M.getMem (X.at_ q) :=
    fun q hq hs => slotK hP hlo hhi (by omega) hn hk h2 h10 h11 hq hs
  have hkey : ∀ q ∈ lvSlots, q + 8 ≤ 0x380 ∧ (q + 8 ≤ 0x2a0 ∨ 0x318 ≤ q) := by decide
  obtain ⟨hV', hLc'⟩ := lvParts_keepT (r' := r') hlo hP hAt.1
    (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact hsub b (List.mem_append_left _ hb)
      · exact hlv b hb)
    (fun b hb => hfr b (List.mem_append_left _ hb)) hV hLc hk'
    (fun q hq => hsl q (hkey q hq).1 (by have := hkey q hq; omega)) r2 hc
  have hhi2 := hi_post hAt.1 hhi' hA'.1 hpr hok.2.1
  refine ⟨⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV', hLc', h', live', hA', ?_, fun b hb => ?_, by omega⟩, hsl,
    fun b hb => own_agreeT hAt.1 hlo' hlv hP.2.2.1 hk' (hsub b (List.mem_append_right _ hb))
      (hfr b (List.mem_append_right _ hb))⟩
  · refine hlv'.trans ((hperm.append_left bufs).trans (List.perm_iff_count.2 fun a => ?_))
    simp only [List.count_append]
    omega
  · rw [← List.append_assoc] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hfr b hb
    · exact fun hl => hfrs b hb (hlv b hl)

/-- **The subspace kept** where its six header words and its blocks are. -/
theorem sub_agree {X : Ctx} {M M' : MachineState} {sub : Model.SubspaceRust} {bSub : List Hole}
    (h : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hs : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hb : ∀ b ∈ bSub, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : SubspaceAtH M' (X.at_ 0x220) sub bSub := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine ⟨b1, b2, kvec_agree h1 ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_left _ hb')),
    kvec_agree h2 ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_right _ hb')), rfl⟩ <;>
    simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
      GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add] <;> simp only [hs]

/-- **A level's frame for another register file** with the same stack pointer. -/
theorem lvE_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat} {r r' : Reg → Word}
    {M : MachineState} (h : LvN X cfg sc ℓ al gl root more δ r M) (h2 : r' .x2 = X.sp) :
    LvE X cfg sc ℓ al gl root more δ r' M := by
  obtain ⟨h1, hg, bV, bS, bR, bF, bA, bG, hV, hLc, hH⟩ := h
  exact ⟨h1, hg, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hV.1.2⟩, hV.2⟩, hLc, hH⟩

theorem res_of {X : Ctx} {w : Word} {M : MachineState} (hw : ErrW X w) : Res X w M :=
  ⟨fun he => (hw.2.2 he).elim, fun _ => hw.1, fun _ => hw.2.1⟩

/-- **An `E` vector's three words**: its capacity, its length and its buffer. -/
theorem evec_facts {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (hev : EVecAtH M a (xs.map Model.limbs) bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 xs.length ∧
      BodyAtH GenF.Layouts.E.byteSize EEl M cap (M.getMem (a + BitVec.ofNat 64 8)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hev
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  simp only [List.length_map] at hle hlen
  rw [hnil, List.append_nil]
  simp only [GenF.Layouts.E.byteSize] at hw hbuf ⊢
  refine ⟨cap, hcap, hlen, ⟨by omega, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩⟩
  have := (he k (by simpa using hk) (by rw [hebl]; simpa using hk)).1
  rw [hptr]
  simpa [EEl, GenF.Layouts.E.byteSize] using this

/-! ## The states -/

/-- **`Sub`'s facts the final level keeps** (all but the blocks and the registers). -/
def F15 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (s : Model.WhirLocals) (c : E) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧ rs.length = foldOf cfg ℓ ∧
    RF X cfg ℓ M ∧ ESl X M 0x1d0 0x1c8 c ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ

/-- The slots `F15` reads. -/
def f15Slots : List Nat :=
  [0x78, 0x80, 0xc0, 0xa8, 0xc8, 0x1d0, 0x1c8, 0x178, 0x298, 0x130, 0x240, 0x138, 0x238, 0x40, 0x170, 0x1d8, 0x160]

theorem f15_keep {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {M M' : MachineState} (h : F15 X cfg ℓ s c al rs sub M)
    (hs : ∀ q ∈ f15Slots, M'.getMem (X.at_ q) = M.getMem (X.at_ q)) : F15 X cfg ℓ s c al rs sub M' := by
  obtain ⟨h1, h2, h3, ⟨⟨c1, c2, c3⟩, c4, c5⟩, ⟨e1, e2⟩, hRp, ⟨j1, j2, j3⟩, ⟨l1, l2, l3, l4⟩, h9, h10⟩ := h
  simp only [f15Slots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨s78, s80, sc0, sa8, sc8, s1d0, s1c8, s178, s298, s130, s240, s138, s238, s40, s170, s1d8, s160⟩ := hs
  refine ⟨h1, h2, h3, ⟨⟨s78.trans c1, s80.trans c2, sc0.trans c3⟩, sa8.trans c4, sc8.trans c5⟩,
    ⟨s1d0.trans e1, s1c8.trans e2⟩, rp_keep hRp s178 s298,
    ⟨by rw [s130, s240, j1], by rw [s138, s238, j2], by rw [s40, s138, j3]⟩,
    ⟨s170.trans l1, by simpa only [Option.elim] using s1d8.trans l2, s40.trans l3, s160.trans l4⟩, h9, h10⟩

theorem lvN_mono {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ δ' : Nat} {r : Reg → Word}
    {M : MachineState} (h : LvN X cfg sc ℓ al gl root more δ r M) (hd : δ ≤ δ') :
    LvN X cfg sc ℓ al gl root more δ' r M := by
  obtain ⟨h1, h2, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩⟩ := h
  exact ⟨h1, h2, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hA, hperm, hfr, by omega⟩⟩

section States

variable (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
  (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust)

/-- **After `folded`'s `next_scalars`, `Ok`** (label 1473): `folded` at `0x2c0` owning `bFo`, the transcript at
`t1`. -/
def N1473 (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t0 t1 fo bRd bSub bFo, (Model.TM.nextScalars (nF X cfg ℓ al)).run t0 = some (fo, t1) ∧
    Rest X (fb X cfg sc ℓ s c al rs sub) t0 ∧ PRest X (fbf X cfg sc ℓ s c al rs sub) t0 ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al)) r M ∧
    Tr X M t1 ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    EVecAtH M (X.at_ 0x2c0) (fo.map Model.limbs) bFo ∧ F15 X cfg ℓ s c al rs sub M ∧ Kp X r ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x21 = M.getMem (X.at_ 0x298) ∧ r .x19 = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64))

/-- **After the grind, `Ok`** (label 1686): `folded` (`FoAt`), the rest `afterGr`. -/
def N1686 (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t fo bRd bSub bFo, fo.length = nF X cfg ℓ al ∧ Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t ∧
    PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al)) r M ∧
    Tr X M t ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M fo bFo ∧
    F15 X cfg ℓ s c al rs sub M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    r .x9 = 0xffffffffffffffff#64 ∧ r .x10 = 0xffffffffffffffff#64 ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x19 = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64))

end States

/-- **After `folded`'s `Err`** (label 1473): the level's frame with `rounds` and the subspace, the word at `0x2c8`
an `Err`, the niche at `0x2c0`. -/
def N1473e (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ErrW X (M.getMem (X.at_ 0x2c8)) ∧ M.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 ∧
    ∃ cfg sc ℓ al gl root δ f rs sub bRd bSub, LvN X cfg sc ℓ al gl root (bRd ++ bSub) δ r M ∧
      RdAt X M f rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ JAt X M ∧ r .x21 = M.getMem (X.at_ 0x298) ∧
      r .x23 = BitVec.ofNat 64 X.env.alloc.heap

/-- **The `Err` exits' join** (label 2050): `B15`, the result in `x9`, the inverses' size in `x18`. -/
def E2050 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  B15 X [] r M ∧ ErrW X (r .x9) ∧ r .x18 = M.getMem (X.at_ 0x40) ∧ r .x21 = M.getMem (X.at_ 0x298)

/-- **Before the queries' free** (label 2039): `B15` owning the queries, the result in `x9`, the inverses' size in
`x18`. -/
def F2039 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ (qs : List Word) (qc : Nat) (bQ : List Hole), B15 X bQ r M ∧ r .x27 = BitVec.ofNat 64 qc ∧
    BodyAtH 8 WEl M qc (r .x26) qs bQ ∧ ErrW X (r .x9) ∧ r .x18 = M.getMem (X.at_ 0x40)

end Rv64mc.ProofF.Whir.StackedOpening.A15
