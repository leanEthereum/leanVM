/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.NotVsoFail

  **`verify_stacked_opening` does not panic at `walk`'s call** (track E's obligation `not_vsoFail`, owed by W):
  `vsoFail` is false at the transcript, root, stack claims and registers `walkFail` passes, given the earlier steps
  of `walk` that returned. A `BoolVerdict` fact only: no `Ok` or safety module imports it.

  `vsoFail`'s disjuncts and what excludes each:
  * the transcript panics (`nextScalarsFail`, `grindFail`, `readOodFail`, `sumcheckFail`): the sponge holds no
    ground there (`Ground0`). `vsoFail`'s own first `sample` clears it, every fold round ends with a `sample`, and
    every later grind is followed by one (`read_ood`'s samples, `mu ≥ 1`; `sample_queries`, every count at least 1),
    while `commit` and `merkle` leave the sponge alone;
  * `dot`'s for the target: `powers` gives one scale per claim;
  * `fold_row`'s and `novel_eval`'s (the batched queries, the final checks): `merkle` returns leaves of `leafWords`
    words only, so `lanes_of` gives `2^f` lanes for `f` rounds; `novel_eval` gets at most `2^(mu+1)` coefficients,
    `f` on a non-final level and `2^mu + f` on the final one. The final bound is tight at `mu = 2`, the smallest
    final `mu` the ladder leaves;
  * closure 1's (`basisRust`): every stack weight evaluates at a point of `stack_log` coordinates (`StackOk`). The
    OOD point has `stack_log` coordinates; the placed ring weight's point has `QKECCAK`'s variables
    (`verify_keccak`'s inputs), at most `stack_log`; every column claim's point has its column's variables
    (`column_kappas`), at most `stack_log`;
  * a glued `Ood` claim's: its point has the level's `mu` coordinates, the terminal point's tail past the level's
    alphas.

  The ladder's facts come from `ladder_facts` (`Ladder.lean`), decided over the window `16 ≤ stack_log ≤ 30`,
  rates 1 to 4. `not_levelsFail` walks the levels on that ladder, where the basis returns on `stack_log` points;
  `stackOk_walk` shows `walk`'s stack claims evaluate at every point of `stack_log` coordinates.

  `walk`'s stages (`claimsOf`, `stackClaimsOf`, `vsoRegs`) are E's (`Walk/Stages.lean`); the layout's facts
  (`layoutOk`) and the `Returns` facts of `walk`'s steps are `Walk/Obligations/LayoutColumns.lean`'s, and the steps
  that leave no ground `Walk/Obligations/Ground.lean`'s. All three are neutral, and this module imports no
  completeness module (`Rv64mc/Model/Complete`).

  ## Main results

  * `not_vsoFail'`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Contract
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.Ladder
import Rv64mcFaithful.ProofF.Walk.Obligations.Ground
import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns

namespace Rv64mc.ProofF.Whir.StackedOpening.Obligations

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir.StackedOpening
open Rv64mc.ProofF.Walk (claimsOf stackClaimsOf vsoRegs)
open Rv64mc.ProofF.Walk.Obligations (keeps_whenChecked keeps_ofOption commit_keepsG readOod_endsG
  not_readOodFail)
open Rv64mc.ProofF.Layout (LayoutOk layoutOk getD_mem sumcheck_length selectorPoint_length powersM_length
  returns_announced returns_bus returns_tablePhase returns_public returns_keccakPhase returns_ringSwitch
  returns_readOod)

/-! ## Transcript steps that leave no ground -/

private theorem foldRound_ground0 {c : E} {r : E × FoldRound} {t t' : Model.TState}
    (h : (Model.foldRoundRust c).run t = some (r, t')) : Ground0 t' := by
  unfold Model.foldRoundRust at h
  obtain ⟨_, t1, -, h⟩ := bind_some_inv h
  obtain ⟨_, t2, -, h⟩ := bind_some_inv h
  obtain ⟨_, t3, -, h⟩ := bind_some_inv h
  obtain ⟨_, t4, h4, h⟩ := bind_some_inv h
  simp only [StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ sample_ground0 h4

private theorem not_roundFail {t : Model.TState} (h0 : Ground0 t) : ¬ roundFail t := by
  rintro (h | ⟨_, t', h1, h2⟩)
  · exact not_nextScalarsFail h0 h
  · exact not_grindFail (nextScalars_ground0 h0 h1) h2

private theorem queriesLoop_ground0 {bl : BitVec 64} {depth count : Nat} :
    ∀ (fuel : Nat) (acc : List (BitVec 64)) {r : List (BitVec 64)} {t t' : Model.TState}, Ground0 t →
      (Model.sampleQueriesLoop bl depth count fuel acc).run t = some (r, t') → Ground0 t'
  | 0, acc, r, t, t', h0, h => by
    simp only [Model.sampleQueriesLoop, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ h0
  | fuel + 1, acc, r, t, t', h0, h => by
    simp only [Model.sampleQueriesLoop] at h
    split at h
    · obtain ⟨_, t1, h1, h⟩ := bind_some_inv h
      exact queriesLoop_ground0 fuel _ (sample_ground0 h1) h
    · simp only [StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ h0

/-- `sample_queries` with at least one query samples, so it leaves no ground. -/
private theorem sampleQueries_ground0 {bl : BitVec 64} {count : Nat} {r : List (BitVec 64)} {t t' : Model.TState}
    (hc : 1 ≤ count) (h : (Model.sampleQueriesRust bl count).run t = some (r, t')) : Ground0 t' := by
  unfold Model.sampleQueriesRust at h
  obtain ⟨depth, t1, -, h⟩ := bind_some_inv h
  obtain ⟨n, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
  simp only [Model.sampleQueriesLoop, List.length_nil, Nat.zero_lt_succ, ↓reduceIte] at h
  obtain ⟨_, t2, h2, h⟩ := bind_some_inv h
  exact queriesLoop_ground0 n _ (sample_ground0 h2) h

/-- `merkle` returns leaves of `leafWords` words and leaves the sponge alone. -/
private theorem merkle_spec {root : List (BitVec 8)} {bl : BitVec 64} {qs : List (BitVec 64)} {lw : Nat}
    {ws : List (List (BitVec 64))} {t t' : Model.TState} (h : (Model.TM.merkle root bl qs lw).run t = some (ws, t')) :
    (∀ w ∈ ws, w.length = lw) ∧ t'.sponge = t.sponge := by
  simp only [Model.TM.merkle, StateT.run] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split_ifs at h with h1 h2 h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun w hw => ?_, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      have := List.all_eq_true.1 h1 p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1

/-! ## The levels -/

/-- **The glued claims fit the terminal point**: an `Ood` claim's point is as long as the point past its fold
start. -/
private def GluedOk (logN : Nat) (gl : List Model.GluedClaimRust) : Prop :=
  ∀ g ∈ gl, ∀ pt, g.weight = .ood pt → pt.length + g.foldStart = logN

private theorem not_gluedSumFail {logN : Nat} {point : List E} (hp : point.length = logN) :
    ∀ gl : List Model.GluedClaimRust, GluedOk logN gl → ¬ gluedSumFail point gl
  | [], _, h => h
  | g :: gs, hg, h => by
    rcases h with ⟨pt, hw, hl⟩ | ⟨-, h⟩
    · have := hg g (by simp) pt hw
      simp only [List.length_drop] at hl
      omega
    · exact not_gluedSumFail hp gs (fun g' hg' => hg g' (by simp [hg'])) h

private theorem extRow_len : ∀ ws : List (BitVec 64), (Model.extRowRust ws).length = ws.length / 2
  | [] => rfl
  | [_] => by simp [Model.extRowRust]
  | _ :: _ :: ws => by simp only [Model.extRowRust, List.length_cons, extRow_len ws]; omega

private theorem lanes_length {level f : Nat} {row : List (BitVec 64)} (hf : f < 64)
    (hrow : row.length = if level = 0 then 2 ^ (f % 64) else 2 * 2 ^ (f % 64)) :
    (Model.lanesOfRust level row).length = 2 ^ f := by
  rw [Nat.mod_eq_of_lt hf] at hrow
  unfold Model.lanesOfRust
  split_ifs at hrow ⊢ with h
  · simpa using hrow
  · rw [extRow_len, hrow]; omega

private theorem not_checksFail {mu : Nat} {sub : Model.SubspaceRust} (hmu : mu < 64)
    (hsub : Model.SubspaceRust.new mu = some sub) {lanesOf : List (BitVec 64) → List E}
    {rounds : List FoldRound} {folded : List E} (hf : folded.length ≤ 2 ^ (mu + 1)) :
    ∀ l : List (BitVec 64 × List (BitVec 64)), (∀ x ∈ l, (lanesOf x.2).length = 2 ^ rounds.length) →
      ¬ checksFail sub lanesOf rounds folded l
  | [], _, h => h
  | x :: l, hl, h => by
    have hw : folded.length ≤ 2 ^ (sub.at (BF64.ofBitVec x.1)).length := by
      rw [Model.SubspaceRust.at_eq hmu hsub, Model.subspaceAt_length]; exact hf
    simp only [checksFail, Model.foldRowRust_eq (hl x (by simp)), Model.novelEvalRust_eq hw] at h
    exact not_checksFail hmu hsub hf l (fun y hy => hl y (by simp [hy])) h.2

/-- A fold round's panic is excluded round by round, given the level's rest after its rounds. -/
private theorem not_roundsFail {logN : Nat} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    {level f r : Nat} {next : Model.WhirLocals → Model.TState → Prop} {s : Model.WhirLocals}
    (hA : ∀ claim alphas rs t, Ground0 t → alphas.length = s.alphas.length + f → rs.length = f →
      ¬ afterRoundsFail logN cfg basis level f r next s claim alphas rs t) :
    ∀ (left : Nat) (claim : E) (alphas : List E) (rs : List FoldRound) (t : Model.TState), Ground0 t →
      alphas.length + left = s.alphas.length + f → rs.length + left = f →
      ¬ roundsFail logN cfg basis level f r next s left claim alphas rs t
  | 0, claim, alphas, rs, t, h0, ha, hr, h => hA claim alphas rs t h0 (by omega) (by omega) h
  | left + 1, claim, alphas, rs, t, h0, ha, hr, h => by
    rcases h with h | ⟨cr, t', h1, h⟩
    · exact not_roundFail h0 h
    · exact not_roundsFail hA left _ _ _ _ (foldRound_ground0 h1) (by simp; omega) (by simp; omega) h

private theorem take_sum_le (l : List Nat) (k : Nat) : (l.take k).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l k
  omega

private theorem take_succ_sum {l : List Nat} {i : Nat} (h : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l.getD i 0 := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  simp

/-- **No level panics** on the window's ladder, from a transcript with no ground, the alphas of the levels before,
glued claims that fit, where the basis returns on every point of `logN` coordinates. -/
private theorem not_levelsFail {logN : Nat} {cfg : Model.WhirConfigRust} (hc : LadderFacts logN cfg) (hN : logN < 64)
    {basis : List E → Option E} (hB : ∀ x : List E, x.length = logN → (basis x).isSome) :
    ∀ (ps : List (Nat × Nat)) (level : Nat) (s : Model.WhirLocals) (t : Model.TState),
      ps = (cfg.folds.zip cfg.logInvRates).drop level → Ground0 t →
      s.alphas.length = (cfg.folds.take level).sum → GluedOk logN s.glued → ¬ levelsFail logN cfg basis level ps s t
  | [], _, _, _, _, _, _, _, h => h
  | (f, r) :: rest, level, s, t, hps, h0, ha, hg, h => by
    have hget : (cfg.folds.zip cfg.logInvRates)[level]? = some (f, r) := by
      rw [← List.head?_drop, ← hps]; rfl
    have hlz : level < (cfg.folds.zip cfg.logInvRates).length := by
      by_contra hn; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hl : level < cfg.folds.length := by simp at hlz; omega
    have hf : cfg.folds.getD level 0 = f := by
      rw [List.getElem?_zip_eq_some] at hget
      rw [List.getD_eq_getElem?_getD, hget.1]; rfl
    have hrest : rest = (cfg.folds.zip cfg.logInvRates).drop (level + 1) := by
      rw [← List.tail_drop, ← hps]; rfl
    have hf6 : f ≤ 6 := hf ▸ hc.folds _ (getD_mem hl)
    have hq : 1 ≤ cfg.queries.getD level 0 := hc.count _ (getD_mem (by rw [hc.queries]; exact hl))
    have hA1 : (cfg.folds.take (level + 1)).sum = (cfg.folds.take level).sum + f := hf ▸ take_succ_sum hl
    have hAN : (cfg.folds.take (level + 1)).sum ≤ logN := (take_sum_le _ _).trans hc.sum
    have IH := not_levelsFail hc hN hB rest (level + 1)
    rw [levelsFail] at h
    refine not_roundsFail (fun claim alphas rs t h0 hal hrs h => ?_) f s.claim s.alphas [] t h0 rfl (by simp) h
    have hmu : logN - alphas.length < 64 := by omega
    have hAl : alphas.length = (cfg.folds.take (level + 1)).sum := by omega
    obtain ⟨sub, hsub⟩ : ∃ sub, Model.SubspaceRust.new (logN - alphas.length) = some sub :=
      ⟨_, Model.SubspaceRust.new_eq hmu⟩
    have hlanes : ∀ (lw : Nat) (ws : List (List (BitVec 64))), lw = (if level = 0 then 2 ^ (f % 64) else
        2 * 2 ^ (f % 64)) → (∀ w ∈ ws, w.length = lw) → ∀ (qs : List (BitVec 64)),
        ∀ x ∈ qs.zip ws, (Model.lanesOfRust level x.2).length = 2 ^ rs.length := fun lw ws hlw hws qs x hx => by
      rw [hrs]; exact lanes_length (by omega) (hlw ▸ hws _ (List.of_mem_zip hx).2)
    simp only [afterRoundsFail, hsub] at h
    by_cases hfin : level = cfg.folds.length - 1
    · -- the final level
      rw [ite_eq_left hfin] at h
      have hsum : (cfg.folds.take (level + 1)).sum = cfg.folds.sum := by
        rw [List.take_of_length_le (by omega)]
      have hfinal := hc.final
      rw [show cfg.folds.length - 1 = level by omega, hf, ← hsum, hA1, ← ha, ← hal] at hfinal
      rcases h with h | ⟨folded, t1, h1, h⟩
      · exact not_nextScalarsFail h0 h
      rcases h with h | ⟨_, t2, -, h⟩
      · exact not_grindFail (nextScalars_ground0 h0 h1) h
      rcases h with h | ⟨queries, t3, h3, h⟩
      · exact h
      rcases h with h | ⟨words, t4, h4, h⟩
      · exact h
      obtain ⟨hws, hsp⟩ := merkle_spec h4
      have g4 : Ground0 t4 := by
        show t4.sponge.ground = none; rw [hsp]; exact sampleQueries_ground0 hq h3
      have hfl : folded.length ≤ 2 ^ (logN - alphas.length + 1) := by
        rw [Model.Returns.nextScalars _ _ _ _ h1, Nat.mod_eq_of_lt hmu]; omega
      rcases h with ⟨-, h⟩ | ⟨_, t5, h5, h⟩
      · exact not_checksFail hmu hsub hfl _ (hlanes _ words rfl hws queries) h
      rw [keeps_whenChecked (keeps_ofOption _) _ _ _ h5] at h
      rcases h with h | ⟨tc, t6, h6, -, h⟩
      · exact not_sumcheckFail g4 h
      have htl : tc.1.length = logN - alphas.length := by
        simpa using sumcheck_length _ _ _ _ _ h6
      have hp : (alphas ++ tc.1).length = logN := by simp [htl]; omega
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
        (hB ((alphas ++ tc.1).drop (cfg.folds.getD 0 0) ++ (alphas ++ tc.1).take (cfg.folds.getD 0 0))
          (by simp only [List.length_append, List.length_drop, List.length_take, hp]; omega))
      simp only [terminalFail, hv] at h
      exact not_gluedSumFail hp _ hg h
    · -- a non-final level
      rw [ite_eq_right hfin] at h
      have hnf := hc.nonFinal level hl (by omega)
      rw [hf, hA1, ← ha, ← hal] at hnf
      rcases h with h | ⟨root', t1, h1, h⟩
      · exact not_nextScalarsFail h0 h
      have g1 := commit_keepsG _ _ _ _ _ h0 h1
      rcases h with h | ⟨high, t2, h2, h⟩
      · exact not_nextScalarsFail g1 h
      rcases h with h | ⟨ood, t3, h3, h⟩
      · exact not_readOodFail (nextScalars_ground0 g1 h2) hnf.1 h
      have g3 := readOod_endsG _ _ _ _ _ h3
      have hood := returns_readOod _ _ _ _ h3
      rcases h with h | ⟨_, t4, -, h⟩
      · exact not_grindFail g3 h
      rcases h with h | ⟨queries, t5, -, h⟩
      · exact h
      rcases h with h | ⟨lambda, t6, h6, h⟩
      · exact h
      rcases h with h | ⟨words, t7, h7, h⟩
      · exact h
      obtain ⟨hws, hsp⟩ := merkle_spec h7
      have g7 : Ground0 t7 := by
        show t7.sponge.ground = none; rw [hsp]; exact sample_ground0 h6
      have hh : high.length ≤ 2 ^ (logN - alphas.length + 1) := by
        rw [Model.Returns.nextScalars _ _ _ _ h2]; exact hnf.2
      simp only [afterReadsFail, Model.batchedRust_eq hmu hsub hh (hlanes _ words rfl hws queries)] at h
      refine IH _ _ hrest g7 hAl (fun g hg' pt hpt => ?_) h
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with (hg' | rfl) | rfl
      · exact hg g hg' pt hpt
      · cases hpt; rw [hood]; show logN - alphas.length + alphas.length = logN; omega
      · cases hpt

/-! ## The stack claims -/

/-- **Every stack weight evaluates at every point of `n` coordinates.** -/
private def StackOk (n : Nat) (cs : List (Model.StackWeightRust × E)) : Prop :=
  ∀ c ∈ cs, ∀ x : List E, x.length = n → (c.1.evaluate x).isSome

private theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r ∧ r.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, hr, hl⟩ := mapM_isSome l fun a' ha' => h a' (by simp [ha'])
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr], by simp [hl]⟩

/-- **`verify_stacked_opening` does not panic** on claims that all evaluate at the stack's points, on the window. -/
private theorem not_vsoFail_of {t : Model.TState} {d : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {n rate : Nat} (h16 : 16 ≤ n) (h30 : n ≤ 30) (hr1 : 1 ≤ rate) (hr4 : rate ≤ 4) (hS : StackOk n cs) :
    ¬ vsoFail t d cs (vsoRegs n rate) := by
  rintro ⟨-, c, t1, hs, h⟩
  have h12 : (vsoRegs n rate .x12).toNat = n := by simp [vsoRegs]; omega
  have h13 : (vsoRegs n rate .x13).toNat = rate := by simp [vsoRegs]; omega
  have hsc : ((Model.powersM (Model.limbs c) cs.length).map Model.ofLimbsW).length = cs.length := by
    simp [powersM_length]
  have hlen : ((Model.powersM (Model.limbs c) cs.length).map Model.ofLimbsW).length =
      (cs.map fun x => x.2).length := by simp [hsc]
  simp only [h12, h13, Model.dotRust_eq hlen] at h
  obtain ⟨cfg, hc, hf⟩ := ladder_facts h16 h30 hr1 hr4
  simp only [hc] at h
  refine not_levelsFail hf (by omega) (fun x hx => ?_) _ 0 _ t1
    List.drop_zero.symm (sample_ground0 hs) (by simp) (by simp [GluedOk]) h
  obtain ⟨ws, hws, hwl⟩ := mapM_isSome (f := fun c : Model.StackWeightRust × E => c.1.evaluate x) cs
    fun a ha => hS a ha x hx
  simp [basisRust, hws, Model.dotRust_eq (hsc.trans hwl.symm)]

private theorem eqEval_isSome {a b : List E} (h : a.length = b.length) : (Model.eqEvalRust a b).isSome := by
  simp [Model.eqEvalRust, h]

/-- **`walk`'s stack claims evaluate at every point of `stack_log` coordinates**: the placed ring weight's point
has `QKECCAK`'s variables, each column claim's its column's, the OOD point `stack_log`. -/
private theorem stackOk_walk {l : Model.LayoutRust} {K : List Nat} (hl : LayoutOk l K) {q : Model.PlacementRust}
    (hq : l.committed 4 = some q) {rw : Model.RingWeightRust} (hrw : rw.point.length = K.getD 4 0) {rt : E}
    {claims : List ColumnClaim} (hc : ∀ c ∈ claims, c.point.length = K.getD c.column 0) {oodPoint : List E}
    {oodValue : E} (hood : oodPoint.length = l.stackLog) :
    StackOk l.stackLog (stackClaimsOf l q rw rt claims oodPoint oodValue) := by
  have hqv := hl.place 4 q hq
  have hq4 := hl.le 4
  intro c hcm x hx
  simp only [stackClaimsOf, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hcm
  rcases hcm with rfl | hcm | rfl
  · simp only [Model.StackWeightRust.evaluate, Model.PlacementRust.eqAbove, Option.bind_eq_bind]
    rw [Option.isSome_iff_exists.1 (eqEval_isSome (by simp [selectorPoint_length]))|>.choose_spec]
    simp only [Option.bind_some, Model.RingWeightRust.evaluate, Model.ringWeightRust, List.length_take, hx,
      hrw, ← hqv]
    simp [show min q.variableCount l.stackLog = q.variableCount by omega]
  · obtain ⟨cc, hcc, hon⟩ := List.mem_filterMap.1 hcm
    unfold Model.onStackRust at hon
    cases hp : l.placements.getD cc.column none with
    | none => rw [hp] at hon; simp at hon
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at hon
      subst hon
      have hpv := hl.place cc.column p hp
      have hpl := hl.le cc.column
      simp only [Model.StackWeightRust.evaluate]
      refine eqEval_isSome ?_
      simp only [Model.PlacementRust.stackPoint, List.length_append, selectorPoint_length, hc cc hcc, hx]
      omega
  · exact eqEval_isSome (by simp [hood, hx])

/-! ## `walk`'s arguments -/

/-- **`verify_stacked_opening` does not panic at the arguments `walk` passes**, given `walk`'s earlier steps:
`announced`, the stack commitment, `read_ood`, the bus balance, the table phase, the public input, the Keccak phase,
the ring switch, and `QKECCAK`'s placement. The stack commitment `_hroot` is not used: it is kept so the statement
matches `walkFail`'s innermost branch, which applies it without a bridge. -/
theorem not_vsoFail' (bc : Model.BytecodeRust) (pi : List (BitVec 8))
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 : Model.TState}
    {a : Model.LayoutRust × List (BitVec 64) × BitVec 64} {root : List (BitVec 8)} {ood : List E × E}
    {bus : Model.BusResultRust} {evs : List (List E × List E)} {pcs : List ColumnClaim}
    {ko : Model.KeccakOpenings × Nat × Nat} {rs : E × Model.RingWeightRust} {q : Model.PlacementRust}
    (ha : (Model.announcedRust bc).run t0 = some (a, t1))
    (_hroot : (Model.TM.commit (Model.stackShape a.1.stackLog a.2.2.toNat).1
      (Model.stackShape a.1.stackLog a.2.2.toNat).2).run t1 = some (root, t2))
    (hood : (Model.readOodRust a.1.stackLog 15).run t2 = some (ood, t3))
    (hbus : (Model.verifyBusBalanceRust a.1 bc).run t3 = some (bus, t4))
    (hevs : (Model.tablePhaseRust a.1 bus).run t4 = some (evs, t5))
    (hpcs : (Model.publicInputRust a.1 pi).run t5 = some (pcs, t6))
    (hko : (Model.keccakPhaseRust a.1 evs).run t6 = some (ko, t7))
    (hrs : (Model.ringSwitchRust ko.1.inputs.1 ko.1.inputs.2).run t7 = some (rs, t8))
    (hq : a.1.committed 4 = some q) :
    ¬ vsoFail t8 root (stackClaimsOf a.1 q rs.2 rs.1 (claimsOf bus evs pcs ko.1) ood.1 ood.2)
      (vsoRegs a.1.stackLog a.2.2.toNat) := by
  obtain ⟨⟨_, hbl⟩, hrows, h16, h30, hr1, hr4⟩ := returns_announced bc _ _ _ ha
  have hl := layoutOk hbl hrows
  have hb := (returns_bus hl bc _ _ _ hbus).2.2
  have he := (returns_tablePhase hl bus _ _ _ hevs).2.2
  have hp := (returns_public hl pi _ _ _ hpcs).2
  have hk := returns_keccakPhase a.1 evs _ _ _ hko
  refine not_vsoFail_of h16 h30 hr1 hr4 (stackOk_walk hl hq ?_ ?_ (returns_readOod _ _ _ _ hood))
  · rw [(returns_ringSwitch _ _ _ _ _ hrs).1, hk.2, hl.qk]
  · intro c hc
    simp only [claimsOf, List.mem_append, List.mem_map, Option.mem_toList] at hc
    rcases hc with ((h | h) | h) | ⟨pw, hpw, rfl⟩
    · exact hb c h
    · exact he c h
    · exact hp c h
    · exact (hk.1 pw hpw).trans hl.qk.symm

/--
info: 'Rv64mc.ProofF.Whir.StackedOpening.Obligations.not_vsoFail'' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_vsoFail'

end Rv64mc.ProofF.Whir.StackedOpening.Obligations
