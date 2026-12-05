/-
  Rv64mcFaithful.ProofF.Walk.P11Fail

  **`verify_stacked_opening`'s panic is its Model's `none`** (`vsoFail_none11`): along `Tails.lean`'s fragments, a
  step's panic is its callee's Model `none`, and an `Err` (`False` in a `Then`) has none. So where the opening's Model
  returns, it does not panic (`not_vsoFail11`), which `COk`'s and the `finish` errors' `¬ walkFail` need.

  ## Main results

  * `then_none11`, `roundFail_none11`, `checksFail_none11`, `gluedSumFail_none11`, `terminalFail_none11`
  * `afterSumcheck_none11`, `afterChecks_none11`, `afterMerkleF_none11`, `finalBody_none11`, `afterReads_none11`,
    `commit_none11`, `nonFinalBody_none11`, `afterRounds_none11`, `rounds_none11`, `levels_none11`
  * `vsoFail_none11`, `not_vsoFail11`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Contract
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Tails
import Rv64mcFaithful.ProofF.Whir.StackedOpening.FailNone
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA3

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.ProofF.Whir.StackedOpening
open LeanVM.Protocol.Verifier (FoldRound)

/-- **A `Then` whose panic and rest are `none`** is `none`. -/
theorem then_none11 {α β : Type} {m : Model.TM α} {F : Model.TState → Prop} {k : α → Model.TState → Prop}
    {rest : α → Model.TM β} {t : Model.TState} (hF : ∀ t, F t → m.run t = none)
    (hk : ∀ a t', k a t' → (rest a).run t' = none) (h : Then m F k t) : (m >>= rest).run t = none := by
  rcases h with h | ⟨a, t', h1, h2⟩
  · exact bind_none (hF _ h)
  · exact bind_some h1 (hk _ _ h2)

theorem roundFail_none11 (c : E) {t : Model.TState} (h : roundFail t) : (Model.foldRoundRust c).run t = none := by
  unfold Model.foldRoundRust
  exact then_none11 (fun _ h => nextScalarsFail_none _ _ h) (fun _ _ hg => bind_none (grindFail_none hg)) h

theorem checksFail_none11 {sub : Model.SubspaceRust} {lanesOf : List (BitVec 64) → List E} {rounds : List FoldRound}
    {folded : List E} : ∀ {qs : List (BitVec 64 × List (BitVec 64))}, checksFail sub lanesOf rounds folded qs →
      qs.forM (fun qr => do
        let x := BF64.ofBitVec qr.1
        let value ← Model.foldRowRust (lanesOf qr.2) x rounds
        let expected ← Model.novelEvalRust folded (sub.at x)
        if value = expected then pure () else none) = none
  | [], h => h.elim
  | qr :: rest, h => by
    simp only [checksFail] at h
    rw [show ∀ (f : BitVec 64 × List (BitVec 64) → Option Unit) (l : List (BitVec 64 × List (BitVec 64))),
      (qr :: l).forM f = f qr >>= fun _ => l.forM f from fun _ _ => rfl]
    split at h
    · next v e h1 h2 =>
      obtain ⟨rfl, h⟩ := h
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, ite_true]
      exact checksFail_none11 h
    · next h12 =>
      rcases hv : Model.foldRowRust (lanesOf qr.2) (BF64.ofBitVec qr.1) rounds with _ | v
      · simp [hv]
      · rcases he : Model.novelEvalRust folded (sub.at (BF64.ofBitVec qr.1)) with _ | e
        · simp [hv, he]
        · exact (h12 v e hv he).elim

theorem gluedSumFail_none11 {point : List E} : ∀ {glued : List Model.GluedClaimRust} (w : E),
    gluedSumFail point glued → glued.foldlM (fun weight (g : Model.GluedClaimRust) => do
      let value ← g.weight.evaluate (point.drop g.foldStart)
      pure (weight + g.scalar * value)) w = none
  | [], _, h => h.elim
  | g :: gs, w, h => by
    rw [List.foldlM_cons]
    rcases h with h | ⟨⟨v, hv⟩, h⟩
    · simp [glued_none_of_fail h]
    · simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact gluedSumFail_none11 _ h

section Frag

variable {logN : Nat} {cfg : Model.WhirConfigRust} {basis : List E → Option E} {glued : List Model.GluedClaimRust}
  {alphas : List E} {mu : Nat} {folded : List E} {claim : E} {t : Model.TState}

theorem terminalFail_none11 {tail : List E} (h : terminalFail cfg basis glued alphas tail) :
    Model.terminalWeightRust basis (cfg.folds.getD 0 0) glued (alphas ++ tail) = none := by
  unfold terminalFail at h
  unfold Model.terminalWeightRust
  simp only at h
  split at h
  · next hb => simp only [hb, Option.bind_eq_bind, Option.bind_none]
  · next w hb =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some]
    exact gluedSumFail_none11 w h

theorem afterSumcheck_none11 {tail : List E} (h : afterSumcheckFail cfg basis glued alphas tail t) :
    (afterSumcheck cfg basis glued alphas mu folded tail claim).run t = none := by
  obtain ⟨hc, hT⟩ := h
  have hw := terminalFail_none11 hT
  unfold afterSumcheck
  refine bind_some (a := true) (t' := t) (by rw [← hc]; rfl) ?_
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, terminalRest, hw, Model.TM.ofOption]
  exact bind_none rfl

theorem afterChecks_none11 (h : afterChecksFail cfg basis glued alphas mu claim t) :
    (afterChecks cfg basis glued alphas mu folded claim).run t = none := by
  unfold afterChecks
  refine then_none11 (fun _ h => sumcheckFail_none _ _ _ h) (fun a _ hk => ?_) h
  obtain ⟨tail, c⟩ := a
  exact afterSumcheck_none11 hk

theorem afterMerkleF_none11 {level : Nat} {rounds : List FoldRound} {sub : Model.SubspaceRust}
    {queries : List (BitVec 64)} {words : List (List (BitVec 64))}
    (h : afterMerkleFFail cfg basis level glued claim alphas rounds mu sub folded queries words t) :
    (afterMerkleF cfg basis level glued claim alphas rounds mu sub folded queries words).run t = none := by
  unfold afterMerkleF
  refine then_none11 (fun t' ⟨hc, hk⟩ => ?_) (fun _ _ hk => afterChecks_none11 hk) h
  unfold Model.TM.whenChecked
  refine bind_some (a := true) (t' := t') (by rw [← hc]; rfl) ?_
  simp only [ite_true, Model.finalChecksRust, checksFail_none11 hk, Model.TM.ofOption]
  rfl

theorem finalBody_none11 {level foldCount : Nat} {s : Model.WhirLocals} {rounds : List FoldRound}
    {sub : Model.SubspaceRust} {bl : BitVec 64} {lw : Nat}
    (h : finalBodyFail cfg basis level foldCount s claim alphas rounds mu sub bl lw t) :
    (finalBody cfg basis level foldCount s claim alphas rounds mu sub bl lw).run t = none := by
  unfold finalBody
  refine then_none11 (fun _ h => nextScalarsFail_none _ _ h) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => grindFail_none h) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => h.elim) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => h.elim) (fun _ _ h => ?_) h
  exact afterMerkleF_none11 h

theorem afterReads_none11 {level : Nat} {rest : List (Nat × Nat)} {next : Model.WhirLocals → Model.TState → Prop}
    (hnext : ∀ s t, next s t → (Model.whirLevelsRust logN cfg basis (level + 1) rest s).run t = none)
    {s : Model.WhirLocals} {rounds : List FoldRound} {sub : Model.SubspaceRust} {nextRoot : List (BitVec 8)}
    {high oodPoint : List E} {oodValue : E} {queries : List (BitVec 64)} {lambda : E} {qw : List E}
    {words : List (List (BitVec 64))}
    (h : afterReadsFail next level s claim alphas rounds mu sub nextRoot high oodPoint oodValue queries lambda qw
      words t) :
    (afterReads logN cfg basis level rest s claim alphas rounds mu sub nextRoot high oodPoint oodValue queries lambda
      qw words).run t = none := by
  unfold afterReadsFail at h
  unfold afterReads
  rcases hb : Model.batchedRust sub mu (Model.lanesOfRust level) rounds high queries words qw with _ | b
  · exact bind_none rfl
  · rw [hb] at h; exact bind_some rfl (hnext _ _ h)

theorem commit_none11 {h w : Nat} (h1 : (Model.TM.nextScalars 2).run t = none) :
    (Model.TM.commit h w).run t = none := by
  unfold Model.TM.commit
  rw [StateT.run_bind, h1]
  rfl

theorem nonFinalBody_none11 {level foldCount : Nat} {rest : List (Nat × Nat)}
    {next : Model.WhirLocals → Model.TState → Prop}
    (hnext : ∀ s t, next s t → (Model.whirLevelsRust logN cfg basis (level + 1) rest s).run t = none)
    {s : Model.WhirLocals} {rounds : List FoldRound} {sub : Model.SubspaceRust} {bl : BitVec 64} {lw : Nat}
    (h : nonFinalBodyFail next cfg level foldCount s claim alphas rounds mu sub bl lw t) :
    (nonFinalBody logN cfg basis level foldCount rest s claim alphas rounds mu sub bl lw).run t = none := by
  unfold nonFinalBody
  refine then_none11 (fun _ h => commit_none11 (nextScalarsFail_none _ _ h)) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => nextScalarsFail_none _ _ h) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => readOod_none_of_fail h) (fun a _ h => ?_) h
  obtain ⟨oodPoint, oodValue⟩ := a
  refine then_none11 (fun _ h => grindFail_none h) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => h.elim) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => h.elim) (fun _ _ h => ?_) h
  refine then_none11 (fun _ h => h.elim) (fun _ _ h => ?_) h
  exact afterReads_none11 hnext h

theorem afterRounds_none11 {level foldCount levelRate : Nat} {rest : List (Nat × Nat)}
    {next : Model.WhirLocals → Model.TState → Prop}
    (hnext : ∀ s t, next s t → (Model.whirLevelsRust logN cfg basis (level + 1) rest s).run t = none)
    {s : Model.WhirLocals} {rounds : List FoldRound}
    (h : afterRoundsFail logN cfg basis level foldCount levelRate next s claim alphas rounds t) :
    (afterRounds logN cfg basis level foldCount levelRate rest s claim alphas rounds).run t = none := by
  unfold afterRoundsFail at h
  unfold afterRounds
  rcases hs : Model.SubspaceRust.new (logN - alphas.length) with _ | sub
  · rw [hs] at h; exact h.elim
  · rw [hs] at h
    dsimp only at h ⊢
    rw [hs]
    refine bind_some rfl ?_
    split
    · next hl => rw [ite_eq_left hl] at h; exact finalBody_none11 h
    · next hl => rw [ite_eq_right hl] at h; exact nonFinalBody_none11 hnext h

theorem rounds_none11 {level foldCount levelRate : Nat} {rest : List (Nat × Nat)}
    {next : Model.WhirLocals → Model.TState → Prop}
    (hnext : ∀ s t, next s t → (Model.whirLevelsRust logN cfg basis (level + 1) rest s).run t = none)
    {s : Model.WhirLocals} :
    ∀ (left : Nat) (claim : E) (alphas : List E) (rs : List FoldRound) (t : Model.TState),
      roundsFail logN cfg basis level foldCount levelRate next s left claim alphas rs t →
      (roundsRest logN cfg basis level foldCount levelRate rest s left claim alphas rs).run t = none
  | 0, claim, alphas, rs, t, h => by
    have := afterRounds_none11 (rest := rest) hnext h
    rw [← List.append_nil rs] at this
    exact this
  | left + 1, claim, alphas, rs, t, h => by
    rcases h with h | ⟨⟨c', r⟩, t', h1, h2⟩
    · unfold roundsRest
      rw [Model.foldRoundsRust]
      exact bind_none (bind_none (roundFail_none11 claim h))
    · rw [roundsRest_succ _ _ _ _ _ _ _ _ _ _ _ h1]
      exact rounds_none11 hnext left _ _ _ _ h2

theorem levels_none11 : ∀ (folds : List (Nat × Nat)) (level : Nat) (s : Model.WhirLocals) (t : Model.TState),
    levelsFail logN cfg basis level folds s t → (Model.whirLevelsRust logN cfg basis level folds s).run t = none
  | [], _, _, _, h => h.elim
  | (f, r) :: rest, level, s, t, h => by
    rw [whirLevels_cons]
    exact rounds_none11 (fun s t h => levels_none11 rest (level + 1) s t h) f s.claim s.alphas [] t h

end Frag

/-- **`verify_stacked_opening`'s panic is its Model's `none`.** -/
theorem vsoFail_none11 {t : Model.TState} {d : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {regs : Reg → Word} (h : vsoFail t d cs regs) : vsoRun t d cs regs = none := by
  obtain ⟨hl, c, t1, hs, h⟩ := h
  unfold vsoRun Model.verifyStackedOpeningRust
  refine bind_some (a := ()) (t' := t) (by simp [Model.TM.require, StateT.run, hl]) ?_
  refine bind_some hs ?_
  dsimp only at h ⊢
  split at h
  · next hd => rw [hd]; exact bind_none rfl
  · exact h.elim
  · next tg cfg hd hc =>
    rw [hd]
    refine bind_some rfl ?_
    unfold Model.verifyWhirRust
    rw [hc]
    exact bind_some rfl (levels_none11 _ _ _ _ h)

/-- **Where the opening's Model returns, it does not panic.** -/
theorem not_vsoFail11 {t : Model.TState} {d : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {regs : Reg → Word} {x : Unit × Model.TState} (h : vsoRun t d cs regs = some x) : ¬ vsoFail t d cs regs :=
  fun hf => by rw [vsoFail_none11 hf] at h; cases h

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.then_none11' depends on axioms: [propext] -/
#guard_msgs in #print axioms then_none11

/-- info: 'Rv64mc.ProofF.Walk.roundFail_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roundFail_none11

/-- info: 'Rv64mc.ProofF.Walk.checksFail_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checksFail_none11

/-- info: 'Rv64mc.ProofF.Walk.gluedSumFail_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gluedSumFail_none11

/-- info: 'Rv64mc.ProofF.Walk.terminalFail_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms terminalFail_none11

/-- info: 'Rv64mc.ProofF.Walk.afterSumcheck_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterSumcheck_none11

/-- info: 'Rv64mc.ProofF.Walk.afterChecks_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterChecks_none11

/-- info: 'Rv64mc.ProofF.Walk.afterMerkleF_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterMerkleF_none11

/-- info: 'Rv64mc.ProofF.Walk.finalBody_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finalBody_none11

/-- info: 'Rv64mc.ProofF.Walk.afterReads_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterReads_none11

/-- info: 'Rv64mc.ProofF.Walk.commit_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms commit_none11

/-- info: 'Rv64mc.ProofF.Walk.nonFinalBody_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nonFinalBody_none11

/-- info: 'Rv64mc.ProofF.Walk.afterRounds_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterRounds_none11

/-- info: 'Rv64mc.ProofF.Walk.rounds_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rounds_none11

/-- info: 'Rv64mc.ProofF.Walk.levels_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levels_none11

/-- info: 'Rv64mc.ProofF.Walk.vsoFail_none11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vsoFail_none11

/-- info: 'Rv64mc.ProofF.Walk.not_vsoFail11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_vsoFail11

end Rv64mc.ProofF.Walk
