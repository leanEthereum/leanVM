/-
  Zkvm.EndToEnd.Sound.SkelFull

  The whole verifier's skeleton: the cut verifier's, with the final level's opening and sumcheck.
-/

module

public import Zkvm.EndToEnd.Sound.SkelDecode

/-!
# The whole verifier's skeleton

The cut verifier's skeleton (`SkelDecode.lean`) stops at the final polynomial. The whole
verifier's goes on: the final level's proof of work, its positions' samples, its opening and the
last sumcheck (`skFinalTail`), so `skBodyFull layout ρ` is every
transcript operation of the verifier after the announced sizes, computed from the layout and the
rate.

* `SkelAt.finalQueries`: the final opening is at the positions its samples give;
* `skel_veBodyG`: the body's skeleton, whatever checks the bytecode's value;
* **`fits_verifyExecution_ret`**, `fits_deferringVerifierProgram`:
  along a history on which the verifier returns, the history gives the announced sizes
  (`decSizes`) and the verifier performs `skSizes ++ skBodyFull` at them, so the replay of that
  skeleton is the verifier's replay (`skelReplay_of_replayU`). The verifier checks the bytecode's
  value last, the body right after the bus phase: the verifier performs the body's operations
  wherever it returns (`fits_of_bind_neverRet`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common Common.Parameters Common.Transcript Iop Pcs.Parameters Pcs.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  Snark.Rom LeanVM.Protocol.Verifier Pcs.Whir.Sound

@[expose] public section

/-- The samples of the final positions' loop. -/
def sqFinalSamples (depth count : ℕ) : ℕ := sqSamples depth count count

/-- **The final opening after its positions**: the final positions' loop from the empty context,
then the opening of commitment `i` at the positions. -/
theorem SkelAt.finalQueries {β : Type} (i depth count : ℕ)
    {f : List ℕ → List (List K) → VerifierProgram β} {sk : List Op}
    (hf : ∀ qs rows, SkelAt [] (f qs rows) sk) :
    SkelAt [] ((sampleQueries depth count).bind fun qs ↦
        (VerifierProgram.queryOpenings i qs).bind fun rows ↦ f qs rows)
      (List.replicate (sqFinalSamples depth count) .sample ++ (.query i depth count :: sk)) :=
  SkelAt.sampleQueriesAux_bind depth count count [] _ fun _ _ ↦
    SkelAt.query (by rw [List.append_nil, List.reverse_reverse]) fun rows ↦ hf _ rows

/-- The skeleton of the final level after its folds, `A` the folds made: the final polynomial, the
proof of work, the positions' samples, the opening of commitment `index` at those positions, and
the last sumcheck. -/
def skFinalTail (logN index A : ℕ) (level : Whir.Level) : List Op :=
  List.replicate (2 ^ (logN - A) + level.fold) .read ++ skGrind Whir.queryGrindingBits ++
    List.replicate (sqFinalSamples (logN - A + level.logInvRate) level.queries) .sample ++
    [.query index (logN - A + level.logInvRate) level.queries] ++
    skSum 3 (List.replicate (logN - A) false)

theorem skel_finalTailG (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (rounds : List FoldRound) :
    SkelP (finalTailG logN laneFolds eb index level s rounds)
      (skFinalTail logN index s.alphas.length level) fun _ ↦ True := by
  unfold finalTailG
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  refine ⟨?_, fun _ _ ↦ trivial⟩
  -- The proof of work empties the context before the positions' samples.
  exact (Skel.bind (skel_readScalars _).1 fun folded _ _ ↦
    SkelAt.grindProofOfWork_bind (by decide) (SkelAt.finalQueries _ _ _ fun qs rows ↦
      (((skel_require _).bind fun _ _ ↦ (skel_sumcheck 3 _ _).bind fun _ _ ↦
        (skel_require _).bind fun _ _ ↦ SkelP.ret (Q := fun _ : List E ↦ True) trivial).mono
        (sk' := skSum 3 (List.replicate (logN - s.alphas.length) false))
        (by simp [List.map_replicate]) fun _ h ↦ h).1 [])).mono
    (by simp [skFinalTail, List.append_assoc])

/-- The skeleton of the levels from level `index`, whole, `A` the folds made before them. -/
def skLevelsFull (logN : ℕ) : ℕ → ℕ → List Whir.Level → List Op
  | _, _, [] => []
  | index, A, [level] => skFoldRounds level.fold ++ skFinalTail logN index (A + level.fold) level
  | index, A, level :: next :: rest => skFoldRounds level.fold ++
      skMidTail logN index (A + level.fold) level next ++
      skLevelsFull logN (index + 1) (A + level.fold) (next :: rest)

theorem skLevelsFull_eq (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    skLevelsFull logN index A levels = skLevelsWith logN (skFinalTail logN) index A levels
  | _, _, [] => rfl
  | _, _, [_] => rfl
  | index, A, level :: next :: rest => by
    rw [skLevelsFull, skLevelsWith,
      skLevelsFull_eq logN (index + 1) (A + level.fold) (next :: rest)]

/-- The skeleton of the opening at the stack's size and the rate. -/
def skWhirFull (logN logInvRate : ℕ) : List Op :=
  match Whir.ladder logN logInvRate with
  | some config => skLevelsFull logN 0 0 config
  | none => []

theorem skel_verifyStackedOpeningG (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    SkelP (verifyStackedOpeningG stackLog logInvRate claims)
      ([.sample] ++ skWhirFull stackLog logInvRate) fun _ ↦ True := by
  unfold verifyStackedOpeningG verifyWhirG
  simp only [VerifierProgram.bind_eq]
  refine ((skel_require _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    (skel_liftOption _).bind (sk₂ := skWhirFull stackLog logInvRate) (Q₂ := fun _ ↦ True)
      fun config hc ↦ ?_).mono (by simp) fun _ h ↦ h
  rw [whirLevelsG_eq]
  exact (skel_whirLevelsGF_with stackLog _ (skFinalTail stackLog) (fun index level s rounds ↦ by
    unfold finFull
    simp only [VerifierProgram.bind_eq]
    exact ((skel_finalTailG stackLog _ _ index level s rounds).bind fun _ _ ↦
      SkelP.ret (Q := fun _ : WhirTrace ↦ True) trivial).mono (List.append_nil _)
      fun _ _ ↦ trivial) 0 config ⟨_, [], []⟩).mono (sk' := skWhirFull stackLog logInvRate)
    (by rw [skWhirFull, hc]; exact (skLevelsFull_eq stackLog 0 0 config).symm) fun _ h ↦ h

/-- The skeleton of the verifier's body at a layout and a rate. -/
def skBodyFull (layout : Verifier.Layout) (ρ : ℕ) : List Op :=
  skCommitStack layout.stackLog ρ layout.stackLanes ++ skOod layout.stackLog ++ skFront layout ++
    skRing ++ ([.sample] ++ skWhirFull layout.stackLog ρ)

/-- **The verifier's body's skeleton**, fixed by the layout and the rate, the bytecode's value
checked by `ev` without a transcript operation. -/
theorem skel_veBodyG (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, SkelP (ev w p v) [] fun _ ↦ True) (pd : Digest256) (layout : Verifier.Layout)
    (ρ : ℕ) : SkelP (veBodyG ev pd layout ρ) (skBodyFull layout ρ) fun _ ↦ True := by
  unfold veBodyG
  simp only [VerifierProgram.bind_eq]
  exact ((skel_commitStack _ _ _).bind fun _ _ ↦ (skel_readOod _).bind fun _ _ ↦
    (skel_frontProg ev hev layout pd).bind fun r _ ↦ (skel_ringSwitch _ _).bind fun y _ ↦
    skel_verifyStackedOpeningG _ _ _).mono (by simp [skBodyFull, List.append_assoc]) fun _ h ↦ h

/-- A program whose skeleton is empty returns at once or never. -/
theorem SkelP.eq_ret_or {e : VerifierProgram Unit} {Q : Unit → Prop} (he : SkelP e [] Q) :
    e = .ret () ∨ e.NeverRet := by
  by_cases hn : e.NeverRet
  · exact .inr hn
  · simp only [VerifierProgram.NeverRet, not_forall, not_not] at hn
    obtain ⟨l, u, hl⟩ := hn
    have hfit := he.1 [] l u hl
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq] at hl
      exact .inl hl
    | cons _ _ =>
      rw [Fits] at hfit
      exact hfit.elim

/-- Nodes of the same kind perform the same operation. -/
theorem opFits_of_sameNode {α : Type} {cs : List E} {q q' : VerifierProgram α} {op : Op}
    (hs : VerifierProgram.SameNode q q') (h : opFits cs q op) : opFits cs q' op := by
  cases q <;> cases q' <;> try exact (hs : False).elim
  all_goals cases op <;> try exact (h : False).elim
  all_goals first
    | trivial
    | (obtain rfl := (hs : _ = _); exact h)
    | (obtain ⟨rfl, rfl, rfl⟩ := (hs : _ ∧ _ ∧ _); exact h)
    | (obtain ⟨rfl, rfl⟩ := (hs : _ ∧ _); exact h)

/-- **Replacing continuations by ones that never return keeps the operations** along a history on
which the new program returns. -/
theorem fits_of_bind_neverRet {α β : Type} {p : VerifierProgram α} {f g : α → VerifierProgram β}
    (hfg : ∀ a, g a = f a ∨ (g a).NeverRet) {b : β} :
    ∀ (h l : List Ev) {cs : List E} {sk : List Op} {q₁ q₂ : VerifierProgram β},
      (p.bind g).after (l ++ h) = some (.ret b) → (p.bind f).after l = some q₁ →
      (p.bind g).after l = some q₂ → Fits cs q₁ h sk → Fits cs q₂ h sk
  | [], _, _, _, _, _, _, _, _, hfit => by rw [Fits] at hfit ⊢; exact hfit
  | _ :: _, _, _, [], _, _, _, _, _, hfit => by rw [Fits] at hfit; exact hfit.elim
  | e :: h, l, cs, op :: sk, q₁, q₂, hret, hq₁, hq₂, hfit => by
    rw [Fits] at hfit ⊢
    obtain ⟨hop, q₁', hq₁', hfit⟩ := hfit
    have hb : ¬ VerifierProgram.BadAt p f g l := fun hb ↦
      VerifierProgram.not_badAt_of_ret hfg hret (VerifierProgram.badAt_append _ hb)
    obtain ⟨q, hq, hs⟩ := VerifierProgram.sameNode_of_not_badAt hb hq₂
    rw [hq₁, Option.some.injEq] at hq
    subst hq
    have hret' : (p.bind g).after ((l ++ [e]) ++ h) = some (.ret b) := by
      rwa [List.append_assoc, List.singleton_append]
    obtain ⟨q₂', hq₂'⟩ : ∃ q₂', q₂.after [e] = some q₂' := by
      rw [VerifierProgram.after_append, VerifierProgram.after_append, hq₂, Option.bind_some] at hret'
      rcases hq₂e : q₂.after [e] with _ | q₂'
      · rw [hq₂e] at hret'
        simp at hret'
      · exact ⟨q₂', rfl⟩
    exact ⟨opFits_of_sameNode hs hop, q₂', hq₂',
      fits_of_bind_neverRet hfg h (l ++ [e]) hret' (by rw [VerifierProgram.after_append, hq₁,
        Option.bind_some, hq₁']) (by rw [VerifierProgram.after_append, hq₂, Option.bind_some, hq₂'])
        hfit⟩

/-- **The verifier, then a verdict, performs its skeleton**: the announced sizes', then the
body's at the sizes the history gives; the check moved last by `fits_of_bind_neverRet`. -/
theorem fits_verifyExecution_ret {γ : Type} (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, SkelP (ev w p v) [] fun _ ↦ True) (bytecode : List K) (pd : Digest256)
    (c : γ) {hist : List Ev} {c' : γ}
    (h : ((verifyExecution ev bytecode pd).bind fun _ ↦ VerifierProgram.ret c).after hist =
      some (.ret c')) :
    ∃ a, decSizes bytecode (hist.take skSizes.length) = some a ∧
      Fits [] ((verifyExecution ev bytecode pd).bind fun _ ↦ VerifierProgram.ret c) hist
        (skSizes ++ skBodyFull a.1 a.2) := by
  have hcont : ∀ x, ((veRestG pd x).bind fun _ ↦ (veCheck ev x).bind fun _ ↦
      VerifierProgram.ret c) = ((veCheck ev x).bind fun _ ↦ (veRestG pd x).bind fun _ ↦
      VerifierProgram.ret c) ∨ ((veRestG pd x).bind fun _ ↦ (veCheck ev x).bind fun _ ↦
      VerifierProgram.ret c).NeverRet := fun x ↦
    VerifierProgram.bind_postpone (SkelP.eq_ret_or (hev _ _ _)) _ _
  have hlate : (verifyExecution ev bytecode pd).bind (fun _ ↦ VerifierProgram.ret c) =
      (vePre bytecode).bind fun x ↦ (veRestG pd x).bind fun _ ↦ (veCheck ev x).bind fun _ ↦
        VerifierProgram.ret c := by
    rw [verifyExecution_eq]
    simp only [VerifierProgram.bind_assoc]
  have hearly : (verifyExecutionClaimsG ev bytecode pd).bind (fun _ ↦ VerifierProgram.ret c) =
      (vePre bytecode).bind fun x ↦ (veCheck ev x).bind fun _ ↦ (veRestG pd x).bind fun _ ↦
        VerifierProgram.ret c := by
    rw [verifyExecutionClaimsG_eq]
    simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  have hghost : ∀ {hist : List Ev},
      ((verifyExecutionClaimsG ev bytecode pd).bind fun _ ↦ VerifierProgram.ret c).after hist =
        some (.ret c') → ∃ a, decSizes bytecode (hist.take skSizes.length) = some a ∧
          Fits [] ((verifyExecutionClaimsG ev bytecode pd).bind fun _ ↦ VerifierProgram.ret c)
            hist (skSizes ++ skBodyFull a.1 a.2) := by
    intro hist h
    unfold verifyExecutionClaimsG at h ⊢
    simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind] at h ⊢
    exact fits_sizes_bind bytecode (g := fun _ _ ↦ c)
      (fun a ↦ (skel_veBodyG ev hev pd a.1 a.2).1) h
  rw [hlate] at h ⊢
  obtain ⟨a, hdec, hfits⟩ := hghost (by rw [hearly]; exact VerifierProgram.after_ret_of_bind hcont h)
  rw [hearly] at hfits
  exact ⟨a, hdec, fits_of_bind_neverRet hcont hist [] (by rwa [List.nil_append]) rfl rfl hfits⟩

/-- **The deferring verifier performs its skeleton.** -/
theorem fits_deferringVerifierProgram (claim : BytecodeClaim) (bytecode : List K) (pd : Digest256)
    {hist : List Ev} {b : Bool}
    (h : (deferringVerifierProgram claim bytecode pd).after hist = some (.ret b)) :
    ∃ a, decSizes bytecode (hist.take skSizes.length) = some a ∧
      Fits [] (deferringVerifierProgram claim bytecode pd) hist
        (skSizes ++ skBodyFull a.1 a.2) :=
  fits_verifyExecution_ret _ (skel_claimedBytecodeValue claim) bytecode pd true h

end
end LeanVM.Protocol.EndToEnd.Sound
