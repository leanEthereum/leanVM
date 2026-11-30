/-
  LeanVM.FvEntry.PhasesHonest

  The honest prover's nine phases end together with their scripts: `runScript_honest` without its
  shape hypotheses.
-/

module

public import LeanVM.FvEntry.PhasesHonestSteps

/-!
# The honest phases end with their scripts

Over a permutation in `Id`, for a valid execution within the cap, a valid rate and the executable
data `W` the specification's (`WitnessSpec`; `witness?_spec` gives it for the witness `prove`
computes):

* `honest_phases_done`: the honest script's run (`runScript` of `honestScript`) finds no nonce for
  some proof of work, or each of its nine phases, run beside the verifier's phase from the state
  the one before ended in (`phaseRun`), ends together with its script: the announcement (the
  verifier reads `W.layout` and `ρ`), the commitment, the out-of-domain sample (the verifier's
  claim `scriptOod` of the script's point and value), the bus, the table sumcheck, the public input
  and the Keccak phase (the verifier's value the script's), ring switching (the verifier's
  `ringValue` of the script's result) and the stacked opening.
* `runScript_honest'`: the same, with the proof the last state's (`runScript_honest`, its shape
  hypotheses discharged).
* `prove_phases`: a proof `prove` returns is the last state's of those nine phase runs.

A run finds no nonce only where a proof of work's search below `fuel` fails, where `prove`
returns `none` (`fvProve` then returns `.error .prove`).
-/

@[expose] public section

namespace LeanVM.FvEntry.Phases

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.Whir.Complete LeanVM.Prover

section Chain

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
variable (fuel : ℕ) {α β γ δ ε : Type}

/-- A phase that finds no nonce, inside a program that continues: the run finds none. -/
theorem runFromState_none' {P : VerifierProgram α} {S : Script β} {σ : PState}
    (h : phaseRun F fuel P (some S) σ = pure none)
    (k : α → VerifierProgram γ) (r : γ → VerifierProgram ε) (g : β → Script δ) :
    runFromState F fuel ((P >>= k) >>= r) (some (S.bind g)) σ = pure none := by
  show runFromState F fuel ((P.bind k).bind r) _ σ = _
  rw [vbind_assoc]
  have hb := runFromState_bind F fuel (fun a ↦ (k a).bind r) g P (some S) σ
  rw [h, pure_bind] at hb
  exact hb

/-- The last phase finds no nonce: the run finds none. -/
theorem runFromState_last_none {P : VerifierProgram α} {S : Script β} {σ : PState}
    (h : phaseRun F fuel P (some S) σ = pure none) (r : α → VerifierProgram γ) :
    runFromState F fuel (P >>= r) (some S) σ = pure none := by
  have hb := runFromState_bind F fuel r Script.ret P (some S) σ
  rw [h, pure_bind] at hb
  simp only [Option.map_some, sbind_ret] at hb
  exact hb

theorem or_of_eq {τ : Type} {Q : Prop} {a b c : τ} (e : a = b) (h : b = c ∨ Q) : a = c ∨ Q :=
  e ▸ h

end Chain

variable (F : KeccakState → Id KeccakState) (fuel : ℕ)
variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {ρ : ℕ} {W : Witness}

/-- **The honest phases end with their scripts**: see the module docstring. -/
theorem honest_phases_done (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30)
    (hρ : validRate ρ) (hW : WitnessSpec prog input t W) (seed : KeccakState) :
    runScript F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (honestScript W ρ (publicInputDigest input)) seed fuel = pure none ∨
      ∃ (oodS : List E × E) (bus : BusResult) (ev : List (List E × List E))
        (pub : List ColumnClaim) (kc : List ColumnClaim × List E × List E) (ringS : RingOut)
        (σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇ σ₈ σ₉ : PState),
        phaseRun F fuel (readAnnouncedSizes (bytecodeWords prog))
            (some (Script.sendList (W.announce ρ))) (PState.init seed) =
          pure (some (.done (W.layout, ρ) (some (.ret ())) σ₁)) ∧
        phaseRun F fuel (commitStack W.layout.stackLog ρ)
            (some (Script.commitS (stackWordFast W.layout.stackLog ρ W.stack))) σ₁ =
          pure (some (.done () (some (.ret ())) σ₂)) ∧
        phaseRun F fuel (readOod W.layout.stackLog) (some (oodFast W.layout.stackLog W.stack)) σ₂ =
          pure (some (.done (scriptOod oodS) (some (.ret oodS)) σ₃)) ∧
        phaseRun F fuel (verifyBusBalance computedBytecodeValue W.layout)
            (some (Script.alongside (verifyBusBalance computedBytecodeValue W.layout)
              (busFast W.layout W.cols))) σ₃ =
          pure (some (.done bus (some (.ret bus)) σ₄)) ∧
        phaseRun F fuel (tablePhase W.layout bus)
            (some (Script.alongside (tablePhase W.layout bus)
              (tableFast W.cols W.layout.tableLogHeights bus))) σ₄ =
          pure (some (.done ev (some (.ret ev)) σ₅)) ∧
        phaseRun F fuel (publicInputPhase W.layout (publicInputDigest input))
            (some (Script.alongside (publicInputPhase W.layout (publicInputDigest input))
              Script.sampleE)) σ₅ =
          pure (some (.done pub (some (.ret pub)) σ₆)) ∧
        phaseRun F fuel (keccakPhase W.layout ev)
            (some (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve
              (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev))) σ₆ =
          pure (some (.done kc (some (.ret kc)) σ₇)) ∧
        phaseRun F fuel (ringSwitch kc.2.1 kc.2.2) (some (ringFast kc.2.1 kc.2.2)) σ₇ =
          pure (some (.done (ringValue ringS) (some (.ret ringS)) σ₈)) ∧
        phaseRun F fuel
            (verifyStackedOpening W.layout.stackLog ρ
              (verifierOpeningClaims W.layout bus ev pub kc.1 (scriptOod oodS) (ringValue ringS)))
            (some (openingFast W.layout.stackLog ρ W.stack
              (scriptOpeningClaims W.layout bus ev pub kc oodS ringS))) σ₈ =
          pure (some (.done () (some (.ret ())) σ₉)) := by
  have hd := honestData_of hv hcap hρ hW
  generalize traceSizes prog input t = s at hd
  generalize stackOf prog s (traceWitness prog input t) = q at hd
  rw [runScript_eq_runFromState]
  unfold leanVmVerifierProgram verifyExecution honestScript
  -- the announcement
  rcases ends_announce F fuel hd (PState.init seed) treesAgree_nil with
    h₁ | ⟨_, ⟨⟩, σ₁, h₁, rfl, ht₁⟩
  · exact Or.inl (runFromState_none' F fuel h₁ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₁ _ _ _) ?_
  -- the commitment
  rcases ends_commit F fuel hd σ₁ ht₁ with h₂ | ⟨⟨⟩, ⟨⟩, σ₂, h₂, ht₂⟩
  · exact Or.inl (runFromState_none' F fuel h₂ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₂ _ _ _) ?_
  -- the out-of-domain sample
  rcases ends_ood F fuel hd _ σ₂ ht₂ with h₃ | ⟨_, oodS, σ₃, h₃, rfl, hoh, hom, ht₃⟩
  · exact Or.inl (runFromState_none' F fuel h₃ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₃ _ _ _) ?_
  -- the bus
  rcases ends_bus F fuel hd _ σ₃ ht₃ with h₄ | ⟨bus, _, σ₄, h₄, rfl, hbg, hbcol, hbok, ht₄⟩
  · exact Or.inl (runFromState_none' F fuel h₄ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₄ _ _ _) ?_
  -- the table sumcheck
  rcases ends_table F fuel hd hbg hbok _ σ₄ ht₄ with
    h₅ | ⟨ev, _, σ₅, h₅, rfl, hrows, htrue, htl, ⟨z, hz⟩, ht₅⟩
  · exact Or.inl (runFromState_none' F fuel h₅ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₅ _ _ _) ?_
  -- the public input
  rcases ends_pub F fuel hd _ σ₅ ht₅ with
    h₆ | ⟨pub, _, σ₆, h₆, rfl, hpub, hpl, hpcol, hpmem, ht₆⟩
  · exact Or.inl (runFromState_none' F fuel h₆ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₆ _ _ _) ?_
  -- the Keccak phase
  rcases ends_keccak F fuel hd hbcol hbok hrows htrue z hz hpub hpcol hpmem _ σ₆ ht₆ with
    h₇ | ⟨⟨kOut, kPoint, kSlices⟩, _, σ₇, h₇, rfl, hout, hkc, hsl, hkl, ht₇⟩
  · exact Or.inl (runFromState_none' F fuel h₇ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₇ _ _ _) ?_
  -- ring switching
  rcases ends_ring F fuel hd hsl _ σ₇ ht₇ with h₈ | ⟨_, ringS, σ₈, h₈, rfl, hrh, hrm, ht₈⟩
  · exact Or.inl (runFromState_none' F fuel h₈ _ _ _)
  refine or_of_eq (runFromState_step' F fuel h₈ _ _ _) ?_
  -- the stacked opening
  rcases ends_opening F fuel hd (kc := (kOut, kPoint, kSlices)) hbg hbok hrows htl hpl hpmem hout
      hkc hkl hoh hom hrh hrm σ₈ ht₈ with h₉ | ⟨⟨⟩, ⟨⟩, σ₉, h₉, -⟩
  · exact Or.inl (runFromState_last_none F fuel h₉ _)
  exact Or.inr ⟨oodS, bus, ev, pub, (kOut, kPoint, kSlices), ringS,
    σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈, σ₉, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

/-- **The transcript bridge without shape hypotheses**: the honest script's run finds no nonce for
some proof of work, or its nine phases end with their scripts at the values
`honest_phases_done` names, and its proof is the last state's. -/
theorem runScript_honest' (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30)
    (hρ : validRate ρ) (hW : WitnessSpec prog input t W) (seed : KeccakState) :
    runScript F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (honestScript W ρ (publicInputDigest input)) seed fuel = pure none ∨
      ∃ (oodS : List E × E) (bus : BusResult) (ev : List (List E × List E))
        (pub : List ColumnClaim) (kc : List ColumnClaim × List E × List E) (ringS : RingOut)
        (σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇ σ₈ σ₉ : PState),
        phaseRun F fuel (readAnnouncedSizes (bytecodeWords prog))
            (some (Script.sendList (W.announce ρ))) (PState.init seed) =
          pure (some (.done (W.layout, ρ) (some (.ret ())) σ₁)) ∧
        phaseRun F fuel (commitStack W.layout.stackLog ρ)
            (some (Script.commitS (stackWordFast W.layout.stackLog ρ W.stack))) σ₁ =
          pure (some (.done () (some (.ret ())) σ₂)) ∧
        phaseRun F fuel (readOod W.layout.stackLog) (some (oodFast W.layout.stackLog W.stack)) σ₂ =
          pure (some (.done (scriptOod oodS) (some (.ret oodS)) σ₃)) ∧
        phaseRun F fuel (verifyBusBalance computedBytecodeValue W.layout)
            (some (Script.alongside (verifyBusBalance computedBytecodeValue W.layout)
              (busFast W.layout W.cols))) σ₃ =
          pure (some (.done bus (some (.ret bus)) σ₄)) ∧
        phaseRun F fuel (tablePhase W.layout bus)
            (some (Script.alongside (tablePhase W.layout bus)
              (tableFast W.cols W.layout.tableLogHeights bus))) σ₄ =
          pure (some (.done ev (some (.ret ev)) σ₅)) ∧
        phaseRun F fuel (publicInputPhase W.layout (publicInputDigest input))
            (some (Script.alongside (publicInputPhase W.layout (publicInputDigest input))
              Script.sampleE)) σ₅ =
          pure (some (.done pub (some (.ret pub)) σ₆)) ∧
        phaseRun F fuel (keccakPhase W.layout ev)
            (some (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve
              (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev))) σ₆ =
          pure (some (.done kc (some (.ret kc)) σ₇)) ∧
        phaseRun F fuel (ringSwitch kc.2.1 kc.2.2) (some (ringFast kc.2.1 kc.2.2)) σ₇ =
          pure (some (.done (ringValue ringS) (some (.ret ringS)) σ₈)) ∧
        phaseRun F fuel
            (verifyStackedOpening W.layout.stackLog ρ
              (verifierOpeningClaims W.layout bus ev pub kc.1 (scriptOod oodS) (ringValue ringS)))
            (some (openingFast W.layout.stackLog ρ W.stack
              (scriptOpeningClaims W.layout bus ev pub kc oodS ringS))) σ₈ =
          pure (some (.done () (some (.ret ())) σ₉)) ∧
        runScript F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
          (honestScript W ρ (publicInputDigest input)) seed fuel = pure (some σ₉.proof) := by
  rcases honest_phases_done F fuel hv hcap hρ hW seed with h | ⟨oodS, bus, ev, pub, kc, ringS,
      σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈, σ₉, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  · exact Or.inl h
  exact Or.inr ⟨oodS, bus, ev, pub, kc, ringS, σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈, σ₉,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    runScript_honest F fuel (kOut := kc.1) (kPoint := kc.2.1) (kSlices := kc.2.2)
      h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉⟩

/-- **A proof the honest prover returns** is the last state's of its nine phase runs, each ending
with its script, from the seed's state. -/
theorem prove_phases (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30)
    (hρ : validRate ρ) {p : Proof} (hp : Id.run (prove F prog input t ρ fuel) = some p) :
    ∃ (W : Witness), witness? prog input t = some W ∧
      ∃ (oodS : List E × E) (bus : BusResult) (ev : List (List E × List E))
        (pub : List ColumnClaim) (kc : List ColumnClaim × List E × List E) (ringS : RingOut)
        (σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇ σ₈ σ₉ : PState),
        phaseRun F fuel (readAnnouncedSizes (bytecodeWords prog))
            (some (Script.sendList (W.announce ρ)))
            (PState.init (Id.run (spongeSeedWith F (bytecodeWords prog)
              (publicInputDigest input)))) =
          pure (some (.done (W.layout, ρ) (some (.ret ())) σ₁)) ∧
        phaseRun F fuel (commitStack W.layout.stackLog ρ)
            (some (Script.commitS (stackWordFast W.layout.stackLog ρ W.stack))) σ₁ =
          pure (some (.done () (some (.ret ())) σ₂)) ∧
        phaseRun F fuel (readOod W.layout.stackLog) (some (oodFast W.layout.stackLog W.stack)) σ₂ =
          pure (some (.done (scriptOod oodS) (some (.ret oodS)) σ₃)) ∧
        phaseRun F fuel (verifyBusBalance computedBytecodeValue W.layout)
            (some (Script.alongside (verifyBusBalance computedBytecodeValue W.layout)
              (busFast W.layout W.cols))) σ₃ =
          pure (some (.done bus (some (.ret bus)) σ₄)) ∧
        phaseRun F fuel (tablePhase W.layout bus)
            (some (Script.alongside (tablePhase W.layout bus)
              (tableFast W.cols W.layout.tableLogHeights bus))) σ₄ =
          pure (some (.done ev (some (.ret ev)) σ₅)) ∧
        phaseRun F fuel (publicInputPhase W.layout (publicInputDigest input))
            (some (Script.alongside (publicInputPhase W.layout (publicInputDigest input))
              Script.sampleE)) σ₅ =
          pure (some (.done pub (some (.ret pub)) σ₆)) ∧
        phaseRun F fuel (keccakPhase W.layout ev)
            (some (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve
              (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev))) σ₆ =
          pure (some (.done kc (some (.ret kc)) σ₇)) ∧
        phaseRun F fuel (ringSwitch kc.2.1 kc.2.2) (some (ringFast kc.2.1 kc.2.2)) σ₇ =
          pure (some (.done (ringValue ringS) (some (.ret ringS)) σ₈)) ∧
        phaseRun F fuel
            (verifyStackedOpening W.layout.stackLog ρ
              (verifierOpeningClaims W.layout bus ev pub kc.1 (scriptOod oodS) (ringValue ringS)))
            (some (openingFast W.layout.stackLog ρ W.stack
              (scriptOpeningClaims W.layout bus ev pub kc oodS ringS))) σ₈ =
          pure (some (.done () (some (.ret ())) σ₉)) ∧
        p = σ₉.proof := by
  obtain ⟨W, hW, hspec⟩ := witness?_spec hv hcap
  rw [prove_eq_runScript F hW hρ] at hp
  refine ⟨W, hW, ?_⟩
  rcases runScript_honest' F fuel hv hcap hρ hspec
      (Id.run (spongeSeedWith F (bytecodeWords prog) (publicInputDigest input))) with
    h | ⟨oodS, bus, ev, pub, kc, ringS, σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈, σ₉,
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hr⟩
  · rw [h] at hp
    cases hp
  · rw [hr] at hp
    cases hp
    exact ⟨oodS, bus, ev, pub, kc, ringS, σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈, σ₉,
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, rfl⟩

end LeanVM.FvEntry.Phases

end
