module

public import LeanVM.Pcs.Complete.Experiment
public import LeanVM.Pcs.Complete.PotRun
public import LeanVM.Pcs.Ladder
public import LeanVM.Protocol.Compile.Rom.Complete

/-!
# The honest side's runs against a log

`look_reject`: if the honest side rejects a ticket of a valid shape with every query answered from
a log, the log's proof-of-work potential is at least one, or it holds a permutation answer whose
challenge is zero.

The honest side's calls are answered from the log in `Option` (`lookH`, `lookF`). Where the
deterministic completeness (`Deterministic.lean`) is used, they are answered by the total hash and
permutation that agree with the log (`hOf`, `fOf`), through `simulateQ_id_of_look`.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom
open LeanVM.Prover (Script Tree findNonceM buildTreeWithHash)
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed levelLanes encodeFirst proveWhir)
open OracleComp OracleSpec

/-! ## Simulation commutes with the forms -/

section Transport

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_commitWithHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) :
    simulateQ impl (commitWithHash callKeccak256 shape words rc) =
      commitWithHash (implH impl) shape words rc := by
  rw [commitWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH]

theorem simulateQ_oodPointsWithHash (shape : Shape) (root : Digest256) :
    simulateQ impl (oodPointsWithHash callKeccak256 shape root) =
      oodPointsWithHash (implH impl) shape root := by
  rw [oodPointsWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH]

theorem simulateQ_claimSeedWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    simulateQ impl (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim) =
      claimSeedWithHash (implH impl) (implF impl) shape commitment claim := by
  rw [claimSeedWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH, simulateQ_queryF]

theorem simulateQ_pcsRun {A : Type} (P : PcsProgram A) (s : VerifierProgramState) :
    simulateQ impl (runWithHash callKeccak256 callKeccakF1600 P s) =
      runWithHash (implH impl) (implF impl) P s := by
  rw [runWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH, simulateQ_queryF]

theorem simulateQ_pcsRunFrom (fuel : Nat) {A B : Type} (P : PcsProgram A) (S : Option (Script B))
    (sp : Sponge) (cs : List (Tree × Nat)) :
    simulateQ impl (runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) =
      runFromWithHash (implH impl) (implF impl) fuel P S sp cs := by
  rw [runFromWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH, simulateQ_queryF]

theorem simulateQ_proveWithHash {shape : Shape} (committed : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : Nat) :
    simulateQ impl (proveWithHash callKeccak256 callKeccakF1600 committed point coins fuel) =
      proveWithHash (implH impl) (implF impl) committed point coins fuel := by
  rw [proveWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH, simulateQ_queryF]

theorem simulateQ_verifyWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    simulateQ impl (verifyWithHash callKeccak256 callKeccakF1600 shape commitment claim proof) =
      verifyWithHash (implH impl) (implF impl) shape commitment claim proof := by
  rw [verifyWithHash_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [simulateQ_queryH, simulateQ_queryF]

end Transport

/-! ## From the log to the total calls -/

/-- The hash the log gives, `default` where it has no answer. -/
def hOf (ℓ : Log) : Bytes → Digest256 := fun x ↦ (lookH ℓ x).getD default

/-- The permutation the log gives, `default` where it has no answer. -/
def fOf (ℓ : Log) : KeccakState → KeccakState := fun s ↦ (lookF ℓ s).getD default

theorem hOf_spec (ℓ : Log) : ∀ x u, lookH ℓ x = some u → hOf ℓ x = u := fun x u hx ↦ by
  simp [hOf, hx]

theorem fOf_spec (ℓ : Log) : ∀ s u, lookF ℓ s = some u → fOf ℓ s = u := fun s u hs ↦ by
  simp [fOf, hs]

theorem id_of_look (ℓ : Log) {β : Type} (oa : OracleComp KeccakCalls β) (r : β)
    (h : simulateQ (lookImpl ℓ) oa = some r) : simulateQ (totalImpl (hOf ℓ) (fOf ℓ)) oa = r :=
  simulateQ_id_of_look ℓ (hOf ℓ) (fOf ℓ) (hOf_spec ℓ) (fOf_spec ℓ) oa r h

theorem commit_id_of_look {ℓ : Log} {shape : Shape} {words : Vector K (2 ^ shape.n)}
    {rc : LaneRandomness K} {c : Option (Committed shape)}
    (h : simulateQ (lookImpl ℓ) (commitWithHash callKeccak256 shape words rc) = some c) :
    commitWithHash (M := Id) (hOf ℓ) shape words rc = c := by
  have := id_of_look ℓ _ c h
  rw [simulateQ_commitWithHash] at this
  exact this

theorem prove_id_of_look {ℓ : Log} {shape : Shape} {committed : Committed shape}
    {point : Vector E shape.n} {coins : List SwitchRandomness} {fuel : Nat} {p : Option Proof}
    (h : simulateQ (lookImpl ℓ)
      (proveWithHash callKeccak256 callKeccakF1600 committed point coins fuel) = some p) :
    proveWithHash (M := Id) (hOf ℓ) (fOf ℓ) committed point coins fuel = p := by
  have := id_of_look ℓ _ p h
  rw [simulateQ_proveWithHash] at this
  exact this

theorem verify_id_of_look {ℓ : Log} {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {proof : Proof} {v : Bool}
    (h : simulateQ (lookImpl ℓ)
      (verifyWithHash callKeccak256 callKeccakF1600 shape commitment claim proof) = some v) :
    verifyWithHash (M := Id) (hOf ℓ) (fOf ℓ) shape commitment claim proof = v := by
  have := id_of_look ℓ _ v h
  rw [simulateQ_verifyWithHash] at this
  exact this

/-! ## The pieces of the opening, from `Option` to `Id` -/

theorem ood_id_of_look {ℓ : Log} {shape : Shape} {root : Digest256} {o : List E × List E}
    (h : oodPointsWithHash (M := Option) (lookH ℓ) shape root = some o) :
    Id.run (oodPointsWithHash (M := Id) (hOf ℓ) shape root) = o := by
  have := id_of_look ℓ (oodPointsWithHash callKeccak256 shape root) o
    (by rw [simulateQ_oodPointsWithHash]; exact h)
  rw [simulateQ_oodPointsWithHash] at this
  exact this

theorem seed_id_of_look {ℓ : Log} {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {seed : KeccakState}
    (h : claimSeedWithHash (M := Option) (lookH ℓ) (lookF ℓ) shape commitment claim = some seed) :
    Id.run (claimSeedWithHash (M := Id) (hOf ℓ) (fOf ℓ) shape commitment claim) = seed := by
  have := id_of_look ℓ (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim) seed
    (by rw [simulateQ_claimSeedWithHash]; exact h)
  rw [simulateQ_claimSeedWithHash] at this
  exact this

theorem runFrom_id_of_look {ℓ : Log} {fuel : Nat} {A B : Type} {P : PcsProgram A}
    {S : Option (Script B)} {sp : Sponge} {cs : List (Tree × Nat)} {o : Option Bytes}
    (h : runFromWithHash (M := Option) (lookH ℓ) (lookF ℓ) fuel P S sp cs = some o) :
    runFromWithHash (M := Id) (hOf ℓ) (fOf ℓ) fuel P S sp cs = o := by
  have := id_of_look ℓ (runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) o
    (by rw [simulateQ_pcsRunFrom]; exact h)
  rw [simulateQ_pcsRunFrom] at this
  exact this

theorem run_id_of_look {ℓ : Log} {A : Type} {P : PcsProgram A} {s : VerifierProgramState}
    {o : Option (A × VerifierProgramState)}
    (h : runWithHash (M := Option) (lookH ℓ) (lookF ℓ) P s = some o) :
    runWithHash (M := Id) (hOf ℓ) (fOf ℓ) P s = o := by
  have := id_of_look ℓ (runWithHash callKeccak256 callKeccakF1600 P s) o
    (by rw [simulateQ_pcsRun]; exact h)
  rw [simulateQ_pcsRun] at this
  exact this

/-! ## The honest side rejects -/

/-- **A rejection of the honest side costs a whole proof of work or a zero challenge.** If the
honest side rejects a ticket of a valid shape with every query answered from the log `ℓ`, the
log's proof-of-work potential is at least one, or it holds a permutation answer whose challenge is
zero. -/
theorem look_reject {ℓ : Log} {t : Ticket} (ht : t.shape.Valid)
    (hV : simulateQ (lookImpl ℓ) (honestV t) = some false) :
    1 ≤ powPot Whir.queryGrindingBits proverFuel ℓ ∨ ∃ e ∈ rightOf ℓ, challengeOf e.2 = 0 := by
  have hfuel : proverFuel ≤ 2 ^ 64 := by decide
  have hfuel0 : proverFuel ≠ 0 := by decide
  obtain ⟨levels, hl, hfacts⟩ := ladder_facts ht
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
    cases levels with
    | nil => have := hfacts.three_le_length; simp at this
    | cons a b => exact ⟨a, b, rfl⟩
  have hpad : ∀ level ∈ (first :: rest).dropLast, 1 ≤ level.padLen := fun level hlv ↦
    (hfacts.before_last level hlv).1
  unfold honestV at hV
  split at hV
  · simp at hV
  · rename_i point hpt
    split at hV
    · rename_i hfit
      obtain ⟨hrc, hco⟩ := hfit
      rw [simulateQ_bind] at hV
      obtain ⟨c?, hc, hV⟩ := Option.bind_eq_some_iff.mp hV
      rcases c? with _ | committed
      · simp at hV
      · dsimp only at hV
        rw [simulateQ_bind] at hV
        obtain ⟨p?, hpv, hV⟩ := Option.bind_eq_some_iff.mp hV
        rcases p? with _ | proof
        · -- the opening is not made
          have hc' := commit_id_of_look hc
          have hpv' : proveWithHash (M := Option) (lookH ℓ) (lookF ℓ) committed point t.proveCoins
              proverFuel = some none := by
            rw [simulateQ_proveWithHash] at hpv
            exact hpv
          unfold proveWithHash at hpv'
          rw [hl] at hpv'
          dsimp only at hpv'
          obtain ⟨ood, hood, hpv'⟩ := Option.bind_eq_some_iff.mp hpv'
          obtain ⟨seed, hseed, hpv'⟩ := Option.bind_eq_some_iff.mp hpv'
          obtain ⟨r?, hrf, hpv'⟩ := Option.bind_eq_some_iff.mp hpv'
          rcases r? with _ | proof
          · -- a proof-of-work search fails
            obtain ⟨sp', hsp', hfind⟩ := runFromWithHash_eq_some_none proverFuel
              Whir.queryGrindingBits _ _ _ _ (grinds_verifyWhir _ _) ⟨by simp, by simp⟩ hrf
            exact Or.inl (one_le_powPot_of_findNonceM hfuel hfuel0 le_rfl hsp' hfind)
          · obtain ⟨r2, hrun, hpv'⟩ := Option.bind_eq_some_iff.mp hpv'
            rcases r2 with _ | ⟨betas, s'⟩
            · -- the verifier's run rejects: against the completeness of the run
              exfalso
              have hrun' := run_id_of_look hrun
              have hrf' := runFrom_id_of_look hrf
              have hood' := ood_id_of_look hood
              subst hood'
              obtain ⟨betas, s, hb, -⟩ := runWithHash_of_runFromWithHash (hOf ℓ) (fOf ℓ) ht
                t.words t.commitCoins hrc point t.proveCoins hco proverFuel hc' hl rfl
                seed hrf'
              rw [hrun'] at hb
              cases hb
            · -- the pad weights are all zero
              have hnot : ¬ (betas.all (·.any (· ≠ 0))) = true := by
                intro hall
                simp only [hall, ↓reduceIte] at hpv'
                simp at hpv'
              have hq := runWithHash_sampled ℓ _ _ (draws_verifyWhir (Sampled ℓ) (first :: rest) _
                hpad) (goodSp_of_ground_none rfl) betas s' hrun
              simp only [List.all_eq_true, List.any_eq_true, not_forall] at hnot
              obtain ⟨b, hb, hz⟩ := hnot
              obtain ⟨hne, hs⟩ := hq b hb
              obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b hne
              obtain ⟨t0, u, hlook, hcx⟩ := hs x hx
              have hx0 : x = 0 := by
                by_contra hne0
                exact hz ⟨x, hx, by simpa using hne0⟩
              obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff ℓ t0 u).mp hlook
              exact Or.inr ⟨(t0, u), mem_rightOf.mpr (hei ▸ List.getElem_mem hi), hcx.trans hx0⟩
        · -- the opening is made and rejected
          exfalso
          have hc' := commit_id_of_look hc
          have hp' := prove_id_of_look hpv
          have hv' := verify_id_of_look hV
          have := verifyWithHash_of_proveWithHash (hOf ℓ) (fOf ℓ) ht t.words t.commitCoins hrc
            point t.proveCoins hco proverFuel hc' hp'
          rw [hv'] at this
          cases this
    · simp at hV

end LeanPcs.Complete

end
