module

public import ProverEnd.Replay
public import ProverEnd.StackTree
public import LeanVM.Parameters.Whir

/-!
# B2.8: what `lean_vm` gives the prover's end theorem (draft)

B2.8 proves B1.9's statement (`ProverAsm.Statement.ProveCorrect`, `Bridge/ProverAsm/Statement/Prove.lean`)
and joins it with `lean_vm`'s completeness. The statement is a machine-code statement, on Kraken's
machine; this package cannot import it beside `lean_vm` until Kraken's root `Operation` no longer
clashes with Clean's, nor `lean_prover_asm`'s executor model beside `lean_vm`'s executor lemmas
until the model's lemmas on `Exec.Mem` leave `LeanVM.Prover.Exec.Mem`. This module is the part of
the composition that reads the specification alone: `specSide` gives, for every execution
`Exec.execute` returns, each input of the end theorem that `lean_vm` owns, in the form the end
theorem's hypotheses take (`ProverAsm/Model/End/OPEN.md`, "B2.8"):

* `ReplayFacts` (`proveBytes_spec`'s `hReplay`), from `replayFactsOf`;
* `ReplayKeccaks` (`modelProve_eq_specProve_all`'s `hkec`), from `replayKeccaks_of_execute`;
* the statement's witness exists exactly when the stack of the execution's sizes fits
  (`witness?_isSome_iff`), the fact `MuIsStackLog` turns into `prove_execution`'s refusal;
* the WHIR opening's guard (`Accepts`, lane A's C10) at the leanISA instance, on
  `OpeningInputs`, along the stack's tree `stackTree` of the stack whose values are the opening's
  (`accepts_opening_leanIsa`, `treesAgree_stackTree`).
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open ProverAsm.Model.End ProverAsm.Statement.Whir

@[expose] public section

/-- **The specification's side of B2.8**: for a program of fewer than `2^30` instructions and an
execution `t` that `Exec.execute` gives it, the replay's facts (whose steps the rest reads), the
replay's `KECCAK` count, the witness's existence exactly at a stack that fits, and, at the leanISA
instance's admissible sizes and a valid rate, the WHIR opening's guard on `OpeningInputs` along the
tree of a stack whose values are `q`'s. -/
theorem specSide {prog : LeanIsaProgram} {input : PublicInput} {adv : Exec.Advice}
    {t : Execution prog} (hlog : prog.logSize < 30) (he : Exec.execute prog input adv = .ok t) :
    ∃ R : ReplayFacts prog input t,
      ReplayKeccaks prog input adv t ∧
      ((witness? prog input t).isSome ↔
        (placementsOf (columnKappas t.logMemorySize prog.logSize
          (heightsOf (countsOf R.steps)))).2.1 ≤ Whir.maxLogStack) ∧
      ∀ (s : Sizes) (ρ : Nat), s.Admissible prog → validRate ρ →
        ∀ (q : Column (leanIsaμ prog s)) (point slices : List E) (cols : List ColumnClaim)
          (z : List E), OpeningInputs prog s q point slices cols z →
        ∀ (stack : List K), stack.toArray = q.values.toArray → ∀ (n : Nat) sp, Accepts
          (openingProgram (leanIsaμ prog s) ρ (verifierLayout prog s) point slices
            (restClaims prog s q cols z))
          (some (openingScript (leanIsaμ prog s) ρ stack.toArray (verifierLayout prog s) point
            slices (restClaims prog s q cols z))) sp
          [(stackTree (leanIsaμ prog s) ρ stack, n)] := by
  let R := replayFactsOf he
  refine ⟨R, replayKeccaks_of_execute he,
    witness?_isSome_iff hlog R.boundary R.replay R.size R.rows, ?_⟩
  intro s ρ hs hρ q point slices cols z hin stack hst n sp
  have hμ : leanIsaμ prog s ≤ 64 := by
    have := (Whir.admissible_bounded (whirAdmissible prog hs hρ)).1
    simp only [Whir.maxLogStack] at this
    omega
  rw [hst]
  exact accepts_opening_leanIsa hs hρ q hin (treesAgree_stackTree hμ ρ q hst n) sp

end

end ProverEnd
