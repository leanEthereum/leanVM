module

public import Bridge.ProverAsm.Statement.Transcript.Spec
public import Spec.Prover.Run

/-!
# A script accepted along the specification's run

`FollowsWith`, `Follows` and `Accepts` are the WHIR opening's contracts' guards
(`ProverAsm.Statement.Whir.FollowsWith` in `Bridge/ProverAsm/Statement/Whir/Spec.lean`, lane A's C10),
copied verbatim: `Accepts P S sp cs` says the script `S` makes the moves of the program `P` along
the run `runFrom` makes from the sponge `sp` and the trees `cs`, and `P` never rejects. Their module
imports the transcript's statement (`Whir/Layout.lean`, through `Commit/X64.lean`), which loads
Kraken; this copy reads the specification alone, so that `Proofs/prover_end` can discharge it from
`lean_vm`'s completeness, whose modules clash with Kraken's. The two are the same definition, an
`rfl` where both are in scope.
-/

namespace ProverAsm.Model.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Statement

@[expose] public section

/-- **The script `S` follows the program `P` up to a rejection** from the sponge `sp` and the
trees `cs`, over Keccak-f[1600], along the run `runFrom` makes: at each of `P`'s steps the script
makes the same kind of move, each query opens a tree committed so far, and the script ends where
`P` does; where `P` rejects, `onFail`. A proof-of-work search that finds no nonce ends the run. -/
def FollowsWith {α β : Type} (onFail : Prop) :
    VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → Prop
  | .ret _, S, _, _ => ∃ b, S = some (.ret b)
  | .fail, _, _, _ => onFail
  | .read k, S, sp, cs => (∃ x S', S = some (.send x S')) ∧
      FollowsWith onFail (k (Script.msgOf S)) (Script.afterSend S)
        (Transcript.observed sp (Script.msgOf S)) cs
  | .sample k, S, sp, cs => (∃ S', S = some (.sample S')) ∧
      FollowsWith onFail (k (Transcript.sampled sp).1) (Script.afterSample (Transcript.sampled sp).1 S)
        (Transcript.sampled sp).2 cs
  | .grind bits k, S, sp, cs => (∃ S', S = some (.grind S')) ∧
      ∀ n, Id.run (findNonceM (m := Id) keccakF1600 bits sp) = some n →
        FollowsWith onFail k (Script.afterGrind S) (Id.run (absorbNonce (m := Id) keccakF1600 sp n)).2 cs
  | .commit ht _ row k, S, sp, cs => (∃ w S', S = some (.commit w S')) ∧
      FollowsWith onFail k (Script.afterCommit S)
        (Transcript.observed (Transcript.observed sp
          (digestHalves (Id.run (buildTreeM (m := Id) keccakF1600 ht (Script.wordOf S))).root).1)
          (digestHalves (Id.run (buildTreeM (m := Id) keccakF1600 ht (Script.wordOf S))).root).2)
        (cs ++ [(Id.run (buildTreeM (m := Id) keccakF1600 ht (Script.wordOf S)), row)])
  | .query i ps k, S, sp, cs => (∃ S', S = some (.query S')) ∧ ∃ t, cs[i]? = some t ∧
      FollowsWith onFail (k (ps.map fun q ↦ t.1.word (q % 2 ^ t.1.height)))
        (Script.afterQuery (ps.map fun q ↦ t.1.word (q % 2 ^ t.1.height)) S) sp cs

/-- **The program accepts along the script**: the script follows it and it never rejects. -/
abbrev Accepts {α β : Type} : VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → Prop :=
  FollowsWith False

end

end ProverAsm.Model.End
