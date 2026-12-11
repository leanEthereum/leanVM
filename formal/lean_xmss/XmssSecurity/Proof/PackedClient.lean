module

public import XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedOpeningGame

/-!
# The adversary and final verifier as a single packed hash client

Signing replies enter the transcript in execution order. Verification receives the
same installed oracle and contributes no signing entries.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
set_option backward.isDefEq.respectTransparency false

private abbrev forwardQuery : QueryImpl OracleWorld (OracleComp (OracleWorld + SigningSpec)) :=
  fun t => liftM ((OracleWorld + SigningSpec).query (.inl t))

/-- The verifier follows the adaptive adversary inside the same coin-and-hash program. -/
noncomputable def checkedClient (a : Adversary) (pk : PublicKey) :
    OracleComp (OracleWorld + SigningSpec) (Forgery × Bool) := do
  let f ← a.main pk
  let ok ← simulateQ forwardQuery (Concrete.scheme.verify pk f.leafIndex f.message f.signature)
  return (f,ok)

/-- The winning test reads the recorded signing history and the verifier's answer. -/
def transcriptWin (z : Forgery × Bool) (log : PackedLog) : Bool :=
  decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log z.1) && z.2

private theorem run_verified (rnd : RandomizerOutputs) (a : Adversary) (pk : PublicKey) (sk : SecretKey) :
    gameRest (tableScheme rnd) a pk sk =
      ((simulateQ (forwardOracles + signingOracle (tableScheme rnd) sk) (checkedClient a pk)).run >>=
        fun z => pure (transcriptWin z.1 z.2)) := by
  unfold gameRest checkedClient
  rw [simulateQ_bind, WriterT.run_bind', bind_assoc]
  apply bind_congr
  rintro ⟨f,log⟩
  dsimp only
  rw [simulateQ_bind, WriterT.run_bind']
  have liftV (v : OracleComp OracleWorld Bool) :
      simulateQ (forwardOracles + signingOracle (tableScheme rnd) sk) (simulateQ forwardQuery v) =
        simulateQ forwardOracles v := by
    rw [← QueryImpl.simulateQ_compose]
    apply congrArg (fun j => simulateQ j v)
    funext t
    exact simulateQ_spec_query (forwardOracles + signingOracle (tableScheme rnd) sk) (.inl t)
  rw [liftV]
  have forward (c : OracleComp OracleWorld Bool) : (simulateQ forwardOracles c).run = (·,([] : PackedLog)) <$> c :=
    Common.SufCma.run_simulateQ_ofLift_writer c
  simp only [forward,bind_map_left,map_bind,bind_assoc,simulateQ_pure,WriterT.run_pure,map_pure,pure_bind]
  apply bind_congr
  intro ok
  change pure (_ && ok) = pure (transcriptWin (f,ok) (log ++ []))
  rw [List.append_nil]
  rfl

/-- Running the endpoint signer and the separate verifier is exactly running the logged
client, for every supported cache and every hidden table assignment. -/
theorem installed_checkedClient (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec)
    (a : Adversary) :
    simulateQ (installedWorld p u ends high) (gameRest (tableScheme rnd) a ⟨root,p⟩
      (openingKey p root u ends (Concrete.replayHash c))) =
      ((simulateQ (openingOracle p u ends high (signingContext p root ends rnd c))
        (checkedClient a ⟨root,p⟩)).run >>= fun z => pure (transcriptWin z.1 z.2)) := by
  rw [run_verified,simulateQ_bind,QueryImpl.simulateQ_writerTMapBase_run,logged_oracles]
  exact bind_congr fun _ => simulateQ_pure ..

end XmssSecurity.Bridge
end
