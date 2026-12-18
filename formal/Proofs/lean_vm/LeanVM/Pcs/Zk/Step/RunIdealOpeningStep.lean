module

public import LeanVM.Pcs.Zk.Step.RunIdealOpening
public import LeanVM.Pcs.Zk.Step.RunIdealDriver

/-!
# The opening from a fresh start: the step

`opening_step_proved`, step S5 of the run against the ideal opening (`RunIdealSteps.lean`'s
`opening_step`), from its three steps: the run in the environment is the driver's run in the
oracles (`opening_run_le`), the driver's run is the ideal driver's but for `openErr` and
`grindError` (`opening_le_idealDriver`), and the ideal driver's challenges of level `0` are the
ideal ones (`idealDriver_coins_le_proved`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- The history of the opening's run after the batching challenge is that challenge. -/
theorem sampledDriver_heard (n logInvRate : Nat) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E n) (v : E) (z : List E) (seed state : KeccakState)
    (ε : E) :
    (sampledDriver (openDriver n logInvRate levels commitment p v z seed) ε state).heard =
      [⟨.sample, ε⟩] := rfl

/-- **The stopped opening from a fresh start**, as `opening_step_proved`: the challenges of
level `0` of the stopped history are a view (`StopView`) of the ideal ones. -/
theorem opening_step_proved {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2)
    (hd : st.1.driver = sampledDriver
      (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε state)
    (hs : Sized3 N st.2.1 st.2.2)
    (hfresh : FreshStartAt st.2.1 st.2.2 state
      ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0))
    (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let b ← (fun y ↦ B p z (coinsOf (⟨.sample, ε⟩ :: iopPart y.1.transcript)) ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) <$>
        (iopMoves (rest ε)).runTrace (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  have hheard : st.1.driver.heard = [⟨.sample, ε⟩] := by
    rw [hd]
    rfl
  have h1 := opening_run_le (choice := choice) (rest ε) st
    fun h f ↦ B p z (coinsOf h) ∨ f = true
  rw [hheard, hd] at h1
  have h2 := opening_le_idealDriver hvalid st.2.1 st.2.2 levels commitment p v z seed state ε
    table rest hrest hs hfresh fun h ↦ B p z (coinsOf h)
  have h3 := idealDriver_coins_le_proved hvalid levels commitment p v z seed state ε table rest
    hrest hz B
  exact h1.trans (h2.trans (add_le_add (add_le_add h3 le_rfl) le_rfl))

end LeanPcs.Zk

end
