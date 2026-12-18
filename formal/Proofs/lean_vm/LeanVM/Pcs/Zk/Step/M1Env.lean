module

public import LeanVM.Pcs.Zk.Step.M1Defs

/-!
# What the environment over `quietBase` writes in the log

The facts on the environment of the game's moves that the bound on `M1` reads, each on the
support of one move.

* `EnvInv`: every row a history sends for the tree of level `0` is opened in the log, and after a
  `query` answered by the matrix `0` at some positions the run awaits their rows.
* `envInv_step`: a move keeps `EnvInv` and appends to the log queries of `H` only, or programmed
  points only.
* `gamePost_log`: the end of the game appends queries of `H` only.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover (Tree)
open OracleComp OracleSpec
open scoped ENNReal

/-- The log of a state of the strategy's run. -/
def logOf {n : Nat} (s : GameState n × (RomSim × QState)) : List LazyEvent := s.2.2.2

/-- Events that are all queries of `H`. -/
def AllHashed (w : List LazyEvent) : Prop := ∀ e ∈ w, ∃ data, e = LazyEvent.hashed data

/-- Events that are all programmed points. -/
def AllOpened (w : List LazyEvent) : Prop := ∀ e ∈ w, ∃ data, e = LazyEvent.opened data

/-- **The run of an opening awaits the rows of the matrix `0` at the positions `ps`**: it has not
stopped, and the verifier's program is at a query of the tree `0` whose positions, reduced to the
tree's height, are `ps`. -/
def Awaiting (d : LazyDriver (List E)) (ps : List Nat) : Prop :=
  d.stopped = false ∧ d.awaiting = true ∧
    ∃ (ps₀ : List Nat) (k : List (List K) → VerifierProgram (List E)) (tree : Tree) (row : Nat),
      d.program = .query 0 ps₀ k ∧ d.trees[0]? = some (tree, row) ∧
        ps = ps₀.map (· % 2 ^ tree.height)

/-- **What the environment keeps along a history**: every row the history sends for the tree of
level `0` is opened in the log, and if the history ends with a `query` answered by the matrix `0`
at some positions, the run of the opening awaits their rows. -/
def EnvInv {n : Nat} (τ : GHistory n) (s : GameState n × (RomSim × QState)) : Prop :=
  (∀ g, SentRow τ g → LazyEvent.opened g ∈ logOf s) ∧
    ∀ (τ₀ : GHistory n) (ps : List Nat),
      τ = τ₀ ++ [(⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer)] →
        ps = [] ∨ Awaiting s.1.driver ps

/-- The empty history keeps `EnvInv` at every state. -/
theorem envInv_nil {n : Nat} (s : GameState n × (RomSim × QState)) : EnvInv [] s := by
  refine ⟨?_, fun τ₀ ps h ↦ absurd h (by simp)⟩
  rintro g ⟨before, after, ps, opened, row, h, -⟩
  exact absurd h (by simp)

set_option warningAsError false in
/-- **A move of the environment keeps `EnvInv` and appends to the log** queries of `H` only, or
programmed points only. -/
theorem envInv_step (choice : ZeroKnowledgeChoice) (τ : GHistory choice.n) (q : GMove choice.n)
    (s : GameState choice.n × (RomSim × QState)) (h : EnvInv τ s) :
    ∀ z ∈ support ((gameEnv quietBase choice q).run s),
      EnvInv (τ ++ [⟨q, z.1⟩]) z.2 ∧
        ∃ w, logOf z.2 = logOf s ++ w ∧ (AllHashed w ∨ AllOpened w) := by
  -- TODO(ZK, WP-M3): by cases on the move, on the support of `gameMove`: every call of the game
  -- but `program` appends queries of `H`; a `query` is answered without a call; a `rows` move
  -- programs `H` at the rows paired with the awaited positions.
  sorry

set_option warningAsError false in
/-- **The end of the game appends queries of `H` only.** -/
theorem gamePost_log (choice : ZeroKnowledgeChoice)
    (z : Unit × GameState choice.n × (RomSim × QState)) :
    ∀ out ∈ support (gamePost quietBase choice z),
      ∃ w, out.2.2.2 = logOf z.2 ++ w ∧ AllHashed w := by
  -- TODO(ZK, WP-M3): `gameEnd` calls the tree hash, the permutation and the distinguisher only.
  sorry

end LeanPcs.Zk

end
