module

public import Common.Sponge

@[expose] public section

/-!
# The sponge with several outputs

The sponge over a permutation whose padding outputs several digests for one message (`Padding`,
`spongeWith`), and the real world of the indifferentiability game (`realGame`). The generic sponge
(`SpState`, `absorb`, `absorbAll`) and the simulator's bookkeeping (`SimState`, `replay`) are
`Common.Defs`'.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Common.TwoHash

/-! ## Paddings with several outputs -/

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]


/-- Absorb the blocks `bs` from the state `s`, and collect the state after every block. -/
def absorbStates {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C)) :
    SpState Dg E C → List (Dg × E) → m (List (SpState Dg E C))
  | _, [] => pure []
  | s, B :: bs => do
    let y ← π (absorb s B)
    let ys ← absorbStates π y bs
    pure (y :: ys)

/-- A sponge padding: messages to lists of blocks, with a decoder. -/
structure Padding (Msg Blk : Type) where
  pad : Msg → List Blk
  unpad : List Blk → Option Msg
  /-- The messages whose digests the sponge of a message outputs (several for an extendable one). -/
  outs : Msg → List Msg

/-- The digests of the messages of `outs msg`, read off the states after each block of `pad msg`. -/
def readOuts {Msg : Type} (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)
    (states : List (SpState Dg E C)) (msg : Msg) : List Dg :=
  (P.outs msg).map fun m' ↦ SpState.out (states.getD ((P.pad m').length - 1) iv)

/-- The sponge: absorb `pad msg` from `iv` with `π` and output the digests of `outs msg`. -/
def spongeWith {Msg : Type} {m : Type → Type} [Monad m] (P : Padding Msg (Dg × E))
    (iv : SpState Dg E C) (π : SpState Dg E C → m (SpState Dg E C)) (msg : Msg) : m (List Dg) :=
  (fun states ↦ readOuts P iv states msg) <$> absorbStates π iv (P.pad msg)

/-! ## The hash over the random permutation -/

/-- The distinguisher's oracles: coins, the hash `H` (the digests of the `outs`), `π` and `π⁻¹`. -/
abbrev dSpec (Msg Dg St : Type) := unifSpec + (roSpec Msg (List Dg) + permutationOracleSpec St)

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- The real world: `H` is the sponge over the lazy random permutation behind `π` and `π⁻¹`. -/
noncomputable def realImpl (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C)) (StateT (PermutationEdges (SpState Dg E C)) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => (spongeWith P iv (fun x ↦ lazyRandomPermutation (.forward x)) m :
      StateT (PermutationEdges (SpState Dg E C)) ProbComp (List Dg))
  | .inr (.inr q) => lazyRandomPermutation q

noncomputable def realGame (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) : ProbComp α :=
  (simulateQ (realImpl P iv) D).run' []

end Common.TwoHash
