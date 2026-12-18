module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The simulator of leanPCS's zero knowledge

The simulator `zkSimulator` of `LeanPcs.ZeroKnowledge` is the Merkle-lazy world of `Hybrids.lean`
on the simulator's table (`fakePick`), which does not read the data. Its state holds the
indifferentiability simulator's state, the cache of the two random oracles `H` and `F`, and the
commitment it made: the masks and the levels of the planted tree of level `0`.

* `answer` answers a call of `π` or `π⁻¹` as the Merkle-lazy world does (`lazyImpl plainBase`): by
  the indifferentiability simulator over `H` and `F`, lazily sampled.
* `commit` draws the masks and makes the Merkle-lazy commitment (`lazyCommit`) to zero data: the
  root of a planted tree with the value of the masks' table at the out-of-domain point. If every
  masks is refused it gives the commitment that stands for none.
* `prove` is the Merkle-lazy opening (`lazyProve`) of a table with the claimed value at the point
  and the committed value at the out-of-domain point.

Each step is a computation of VCVio's coins, read as one of the statement's coins
(`Rpm.Coins.ofProbComp`). The ideal world is the Merkle-lazy world on the simulator's table that
goes on when no commitment is made (`IdealEq`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rpm

/-- **A computation of VCVio's coins as one of the statement's**: each uniform draw of
`Fin (n + 1)` a coin of `n`, the inverse of `Coins.toProbComp`. -/
def Coins.ofProbComp {α : Type} : ProbComp α → Coins α
  | .pure a => .pure a
  | .liftBind n k => .query n fun r ↦ Coins.ofProbComp (k r)

@[simp] theorem Coins.toProbComp_ofProbComp {α : Type} (oa : ProbComp α) :
    (Coins.ofProbComp oa).toProbComp = oa := by
  induction oa with
  | pure a => rfl
  | liftBind n k ih =>
    simp only [Coins.ofProbComp, Coins.toProbComp, Free.interp_query] at ih ⊢
    simp only [ih]
    rfl

end Rpm

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **The simulator's state**: the indifferentiability simulator's state, the cache of the two
random oracles, and the commitment made, with the number of variables of its data. -/
structure SimWorld where
  sim : RomSim
  cache : RomCache
  committed : Option ((n : Nat) × LazyCommitted n)

/-- The simulator's first state: no edge, no answer, no commitment. -/
noncomputable def SimWorld.start : SimWorld :=
  ⟨Common.SimState.init Common.SState.zero, ∅, none⟩

/-- **A computation of the Merkle-lazy game run from a state of the simulator**, in the two-oracle
random-oracle model. -/
noncomputable def SimWorld.run {α : Type} (world : SimWorld) (x : OracleComp LSpec α) :
    ProbComp (α × SimWorld) :=
  (fun r ↦ (r.1.1, { world with sim := r.1.2, cache := r.2 })) <$>
    ((simulateQ (lazyImpl plainBase) x).run world.sim).run world.cache

/-- **The simulator's commitment** to data of `2^n` words: the masks, then the Merkle-lazy
commitment to zero data, or the commitment that stands for none. -/
noncomputable def simCommit (n logInvRate : Nat) : OracleComp LSpec (LazyCommitted n) := do
  let masks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (n + 2))))
  let made ← lazyCommit lazyOps (fakePick n) logInvRate masks
  pure (made.getD (LazyCommitted.none n))

/-- **The simulator's opening** from the commitment it made: the Merkle-lazy opening on the
simulator's table; none without a commitment to data of `2^n` words. -/
noncomputable def simProve (made : Option ((n : Nat) × LazyCommitted n)) (n logInvRate : Nat)
    (p : Vector E n) (value : E) : OracleComp LSpec (Option Proof) :=
  match made with
  | some ⟨n', committed⟩ =>
    if h : n' = n then
      Prod.fst <$> lazyProve lazyOps (fakePick n) logInvRate (h ▸ committed) p value
    else pure none
  | none => pure none

/-- **The simulator of leanPCS's zero knowledge.** Reducible, so that its state is `SimWorld` to
`simp`. -/
@[reducible] noncomputable def zkSimulator : Simulator where
  State := SimWorld
  start := SimWorld.start
  answer world q := Rpm.Coins.ofProbComp (world.run (askL (.permutation q)))
  commit world n logInvRate := Rpm.Coins.ofProbComp
    ((fun r ↦ (r.1.commitment, { r.2 with committed := some ⟨n, r.1⟩ })) <$>
      world.run (simCommit n logInvRate))
  prove world n logInvRate _ p value := Rpm.Coins.ofProbComp
    (world.run (simProve world.committed n logInvRate p value))

/-- **The ideal world is the Merkle-lazy world on the simulator's table** that goes on when no
commitment is made: they output `true` with the same probability. -/
def IdealEq : Prop :=
  ∀ distinguisher : ZeroKnowledgeDistinguisher,
    ENNReal.ofReal (Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true)) =
      Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) distinguisher}[b = true]

set_option warningAsError false in
/-- The ideal world is the Merkle-lazy world on the simulator's table (`IdealEq`). -/
theorem ideal_eq : IdealEq := by
  -- TODO(ZK, WP-I)
  sorry

end LeanPcs.Zk

end
