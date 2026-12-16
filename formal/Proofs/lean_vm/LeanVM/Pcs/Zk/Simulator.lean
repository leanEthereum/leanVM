module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The simulator of leanPCS's zero knowledge

The simulator `zkSimulator` of `LeanPcs.ZeroKnowledge` is the Merkle-lazy world of `Hybrids.lean`
run without the words. Its state holds the indifferentiability simulator's state, the cache of the
two random oracles `H` and `F`, and the levels of the lazy tree of level `0`, whose leaf digests
are pending.

* `answer` answers a call of `π` or `π⁻¹` as the Merkle-lazy world does (`lazyImpl plainBase`): by
  the indifferentiability simulator over `H` and `F`, lazily sampled.
* `commit` plants the tree of level `0` (`plantFirst`): uniform leaf digests, the nodes hashed
  through `H`, and returns its root.
* `prove` is the Merkle-lazy opening (`lazyProve`) on words with the leakage that the commitment
  and the claim state (`fakeWords`), the coins of `commit` and of `prove` drawn there, after the
  out-of-domain points, which it computes again.

Each step is a computation of VCVio's coins, read as one of the statement's coins
(`Rpm.Coins.ofProbComp`), which reading back gives again (`Rpm.Coins.toProbComp_ofProbComp`). So
the ideal world is hybrid `H2'` on the simulator's words, as a computation (`ideal_eq`).
-/

-- While the step below is `sorry`.
set_option warningAsError false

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
random oracles, and the levels of the lazy tree of level `0`. -/
structure SimWorld where
  sim : RomSim
  cache : RomCache
  firstLevels : Array (Array Digest256)

/-- The simulator's first state: no edge, no answer, no tree. -/
noncomputable def SimWorld.start : SimWorld :=
  ⟨Common.SimState.init Common.KState.zero, ∅, #[]⟩

/-- **A computation of the Merkle-lazy game run from a state of the simulator**, in the two-oracle
random-oracle model. -/
noncomputable def SimWorld.run {α : Type} (world : SimWorld) (x : OracleComp LSpec α) :
    ProbComp (α × SimWorld) :=
  (fun r ↦ (r.1.1, { world with sim := r.1.2, cache := r.2 })) <$>
    ((simulateQ (lazyImpl plainBase) x).run world.sim).run world.cache

/-- **The simulator of leanPCS's zero knowledge.** -/
noncomputable def zkSimulator : Simulator where
  State := SimWorld
  start := SimWorld.start
  answer world q := Rpm.Coins.ofProbComp (world.run (askL (.permutation q)))
  commit world shape := Rpm.Coins.ofProbComp
    ((fun r ↦ (firstRoot shape r.1, { r.2 with firstLevels := r.1 })) <$>
      world.run (plantFirst lazyOps shape))
  prove world shape commitment claim := Rpm.Coins.ofProbComp
    (world.run (Prod.fst <$> lazyProve lazyOps shape commitment claim world.firstLevels none
      fun oodPoints ↦ fakeWords shape claim.point oodPoints (claim.value, commitment.oodValues)))

/-- **The ideal world is hybrid `H2'` on the simulator's words** (`ideal_eq`): the ideal world of
`zkSimulator` outputs `true` with the probability of `hybrid2' fakePick`. -/
theorem ideal_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    ENNReal.ofReal (Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true)) =
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] := by
  sorry -- TODO(WP9)

end LeanPcs.Zk

end
