/-
  Zkvm.Piop.LeanIsa.Opcode

  The leanISA instance's six opcode components, and the kernel's facts about their constraints
  and messages, decided in one evaluation of the components.
-/

module

public import Zkvm.Bridges.ToClean.ComponentPolynomial
public import Zkvm.Piop.Arithmetization.Statement
public import Zkvm.EndToEnd.Complete.FlushesC
public import Theory.Pcs.Scheme

/-!
# The opcode components and their facts

The six opcode components of the leanISA instance (`opcodeComponent`, `opcodeTable`, read by
`Zkvm/Piop/LeanIsa.lean`), and what the kernel decides of them: their constraints' and messages' degrees,
their messages' widths, their count columns against their push flushes and as numbers
(`countCols`), and their flushes in the canonical form of `Complete/Flushes.lean` (`clNF`) against
the verifier's (`refNF`). The kernel shares nothing between declarations, and a component's
expressions cost it most of each decision (Clean builds them through its vectors), so every fact
is one evaluation of the six components (`opcodeOk`), from which `Zkvm/Piop/LeanIsa.lean`,
`LeanIsa/Bus.lean` and `Complete/Flushes.lean` read theirs.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Arithmetization CompPoly CPoly Snark Common.Parameters
open Air.Flat (Component)

@[expose] public section

namespace LeanIsa

/-- The six opcode tables, in the ensemble's order. -/
def opcodeComponent : Fin 6 → Component K
  | 0 => Arithmetization.opcodeComponent xorTable
  | 1 => Arithmetization.opcodeComponent mulTable
  | 2 => Arithmetization.opcodeComponent setTable
  | 3 => Arithmetization.opcodeComponent derefTable
  | 4 => Arithmetization.opcodeComponent jumpTable
  | 5 => Arithmetization.opcodeComponent keccakTable

/-- The channels whose coordinate `1` is a read count: the memory and bytecode pulls (§6.2). -/
def counted (c : RawChannel K) : Bool :=
  c.name = MemPull.name || c.name = BytecodePull.name

/-- Opcode table `j` as an M3 table. -/
def opcodeTable (j : Fin 6) : M3Table K Arithmetization.Direction :=
  (opcodeComponent j).toM3 channelSep channelDir counted

/-- The side of the bus a direction flushes on. -/
def sideOf : Arithmetization.Direction → Side
  | .push => .push
  | .pull => .pull

end LeanIsa

namespace EndToEnd.Complete

open LeanIsa

/-- A Clean expression as a list of terms. -/
def exprTerms : Expression K → Terms K
  | .var v => [([v.index], 1)]
  | .const c => [([], c)]
  | .add a b => exprTerms a ++ exprTerms b
  | .mul a b => termsMulK (exprTerms a) (exprTerms b)

/-- Slot `k` of an interaction's flush, as terms: the separator, then the message. -/
def coordTerms (i : AbstractInteraction K) (k : ℕ) : Terms K :=
  if k = 0 then [([], channelSep i.channel)]
  else exprTerms ((i.msg.toArray[k - 1]?).getD (.const 0))

/-- The canonical forms of the instance's flushes of a side, sixteen slots each. -/
def clNF (t : Fin 6) (side : Side) : List (List (Terms K)) :=
  (((opcodeComponent t).rowOperations.interactions.filter
    fun i ↦ decide (sideOf (channelDir i.channel) = side)).map
      fun i ↦ (List.range 16).map fun k ↦ canon (coordTerms i k))

end EndToEnd.Complete

namespace LeanIsa

open EndToEnd.Complete

/-- The opcode tables' count columns, by index. -/
def countCols : Fin 6 → List ℕ
  | 0 => [9, 10, 11, 12]
  | 1 => [9, 10, 11, 12]
  | 2 => [5, 6]
  | 3 => [10, 11, 12, 13]
  | 4 => [8, 9, 10, 11]
  | 5 => (List.range 31).map (97 + ·)

/-- What the kernel decides of opcode table `t`: its constraints and its messages have degree at
most two, its messages read within its width, it has no more count columns than push flushes and
a push flush if it has a constraint, its flushes are the verifier's in canonical form, its count
columns are `countCols t`, and every read count is a column. -/
def OpcodeOk (t : Fin 6) : Prop :=
  (∀ e ∈ (opcodeComponent t).rowOperations.constraints, e.degreeBound ≤ 2) ∧
  (∀ i ∈ (opcodeComponent t).rowOperations.interactions, ∀ e ∈ i.msg.toList,
    e.degreeBound ≤ 2 ∧ e.WithinWidth (opcodeComponent t).width) ∧
  (opcodeTable t).count.length ≤
    ((opcodeTable t).flushes.filter fun f ↦ decide (sideOf f.1 = Side.push)).length ∧
  (0 < (opcodeTable t).constraints.length →
    0 < ((opcodeTable t).flushes.filter fun f ↦ decide (sideOf f.1 = Side.push)).length) ∧
  refNF t .push = clNF t .push ∧ refNF t .pull = clNF t .pull ∧
  (opcodeTable t).count.map (·.val) = countCols t ∧
  CountsAreVariables (opcodeComponent t) counted

instance : DecidablePred OpcodeOk := fun t ↦ by unfold OpcodeOk; infer_instance

/-- **The opcode tables' facts**, in one kernel evaluation of the six components. -/
theorem opcodeOk : ∀ t, OpcodeOk t := by
  decide +kernel

end LeanIsa

end

end LeanVM.Protocol
