/-
  LeanVM.Protocol.LeanIsa.Opcode

  The leanISA instance's six opcode components, and the kernel's facts about their messages and
  constraints, decided in one evaluation of the components.
-/

module

public import LeanVM.Protocol.ToClean.ComponentPolynomial
public import LeanVM.Arithmetization.Statement
public import LeanVM.Protocol.EndToEnd.Complete.FlushesC
import LeanVM.Facts.LayoutNumbers

/-!
# The opcode components and their facts

The six opcode components of the leanISA instance (`opcodeComponent`, `opcodeTable`, read by
`LeanIsa.lean`), and what the kernel decides of them: their `assert` expressions' and messages'
degrees and widths, their count columns against their push flushes and as numbers (`countCols`),
that their constraints fit in their constraint push (`ConstraintsFit`), and their flushes, the
constraint pair after the interactions, in the canonical form of `Complete/Flushes.lean` (`clNF`)
against the verifier's (`refNF`), `JUMP`'s constraint pair against `Flushes.constraints`. The kernel
shares nothing between declarations, and a component's expressions cost it most of each decision
(Clean builds them through its vectors), so every fact is one evaluation of the six components
(`opcodeOk`), from which `LeanIsa.lean`, `LeanIsa/Bus.lean` and `Complete/Flushes.lean` read theirs.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Arithmetization CompPoly CPoly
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

/-- The domain separator of the constraints, `g^3` (§6, "Constraints", `sec:constraints`;
`sepConstraint`): no channel's. -/
def consSep : K := addressOfIndex 3

/-- Opcode table `j` as an M3 table: its interactions, then its constraints pushed and zeros pulled
under `consSep`. -/
def opcodeTable (j : Fin 6) : M3Table K Arithmetization.Direction :=
  (opcodeComponent j).toM3 channelSep channelDir counted consSep .push .pull

/-- The side of the bus a direction flushes on. -/
def sideOf : Arithmetization.Direction → Side
  | .push => .push
  | .pull => .pull

/-- Opcode table `j`'s flushes as data: each flush's side, separator and expressions, its
interactions' and then its constraints' (the push of its `assert` expressions and the pull of
zeros). -/
def slotsOf (j : Fin 6) : List (Side × K × List (Expression K)) :=
  (opcodeComponent j).rowOperations.interactions.map
      (fun i ↦ (sideOf (channelDir i.channel), channelSep i.channel, i.msg.toList)) ++
    if (opcodeComponent j).rowOperations.constraints.isEmpty then []
    else [(.push, consSep, (opcodeComponent j).rowOperations.constraints), (.pull, consSep, [])]

end LeanIsa

namespace EndToEnd.Complete

open LeanIsa

/-- A Clean expression as a list of terms. -/
def exprTerms : Expression K → Terms K
  | .var v => [([v.index], 1)]
  | .const c => [([], c)]
  | .add a b => exprTerms a ++ exprTerms b
  | .mul a b => termsMulK (exprTerms a) (exprTerms b)

/-- Slot `k` of a flush with the separator `s` and the expressions `es`, as terms. -/
def slotTerms (s : K) (es : List (Expression K)) (k : ℕ) : Terms K :=
  if k = 0 then [([], s)] else exprTerms ((es[k - 1]?).getD (.const 0))

/-- The canonical forms of the instance's flushes of a side, sixteen slots each. -/
def clNF (t : Fin 6) (side : Side) : List (List (Terms K)) :=
  ((slotsOf t).filter fun p ↦ decide (p.1 = side)).map
    fun p ↦ (List.range 16).map fun k ↦ canon (slotTerms p.2.1 p.2.2 k)

end EndToEnd.Complete

namespace LeanIsa

open EndToEnd.Complete

/-- The opcode tables' count columns, by index. -/
def countCols : Fin 6 → List ℕ
  | 0 => [11, 12, 13, 14]
  | 1 => [11, 12, 13, 14]
  | 2 => [6, 7]
  | 3 => [9, 10, 11, 12]
  | 4 => [8, 9, 10, 11]
  | 5 => (List.range (Verifier.keccakCounts + 1)).map (lit% Verifier.keccakCnt + ·)

/-- A component's constraints fit in its constraint push: it has no lookups, so Clean's constraints
are its `assert` expressions, and at most fifteen of those. -/
def ConstraintsFit (c : Component K) : Prop :=
  c.rowOperations.lookups.isEmpty ∧ c.rowOperations.constraints.length ≤ 15

instance (c : Component K) : Decidable (ConstraintsFit c) := by
  unfold ConstraintsFit; infer_instance

/-- What the kernel decides of opcode table `t`: its `assert` expressions and its messages have
degree at most two and read within its width, it has no more count columns than push flushes, its
constraints fit in its constraint push, its flushes are the verifier's in canonical form, its count
columns are `countCols t`, and every read count is a column. -/
def OpcodeOk (t : Fin 6) : Prop :=
  (∀ e ∈ (opcodeComponent t).rowOperations.constraints,
    e.degreeBound ≤ 2 ∧ e.WithinWidth (opcodeComponent t).width) ∧
  (∀ i ∈ (opcodeComponent t).rowOperations.interactions, ∀ e ∈ i.msg.toList,
    e.degreeBound ≤ 2 ∧ e.WithinWidth (opcodeComponent t).width) ∧
  (opcodeTable t).count.length ≤
    ((opcodeTable t).flushes.filter fun f ↦ decide (sideOf f.1 = Side.push)).length ∧
  ConstraintsFit (opcodeComponent t) ∧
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
