module

public import LeanVM.Parameters.Field
public import ArkLib.OracleReduction.OracleInterface
public import CompPoly.Multilinear.Basic
public import CompPoly.Multivariate.Basic
public import VCVio.OracleComp.Constructions.SampleableType
public import LeanVM.Protocol.Spine.Seams
public import LeanVM.Protocol.ToArkLib.Typed.Commit
public import LeanVM.Protocol.ToArkLib.Typed.Schedule

/-!
# Typed slots and errors

Each phase's typed component, its slot, and the error charged to each challenge. In order:

* errors as fractions of `|E|` (`overE`);
* the slots and their errors, and the question the protocol ends with (`stackQuestion`,
  `Seam.opened`).
-/

namespace LeanVM.Protocol

@[expose] public section

/-!
## Errors as fractions of `|E|`

Every knowledge error of the protocol is a count of bad challenges over the size of the challenge
field `E`: `overE c = c / |E|`, with the arithmetic the slots' bounds use. The slots, their
schedules and the errors charged to each challenge follow.
-/

section

open LeanVM.Parameters
open scoped NNReal

/-- `c / |E|`. -/
noncomputable def overE (c : ℕ) : ℝ≥0 := (c : ℝ≥0) / (Fintype.card E : ℝ≥0)

theorem overE_add (a b : ℕ) : overE (a + b) = overE a + overE b := by
  simp only [overE, Nat.cast_add, add_div]

theorem nat_mul_overE (n c : ℕ) : (n : ℝ≥0) * overE c = overE (n * c) := by
  simp only [overE, Nat.cast_mul]
  ring

/-- `k / |E|` with `|E|` counted by `Nat.card`, the form a generic component's error takes, is
`overE k`. -/
theorem natCast_div_card_eq_overE (k : ℕ) : ((k : ℝ≥0) / Nat.card E) = overE k := by
  rw [overE, Nat.card_eq_fintype_card]

end

/-!
## Typed slots and errors

Each phase's typed component is at the slot written here (the slot is part of its type). The
errors written here bound each challenge of a slot, the numbers charged to the
same challenges:

* the bus (`busSlot`, `busErrors`): `(α, β)` at `2^{μ_bus}/|E|`, the roots at no error, the
  grand-product argument at its errors from the unit `1/|E|`, the boundary values at no error;
* the table sumcheck (`tableSlot`): `ξ` at `(B + 2)/|E|`, the `τ_max` rounds of
  degree `3` at `3/|E|` each, the final values at no error;
* the public input (`pubSlot`, `pubErrors`): the challenge `r` at `1/|E|`, then the values of
  the lines marked `sent`.

The Keccak reduction and the stacked opening are specified directly on the verifier program
(`LeanVM.Protocol.Keccak`, `LeanVM.Protocol.Whir`), not as typed components.

The protocol ends with one question to the stack (`stackQuestion`): the final weighted claim's
weight, accepted when the answer is the claim's value. `Seam.opened` is what the opening must
reach for the question to pass: the final claim holds of the stack.
-/

section

open LeanVM.Parameters Interaction Interaction.Oracle Typed
open scoped NNReal

variable (I : M3Instance)

/-! ### The bus -/

/-- The bus phase's slot: the fingerprint challenges `(α, β)`, the two roots, the grand-product
argument for the three trees, then the boundary columns' values. -/
abbrev busSlot : Slot :=
  (((drawSlot ((Fin 16 → E) × E)).append (saySlot (E × E))).append (gkrSlot E 3 I.μBus)).append
    (saySlot (Vector E I.busClaims))

/-- The bus phase's errors: `2^{μ_bus}` on `(α, β)`, then the grand-product argument's at the
unit `1/|E|`. -/
noncomputable abbrev busErrors : Errors (busSlot I).tree (busSlot I).roles :=
  Errors.append _ _ (Errors.append _ _ (Errors.append (drawSlot ((Fin 16 → E) × E)).tree
    (drawSlot ((Fin 16 → E) × E)).roles (drawErrors _ (overE (2 ^ I.μBus))) (sayErrors _))
    (gkrErrors E (overE 1) 3 I.μBus)) (sayErrors _)

/-! ### The table sumcheck -/

/-- The table sumcheck's slot: the batching challenge `ξ`, one cubic round per variable, then one
value per column of each sumcheck table. -/
abbrev tableSlot : Slot :=
  ((drawSlot E).append (roundsSlot E 3 I.τmax)).append (saySlot (Vector E I.tableColumns))

/-! ### The public input -/

/-- The public-input phase's tree: the challenge, then the values sent. -/
abbrev pubTree : Oracle.TypeTree.{0} := .public E fun _ ↦ .public (List E) fun _ ↦ .done

/-- The verifier draws the challenge, the prover sends the values. -/
abbrev pubRoles : pubTree.RoleDecoration := ⟨.receiver, fun _ ↦ ⟨.sender, fun _ ↦ ⟨⟩⟩⟩

/-- The public-input phase's slot: the challenge drawn uniformly, then the values sent. -/
abbrev pubSlot : Slot :=
  ⟨pubTree, pubRoles, ⟨PUnit.unit, fun _ ↦ ⟨PUnit.unit, fun _ ↦ ⟨⟩⟩⟩, ($ᵗ E, fun _ _ ↦ PUnit.unit)⟩

/-- The public-input phase's error: `1/|E|` at the challenge. -/
noncomputable abbrev pubErrors : Errors pubSlot.tree pubSlot.roles :=
  (overE 1, fun _ _ ↦ PUnit.unit)

/-! ### Each slot's errors along a path -/

/-- The bus phase's errors sum to at most `(2^{μ_bus} + (μ_bus + 1)·2 + 2μ_bus² + 3μ_bus + 3)/|E|`
along every path. -/
theorem busErrors_bounded : Errors.Bounded (busSlot I).tree (busSlot I).roles (busErrors I)
    (overE (2 ^ I.μBus + ((I.μBus + 1) * 2 + 2 * I.μBus * I.μBus + 3 * I.μBus + 3))) :=
  ((((drawErrors_bounded _ _).append (sayErrors_bounded _)).append
    (gkrErrors_bounded E (overE 1) 3 I.μBus)).append (sayErrors_bounded _)).mono
    (le_of_eq (by rw [nat_mul_overE, add_zero, add_zero, mul_one, ← overE_add]))

/-! ### The question to the stack -/

/-- The check on the stack's answer to a claim's weight: the answer is the claim's value. -/
def stackCheck (c : WeightedClaim I) (a : E) : Bool := decide (a = c.value)

/-- The check is the equality. -/
theorem stackCheck_iff (c : WeightedClaim I) (a : E) : stackCheck I c a = true ↔ a = c.value :=
  decide_eq_true_iff

/-- The question the protocol asks the stack at the end: the final claim's weight, accepted when
the answer is the claim's value. -/
def stackQuestion : Question (Column I.μ) (WeightedClaim I) Unit where
  query c := c.weight
  check := stackCheck I
  out _ := ()

/-- Before the question: the stack's answer to the final claim is its value, so that the question
passes into `Seam.done`. -/
def Seam.opened : Set ((WeightedClaim I × ∀ i, TheOracle I i) × Unit) :=
  (stackQuestion I).rel (Seam.done I)

/-- The opened seam is the final claim holding of the stack. -/
theorem Seam.opened_iff (c : WeightedClaim I) (o : ∀ i, TheOracle I i) (w : Unit) :
    ((c, o), w) ∈ Seam.opened I ↔ c.Holds (theStack o) :=
  ⟨fun h ↦ (stackCheck_iff I c _).mp h.1, fun h ↦ ⟨(stackCheck_iff I c _).mpr h, trivial⟩⟩

end

end

end LeanVM.Protocol
