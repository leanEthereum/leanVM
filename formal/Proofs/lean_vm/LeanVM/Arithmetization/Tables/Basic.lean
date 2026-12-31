/-
  LeanVM.Arithmetization.Tables.Basic

  The vocabulary the six opcode tables share, and that the boundary blocks reuse: the
  row environment, and the two `Option` facts that turn a `guard` of `execute` into an equation.
-/

module

public import Spec.Field
public import Clean.Circuit.Expression
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop
public import Spec.LeanIsa

@[expose] public section

/-!
# Shared vocabulary of the tables

Nothing here is transcribed. What the tables share beyond this file lives where it belongs: the limb
arithmetic (`add_limbs`, `mul_limbs`, `ofK_eq_ofLimbs`, `isInK_ofLimbs`, `ofLimbs_of_isInK`,
`ofLimbs_eq_zero_iff`) is `LeanVM.Parameters.Field`'s, and reading a
word of the image back as a row's limbs (`MemoryImage.limbsAt`) is
`LeanVM.Semantics`'s. A row's three-limb column `v` is the word
`E.ofLimbs v[0] v[1] v[2]`, spelled as `MemPull.Guarantees` spells it.

* `rowEnv data` is the prover environment of a row of a table without local witnesses: no
  witness slots, the data, no hints. `*_exec_complete` states completeness in it, and so do the
  boundary blocks (`LeanVM.Arithmetization.Boundary`).
* `guard_bind_eq_some_iff` and `guard_eq_some` are the `Option` facts the `*_spec_iff`
  characterisations and the row builders need: `execute` checks each relation with `guard`,
  and `guard p >>= f = some b` says `p` and `f () = some b`; `readEq_eq_some_iff` is the step
  that reads one cell and checks its word, the whole of `SET_CONSTANT` and the end of the others,
  and `binOp_eq_some_iff` the step of the two instructions that check `v_C = op v_A v_B`.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

/-- The prover environment of a row of a table without local witnesses: no witness slots
(every slot reads `0`), the data, no hints. -/
def rowEnv (data : ProverData K) : ProverEnvironment K := ⟨⟨fun _ ↦ 0, data⟩, default⟩

/-- A guarded `Option` computation succeeds exactly when the guard holds and the rest does. -/
theorem guard_bind_eq_some_iff {α : Type} (p : Prop) [Decidable p] (f : Unit → Option α)
    (b : α) : Option.bind (guard p) f = some b ↔ p ∧ f () = some b := by
  unfold guard
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A step that reads the word at `a` and checks it is `w` (`SET_CONSTANT`'s cell, `DEREF`'s
target, the result of `XOR` and `MUL_NATIVE`) falls through exactly when the word at `a` is `w`. -/
theorem readEq_eq_some_iff {read : K → Option E} {r : Registers K} (a : K) (w : E)
    (next : Registers K) :
    (do
      let v ← read a
      guard (v = w)
      pure r.next : Option (Registers K)) = some next ↔ read a = some w ∧ next = r.next := by
  simp only [Option.bind_eq_bind]
  cases hc : read a with
  | none => simp
  | some c =>
    rw [Option.bind_some, guard_bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Option.some.injEq, eq_comm (a := r.next)]

/-- An instruction that reads the words at `fp·o_A`, `fp·o_B`, `fp·o_C` and checks
`v_C = op v_A v_B` (`XOR`, `MUL_NATIVE`) falls through exactly when the word at `fp·o_C` is `op` of
the other two. -/
theorem binOp_eq_some_iff {read : K → Option E} {r : Registers K} {oA oB oC : K} {a b : E}
    (op : E → E → E) (hA : read (r.fp * oA) = some a) (hB : read (r.fp * oB) = some b)
    (next : Registers K) :
    (do
      let vA ← read (r.fp * oA)
      let vB ← read (r.fp * oB)
      let vC ← read (r.fp * oC)
      guard (vC = op vA vB)
      pure r.next : Option (Registers K)) = some next ↔
      read (r.fp * oC) = some (op a b) ∧ next = r.next := by
  simp only [hA, hB, Option.bind_eq_bind, Option.bind_some]
  exact readEq_eq_some_iff ..

/-- A guard that succeeds holds. -/
theorem guard_eq_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) :
    p := by
  unfold guard at h
  split_ifs at h with hp
  exact hp

end LeanVM.Arithmetization
