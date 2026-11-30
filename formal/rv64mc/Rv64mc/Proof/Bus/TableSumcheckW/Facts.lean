/-
  Rv64mc.Proof.Bus.TableSumcheckW.Facts

  Two facts `table_sumcheck`'s functional proof reads the code's values through: the widths table in its static data
  (`d_c48_a47cc263`) is `TABLE_WIDTHS` (`widths_eq`, so the word `next_scalars` receives is `Table::width`), and
  `Table::constraints` has `Table::n_constraints` elements for every table (`constraints_length`; the Model's own
  lemma is private and stated over `tablesRust` only).

  ## Main results

  * `widths_eq`, `widths_getD`, `constraints_length`
-/

import Rv64mc.Model.Layout
import Rv64mc.Gen.Tmpl.Verifier.Bus.TableSumcheck

namespace Rv64mc.Proof.Bus.TableSumcheckW

open Rv64mc.Model LeanVM.Parameters

/-- **The widths table is `TABLE_WIDTHS`.** -/
theorem widths_eq :
    Gen.Verifier.Bus.TableSumcheck.d_c48_a47cc263_words = tableWidthsRust.map (BitVec.ofNat 64) := by decide

/-- The width word at an opcode below `6` is `Table::width`'s. -/
theorem widths_getD {t : TableRust} (h : t.opcode < 6) :
    Gen.Verifier.Bus.TableSumcheck.d_c48_a47cc263_words.getD t.opcode 0#64 = BitVec.ofNat 64 t.width := by
  rw [widths_eq, TableRust.width]
  obtain ⟨o, ho⟩ : ∃ o, t.opcode = o := ⟨_, rfl⟩
  rw [ho] at h ⊢
  interval_cases o <;> rfl

/-- **`Table::constraints` has `Table::n_constraints` elements**, for every table and columns. -/
theorem constraints_length (t : TableRust) (columns : List E) :
    (t.constraints columns).length = t.nConstraints := by
  unfold TableRust.constraints TableRust.nConstraints nConstraintsRust
  split
  · next h => rw [h]; rfl
  · next h =>
    obtain ⟨o, ho⟩ : ∃ o, t.opcode = o := ⟨_, rfl⟩
    rw [ho] at h ⊢
    rcases o with _ | _ | _ | _ | _ | _ | o <;> first | rfl | exact absurd rfl h

end Rv64mc.Proof.Bus.TableSumcheckW

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.widths_getD' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.widths_getD

/--
info: 'Rv64mc.Proof.Bus.TableSumcheckW.constraints_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.constraints_length
