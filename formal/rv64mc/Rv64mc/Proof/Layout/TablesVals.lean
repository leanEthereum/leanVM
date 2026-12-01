/-
  Rv64mc.Proof.Layout.TablesVals

  The Model's values that `tables` (function 175) builds, as the binary holds them. The `KECCAK` table's padding is
  `92` pairs `(0, 0)` with the lanes `40 + j` of `keccak_f` of the zero state stored by the loop in order (`padW j`
  after `j` passes, `padW_succ`), and `padW 25` is `Model.keccakPaddingRust`'s limbs (`padW_25`). The other paddings
  are `width` pairs `(0, 0)` (`pad_rep`); each `Table`'s opcode, padding and flushes are `tablesRust`'s (`tab_eq`).

  ## Main definitions

  * `outW`, `padW`, `widthW`, `flW`

  ## Main results

  * `padW_succ`, `padW_length`, `padW_25`, `pad_rep`, `tab_eq`
-/

import Rv64mc.Model.Layout
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Layout.TablesVals

open LeanVM.Parameters
open LeanVM.Protocol.Verifier (Flushes)

/-- `keccak_f` of the zero state, its 25 lanes. -/
def outW : List (BitVec 64) := Model.keccakFRust (List.replicate 25 0#64)

/-- The `KECCAK` padding as limbs after `j` passes of the loop. -/
def padW (j : Nat) : List (BitVec 64 × BitVec 64) :=
  (List.range j).foldl (fun l k => l.set (40 + k) (outW.getD k 0#64, 0#64)) (List.replicate 92 (0#64, 0#64))

theorem padW_succ (j : Nat) : padW (j + 1) = (padW j).set (40 + j) (outW.getD j 0#64, 0#64) := by
  rw [padW, List.range_succ, List.foldl_append]
  rfl

theorem padW_length (j : Nat) : (padW j).length = 92 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [padW_succ, List.length_set, ih]

theorem limbs_eNew (x : BitVec 64) : Model.limbs (Model.eNew x) = (x, 0#64) := by
  rw [Model.eNew, Model.limbs_ofK, BF64.toBitVec_ofBitVec]

/-- **The loop's last padding is the Model's**, as limbs. -/
theorem padW_25 : padW 25 = Model.keccakPaddingRust.map Model.limbs := by
  have h : ∀ j, padW j = ((List.range j).foldl (fun padding lane =>
      padding.set (Model.keccakOutRust + lane) (Model.eNew (outW.getD lane 0)))
      (List.replicate 92 (0 : E))).map Model.limbs := by
    intro j
    induction j with
    | zero => simp [padW, Model.limbs_zero, Model.eZero]
    | succ j ih =>
      rw [padW_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_set,
        limbs_eNew]
      rfl
  rw [h, Model.keccakPaddingRust]
  rfl

/-- The width of the `Table` of opcode `i < 5`, as `from_elem` is given it. -/
def widthW (i : Nat) : Nat := [13, 13, 7, 14, 14].getD i 0

/-- The flushes of the `Table` `i < 5`. -/
def flW (i : Nat) : Flushes :=
  [Model.flushesArithRust 0 false, Model.flushesArithRust 1 true, Model.flushesSetRust, Model.flushesDerefRust,
    Model.flushesJumpRust].getD i {}

theorem width_eq {i : Nat} (hi : i < 5) : Model.tableWidthsRust.getD i 0 = widthW i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The `Table`s `i < 5`**: opcode `i`, `widthW i` zeros, `flW i`. -/
theorem tab_eq {i : Nat} (hi : i < 5) :
    Model.tablesRust.getD i default = { opcode := i, padding := List.replicate (widthW i) 0, flushes := flW i } := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Model.tablesRust, ← width_eq (by omega : (0 : Nat) < 5), ← width_eq (by omega : (1 : Nat) < 5),
      ← width_eq (by omega : (2 : Nat) < 5), ← width_eq (by omega : (3 : Nat) < 5),
      ← width_eq (by omega : (4 : Nat) < 5)] <;> rfl

/-- **The `KECCAK` `Table`**: opcode `5`, the padding `padW 25`'s, `flushesKeccakRust`. -/
theorem tab5_eq :
    Model.tablesRust.getD 5 default =
      { opcode := 5, padding := Model.keccakPaddingRust, flushes := Model.flushesKeccakRust } := rfl

/-- **A padding of zeros, as limbs**. -/
theorem pad_rep (w : Nat) : (List.replicate w (0 : E)).map Model.limbs = List.replicate w (0#64, 0#64) := by
  rw [List.map_replicate, Model.limbs_zero]
  rfl

theorem tablesRust_length : Model.tablesRust.length = 6 := rfl

end Rv64mc.Proof.Layout.TablesVals
