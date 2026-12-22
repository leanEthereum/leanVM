module

public import ProverAsm.Model.Witness.Tables.Runs
public import Common.FieldLaws

/-!
# `JUMP`'s batched inversion

`jumpBlock` writes the inverse hint `w = c⁻¹` (`0` where `c = 0`) of each row of its block by one
inversion: the forward pass leaves in column `W` the product of the nonzero conditions before each
row (`prefProd`), the backward pass multiplies it by the inverse of the product up to the row, the
running inverse taking in each nonzero condition. `jumpBlock_writesRows`: the block holds the rows
`jumpRowW`, each with its own hint.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

/-- The product of the nonzero conditions among the first `j`. -/
def prefProd (cs : Nat → K) : Nat → K
  | 0 => 1
  | j + 1 => if cs j = 0 then prefProd cs j else prefProd cs j * cs j

theorem prefProd_ne_zero (cs : Nat → K) (j : Nat) : prefProd cs j ≠ 0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih =>
    simp only [prefProd]
    split
    · exact ih
    · exact mul_ne_zero ih ‹_›

/-- The inverse hint of a condition: its inverse, `0` for `0`. -/
def invOrZero (c : K) : K := if c = 0 then 0 else c⁻¹

theorem jumpRow_eq (ctx : FillCtx) (r : Jrow) (acc : K) :
    jumpRow ctx r acc = (jumpRow ctx r 0).setIfInBounds jumpW acc := rfl

/-- A `JUMP` row's condition. -/
def jumpCond (ctx : FillCtx) (r : Jrow) : K := (jumpRow ctx r 0).getD jumpVCond 0

theorem jumpRow_getD (ctx : FillCtx) (r : Jrow) (acc : K) (c : Nat) :
    (jumpRow ctx r acc).getD c 0 = if c = jumpW then acc else (jumpRow ctx r 0).getD c 0 := by
  rw [jumpRow_eq]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : c = jumpW
  · subst h; simp [jumpRow, jumpW]
  · simp [h, Ne.symm h]

/-- `JumpTable`'s row with its inverse hint. -/
def jumpRowW (ctx : FillCtx) (r : Jrow) : Array K := jumpRow ctx r (invOrZero (jumpCond ctx r))

theorem setW_getElem (buf : Buf 14) (j : Nat) (v : K) (c : Nat) (hc : c < 14) (i : Nat)
    (hi : i < runRows) :
    (buf.set jumpW (buf[jumpW].setIfInBounds j v))[c][i] =
      if c = jumpW ∧ j = i then v else buf[c][i] := by
  rw [Vector.getElem_set]
  by_cases h : jumpW = c
  · subst h; simp [Vector.getElem_setIfInBounds]
  · simp [h, Ne.symm h]

/-- The backward pass from row `m`, with the running inverse that of the product up to `m`, sets
the hint of each row below `m` from its condition and the product before it. -/
theorem jumpBack_getElem (cs : Nat → K) (m : Nat) (hm : m ≤ runRows) (buf : Buf 14)
    (hcond : ∀ i (hi : i < m), buf[jumpVCond][i]'(by unfold runRows at *; omega) = cs i)
    (hw : ∀ i (hi : i < m), buf[jumpW][i]'(by unfold runRows at *; omega) = prefProd cs i)
    (c : Nat) (hc : c < 14) (i : Nat) (hi : i < runRows) :
    (jumpBack m (prefProd cs m)⁻¹ buf)[c][i] =
      if c = jumpW ∧ i < m then invOrZero (cs i) else buf[c][i] := by
  induction m generalizing buf with
  | zero => simp [jumpBack]
  | succ m ih =>
    have hmr : m < runRows := by omega
    have hcm : buf[jumpVCond][m]?.getD 0 = cs m := by
      rw [Vector.getElem?_eq_getElem hmr, Option.getD_some, hcond m (by omega)]
    by_cases hz : cs m = 0
    · have hp : prefProd cs (m + 1) = prefProd cs m := by simp [prefProd, hz]
      have hstep : jumpBack (m + 1) (prefProd cs (m + 1))⁻¹ buf =
          jumpBack m (prefProd cs m)⁻¹ (buf.set jumpW (buf[jumpW].setIfInBounds m 0)) := by
        simp only [jumpBack, hcm, hz, ↓reduceIte, hp]
      rw [hstep, ih (by omega)]
      · rw [setW_getElem _ _ _ _ hc _ hi]
        by_cases hW : c = jumpW
        · by_cases him : i < m
          · simp [hW, him, show i < m + 1 by omega]
          · by_cases hmi : m = i
            · subst hmi; simp [hW, invOrZero, hz]
            · simp [hW, him, hmi, show ¬ i < m + 1 by omega]
        · simp [hW]
      · intro i hi'
        rw [setW_getElem _ _ _ _ (by decide) _ (by omega)]
        rw [ite_eq_right (by simp [jumpVCond, jumpW])]
        exact hcond i (by omega)
      · intro i hi'
        rw [setW_getElem _ _ _ _ (by decide) _ (by omega)]
        simp [show m ≠ i by omega, hw i (by omega)]
    · have hp : prefProd cs (m + 1) = prefProd cs m * cs m := by simp [prefProd, hz]
      have hpm := prefProd_ne_zero cs m
      have hinv : (prefProd cs m * cs m)⁻¹ * cs m = (prefProd cs m)⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      have hstep : jumpBack (m + 1) (prefProd cs (m + 1))⁻¹ buf =
          jumpBack m (prefProd cs m)⁻¹ (buf.set jumpW (buf[jumpW].setIfInBounds m
            ((buf[jumpW][m]?.getD 0) * (prefProd cs m * cs m)⁻¹))) := by
        simp only [jumpBack, hcm, hz, ↓reduceIte, hp, hinv]
      rw [hstep, ih (by omega)]
      · rw [setW_getElem _ _ _ _ hc _ hi]
        have hval : (buf[jumpW][m]?.getD 0) * (prefProd cs m * cs m)⁻¹ = invOrZero (cs m) := by
          rw [Vector.getElem?_eq_getElem hmr, Option.getD_some, hw m (by omega), invOrZero,
            ite_eq_right hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpm, one_mul]
        rw [hval]
        by_cases hW : c = jumpW
        · by_cases him : i < m
          · simp [hW, him, show i < m + 1 by omega]
          · by_cases hmi : m = i
            · subst hmi; simp [hW]
            · simp [hW, him, hmi, show ¬ i < m + 1 by omega]
        · simp [hW]
      · intro i hi'
        rw [setW_getElem _ _ _ _ (by decide) _ (by omega)]
        rw [ite_eq_right (by simp [jumpVCond, jumpW])]
        exact hcond i (by omega)
      · intro i hi'
        rw [setW_getElem _ _ _ _ (by decide) _ (by omega)]
        simp [show m ≠ i by omega, hw i (by omega)]

/-- The forward pass: the product of every nonzero condition, and each row written with the
product before it in column `W`. -/
theorem jumpForward (ctx : FillCtx) (start len : Nat) (buf : Buf 14) :
    let cs := fun j ↦ jumpCond ctx (ctx.trace.jump.getD (start + j) default)
    let res := (List.range len).foldl (fun (acc, buf) j ↦
        let r := ctx.trace.jump.getD (start + j) default
        let row := jumpRow ctx r acc
        let c := row.getD jumpVCond 0
        (if c = 0 then acc else acc * c, setRow buf j row))
      ((1 : K), buf)
    res.1 = prefProd cs len ∧ ∀ c (hc : c < 14) i (hi : i < runRows),
      res.2[c][i] = if i < len then
        (jumpRow ctx (ctx.trace.jump.getD (start + i) default) (prefProd cs i)).getD c 0
      else buf[c][i] := by
  intro cs res
  induction len with
  | zero => simp [res, prefProd]
  | succ len ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    simp only [res, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih₁ ih₂ ⊢
    have hc : (jumpRow ctx (ctx.trace.jump.getD (start + len) default)
        (prefProd cs len)).getD jumpVCond 0 = cs len := by
      rw [jumpRow_getD]; rfl
    refine ⟨?_, fun c hc' i hi ↦ ?_⟩
    · rw [ih₁, hc]; rfl
    · rw [setRow_getElem _ _ _ _ hc' _ hi, ih₁, ih₂ c hc' i hi]
      by_cases h : len = i
      · subst h; simp
      · by_cases h' : i < len
        · simp [h, h', show i < len + 1 by omega]
        · simp [h, h', show ¬ i < len + 1 by omega]

/-- **`jumpBlock` writes the rows with their hints.** -/
theorem jumpBlock_writesRows (ctx : FillCtx) :
    WritesRows (fun x ↦ jumpRowW ctx (ctx.trace.jump.getD x default)) ctx.trace.jump.size
      (jumpBlock ctx) := by
  intro start len buf _ hlen c hc i hi
  obtain ⟨h₁, h₂⟩ := jumpForward ctx start len buf
  unfold jumpBlock
  simp only at h₁ h₂ ⊢
  rw [h₁, jumpBack_getElem _ _ hlen _ (fun i hi ↦ ?_) (fun i hi ↦ ?_) c hc i hi, h₂ c hc i hi]
  · unfold jumpRowW
    simp only [jumpRow_getD _ _ (prefProd _ _), jumpRow_getD _ _ (invOrZero _)]
    by_cases hW : c = jumpW <;> by_cases hil : i < len <;> simp [hW, hil]
  · rw [h₂ _ (by decide) i (by unfold runRows at *; omega), ite_eq_left hi, jumpRow_getD]; rfl
  · rw [h₂ _ (by decide) i (by unfold runRows at *; omega), ite_eq_left hi, jumpRow_getD]
    simp [jumpW]

end ProverAsm.Model.Witness.Tables

end
