module

public import ProverX64V3Clmul.Shim.DecodeHint.Model

/-!
# `decodeHint` in two steps

`decodeHint_eq`: `decodeHint` is its match on the record's kind (`armPart`), then the check that the words after the fields are zero. `consumes_armPart_ok` and
`consumes_armPart_fail` give the whole from the first step.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open ProverAsm.Model.Shim ProverAsm.Model.Execute

@[expose] public section

/-- `decodeHint`'s match on the kind: the hint, the words it uses, the sizes left. -/
def armPart (rec : List Nat) (names : List String) (armSizes : List Nat) :
    Dec (RHint × Nat × List Nat) :=
  let p := fun i ↦ u32Of (rec.getD (2 + i) 0)
  let name := fun i ↦ nameAt names (rec.getD (2 + i) 0)
  let dest := fun i ↦ bitsDest (rec.getD (2 + i) 0) (rec.getD (3 + i) 0)
  match rec.getD 1 0 with
    | 0 => do pure (RHint.frameAddress (← p 0), 1, armSizes)
    | 1 => do
      pure (RHint.allocFrames (← p 0) (← p 1) (← p 2) (kOf (rec.getD 5 0)) (← p 4), 5, armSizes)
    | 2 => do pure (RHint.alloc (← p 0) (← p 1), 2, armSizes)
    | 3 => do pure (RHint.allocDyn (← p 0) (← p 1), 2, armSizes)
    | 4 => do
      let n ← p 2
      if armSizes.length < n then fail badInput
      let these := armSizes.take n
      let rest := armSizes.drop n
      reserve
      let sizes ← these.mapM u32Of
      pure (RHint.allocArm (← p 0) (← p 1) sizes, 3, rest)
    | 5 => do pure (RHint.cellAddress (← p 0) (← p 1), 2, armSizes)
    | 6 => do pure (RHint.witnessStack (← name 0) (← p 1) (← p 2), 3, armSizes)
    | 7 => do pure (RHint.witnessHeap (← name 0) (← p 1) (← p 2) (← p 3), 4, armSizes)
    | 8 => do pure (RHint.log2Ceil (← dest 0) (← p 2) (← p 3) (← p 4), 5, armSizes)
    | 9 => do
      let nbits ← p 3
      if 192 < nbits then fail badInput
      pure (RHint.bitDecompose (← p 0) (← dest 1) nbits, 4, armSizes)
    | 10 => do pure (RHint.bitDecomposeExp (← p 0) (← dest 1) (← p 3), 4, armSizes)
    | 11 => do
      let startCell ← match rec.getD 9 0, rec.getD 10 0 with
        | 0, 0 => pure none
        | 1, c => do pure (some (← u32Of c))
        | _, _ => fail badInput
      pure (RHint.digitDecomposeExp (← p 0) (← dest 1) (← p 3) (← p 4) (← p 5) (← p 6) startCell,
        9, armSizes)
    | 12 => do
      let start ← p 4
      let width ← p 5
      let count ← p 6
      if 192 < start + width * count then fail badInput
      pure (RHint.windowsExp (← p 0) (← dest 1) (← p 3) start width count, 7, armSizes)
    | 13 => do
      let len ← p 2
      if ¬ (1 ≤ len ∧ len ≤ 3) then fail badInput
      pure (RHint.fieldLimbs (← p 0) (← p 1) len, 3, armSizes)
    | 14 => do pure (RHint.inverse (← p 0) (← p 1), 2, armSizes)
    | 15 => do
      let _label ← name 0
      pure (RHint.print (← p 1), 2, armSizes)
    | _ => fail badInput

theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (x y : Dec α) (f : α → Dec β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

/-- **`decodeHint` in two steps**: the kind's match, then the words after the fields. -/
theorem decodeHint_eq (rec : List Nat) (names : List String) (armSizes : List Nat) :
    decodeHint rec names armSizes = (armPart rec names armSizes >>= fun x ↦
      unused rec (2 + x.2.1) >>= fun _ ↦ pure (x.1, x.2.2)) := by
  unfold decodeHint armPart
  generalize rec.getD 1 0 = k
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k := k <;>
    simp only [bind_assoc, pure_bind, ite_bind']
  -- `DigitDecomposeExp`'s start cell: its match on words `9` and `10`.
  generalize rec.getD 9 0 = a
  generalize rec.getD 10 0 = b
  obtain _ | _ | a := a <;> obtain _ | b := b <;> simp only [bind_assoc, pure_bind]

/-- `decodeHint` on a record's words, the last check as `Zero11`. -/
theorem decodeHint_recOf (w : Nat → Nat) (names : List String) (armSizes : List Nat) :
    decodeHint (recOf w) names armSizes = (armPart (recOf w) names armSizes >>= fun x ↦
      (if Zero11 w (2 + x.2.1) then pure () else fail badInput) >>= fun _ ↦
        pure (x.1, x.2.2)) := by
  rw [decodeHint_eq]
  simp only [unused_recOf]

/-- **A failed match fails the whole**, on no answer. -/
theorem consumes_armPart_fail {w : Nat → Nat} {names : List String} {armSizes : List Nat} {s : Nat}
    (h : armPart (recOf w) names armSizes = fail s) :
    Consumes (decodeHint (recOf w) names armSizes) [] (.error s) := by
  rw [decodeHint_recOf, h]
  exact Consumes.bind_error (Consumes.fail s)

/-- **A match on no answer** that gives `x`, then the words from `2 + used` zero or not. -/
theorem consumes_armPart_ok {w : Nat → Nat} {names : List String} {armSizes : List Nat}
    {o : List Bool} {x : RHint × Nat × List Nat}
    (h : Consumes (armPart (recOf w) names armSizes) o (.ok x)) :
    Consumes (decodeHint (recOf w) names armSizes) o
      (if Zero11 w (2 + x.2.1) then .ok (x.1, x.2.2) else .error badInput) := by
  rw [decodeHint_recOf]
  by_cases hz : Zero11 w (2 + x.2.1)
  · have := Consumes.bind h (f := fun x ↦ (if Zero11 w (2 + x.2.1) then pure () else fail badInput) >>=
        fun _ ↦ (pure (x.1, x.2.2) : Dec _)) (o' := []) (r := .ok (x.1, x.2.2)) (by
      simp only [hz, ↓reduceIte]
      exact fun _ ↦ rfl)
    simpa [hz] using this
  · have := Consumes.bind h (f := fun x ↦ (if Zero11 w (2 + x.2.1) then pure () else fail badInput) >>=
        fun _ ↦ (pure (x.1, x.2.2) : Dec _)) (o' := []) (r := .error badInput) (by
      simp only [hz, ↓reduceIte]
      exact fun _ ↦ rfl)
    simpa [hz] using this

end

end ProverX64V3Clmul.Shim.DecodeHint
