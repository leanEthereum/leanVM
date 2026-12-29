module

public import ProverX64V3Clmul.Shim.DecodeHint.ModelSplit

/-!
# `decodeHint` on a name arm

The name arms (`WitnessStack` 6, `WitnessHeap` 7, `Print` 15) read the name `j` (word `2`) by
`nameAt`: `BAD_INPUT` when `j` is not below the names' count, else one answer of the allocator
(`reserve`, `string_of`'s), then the arm's `u32` words. `name_bad`, `name_failed`, `name_word` and
`name_ok` are `decodeHint`'s results on those paths.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open ProverAsm.Model.Shim ProverAsm.Model.Execute

@[expose] public section

/-- **A name arm's match**: the name, then the rest `f` of the arm on it. -/
def NameArm (w : Nat → Nat) (names : List String) (armSizes : List Nat)
    (f : String → Dec (RHint × Nat × List Nat)) : Prop :=
  armPart (recOf w) names armSizes = (nameAt names (w 2) >>= f)

theorem nameArm_6 {w : Nat → Nat} {names : List String} {armSizes : List Nat} (hK : w 1 = 6) :
    NameArm w names armSizes fun n ↦ u32Of (w 3) >>= fun a ↦ u32Of (w 4) >>= fun b ↦
      pure (RHint.witnessStack n a b, 3, armSizes) := by
  unfold NameArm
  simp (disch := omega) only [armPart, getD_recOf, hK, Nat.reduceAdd]

theorem nameArm_7 {w : Nat → Nat} {names : List String} {armSizes : List Nat} (hK : w 1 = 7) :
    NameArm w names armSizes fun n ↦ u32Of (w 3) >>= fun a ↦ u32Of (w 4) >>= fun b ↦
      u32Of (w 5) >>= fun c ↦ pure (RHint.witnessHeap n a b c, 4, armSizes) := by
  unfold NameArm
  simp (disch := omega) only [armPart, getD_recOf, hK, Nat.reduceAdd]

theorem nameArm_15 {w : Nat → Nat} {names : List String} {armSizes : List Nat} (hK : w 1 = 15) :
    NameArm w names armSizes fun _ ↦ u32Of (w 3) >>= fun c ↦ pure (RHint.print c, 2, armSizes) := by
  unfold NameArm
  simp (disch := omega) only [armPart, getD_recOf, hK, Nat.reduceAdd]

variable {w : Nat → Nat} {names : List String} {armSizes : List Nat}
  {f : String → Dec (RHint × Nat × List Nat)}

/-- **The index not below the names' count**: `BAD_INPUT`, on no answer. -/
theorem name_bad (ha : NameArm w names armSizes f) (h : ¬ w 2 < names.length) :
    Consumes (decodeHint (recOf w) names armSizes) [] (.error badInput) :=
  consumes_armPart_fail (by rw [ha, nameAt_bad h]; rfl)

/-- The name read, `reserve` answered `b`. -/
theorem consumes_nameAt {i : Nat} (h : i < names.length) :
    Consumes (nameAt names i) [true] (.ok names[i]) := by
  rw [nameAt_ok h]
  simpa using Consumes.bind (f := fun _ ↦ (pure names[i] : Dec String)) Consumes.reserve_true
    (Consumes.pure names[i])

/-- **`string_of` failed**: `ALLOC_FAILED`, on the answer `false`. -/
theorem name_failed (ha : NameArm w names armSizes f) (h : w 2 < names.length) :
    Consumes (decodeHint (recOf w) names armSizes) [false] (.error allocFailed) := by
  rw [decodeHint_recOf, ha, nameAt_ok h, bind_assoc, bind_assoc]
  exact Consumes.bind_error Consumes.reserve_false

/-- **The name copied, the rest of the arm fails** with `s`, on the answer `true`. -/
theorem name_word {s : Nat} (ha : NameArm w names armSizes f) (h : w 2 < names.length)
    (hf : f names[w 2] = fail s) :
    Consumes (decodeHint (recOf w) names armSizes) [true] (.error s) := by
  rw [decodeHint_recOf, ha]
  have := Consumes.bind (consumes_nameAt h) (f := f) (o' := []) (r := .error s) (by rw [hf]; exact Consumes.fail s)
  rw [List.append_nil] at this
  exact Consumes.bind_error this

/-- **The name copied, the arm's match gives `x`**, on the answer `true`. -/
theorem name_ok {x : RHint × Nat × List Nat} (ha : NameArm w names armSizes f)
    (h : w 2 < names.length) (hf : f names[w 2] = pure x) :
    Consumes (armPart (recOf w) names armSizes) [true] (.ok x) := by
  rw [ha]
  have := Consumes.bind (consumes_nameAt h) (f := f) (o' := []) (r := .ok x) (by rw [hf]; exact Consumes.pure x)
  rwa [List.append_nil] at this

end

end ProverX64V3Clmul.Shim.DecodeHint
