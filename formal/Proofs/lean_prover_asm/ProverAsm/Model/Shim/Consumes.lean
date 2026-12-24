module

public import ProverAsm.Model.Shim.Decode

/-!
# The allocation oracle a decoder's run consumes

`Consumes x o r`: the computation `x` (`Dec`) answers its allocations from `o`, and reads no further:
whatever follows `o`, it ends in `r` with what follows left over (a failure leaves nothing to
compare). A machine proof states each callee's allocations so (`decode_hint`'s contract), and joins
them in the order the code makes them (`Consumes.bind`); `Consumes.run` gives the model's run on the
oracle so built.
-/

namespace ProverAsm.Model.Shim

@[expose] public section

/-- **`x` consumes exactly the answers `o`**, with the result `r`. -/
def Consumes {α : Type} (x : Dec α) (o : List Bool) (r : Except Nat α) : Prop :=
  ∀ rest, x (o ++ rest) = r.map (·, rest)

namespace Consumes

variable {α β : Type}

theorem run {x : Dec α} {o : List Bool} {r : Except Nat α} (h : Consumes x o r) :
    x o = r.map (·, []) := by
  simpa using h []

theorem pure (a : α) : Consumes (Pure.pure a : Dec α) [] (.ok a) := fun _ ↦ rfl

theorem fail (s : Nat) : Consumes (ProverAsm.Model.Shim.fail s : Dec α) [] (.error s) := fun _ ↦ rfl

theorem reserve_true : Consumes reserve [true] (.ok ()) := fun _ ↦ rfl

theorem reserve_false : Consumes reserve [false] (.error allocFailed) := fun _ ↦ rfl

/-- A first computation that succeeds, then the second on its result. -/
theorem bind {x : Dec α} {f : α → Dec β} {o o' : List Bool} {a : α} {r : Except Nat β}
    (hx : Consumes x o (.ok a)) (hf : Consumes (f a) o' r) : Consumes (x >>= f) (o ++ o') r := by
  intro rest
  have h1 : x (o ++ (o' ++ rest)) = .ok (a, o' ++ rest) := hx _
  have h2 : f a (o' ++ rest) = r.map (·, rest) := hf rest
  show StateT.bind x f (o ++ o' ++ rest) = _
  rw [List.append_assoc]
  simp only [StateT.bind, h1]
  exact h2

/-- A first computation that fails: the whole fails alike. -/
theorem bind_error {x : Dec α} {f : α → Dec β} {o : List Bool} {s : Nat}
    (hx : Consumes x o (.error s)) : Consumes (x >>= f) o (.error s) := by
  intro rest
  have h1 : x (o ++ rest) = .error s := hx _
  show StateT.bind x f (o ++ rest) = _
  simp only [StateT.bind, h1]
  rfl

end Consumes

end

end ProverAsm.Model.Shim
