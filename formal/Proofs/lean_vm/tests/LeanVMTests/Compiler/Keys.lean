import LeanVM.Compiler.Keys

/-!
# The check of the jump tables' groups on `main`

`Compiler.keysB`, which the kernel evaluates on the guest, accepts a `main` that sets cell `selfFp` to `1`, the frame's
own frame pointer, before the branches on the groups' guards, whatever other cell an instruction beside it sets to `1`.
It refuses a `main` whose branch comes before that `SET`, one that sets another cell only, and one that sets cell
`selfFp` to another word.
-/

open LeanVM.Compiler

namespace LeanVMTests.Compiler.Keys

/-- `main`'s frame size: the slots lie past it. -/
def base : Nat := 8

/-- Two slots, of one group whose guard is cell `5`. -/
def slots : Slots := { vals := #[.entry 2, .entry 3], early := 0, keys := { groups := [(5, 0, 2)] } }

/-- The group's branch: where the guard is not zero, its two slots written. -/
def branch : PStmt :=
  .ite [] 5 6 [] true 7 4 [.op [] (.set base (.entry 2)), .op [] (.set (base + 1) (.entry 3))]

/-- `SET c (1, 0, 0)`. -/
def setOne (c : Cell) : PStmt := .op [] (.set c (.const 1 0 0))

/-- The check on a program of `main` alone, its body `body`. -/
def accepts (body : List PStmt) : Bool := keysB slots [{ fn := ⟨1, body, base⟩, locs := {} }]

example : accepts [setOne selfFp, branch] = true := by decide +kernel

-- A `SET` of `1` into another cell, before the branch and after cell `selfFp`'s.
example : accepts [setOne selfFp, setOne 4, branch] = true := by decide +kernel
example : accepts [setOne 4, setOne selfFp, branch] = true := by decide +kernel

-- No `SET` of cell `selfFp` before the branch.
example : accepts [branch] = false := by decide +kernel
example : accepts [setOne 4, branch] = false := by decide +kernel
example : accepts [branch, setOne selfFp] = false := by decide +kernel

-- Cell `selfFp` set to another word than `1`.
example : accepts [.op [] (.set selfFp (.const 2 0 0)), branch] = false := by decide +kernel

-- The branch's block writes another slot's entry.
example : accepts [setOne selfFp,
    .ite [] 5 6 [] true 7 4 [.op [] (.set base (.entry 2)), .op [] (.set (base + 1) (.entry 4))]] = false := by
  decide +kernel

end LeanVMTests.Compiler.Keys
