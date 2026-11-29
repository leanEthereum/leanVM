module

public import LeanVM.Cost.Decoder.Ends
public import LeanVM.Ram.Compile
public meta import LeanVM.Cost.Compiler
public meta import Lean.Elab.Command

/-!
# The flat programs' entry, and a compiler rule for the decoder's memory vector

* `flatEntryBody j`: function `0` of the flat extractor's and decoder's programs, a call of their
  compiled top `j` on the input array (`runsBody_flatEntry`: `2` more than the call);
* `memoryVector L` (`Cost/Decoder/Ends.lean`) has the encoding of `L`, the array of its words
  (`encodeValue_memoryVector`), so its code is its argument (`memoryVectorBody`,
  `memoryVector_runs`, price `1`), where the compiler would build the vector by a loop over its
  `2^κ` words: `cost_memory_vector name` registers it as compiled function `name` at the next free
  index;
* `preludePrice_layoutOf`, `limbs_le_three`: the RAM's facts both end modules' budgets use.
-/

namespace LeanVM.Cost.Flat

open LeanVM.Cost LeanVM.Semantics LeanVM.Cost.Decoder

@[expose] public section

/-- **The flat programs' entry**: function `j` on the input array. -/
def flatEntryBody (j : ℕ) : Term := .call j [.position 0]

/-- The entry runs function `j`, at `2` more. -/
theorem runsBody_flatEntry {P : MachineProgram} {j : ℕ} (h0 : P[0]? = some (flatEntryBody j))
    {x v : MachineValue} {d : ℕ} (h : RunsBody P j [x] v d) : RunsBody P 0 [x] v (d + 2) :=
  RunsBody.intro h0 ((Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h).cost_eq (by omega))

/-- `memoryVector`'s code: its argument, the memory's array. -/
def memoryVectorBody : Term := .position 1

/-- **`memoryVector`'s run**, as function `j` of a program holding its body: price `1`. -/
theorem memoryVector_runs (P : MachineProgram) (j : ℕ) (hP : Includes P [(j, memoryVectorBody)])
    {κ : ℕ} (L : MemoryImage κ) :
    RunsBody P j [encodeValue κ, encodeValue L] (encodeValue (memoryVector L)) 1 := by
  rw [encodeValue_memoryVector]
  exact RunsBody.intro (hP.get (List.mem_singleton_self _)) (Runs.var rfl)

end

end LeanVM.Cost.Flat

public meta section

namespace LeanVM.Cost.Flat

open Lean Meta Elab LeanVM.Cost.Compiler

/-- `cost_memory_vector name`: register `memoryVector` as compiled function `name` at the next
free index: `name.costBody` (`memoryVectorBody`), `name.costIdx`, `name.costDeps`,
`name.costSpec` (`memoryVector_runs` there, at price `1`). -/
elab "cost_memory_vector " id:ident : command => Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let idx ← nextIndex
  let body := name.str "costBody"
  addExposedDef body (mkConst ``LeanVM.Cost.Term) (mkConst ``memoryVectorBody)
  addExposedDef (name.str "costIdx") (mkConst ``Nat) (mkNatLit idx)
  let deps ← depsExpr #[(idx, body)]
  let depsTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Cost.Term]]
  addExposedDef (name.str "costDeps") depsTy deps
  let (ty, val) ← withLocalDeclD `P (mkConst ``MachineProgram) fun P ↦ do
    withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, deps]) fun hP ↦ do
      let v := mkAppN (mkConst ``memoryVector_runs) #[P, mkNatLit idx, hP]
      let vty ← inferType v
      pure (← mkForallFVars #[P, hP] vty, ← mkLambdaFVars #[P, hP] v)
  let spec := name.str "costSpec"
  addDecl <| .thmDecl { name := spec, levelParams := [], type := ty, value := val }
  modifyEnv (compiledExt.addEntry · {
    head := ``LeanVM.Cost.Decoder.memoryVector, static := #[], params := #[.fixed, .enc],
    index := idx, body := body, spec := spec, deps := #[(idx, body)] })

end LeanVM.Cost.Flat

end

namespace LeanVM.Ram

open LeanVM.Cost (MachineProgram)

public section

/-- The prelude's price but per number: the static cells' and `16a + 16`, `heapBase + 16a`. -/
theorem preludePrice_layoutOf (P : MachineProgram) (a : ℕ) :
    preludePrice (layoutOf P) a = (layoutOf P).heapBase + 16 * a := by
  simp only [preludePrice, layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase,
    layoutOf_poolBase, regEnd]
  omega

/-- Below `2^192`: at most three limbs. -/
theorem limbs_le_three {n : ℕ} (h : n < 2 ^ 192) : Machine.limbs n ≤ 3 :=
  (Cost.limbs_le_iff (by omega)).2 (by simpa using h)

end

end LeanVM.Ram
