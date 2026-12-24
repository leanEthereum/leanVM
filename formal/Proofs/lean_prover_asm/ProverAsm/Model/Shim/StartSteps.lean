module

public import ProverAsm.Model.Shim.StartFG

/-!
# `start` in the machine's phases

The machine walk of `leanvm_prover_pin::start` (`ProverX64V3Clmul.Shim.Start`) meets the model's
`start` phase by phase: each boundary cut holds an oracle prefix `o` and the computation `start`
leads to on it (`Leads`, `StartFG.lean`). This module splits `start` at the walk's boundary cuts:

* `areas`: the eight `area` checks (phase A);
* `toNames`: through the names (`reserve`, `decodeNames`, phase B);
* `toOps`: through the instructions (`reserve`, `decode_op` record by record, phase C);
* `toGroup`: through the `pc`s' check and the map's `reserve` (phases D, E), the count of lists;
* `restF`: from phase F's end, the sizes used up, the witness's `reserve`, the streams (phase G),
  then `restH`: from the streams' end, the entries and values used up, `main`'s frame and
  `Program::new` (phase H).

`start_eq` is `start` so split; `leads_group` gives the cut `group`'s model from `toGroup`'s
oracle answers.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Model.Execute

@[expose] public section

/-- The eight `area` checks, in the Rust's order. -/
def areas (hd : Header) : Dec Unit := do
  area hd.instructions hd.instructionCount 8
  area hd.hints hd.hintCount 8
  area hd.armSizes hd.armSizeCount 8
  area hd.nameBytes hd.nameByteCount 1
  area hd.nameLengths hd.nameCount 8
  area hd.streams hd.streamCount 8
  area hd.entries hd.entryCount 8
  area hd.values hd.valueCount 8

/-- **Through the names**: the areas, the names' `Vec`, the names. -/
def toNames (hd : Header) (c : Contents) : Dec (List String) := do
  areas hd
  reserve
  decodeNames c.nameLengths c.nameBytes []

/-- **Through the instructions**: the names, the instructions' `Vec`, each record decoded. -/
def toOps (hd : Header) (c : Contents) : Dec (List String × List Op) := do
  let names ← toNames hd c
  reserve
  let prog ← (c.instructions.mapM decodeOp : Except Nat (List Op))
  pure (names, prog)

/-- **Through the map's `reserve`**: the names, the instructions, the `pc`s checked (their count
of lists), the map reserved. -/
def toGroup (hd : Header) (c : Contents) : Dec (List String × List Op × Nat) := do
  let p ← toOps hd c
  let lists ← checkPcs p.2.length c.hints none 0
  reserve
  pure (p.1, p.2, lists)

/-- **From the streams' end** (phase H's model): the entries and values used up, `main`'s frame,
the public input, then `Program::new`. -/
def restH (hd : Header) (prog : List Op) (byPc : List (Nat × List RHint))
    (r : List (String × List (List E)) × List Nat × List (List Nat)) : Dec Program := do
  if r.2.1 ≠ [] ∨ r.2.2 ≠ [] then fail badInput
  let mainFrame ← u32Of hd.mainFrame
  let d : Decoded := ⟨prog, byPc, mainFrame, r.1,
    (eOf (hd.publicInput.take 3), eOf (hd.publicInput.drop 3))⟩
  let stacked ← programNew d.prog
  pure ⟨d, stacked⟩

/-- **From the map's end**: the sizes used up, the witness's `Vec`, the streams (phase G), then
`restH`. -/
def restF (hd : Header) (c : Contents) (names : List String) (prog : List Op)
    (r : List (Nat × List RHint) × List Nat) : Dec Program := do
  if r.2 ≠ [] then fail badInput
  reserve
  let s ← decodeStreams names c.streams c.entries c.values
  restH hd prog r.1 s

/-- A bind after an `if`. -/
theorem ite_bind' {α β : Type} {c : Prop} [Decidable c] (a b : Dec α) (f : α → Dec β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

/-- **`start` in phases.** -/
theorem start_eq (hd : Header) (c : Contents) :
    start hd c = (do
      let t ← toGroup hd c
      let r ← groupHints t.1 [] c.hints c.armSizes c.hints.length
      restF hd c t.1 t.2.1 r) := by
  unfold start decode toGroup toOps toNames areas restF restH
  simp only [bind_assoc, pure_bind, ite_bind']

/-- **The cut `group`**: `toGroup` consumed `o` with the names, the instructions and the count of
lists; `start` leads on `o` to phase F's loop head on the empty map, then `restF`. -/
theorem leads_group {hd : Header} {c : Contents} {o : List Bool} {names : List String}
    {prog : List Op} {lists : Nat} (h : Consumes (toGroup hd c) o (.ok (names, prog, lists))) :
    Leads (start hd c) o (hintsAt names [] c.hints c.armSizes >>= restF hd c names prog) := by
  rw [start_eq]
  exact Leads.bind h

/-- **A run that leads to `pure p` or `fail s`** consumes its answers so. -/
theorem consumes_start {hd : Header} {c : Contents} {o : List Bool} {r : Except Nat Program}
    (h : Leads (start hd c) o (fun s ↦ r.map (·, s))) : Consumes (start hd c) o r :=
  Leads.consumes h

end

end ProverAsm.Model.Shim
