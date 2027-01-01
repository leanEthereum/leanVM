import LeanVM.Guest.Program
import LeanVM.Dsl.Program
import LeanVM.Cli.ReadCore
import LeanVM.Core.Code
import LeanVM.Core.Renumber
import LeanVM.Cli.Functions

/-!
# The core IR's data, checked

`coreProgram`'s definitions (`Guest/Data/Core.lean`, `Guest/Pack`, noncomputable) read back from
their elaborated terms (`LeanVM.Cli.ReadCore`), and compared with the renumbered elaboration of the DSL guest
(`Dsl.Program.assemble LeanVM.Guest.Program.program`, as `lake exe guest-core` writes it), both
evaluated without the kernel: the data cannot drift from the source. And the elaboration against the compiled functions (`LeanVM.Cli.guestFunctions`), `KECCAK` by `KECCAK`. Both are
`check`, compiled (`lake exe test-runs`, on the environment of `LeanVM.Guest.CoreData`'s `.olean`,
loaded when it runs). This module does not import the data, so the executable does not compile
it; `Guest/CoreData.lean` checks access to it.
-/

namespace LeanVMTests.Guest.CoreData

open Lean LeanVM.Parameters LeanVM.Core LeanVM.Guest
open LeanVM.Cli.ReadCore

/-! ## The whole guest against its bytecode

The guest elaborates to one core function per compiled function, in the compiler's order (after
`__jump_tables`), at the compiled function's position (`Dsl.Program.assemble`) and index (`FnId`);
its `KECCAK` atoms are the compiled function's `KECCAK` instructions, one for one and in order: the
same flags, thirteen read values, the output run's `keccakOutCount` values at the consecutive
cells from `o_out`, and every value an atom names at one frame offset of the instructions
(`keccakIns`, `o_out + k`) throughout the function,
each constant among them `SET` at its offset to its word (checked below with the data, the
elaboration run once). -/

mutual
/-- The atoms of a statement, every branch and arm. -/
def atomsOf : LeanVM.Core.Stmt → List LeanVM.Core.Atom
  | .atom a => [a]
  | .ite _ z n => atomsList z ++ atomsList n
  | .match_ _ arms => atomsArms arms
  | _ => []
def atomsList : List LeanVM.Core.Stmt → List LeanVM.Core.Atom
  | [] => []
  | s :: ss => atomsOf s ++ atomsList ss
def atomsArms : List (List LeanVM.Core.Stmt) → List LeanVM.Core.Atom
  | [] => []
  | a :: as => atomsList a ++ atomsArms as
end

/-- The `KECCAK` atoms of a core function, as the values they name in operand order (none if the
atom is malformed) with the flags. -/
def keccakAtoms (f : LeanVM.Core.Fn) : List (List LeanVM.Core.V × LeanVM.Semantics.KeccakFlags) :=
  (atomsList f.body).filterMap fun
    | .keccak ins outs fl =>
        some (if ins.length == 13 && outs.length == keccakOutCount fl then ins ++ outs else [], fl)
    | _ => none

/-- The `KECCAK` instructions of a compiled function, their offsets in operand order (`n` outputs
from `o_out` for the atom's `n`) with the flags. -/
def keccakInstrs (c : CompiledFunction) : List ((Nat → List Nat) × LeanVM.Semantics.KeccakFlags) :=
  c.chunks.flatten.filterMap fun
    | .keccak o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out fl =>
        some (fun n ↦ keccakIns o0 o1 o2 o3 o4 o5 o6 o7 o8 cap ++ (List.range n).map (out + ·), fl)
    | _ => none

/-- Whether a core function's `KECCAK` atoms are a compiled function's instructions. -/
def keccakAgree (f : LeanVM.Core.Fn) (c : CompiledFunction) : Bool := Id.run do
  let as := keccakAtoms f
  let is := keccakInstrs c
  if as.length != is.length then return false
  let mut off : Std.HashMap LeanVM.Core.V Nat := {}
  for ((vs, ka), (cs, ki)) in as.zip is do
    if ka != ki || vs.isEmpty then return false
    let cs := cs (vs.length - 13)
    if vs.length != cs.length then return false
    for (v, k) in vs.zip cs do
      match off[v]? with
      | some k' => if k != k' then return false
      | none => off := off.insert v k
  let code := c.chunks.flatten
  return (atomsList f.body).all fun
    | .const v x => match off[v]? with
      | some k => code.any fun
          | .set k' c0 c1 c2 => k' == k && limbsOf x == (c0, c1, c2)
          | _ => false
      | none => true
    | _ => true

/-! ## The data against the elaboration -/

set_option compiler.extract_closed false in
/-- The data against the elaboration, in an environment holding `coreProgram`. -/
def check (env : Environment) : Except String Unit := do
  let some (.defnInfo d) := env.find? `LeanVM.Guest.coreProgram | throw "no coreProgram"
  let some (.defnInfo c) := env.find? `LeanVM.Guest.Data.coreCount | throw "no coreCount"
  let P ← (list fn d.value).run env
  let n ← (nat c.value).run env
  let E ← LeanVM.Dsl.Program.assemble LeanVM.Guest.Program.program
  let Q : Program := E.map (·.1.core)
  unless P.length == n && P == Q.map Fn.renumber do
    throw "coreProgram is not the renumbered DSL elaboration"
  -- the function table carries no names: the functions match by position, `main` first
  unless E.head?.map (·.1.name) == some "main" && Q.length == LeanVM.Cli.guestFunctions.tail.length do
    throw "the elaboration's functions are not the compiled functions"
  if let some (_, c) := (Q.zip LeanVM.Cli.guestFunctions.tail).find? fun (f, c) => !keccakAgree f c then
    throw s!"the KECCAKs of {c.name} are not the compiled function's"

end LeanVMTests.Guest.CoreData
