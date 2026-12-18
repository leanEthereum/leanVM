/-
  LeanVM.Cli.Names

  The names the compiled program's function table gives the back end's functions. No proof imports it.
-/

module

public import LeanVM.Compiler.Trace

/-!
# The functions' names

The back end names its functions by index (`FnId`) and leaves their names to the front end
(`TracedFn.name`). The compiled program's function table (`Compiler.render`'s `F` lines, which the
Rust reads to name a failure's function) names each one as the front end does, and the jump tables
(id `0`) `__jump_tables`, as the Rust compiler names them.
-/

namespace LeanVM.Cli

open LeanVM.Compiler

@[expose] public section

/-- The name of each function of the traced program `fns`, by its id: its front end's, `__jump_tables` for id `0`,
`""` for an id no function has. -/
def fnNames (fns : List TracedFn) : FnId → String :=
  let byId : Std.HashMap FnId String := fns.foldl (init := {}) fun m tf => m.insert tf.core.id tf.name
  fun f => if f == 0 then "__jump_tables" else byId.getD f ""

end
end LeanVM.Cli
