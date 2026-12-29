module

public import Elf.X64.Sym.Cfg.Cut2
import ProverAsm.Heavy

/-!
# An edge with no new ghost

`gOf_nil`: the ghosts after it are those before it. The loop over the tables and the drops of the tables both use it.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public section

variable [Kraken.Labels]

theorem gOf_nil {env : Env} : gOf [] env = env.vars := funext fun _ ↦ rfl

end

end ProverAsm.Bus.X64.LayoutOf.Tail
