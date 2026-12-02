/-
  Rv64mcFaithful.ProofF.Mem.Wrappers

  **The C symbols `memcpy` and `memmove` of the faithful image** are each a tail call (`auipc t1; jr t1`) of
  `compiler_builtins`' function of the same name, so each meets its callee's contract (`MemcpyGH`, `MemmoveGH`) at
  the same stack: neither contract reads `t1`, the one register the call writes.

  ## Main results

  * `memcpy`, `memmove`: over any program holding the wrappers, from the callee's contract
-/

import Rv64mcFaithful.ProofF.Mem.Defs
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.ProofF.Mem.Wrappers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.Shared (MemcpyGH MemmoveGH)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}

/-- **The C wrapper `memcpy` meets `MemcpyGH`**, from `compiler_builtins`' `memcpy`'s. -/
theorem memcpy {L : GenF.Memcpy.Link} (hp : p[i]? = some (GenF.Memcpy.tmpl L)) (hL : L.WF p)
    (h : MemcpyGH env p L.memcpy.idx need) : MemcpyGH env p i need := by
  rv_autoTH hp with [hL] using [h]
  all_goals (subst hpre_2; assumption)

/-- **The C wrapper `memmove` meets `MemmoveGH`**, from `compiler_builtins`' `memmove`'s. -/
theorem memmove {L : GenF.Memmove.Link} (hp : p[i]? = some (GenF.Memmove.tmpl L)) (hL : L.WF p)
    (h : MemmoveGH env p L.memmove.idx need) : MemmoveGH env p i need := by
  rv_autoTH hp with [hL] using [h]
  all_goals (subst hpre_2; assumption)

end Rv64mc.ProofF.Mem.Wrappers
