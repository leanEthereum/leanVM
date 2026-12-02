module

public import LeanVM.Guest.Complete.LeafA
public import LeanVM.Guest.Complete.PureA
public import LeanVM.Guest.Complete.Agg.SumcheckC
import LeanVM.Guest.CoreRef

/-!
# `batch_sumcheck__L25`, placed

The batching sumcheck's core body is atoms then a `ret`: a pure straight leaf (`bs_pureIn`, not a
loop). Its rounds' grinds read the window table through computed pointers, so it is placed by its
forward evaluation (`bs_placed`, `Agg/SumcheckC.lean`), loading its rounds' `75` words, its point's
`25` cells and the window table.
-/

namespace LeanVM.Guest.Complete.Agg

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.VsC

@[expose] public section

theorem find_bs : coreProgram.find? "batch_sumcheck__L25" = some fn% «batch_sumcheck__L25» :=
  coreProgram_find?_at (j := idx% «batch_sumcheck__L25») rfl

theorem bs_pureIn : coreProgram.PureIn ["batch_sumcheck__L25"] := by
  intro g hg fn hf
  simp only [List.mem_singleton] at hg
  subst hg
  rw [find_bs] at hf
  obtain rfl := Option.some.inj hf
  decide +kernel

theorem bs_not_loop : coreProgram.loop "batch_sumcheck__L25" = false := by decide +kernel

end
end LeanVM.Guest.Complete.Agg
