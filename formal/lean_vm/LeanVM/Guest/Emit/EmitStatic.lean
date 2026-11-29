/-
  LeanVM.Guest.Emit.EmitStatic

  The emitter's checks give the windows' static checks.
-/

module

public import LeanVM.Guest.Emit.Spec

/-!
# `EmitStatic`

The windows' static checks (`StaticOk`: each window's cells consecutive, its insertions, the
parameters at cells `2, 3, …`) are the certificate's, which the emitter keeps: `EmitAt` carries
them as one decided test (`staticAll`), and `staticOk_of_all` reads it.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest.Check

@[expose] public section

theorem emit_static : EmitStatic := fun _ _ _ _ _ h ↦ staticOk_of_all h.2.2.2.2.2.1

end
end LeanVM.Guest.Emit
