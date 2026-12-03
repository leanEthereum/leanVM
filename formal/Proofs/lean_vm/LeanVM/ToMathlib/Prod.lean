/-
  LeanVM.ToMathlib.Prod

  A triple's projections, as equations to rewrite by.
-/

module

namespace Prod

public section

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-! A rewrite by these is checked by instantiation. Reduced instead (`dsimp`, `exact`), a projection
of a triple `(a, b, c).2.1` against a `b` that is itself a projection is compared argument first:
the kernel unfolds and evaluates the definitions under both sides before it reduces the triple. -/

theorem fst_mk (a : α) (b : β) : (a, b).1 = a := rfl

theorem fst_snd_mk (a : α) (b : β) (c : γ) : (a, b, c).2.1 = b := rfl

theorem snd_snd_mk (a : α) (b : β) (c : γ) : (a, b, c).2.2 = c := rfl

end
end Prod
