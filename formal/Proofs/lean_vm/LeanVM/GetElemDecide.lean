/-
  LeanVM.GetElemDecide

  `xs[i]` at a literal index: its bound by `decide`, before the core extensions.
-/

module

/-!
# Literal indices

`xs[i]` elaborates `i < size` by `get_elem_tactic`, which tries its extensions last-declared
first: the core's for ranges rewrite every hypothesis of the context (nine `rw … at *`), then
`dsimp` and `omega`, before its `trivial` reaches `decide`. At a literal index into a vector or
array of literal size, which the hand-written circuits, tables and messages index hundreds of
times under large contexts, that costs hundreds of millions of instructions per index. This
extension, declared after the core's, decides the bound first; it fails at once where the bound
is not closed, and the core's extensions follow.
-/

public section

macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| native_decide)

end
