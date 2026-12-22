module

public import ProverAsm.Bus.X64.Products.E.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `CH`, the quaternary layer's children

From `ch` (`.LBB384_335`, directive 2689, `Q`'s exit after the last round) the code adds each
tree's four children (`tree.children()`, the trees' children `Vec`s at `1808 + 104 t`, their
length at least 4, else `.LBB384_1063`, directive 8818) by `ProverState::add_scalar`, samples the
low and the high challenge (at 1472 and 672, inlined: the ground taken, `duplex`), folds the
values (at `2944 + 24 t`), builds the new point (`malloc(48)`, else `.LBB384_1087`, 8927), frees
the old, extends it by the round point (`2184`: its cap, pointer, length; a nonempty one through
`RL`'s `.LBB384_1034`, 8643, back at `ch368` or `ch369`), frees the round point's block
(`ch368`, `.LBB384_368`, 3028) and the trees' twelve `Vec`s (from `ch369`, `.LBB384_369`, 3031),
then the layer `layer - 2` (`2584`) again (`BIN`'s `.LBB384_177`, 1435) or the result (`RET`'s
`.LBB384_169`, 1358).

The boundary cuts state the frame only: the local area's words are its loads (`.load 8 off 8`), and
what they hold is the invariants'.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The word at `off` of the local area. -/
def lw (off : Nat) : Sym := .load 8 off 8

/-- **`CH`'s entry** (`.LBB384_335`, directive 2689), `Q`'s exit: no live register. -/
def ch : Cut2 := cut2 2689 [] []

/-- **`.LBB384_368`** (directive 3028), the round point's block to free: RBX its pointer
(`2192(%rsp)`), R12 the new point's length (`504(%rsp)`). -/
def ch368 : Cut2 := cut2 3028 [(.rbx, lw 2192), (.r12, lw 504)] []

/-- **`.LBB384_369`** (directive 3031): R12 the new point's length (`504(%rsp)`). -/
def ch369 : Cut2 := cut2 3031 [(.r12, lw 504)] []

end

end ProverAsm.Bus.X64.Products
