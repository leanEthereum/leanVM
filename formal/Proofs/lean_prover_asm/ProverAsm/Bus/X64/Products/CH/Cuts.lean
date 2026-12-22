module

public import ProverAsm.Bus.X64.Products.BIN.Cuts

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

The cuts state the live registers over ghosts (an edge's check rewrites no load), the loop's words
(`BIN.wLoop`) and the `ProverState` (region 10, ghost 3); what else the local area holds is the
invariants'. Inside: `CH.kid t` (2693, 2717, 2741), tree `t`'s children (region 11, read-only,
ghost `195 + t`); the returns of the twelve `add_scalar` calls (`CH.asRets`), of the two `duplex`
calls (2815, 2829); the fold loop's head (`.LBB384_361`, 2848) and exit (2998); `malloc(48)`'s
return (3000) and its block (3002, region 11, born, ghost 192); the old point's `free` (3015);
the twelve `Vec`s' frees (`CH.frees`).

Ghosts: 150, 151 the round point's pointer and the new point's length (`ch368`, `ch369`); 151 to
153 at the frees the new point's pointer, the layer, the point's length; 192 the new point's
block; 195 to 197 the children.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`CH`'s entry** (`.LBB384_335`, directive 2689), `Q`'s exit: no live register; the loop's
words, the `ProverState`. -/
def ch : Cut2 := cut2 2689 [] BIN.wLoop (rs := R.psR) (al := R.psA)

/-- **`.LBB384_368`** (directive 3028), the round point's block to free: RBX its pointer
(`2192(%rsp)`, ghost 150), R12 the new point's length (`504(%rsp)`, ghost 151). -/
def ch368 : Cut2 := cut2 3028 [(.rbx, .var 150), (.r12, .var 151)] BIN.wLoop (rs := R.psR) (al := R.psA)

/-- **`.LBB384_369`** (directive 3031): R12 the new point's length (`504(%rsp)`, ghost 151). -/
def ch369 : Cut2 := cut2 3031 [(.r12, .var 151)] BIN.wLoop (rs := R.psR) (al := R.psA)

namespace CH

open BIN R

/-- A cut of `CH` over the loop's words and the `ProverState`. -/
def at (i : Nat) (regs : List (Reg64 × Sym)) (rs : List (Nat × Nat) := []) (ro born : List Nat := []) :
    Cut2 :=
  cut2 i regs wLoop (rs := psR ++ rs) (al := psA) (ro := ro) (born := born)

/-- Tree `t`'s children (after their length's check): RAX their pointer, region 11. -/
def kid (t : Nat) : Cut2 := at ([2693, 2717, 2741].getD t 0) [(.rax, .ptr 11 0)] [(195 + t, 96)] [11]

/-- The returns of `add_scalar`: RBX `ps`. -/
def asRets : List Nat := [2705, 2708, 2711, 2714, 2729, 2732, 2735, 2738, 2753, 2756, 2759, 2762]

def asRet (i : Nat) : Cut2 := at i [(.rbx, v 3)]

/-- The returns of the two `duplex`: RBX `ps`. -/
def dx1 : Cut2 := at 2815 [(.rbx, v 3)]
def dx2 : Cut2 := at 2829 []

/-- The returns of `malloc(48)` (RAX the block, ghost 192) and the block (region 11, born). -/
def ml : Cut2 := at 3000 [(.rax, v 192)]
def mk : Cut2 := at 3002 [(.rax, .ptr 11 0)] [(192, 48)] [] [11]

/-- After the old point's `free`: R15 the new point's block. -/
def fr : Cut2 := at 3015 [(.r15, v 192)]

/-- The returns of the twelve `Vec`s' frees: R12 the point's length, R14 the layer, R15 the new
point's block. -/
def frees : List Nat := [3037, 3042, 3047, 3052, 3057, 3062, 3067, 3072, 3077, 3082, 3087, 3093]

def freeRet (i : Nat) : Cut2 := at i [(.r12, v 153), (.r14, v 152), (.r15, v 151)]

/-- The fold loop's exit (2998). -/
def ex : Cut2 := at 2998 []

/-- `CH`'s walks' stops: its cuts, `RL`'s `.LBB384_1034` (8643), `lp` (1435), `res` (1358), the
panics. -/
def stops : List Nat :=
  [2689, 2693, 2717, 2741] ++ asRets ++ [2815, 2829, 2848, 2998, 3000, 3002, 3015, 3028, 3031] ++
    frees ++ [8643, 1435, 1358, 8818, 8918, 8927]

end CH

end

end ProverAsm.Bus.X64.Products
