module

public import ProverAsm.Bus.X64.Products.R.Cuts
public import ProverAsm.Bus.X64.Products.CH.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `RL`, the round loop

`for round in first..round_count` (`gkr.rs:892–914`), inlined from `.LBB384_589` (directive 5159)
to its back edge (`jne .LBB384_589`, 8497) and its exit to `CH` (`jmp .LBB384_335`, 8498): per
round the batched message's four coefficients by `ProverState::add_scalar`, the challenge sampled
(inlined: the ground taken, else `duplex`) and pushed on the round point (`2184`: its cap,
pointer, length; `grow_one` when full), then either the next message
(`fold_and_message`: `SplitEq::new` by `eq_table`, `leave_groups`, the scalar or the vertical
kernels and their dispatches) or, in the last round, the trees' `fold` (`.LBB384_606`). RBX holds
`round` at the head, `2864(%rsp)` `round + 1`, `2880(%rsp)` `round_count`.

`RL` also owns the out-of-line extension of the point by the round point in `CH`
(`.LBB384_1034`, directives 8643–8662: `do_reserve_and_handle`, then `memcpy`, back at `ch368` or
`ch369`); the stubs before it (8603–8642) are `QuaternaryLayerState::new`'s, `Q`'s.

The boundary cuts state the frame only, as `CH`'s: the local area's words are its loads, and what
they hold is the invariants'; their registers are ghosts.

Ghosts: 280 `round`; 281 to 283 the stub's live registers.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`RL`'s head** (`.LBB384_589`, directive 5159), `Q`'s exit and the back edge's target: RBX
`round` (280), R13 the constant `2^59`. -/
def rl : Cut2 := cut2 5159 [(.rbx, .var 280), (.r13, R.c59)] []

namespace RL

/-- `CH`'s round point's block and length (`2192(%rsp)` and `2200(%rsp)`; ghosts 281, 282). -/
def rpR : List (Reg64 × Sym) := [(.rbx, .var 281), (.r14, .var 282)]

/-- `.LBB384_1034` (8643), from `CH`'s 3023: the point (`488(%rsp)`) reserved for the round
point's length more. -/
def rv1034 : Cut2 := cut2 8643 rpR []

/-- After its `do_reserve_and_handle` (8650). -/
def rt1034 : Cut2 := cut2 8650 rpR []

/-- After `memcpy` of the round point to the point's end (8658): R12 the point's old length
(`504(%rsp)`, ghost 283); back at `ch368` or `ch369`. -/
def mc1034 : Cut2 := cut2 8658 ((.r12, .var 283) :: rpR) []

/-- The stub's walks' stops: its cuts and the cuts it returns to. -/
def stubStops : List Nat := [8643, 8650, 8658, 3028, 3031]

end RL

end

end ProverAsm.Bus.X64.Products
