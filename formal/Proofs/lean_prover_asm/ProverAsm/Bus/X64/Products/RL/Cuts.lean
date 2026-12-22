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

`RL` also owns the `do_reserve_and_handle` stubs out of line (directives 8603–8662): those of the
point's pushes in `BIN`'s and `Q`'s code (`.LBB384_1028`, `_1030`, `_1032`, back at `Q`'s 2074,
2170, 2262), and the point's extension by the round point in `CH` (`.LBB384_1034`, the reserve,
then `memcpy`, back at `ch368` or `ch369`).

The boundary cuts state the frame only, as `CH`'s: the local area's words are its loads, and what
they hold is the invariants'; their registers are ghosts.

Ghosts: 280 `round`; 281 to 286 the stubs' live registers.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`RL`'s head** (`.LBB384_589`, directive 5159), `Q`'s exit and the back edge's target: RBX
`round` (280), R13 the constant `2^59`. -/
def rl : Cut2 := cut2 5159 [(.rbx, .var 280), (.r13, R.c59)] []

namespace RL

/-- The callee-saved registers a `BIN` or `Q` stub keeps, as ghosts from 281. -/
def keep (rs : List Reg64) : List (Reg64 × Sym) := rs.mapIdx fun j r => (r, .var (281 + j))

/-- The registers of the stubs back at `Q` 2074 and 2170 (and RDI at 2170's). -/
def keep5 : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- The registers of the stub back at `Q` 2262. -/
def keep4 : List Reg64 := [.rbx, .r12, .r13, .r15]

/-- `.LBB384_1028` (8603), from `BIN`'s 2073. -/
def rv1028 : Cut2 := cut2 8603 (keep keep5) []

/-- After its `do_reserve_and_handle` (8612); back at `Q`'s 2074. -/
def rt1028 : Cut2 := cut2 8612 (keep keep5) []

/-- `.LBB384_1030` (8614), from `Q`'s 2169: RDI kept at `160(%rsp)`. -/
def rv1030 : Cut2 := cut2 8614 (keep keep5 ++ [(.rdi, .var 286)]) []

/-- After its `do_reserve_and_handle` (8625); back at `Q`'s 2170. -/
def rt1030 : Cut2 := cut2 8625 (keep keep5) []

/-- `.LBB384_1032` (8628), from `Q`'s 2261: RDI kept at `160(%rsp)`. -/
def rv1032 : Cut2 := cut2 8628 (keep keep4 ++ [(.rdi, .var 286)]) []

/-- After its `do_reserve_and_handle` (8639); back at `Q`'s 2262. -/
def rt1032 : Cut2 := cut2 8639 (keep keep4) []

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

/-- The stubs' walks' stops: their cuts and the cuts they return to. -/
def stubStops : List Nat := [8603, 8612, 8614, 8625, 8628, 8639, 8643, 8650, 8658, 2074, 2170, 2262, 3028, 3031]

end RL

end

end ProverAsm.Bus.X64.Products
