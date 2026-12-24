module

public import ProverAsm.Bus.X64.Products.CH.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts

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

Every cut is `BIN.cutB`'s (R13 `2^59`) with `BIN.wLoop`'s words and the `ProverState` (own region
0, `R.psR`); the other words are the invariants'. The cuts of the round's transcript part:

- `rl` (5159): RBX `round`;
- `bt j` (`.LBB384_590`, 5277), the batch's turn `j < 4` (RCX `24 j`): the messages' sum so far
  (XMM3, RAX), `lambda`'s products (XMM0 to XMM2), the reduction table `.LCPI384_6` (XMM11);
- `asR` (5391, 5394, 5397, 5400), after each `add_scalar` of the four coefficients: R14 `ps`;
- `dx` (`.LBB384_598`, 5414), the challenge at `2256` (inline or after `duplex`);
- `pu` (`.LBB384_600`, 5420; `grow_one` returns here): the round point's pointer and length, its
  slot (own region 1, born);
- `eqr` (5454), after `eq_table` of the point's tail;
- `ft t` (`.LBB384_608`, 5485), the last round's fold of tree `t` (RBX `104 t`).

Ghosts: 280 `round`; 281 to 289 the batch's registers; 290 to 292 the round point's length,
pointer and slot; 293 to 295 `eq_table`'s arguments; 281 to 283 also the `CH` stub's registers.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace RL

open R BIN

/-- A cut of `RL`: `BIN.cutB`'s, the loop's words, the `ProverState`, then `rs` from own region 1. -/
def cutL (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := []) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (born : List Nat := []) : Cut2 :=
  cutB i regs (wLoop ++ words) (psR ++ rs) (psA ++ al) (born := born)

/-- The round, in RBX. -/
def rd : Reg64 × Sym := (.rbx, v 280)

/-- `.LCPI384_6`'s two words (region 16), the reduction table. -/
def lcpi6 : List Sym := ((constW 10).filter (·.r == 16)).map (·.v)

/-- The batch's turn `j`. -/
def bt (j : Nat) : Cut2 :=
  { cutL 5277 [rd, (.rcx, .lit (24 * j)), (.rax, v 281)] with
    vregs := [(.mm0, [v 282, v 283]), (.mm1, [v 284, v 285]), (.mm2, [v 286, v 287]),
      (.mm3, [v 288, v 289]), (.mm11, lcpi6)] }

/-- After an `add_scalar` of a coefficient (back at `i`). -/
def asR (i : Nat) : Cut2 := cutL i [rd, (.r14, v 3)]

/-- The challenge at `2256`. -/
def dx : Cut2 := cutL 5414 [rd]

/-- The round point's pointer and length (`2192`, `2200`), the slot at its end (own region 1, born). -/
def pu : Cut2 :=
  cutL 5420 [rd, (.r14, v 290)] [⟨8, 2192, 8, v 291⟩, ⟨8, 2200, 8, v 290⟩] [(292, 24)]
    [(LayoutTables.Pair.slotAt 291 290, own 1, 0)] [own 1]

/-- After `eq_table` of the point's tail: R12 the tail, R14 its length, R15 `loBits`. -/
def eqr : Cut2 := cutL 5454 [(.r12, v 293), (.r14, v 294), (.r15, v 295)]

/-- The last round's fold of tree `t`. -/
def ft (t : Nat) : Cut2 := cutL 5485 [(.rbx, .lit (104 * t))]

/-- The transcript part's stops: its cuts, the next ones, the panic `.LBB384_1109` (9091). -/
def stopsA : List Nat := [5159, 5277, 5391, 5394, 5397, 5400, 5414, 5420, 5454, 5468, 5485, 6184, 9091]

/-- `CH`'s round point's block and length (`2192(%rsp)` and `2200(%rsp)`; ghosts 281, 282). -/
def rpR : List (Reg64 × Sym) := [(.rbx, v 281), (.r14, v 282)]

/-- `.LBB384_1034` (8643), from `CH`'s 3023: the point (`488(%rsp)`) reserved for the round
point's length more. -/
def rv1034 : Cut2 := cutL 8643 rpR

/-- After its `do_reserve_and_handle` (8650). -/
def rt1034 : Cut2 := cutL 8650 rpR

/-- After `memcpy` of the round point to the point's end (8658): R12 the point's old length
(`504(%rsp)`, ghost 283); back at `ch368` or `ch369`. -/
def mc1034 : Cut2 := cutL 8658 ((.r12, v 283) :: rpR)

/-- The stub's walks' stops: its cuts and the cuts it returns to. -/
def stubStops : List Nat := [8643, 8650, 8658, 3028, 3031]

end RL

open RL in
/-- **`RL`'s head** (`.LBB384_589`, directive 5159), `Q`'s exit and the back edge's target: RBX
`round` (280). -/
def rl : Cut2 := cutL 5159 [rd]

end

end ProverAsm.Bus.X64.Products
