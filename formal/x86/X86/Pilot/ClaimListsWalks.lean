module

public import X86.Spec.Kit
public import X86.Code.F.Statement_claim_lists
public meta import X86.Code.F.Statement_claim_lists
public meta import X86.Sym

/-!
# `statement::claim_lists`'s walks (no proof yet)

`claim_lists(claims)` (`crates/aggregation/src/statement.rs`): two `collect`s of 64-byte claims, `lean_xmss` (header
at `claims + 0`, pointer 8, length 16) into `out[0..24]`, `lean_sphincs` (pointer 32, length 40) into `out[24..48]`;
each `__rust_alloc(64 n, 1)` (trap on null), `n = 0` the dangling pointer 1, each element copied through the frame.
The frame is 16-byte aligned (`vmovaps 32(%rsp)`), so region 0 starts 184 below the entry RSP (`rsp % 16 = 8` at the
entry): 192 bytes, the return slot of the calls at 8, the pushes from 152, the return address at 184.

Walks: `wA` from the entry (the first check's trap, `__rust_alloc`, or `n1 = 0` to the second phase at 63; a stuck
leaf at 43 needs `n1 != 0` with `n1 << 6 = 0`, refuted by the check); `wB` after the first call (null trap, the first
loop's head at 42, or 63 for `n1 = 0`, refuted); `wT1` a turn of the first loop (to 42 or 63); `wM` the second phase
(the empty vector's return, `__rust_alloc`, the check's trap, or 104 with `n2 != 0` and `n2 << 6 = 0`, refuted; its
check reads RCX `= 2^58 - 1`, set before the first loop); `wC` after the second call (null trap, return for `n2 = 0`,
refuted, or the loop's head at 104); `wT2` a turn of the second loop (to 104 or the return). Regions: the frame,
`out`, `claims`, then in a turn the source element (alias of `r12 + rdi`, resp. `r14 + rsi`, at 32) and the
destination's (alias of `rax + rdi`, resp. `rax + rsi`).
-/

namespace X86.Pilot.ClaimListsWalks

open X86.Sym X86.Code.F.Statement_claim_lists

@[expose] public section

def SA : SState := (init [192, 48, 48] [(.rsp, .ptr 0 184), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]).withAlign 0 4
sym_walk wA := run code jumps [63] 0 SA

def SB : SState := (init [192, 48, 48] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]).withAlign 0 4
sym_walk wB := run code jumps [42, 63] 23 SB

def ST1 : SState := (((init [192, 48, 48, 64, 64] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .ptr 2 0),
  (.rdx, .ptr 0 112), (.rsi, .ptr 0 64)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12) (.reg .rdi)) 3
  32).withAlias (.bin .add .W64 (.reg .rax) (.reg .rdi)) 4 0
sym_walk wT1 := run code jumps [42, 63] 42 ST1

def SM : SState := (init [192, 48, 48] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]).withAlign 0 4
sym_walk wM := run code jumps [104] 63 SM

def SC : SState := (init [192, 48, 48] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0)]).withAlign 0 4
sym_walk wC := run code jumps [104] 86 SC

def ST2 : SState := (((init [192, 48, 64, 64] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.rcx, .ptr 0 112),
  (.rdx, .ptr 0 64)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r14) (.reg .rsi)) 2 32).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .rsi)) 3 0
sym_walk wT2 := run code jumps [104] 104 ST2

end

end X86.Pilot.ClaimListsWalks
