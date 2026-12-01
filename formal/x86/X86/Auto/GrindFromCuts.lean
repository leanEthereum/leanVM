module

public import X86.Auto.RulesHD
public import X86.Auto.Cuts
public import X86.Code.F.Grind_from_9406dc17
public meta import X86.Code.F.Grind_from_9406dc17
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `grind_from` (`Grind_from_9406dc17`): the skeleton

Regions: the frame (3488 bytes below the return address: six pushes, 504, the calls' return slot, `find_first`'s
2928-byte window below it), `self` (RDI, 232 bytes; bytes 24 to 232 dirty: `absorb` and `keccak_f` write them).
Named values: `self` (18), `bits` (19, ESI). Cuts, by the call each follows: `memcpy` (`c1`), `absorb` of `(0, 0)`
(`c2`), `memcpy` of the lanes (`c3`); below ten bits the batch loop's head (`c4`, batch start 22, the lane 21 born) and
its `first_nonce` (`c5`); else `find_first` on window 0 (`c6`, the window 20 and the lane 21 born), the hit's
`first_nonce` (`c7`), the window loop's head (`c8`, window start 29), its `find_first` (`c9`) and the hit's
`first_nonce` (`c10`); the join before the nonce's `absorb` (`c11`, the nonce 34); `absorb` (`c12`) and `keccak_f`
(`c13`). Values kept in callee-saved registers across calls (the lane in R12, the window in R15) are named where the
walk computes them (`init`, `born`, the terms `auto_born` prints) and kept by the call edges (`keepCalls`).
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_from_9406dc17

@[expose] public section

def regs : List (Nat × Nat) := [(5, 232)]

def named : List (Nat × Sym) := [(18, .var 5), (19, .var 4)]

/-- `bits` (ESI), `min(bits, 26) + 62 mod 64`. -/
def b32 : Sym := .un .trunc .W32 (.var 4)
def eT : Sym := .bin .and .W32 (.bin .add .W32 (.lit 62) (.ite (.cmp .ult .W32 b32 (.lit 26)) b32 (.lit 26))) (.lit 63)
/-- The window: `ceil(2 ^ (min(bits, 26) - 2) / 64)` as the binary computes it. -/
def winT : Sym := .bin .add .W64 (.bin .shr .W64 (.bin .shl .W64 (.lit 1) eT) (.lit 6))
  (.ite (.cmp .ult .W32 eT (.lit 6)) (.lit 1) (.lit 0))
/-- The lane: `4 n - 4` from the frame copy's count (`n` scalars pending after `absorb`). -/
def laneT : Sym := .bin .add .W64 (.bin .mul .W64 (.load 0 3232 8) (.lit 4)) (.lit 18446744073709551612)

def cE : Cut2H := entryCut code jumps 3488 regs

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 3488
  entry := cE
  named := named
  regions := regs
  dirty := [(1, 24, 232)]
  keepCalls := true
  locs := [(3, [], [⟨0, 2960, 8, .lit 0⟩]), (7, [(.rbp, .var 29), (.r15, .var 20)], [])]
  unlocs := [(7, [.rax, .rdx]), (10, [.rax, .rbx, .rcx, .rdx, .r12, .r13, .r15])]
  cuts := [.call 0 [], .call 1 [], .call 2 [],
    .head 0 (init := [(22, .lit 0), (21, laneT)]) (stepped := some [22]), .call 4 [(.rax, 23), (.rdx, 24)],
    .call 3 [(.rax, 25), (.rdx, 26)] (born := [(20, winT), (21, laneT)]), .call 6 [(.rax, 27), (.rdx, 28)],
    .head 1 (init := [(29, .var 20)]) (stepped := some [29]), .call 8 [(.rax, 30), (.rdx, 31)],
    .call 9 [(.rax, 32), (.rdx, 33)],
    .stop 143 (init := [(34, .var 28)]) (srcs := [7]), .call 11 [], .call 12 []]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] := sk

end

end X86.Auto.GrindFrom
