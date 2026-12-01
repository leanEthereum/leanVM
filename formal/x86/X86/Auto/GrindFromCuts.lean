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
2928-byte window below it), `self` (RDI, 232 bytes). Named values: `self` (18), `bits` (19, ESI). Cuts, by the call
each follows: `memcpy` (`c1`), `absorb` of `(0, 0)` (`c2`), `memcpy` of the lanes (`c3`); below ten bits the batch
loop's head (`c4`) and its `first_nonce` (`c5`); else `find_first` on window 0 (`c6`), the hit's `first_nonce`
(`c7`), the window loop's head (`c8`), its `find_first` (`c9`) and the hit's `first_nonce` (`c10`); then `absorb` of
the nonce (`c11`) and `keccak_f` (`c12`).
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_from_9406dc17

@[expose] public section

def regs : List (Nat × Nat) := [(5, 232)]

def named : List (Nat × Sym) := [(18, .var 5), (19, .var 4)]

def cE : Cut2H := entryCut code jumps 3488 regs

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 3488
  entry := cE
  named := named
  regions := regs
  cuts := [.call 0 [], .call 1 [], .call 2 [],
    .head 0 (init := [(20, .lit 0)]) (stepped := some [20]), .call 4 [(.rax, 21), (.rdx, 22)],
    .call 3 [(.rax, 23), (.rdx, 24)], .call 6 [(.rax, 25), (.rdx, 26)],
    .head 1 (init := [(27, .lit 0)]) (stepped := some [27]), .call 8 [(.rax, 28), (.rdx, 29)],
    .call 9 [(.rax, 30), (.rdx, 31)],
    .call 5 [], .call 11 []]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] := sk

end

end X86.Auto.GrindFrom
