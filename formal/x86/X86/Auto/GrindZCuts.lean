module

public import X86.Auto.RulesHD
public import X86.Auto.Cuts
public import X86.Code.F.Grind_ce796b59
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `ProverState::grind` (`Grind_ce796b59`): the skeleton

The one region is the frame (648 bytes below the return address: three pushes, the call's return slot,
`grind_from`'s 616-byte window): at zero bits nothing else is read or written, and the walk's dead branch (RAX one,
the stream's push) ends stuck on a load through `self`. One cut, back from `grind_from` (`c1`, its tag in RAX: 18).
-/

namespace X86.Auto.GrindZ

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_ce796b59

@[expose] public section

def cE : Cut2H := entryCut code jumps 648 []

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 648
  entry := cE
  named := []
  cuts := [.call 0 [(.rax, 18)]]

auto_cuts [c1] := sk

end

end X86.Auto.GrindZ
