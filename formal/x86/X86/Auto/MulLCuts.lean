module

public import X86.Auto.Cuts
public import X86.Code.F.X86_mul_b93ad682
public meta import X86.Code.F.X86_mul_b93ad682
public meta import X86.Auto.Cuts

/-!
# `lanes::x86::mul` (`X86_mul_b93ad682`) with its `.LCPI` constant as a label region (test bed of `entryCutL`)

The function reads its 16-byte reduction table with an aligned move (`vmovdqa .LCPI…(%rip)`): a label region at base
ghost 40 (`entryCutL`), aligned (`Skel.aligns`). `Tests/SkelT.lean` walks it from the entry to the return.
-/

namespace X86.Auto.MulL

open X86 X86.Sym X86.Cfg X86.Code.F.X86_mul_b93ad682

@[expose] public section

def labs : List (Label × Nat) := [(".LCPI.X86_mul_b93ad682.0", 16)]

def cE : Cut2H := entryCutL code jumps 0 [] labs 40

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 0
  entry := cE
  named := []
  regions := [(40, 16)]
  labels := [(40, ".LCPI.X86_mul_b93ad682.0")]
  aligns := [(40, 4)]
  cuts := []

end

end X86.Auto.MulL
