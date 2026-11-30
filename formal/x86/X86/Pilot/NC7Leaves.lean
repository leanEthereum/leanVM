module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s χ, round-end and output walks, with their leaves decided

`NC7Walks`' walks of these directives, again (a walk state of another module does not unfold, so its facts are
decided where it is declared), each leaf's registers and writes decided: χ's two `along`s (`xQ`, `xQ2`), their
bounds and the lane's rows (`xQ3`: `along` at least 1537 traps, refuted by `NC7Conds.nult_t`), the turn per word
(`xQt`), the lane's end (`xQe`: a round past 24 traps, `NC7Conds.and_t`), the keep path's copy of `u` (`xL`) and
the output's copy of a transposed block (`xU3`).
-/

namespace X86.Pilot.NC7Leaves

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

@[expose] public section

/-- The keep path's offset `12800 (r - 1)` in words. -/
def segOffS : Sym := .bin .add .W64 (.lit 18446744073709538816) (.bin .mul .W64 (.reg .r10) (.lit 12800))

end

end X86.Pilot.NC7Leaves
