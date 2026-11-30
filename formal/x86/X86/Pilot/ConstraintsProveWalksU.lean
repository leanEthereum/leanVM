module

public import X86.Pilot.ConstraintsProveWalksD
public import X86.Pilot.ConstraintsProveWalksE
public meta import X86.Pilot.ConstraintsProveWalksD
public meta import X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: a message's accumulation, cut at 413 and 463

`w406` and `w413` reach calls with different return addresses (the buffer's `free`, and `field::mul` back at 444 on
a table's first round, at 477 otherwise). With 413 and 463 (`.L…_84`, the join of both rounds' `u`) also cut:
`w406u` reaches 413 or the `free`; `w413u` the first round's `field::mul` (back at 444) or 463; `w451u` 463;
`w463` the endpoint's `field::mul` (back at 477).
-/

namespace X86.Pilot.ConstraintsProveWalksU

open X86.Sym X86.Code.F.Constraints_prove_cc680035 X86.Pilot.ConstraintsProveWalksD

@[expose] public section

/-- Walk `w463` from directive 463, `.LConstraints_prove_cc680035_84:`. -/
def S463 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w406u := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 406 S406
sym_walk w413u := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 413 S413
sym_walk w451u := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 451 ConstraintsProveWalksE.S451
sym_walk w463 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 413, 463, 512, 520, 656, 686, 766,
  819, 834] 463 S463

end

end X86.Pilot.ConstraintsProveWalksU
