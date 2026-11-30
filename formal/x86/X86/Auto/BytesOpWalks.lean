module

public import X86.Auto.BytesOpCuts
public meta import X86.Auto.BytesOpCuts
public meta import X86.Sym

/-!
# `isa::bytes::op`: the walks, one per case

Tags 0, 1, 2, 4 (`wT t`); tags 3 and 5 with the enum's index `v < 3` known (`wD v`, `wK v`) or not (`wDn`, `wKn`:
the table load is stuck, refuted); an unknown tag (`wX`: the indirect jump is stuck, refuted).
-/

namespace X86.Auto.BytesOp

open X86 X86.Sym X86.Cfg X86.Code.F.Bytes_op_53f63224

@[expose] public section

auto_walk wT0 := run code (jt 0) [] 0 (cE 0 none).toCut2.S
auto_walk wT1 := run code (jt 1) [] 0 (cE 1 none).toCut2.S
auto_walk wT2 := run code (jt 2) [] 0 (cE 2 none).toCut2.S
auto_walk wT4 := run code (jt 4) [] 0 (cE 4 none).toCut2.S
auto_walk wD0 := run code (jt 3) [] 0 (cE 3 (some 0)).toCut2.S
auto_walk wD1 := run code (jt 3) [] 0 (cE 3 (some 1)).toCut2.S
auto_walk wD2 := run code (jt 3) [] 0 (cE 3 (some 2)).toCut2.S
auto_walk wDn := run code (jt 3) [] 0 (cE 3 none).toCut2.S
auto_walk wK0 := run code (jt 5) [] 0 (cE 5 (some 0)).toCut2.S
auto_walk wK1 := run code (jt 5) [] 0 (cE 5 (some 1)).toCut2.S
auto_walk wK2 := run code (jt 5) [] 0 (cE 5 (some 2)).toCut2.S
auto_walk wKn := run code (jt 5) [] 0 (cE 5 none).toCut2.S
auto_walk wX := run code (jt 6) [] 0 (cE 6 none).toCut2.S

end

end X86.Auto.BytesOp
