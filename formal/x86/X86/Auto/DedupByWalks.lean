module

public import X86.Auto.DedupByCuts
public import X86.Auto.Leaf
public meta import X86.Auto.DedupByCuts
public meta import X86.Sym

/-!
# `dedup_by_key`: the walks and every edge, decided

The byte loops' walks run with their counter below 64 (`withBound`, the skeleton's `bounds`; `At2H.walkB`). Leaves,
in order: entry (return, `c1`); `w2` (two traps, `c3`); `w3` (return, `c4`, `c3`, `c1`, return); `w5` (two traps,
`c6`); `w6` (`c4`, return, `c6`, `c7`); `w8` (`c4`, return).
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i c2.toCut2.S
auto_walk w3 := run code jumps sk.stops c3.i (c3.toCut2.S.withBound (.var 40) 64)
auto_walk w5 := run code jumps sk.stops c5.i c5.toCut2.S
auto_walk w6 := run code jumps sk.stops c6.i (c6.toCut2.S.withBound (.var 41) 64)
auto_walk w8 := run code jumps sk.stops c8.i c8.toCut2.S

theorem okE1 : nextOkH named cE c1 wE.S1 = true := by decide +kernel
theorem ok12 : carveOk c1 c2 23 16 0 (at8m (.var 22)) = true := by decide +kernel
theorem ok23 : nextOkH2 [] c2 c3 w2.S2 = true := by decide +kernel
theorem ok34 : nextOkH [] c3 c4 w3.S1 = true := by decide +kernel
theorem ok33 : nextOkH2 [] c3 c3 w3.S2 = true := by decide +kernel
theorem ok31 : nextOkH [] c3 c1 w3.S3 = true := by decide +kernel
theorem ok45 : carveOk2S c4 c5 31 32 8 16 0 (at8 (.var 29)) (at8m (.var 30)) = true := by decide +kernel
theorem ok56 : nextOkH2 [] c5 c6 w5.S2 = true := by decide +kernel
theorem ok64 : nextOkH [] c6 c4 w6.S0 = true := by decide +kernel
theorem ok66 : nextOkH2 [] c6 c6 w6.S2 = true := by decide +kernel
theorem ok67 : nextOkH [] c6 c7 w6.S3 = true := by decide +kernel
theorem ok78 : carveOk c7 c8 39 8 0 (at8 (.var 30)) = true := by decide +kernel
theorem ok84 : nextOkH [] c8 c4 w8.S0 = true := by decide +kernel

end

end X86.Auto.DedupBy
