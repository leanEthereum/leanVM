module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepVProgram
public import X86.Pilot.SampleVecProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.SweepNProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepNProgram
public import X86.Pilot.GrindNStore
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.SweepPSumProgram
public import X86.Pilot.SweepEQProgram
public import X86.Pilot.SweepPS2Program
public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.SweepRProgram
public import X86.Pilot.DropLoop2Program
public import X86.Pilot.LeafBalanceCuts
public import X86.Pilot.LeafBalanceL779a
public import X86.Pilot.LeafBalanceL835
public import X86.Pilot.LeafBalanceLayerPs
public import X86.Pilot.LeafBalanceL852
public import X86.Pilot.LeafBalancePopKit
public import X86.Pilot.LeafBalanceRootPushOdd
public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance_bdf7219a
public import X86.Sym
public import X86.Pilot.LeafBalanceRootKit2
public import X86.Pilot.LeafBalanceTailDefs
public import X86.Pilot.LeafBalanceDrop
public import X86.Pilot.LeafBalanceRootKit
public import X86.Pilot.LeafBalanceMuBound
public import X86.Pilot.LeafBalanceRowsM
public import X86.Pilot.LeafBalanceR872Mid
public import X86.Pilot.LeafBalanceRoundKit
public import X86.Pilot.EqSumsEntry
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Pilot.LeafBalanceDispGrp
public import X86.Pilot.LeafBalanceDispSep
public import X86.Pilot.LeafBalanceRedKit
public import X86.Pilot.SweepFmProgram
public import X86.Pilot.LeafBalanceSpLoop
public import X86.Pilot.LeafBalancePass952
public import X86.Pilot.LeafBalancePass979S
public import X86.Pilot.LeafBalancePassOut
public import X86.Pilot.LeafBalancePassPre
public import X86.Pilot.LeafBalanceAfter1096
public import X86.Pilot.EqSumsAdPost
public import X86.Code.Placed

/-!
# Sweep LBal in the program

`leaf::prove_balance` (`Leaf_prove_balance`) by `LeafBalanceCuts.spec`: its proved callees discharged by their program
theorems, libc's allocator succeeding; left as hypotheses: `dispatch`'s contract (the pool), the label bound
`proverGrindN'` takes, `eq_sums`' allocating `dispatch` and the binary's layout (`EqSumsAd.Consts`, `eq_sums` at
`D + 944` bytes of stack), and the function's steps (`LeafBalanceCuts.Steps`, the interface's seven parts).
-/

namespace X86.Pilot

open X86.Pilot.LeafBalanceCallees

@[expose] public section

end

end X86.Pilot
