module

public import X86.Cfg.SpecWProgram10
public import X86.Cfg.SpecWProgram4
public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWKit
public import X86.Pilot.NC35Walks
public import X86.Pilot.NC35BodyWalks
public import X86.Pilot.NC35TurnWalks
public import X86.Spec.Kit
public import X86.Code.F.New_call_77bcc9ac
public import X86.Sym
public import X86.Pilot.NC35FinDiv
public import X86.Pilot.NC35TurnPatTW
public import X86.Pilot.NC35TurnRingTW
public import X86.Pilot.NC35TurnRingTWF
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinTask
public import X86.Pilot.NC35FinKit2
public import X86.Pilot.NC35FinEnd
public import X86.Pilot.NC35FinRingRow
public import X86.Pilot.NC35FinRingKit
public import X86.Pilot.NC35FinRingBits
public import X86.Pilot.NC35FinFree
public import X86.Pilot.NC35BodyPre9
public import X86.Pilot.NC35TurnLoop
public import X86.Pilot.NC35TurnKit
public import X86.Pilot.NC35BodyTask
public import X86.Pilot.NC35TurnPatTC
public import X86.Pilot.NC35TurnPfx3
public import X86.Code.F.End_run_6e55a72e
public import X86.Pilot.NC35TurnBlkDefs
public import X86.Pilot.WhirRow8
public import X86.Pilot.NC35TurnBlkCall
public import X86.Pilot.NC35TurnBlkXat
public import X86.Pilot.WhirRow
public import X86.Pilot.NC35Spec
public import X86.Pilot.NC35Steps1
public import X86.Pilot.NC35Steps4
public import X86.Pilot.DispatchAllocProject
public import X86.Pilot.NC35BodyPre2
public import X86.Cfg.SpecWFromElemF128
public import X86.Pilot.NC35BodyPre4
public import X86.Pilot.NC35BodyPre5
public import X86.Pilot.NC35BodyPre6
public import X86.Pilot.NC35BodyPre8
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWEndRun
public import X86.Cfg.SpecWFieldDot
public import X86.Cfg.SpecWNC10Kit
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWXmulXAt
public import X86.Cfg.SpecWXmulXAtF128
public import X86.Pilot.NC35TurnPatT5
public import X86.Pilot.MbuFrame
public import X86.Pilot.NC35TurnPatT3
public import X86.Cfg.SpecWNC35Kit3
public import X86.Pilot.NC35TurnRingTDefs
public import X86.Pilot.NC35TurnRingTFD
public import X86.Pilot.NC35TurnConst
public import Kraken.Mem
public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Pilot.NC7Round1
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9
public import X86.Pilot.NC7Round2
public import X86.Pilot.NC7RoundV
public import X86.Pilot.NC7Round7
public import X86.Pilot.NC7Walks
public import X86.Code.F.New_call_d2ffa4e2
public import X86.Pilot.Memcpy
public import X86.Cfg.SpecWNC7Kit3
public import X86.Cfg.SpecWProgram6
public import X86.Cfg.SpecWAlong
public import X86.Code.F.Kernels_along_0a7fbf93

/-!
# `kernels::along`, every step's writes confined

`kernels::along` writes no memory.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- `keccak_gkr::kernels::along`, writing no memory. -/
theorem alongW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Kernels_along_0a7fbf93.offset) Along.Pre Along.Wt Along.Post :=
  Along.specW (X86.Code.F.Kernels_along_0a7fbf93.placed h)

end

end X86.Pilot.ProgramW
