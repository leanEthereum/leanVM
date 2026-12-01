module

-- Every X86/Auto module, so that a name clash between two of them fails the build.
public import X86.Auto.Align
public import X86.Auto.BytesOp
public import X86.Auto.BytesOpCuts
public import X86.Auto.BytesOpDefs
public import X86.Auto.BytesOpKit
public import X86.Auto.BytesOpWalks
public import X86.Auto.CarveOff
public import X86.Auto.Cases
public import X86.Auto.Cmd
public import X86.Auto.Cuts
public import X86.Auto.ETS
public import X86.Auto.ETSCuts
public import X86.Auto.ETSDefs
public import X86.Auto.ETSEntry
public import X86.Auto.ETSH
public import X86.Auto.ETSInv
public import X86.Auto.ETSKit
public import X86.Auto.ETSL
public import X86.Auto.ETSO
public import X86.Auto.ETSRules
public import X86.Auto.ETSS
public import X86.Auto.ETSWalks
public import X86.Auto.ETSZ
public import X86.Auto.Edge
public import X86.Auto.FI3
public import X86.Auto.FI3Cuts
public import X86.Auto.FI3Edges
public import X86.Auto.FInv
public import X86.Auto.FInvCuts
public import X86.Auto.FInvDefs
public import X86.Auto.FInvWalks
public import X86.Auto.FRCuts
public import X86.Auto.FRWalks
public import X86.Auto.Flags
public import X86.Auto.Frame
public import X86.Auto.GPow
public import X86.Auto.GPowCuts
public import X86.Auto.GPowV
public import X86.Auto.GPowVCuts
public import X86.Auto.GPowVarCode
public import X86.Auto.GrZ
public import X86.Auto.GrZWalks
public import X86.Auto.HintCases
public import X86.Auto.HintDefs
public import X86.Auto.HintEntry
public import X86.Auto.HintFld
public import X86.Auto.HintLeaf
public import X86.Auto.HintSem
public import X86.Auto.HintSpec
public import X86.Auto.HintSym
public import X86.Auto.Infer
public import X86.Auto.Jump
public import X86.Auto.JumpBytesOp
public import X86.Auto.JumpHintDemo
public import X86.Auto.Kit
public import X86.Auto.LMA
public import X86.Auto.LMACuts
public import X86.Auto.LMADefs
public import X86.Auto.LMAEntry
public import X86.Auto.LMALoop
public import X86.Auto.LMAStore
public import X86.Auto.LMAWalks
public import X86.Auto.Leaf
public import X86.Auto.Lin
public import X86.Auto.LinkCuts
public import X86.Auto.LinkDefs
public import X86.Auto.LinkProbe
public import X86.Auto.LinkProbeWalks
public import X86.Auto.MCDense
public import X86.Auto.MCDenseCuts
public import X86.Auto.MCEqSums
public import X86.Auto.MCEqSumsCuts
public import X86.Auto.MCFindFirst
public import X86.Auto.MCFindFirstCuts
public import X86.Auto.MCFindFirstP
public import X86.Auto.MCGPow
public import X86.Auto.MCGPowCuts
public import X86.Auto.MCLayerPass
public import X86.Auto.MCLayerPassCuts
public import X86.Auto.MCMessage
public import X86.Auto.MCMessageCuts
public import X86.Auto.MCProducts
public import X86.Auto.MCProductsCuts
public import X86.Auto.MlFCuts
public import X86.Auto.MlFDefs
public import X86.Auto.MlFWalks
public import X86.Auto.Outer
public import X86.Auto.PE
public import X86.Auto.PECuts
public import X86.Auto.PEDefs
public import X86.Auto.PEWalks
public import X86.Auto.Pool
public import X86.Auto.PoolFam
public import X86.Auto.PoolTask
public import X86.Auto.PoolWrap
public import X86.Auto.PoolNA
public import X86.Auto.RowsCallees
public import X86.Auto.RowsCuts
public import X86.Auto.RowsDefs
public import X86.Auto.RowsEntry
public import X86.Auto.RowsInv
public import X86.Auto.RowsM
public import X86.Auto.RowsMem
public import X86.Auto.RowsSpec
public import X86.Auto.RowsT
public import X86.Auto.RowsWalks
public import X86.Auto.Rules
public import X86.Auto.RulesH
public import X86.Auto.StdAlloc
public import X86.Auto.StdCall
public import X86.Auto.StdGrow
public import X86.Auto.StdPush
public import X86.Auto.StdVec
public import X86.Auto.Tac
public import X86.Auto.TransportGrow
public import X86.Auto.TransportHost
public import X86.Auto.TransportRen
public import X86.Auto.TransportReserve
public import X86.Auto.Vc
public import X86.Auto.WPCuts
public import X86.Auto.WPDefs
public import X86.Auto.WPProbe
public import X86.Auto.View
public import X86.Auto.ViewAt
public import X86.Auto.ViewETab
public import X86.Auto.ViewInv
public import X86.Auto.ViewCall
public import X86.Auto.ViewEntry
public import X86.Auto.ViewKOf
public import X86.Auto.ViewETabKit
public import X86.Auto.ViewETabRecV
public import X86.Auto.ViewETabMCV
public import X86.Auto.ViewETabFreeV
public import X86.Auto.ViewETabV
public import X86.Auto.ViewVec
public import X86.Auto.ViewFree
public import X86.Auto.ViewSpec
public import X86.Auto.ETSV
public import X86.Auto.ETWV
public import X86.Auto.ETabVDefs
public import X86.Auto.ViewMem
public import X86.Auto.ViewMatch
public import X86.Auto.ViewBytes
public import X86.Auto.ViewBytesPfx
public import X86.Auto.ViewLoad
public import X86.Auto.ThV

/-! Words that tactic syntax must not reserve as tokens (`walk_open … stops […]`, `auto_to … pre (…)`): user files
name walks' stop lists and definitions so. -/

example (stops pre : Nat) : stops + pre = pre + stops := Nat.add_comm _ _

namespace X86.Auto

/-- `jumpTo` gives `isa::bytes::op`'s hand-written cases. -/
example : ∀ t, t < 7 → BytesOp.jt t = jumpTo X86.Code.F.Bytes_op_53f63224.code X86.Code.F.Bytes_op_53f63224.jumps
    (indJmpAt X86.Code.F.Bytes_op_53f63224.code) ((List.range 6).map BytesOp.tgtL) t := by
  decide +kernel

example (t : Nat) (h1 : t ≠ 1) (hl : t < 3) : t = 0 ∨ t = 2 := by
  cases_lt h : t < 3
  · exact .inl h
  · exact absurd h h1
  · exact .inr h
  · omega

end X86.Auto

namespace X86.Auto.AllCheck

auto_cuts_from [cA] := [X86.Auto.MCGPow.cA]

/-- `auto_cuts_from` adds the templates it is given. -/
example : X86.Auto.Skel.cutEq cA X86.Auto.MCGPow.cA = true := by decide +kernel

end X86.Auto.AllCheck
