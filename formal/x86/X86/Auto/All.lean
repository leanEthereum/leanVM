module

-- Every X86/Auto module, so that a name clash between two of them fails the build.
public import X86.Auto.Align
public import X86.Auto.AlignJ
public import X86.Auto.BornHint
public import X86.Auto.BytesOp
public import X86.Auto.BytesOpCuts
public import X86.Auto.BytesOpDefs
public import X86.Auto.BytesOpKit
public import X86.Auto.BytesOpWalks
public import X86.Auto.CallKit
public import X86.Auto.CalleesV
public import X86.Auto.CarveOff
public import X86.Auto.Cases
public import X86.Auto.Cmd
public import X86.Auto.Cuts
public import X86.Auto.DedupBy
public import X86.Auto.DedupByCuts
public import X86.Auto.DedupByDefs
public import X86.Auto.DedupByEntry
public import X86.Auto.DedupByInv
public import X86.Auto.DedupByP1
public import X86.Auto.DedupByP1b
public import X86.Auto.DedupByP2
public import X86.Auto.DedupByP2b
public import X86.Auto.DedupByP2c
public import X86.Auto.DedupByWalks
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
public import X86.Auto.ETSV
public import X86.Auto.ETSWalks
public import X86.Auto.ETSZ
public import X86.Auto.ETWDefs
public import X86.Auto.ETWV
public import X86.Auto.ETab
public import X86.Auto.ETabCuts
public import X86.Auto.ETabDefs
public import X86.Auto.ETabEntry
public import X86.Auto.ETabFree
public import X86.Auto.ETabInv
public import X86.Auto.ETabMC
public import X86.Auto.ETabRec
public import X86.Auto.ETabRules
public import X86.Auto.ETabVDefs
public import X86.Auto.ETabWalks
public import X86.Auto.Edge
public import X86.Auto.EvArith
public import X86.Auto.FI3
public import X86.Auto.FI3Cuts
public import X86.Auto.FI3Edges
public import X86.Auto.FInv
public import X86.Auto.FInvCuts
public import X86.Auto.FInvDefs
public import X86.Auto.FInvWalks
public import X86.Auto.FRCuts
public import X86.Auto.FRFam
public import X86.Auto.FRFam2
public import X86.Auto.FRFam3
public import X86.Auto.FRPw
public import X86.Auto.FRPwLoc
public import X86.Auto.FRTask
public import X86.Auto.FRTask2
public import X86.Auto.FRTask3
public import X86.Auto.FRTask4
public import X86.Auto.FRTask5
public import X86.Auto.FRVals
public import X86.Auto.FRWalks
public import X86.Auto.FindFirst
public import X86.Auto.FindFirstCall
public import X86.Auto.FindFirstCuts
public import X86.Auto.FindFirstDefs
public import X86.Auto.FindFirstInv
public import X86.Auto.FindFirstStep
public import X86.Auto.FindFirstWalks
public import X86.Auto.FirstNonceV
public import X86.Auto.Flags
public import X86.Auto.Frame
public import X86.Auto.GPow
public import X86.Auto.GPowCuts
public import X86.Auto.GPowV
public import X86.Auto.GPowVCuts
public import X86.Auto.GPowVarCode
public import X86.Auto.GrZ
public import X86.Auto.GrZWalks
public import X86.Auto.GrindFrom
public import X86.Auto.GrindFromCuts
public import X86.Auto.GrindFromDefs
public import X86.Auto.GrindFromHi
public import X86.Auto.GrindFromInv
public import X86.Auto.GrindFromLo
public import X86.Auto.GrindFromSearch
public import X86.Auto.GrindFromSetup
public import X86.Auto.GrindFromTail
public import X86.Auto.GrindFromVals
public import X86.Auto.GrindFromWalks
public import X86.Auto.HintCases
public import X86.Auto.HintDefs
public import X86.Auto.HintEntry
public import X86.Auto.HintFld
public import X86.Auto.HintLeaf
public import X86.Auto.HintSem
public import X86.Auto.HintSpec
public import X86.Auto.HintSym
public import X86.Auto.HintsPackedV
public import X86.Auto.HintsPushV
public import X86.Auto.HintsV
public import X86.Auto.HintsVEff
public import X86.Auto.HintsVMov
public import X86.Auto.HintsVTest
public import X86.Auto.Infer
public import X86.Auto.Jump
public import X86.Auto.JumpBytesOp
public import X86.Auto.JumpHintDemo
public import X86.Auto.KOf
public import X86.Auto.KOfWalks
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
public import X86.Auto.LinkCall
public import X86.Auto.LinkCallK
public import X86.Auto.LinkCuts
public import X86.Auto.LinkDefs
public import X86.Auto.LinkEff
public import X86.Auto.LinkHeapK
public import X86.Auto.LinkInv
public import X86.Auto.LinkProbe
public import X86.Auto.LinkProbeWalks
public import X86.Auto.LinkS0
public import X86.Auto.LinkS0b
public import X86.Auto.LinkS0c
public import X86.Auto.LinkS0d
public import X86.Auto.LinkS0e
public import X86.Auto.LinkTCuts
public import X86.Auto.LinkTWalks
public import X86.Auto.MCBuildLeaves
public import X86.Auto.MCBuildLeavesCuts
public import X86.Auto.MCCells
public import X86.Auto.MCCellsCuts
public import X86.Auto.MCClaimBlocks
public import X86.Auto.MCClaimBlocksCuts
public import X86.Auto.MCCombineRows
public import X86.Auto.MCCombineRowsCuts
public import X86.Auto.MCDense
public import X86.Auto.MCDenseCuts
public import X86.Auto.MCDotRows
public import X86.Auto.MCDotRowsCuts
public import X86.Auto.MCEqSums
public import X86.Auto.MCEqSumsCuts
public import X86.Auto.MCEqSumsT
public import X86.Auto.MCEqSumsTCuts
public import X86.Auto.MCExpand
public import X86.Auto.MCExpandCuts
public import X86.Auto.MCFilled
public import X86.Auto.MCFilled16b
public import X86.Auto.MCFilled16bCuts
public import X86.Auto.MCFilled32
public import X86.Auto.MCFilled32Cuts
public import X86.Auto.MCFilledCuts
public import X86.Auto.MCFindFirst
public import X86.Auto.MCFindFirstCuts
public import X86.Auto.MCFindFirstP
public import X86.Auto.MCFindFirstT
public import X86.Auto.MCFindFirstTCuts
public import X86.Auto.MCFoldLanes
public import X86.Auto.MCFoldLanesCuts
public import X86.Auto.MCGPow
public import X86.Auto.MCGPowCuts
public import X86.Auto.MCGPowT
public import X86.Auto.MCGPowTCuts
public import X86.Auto.MCInduceBasis
public import X86.Auto.MCInduceBasisCuts
public import X86.Auto.MCLayerPass
public import X86.Auto.MCLayerPassCuts
public import X86.Auto.MCMessage
public import X86.Auto.MCMessageCuts
public import X86.Auto.MCProducts
public import X86.Auto.MCProductsCuts
public import X86.Auto.MCSkipSums
public import X86.Auto.MCSkipSumsCuts
public import X86.Auto.MCTranspose
public import X86.Auto.MCTransposeCuts
public import X86.Auto.MCWritten
public import X86.Auto.MCWrittenCuts
public import X86.Auto.MlFAlloc
public import X86.Auto.MlFCuts
public import X86.Auto.MlFDefs
public import X86.Auto.MlFDiv
public import X86.Auto.MlFEntry
public import X86.Auto.MlFInv
public import X86.Auto.MlFMacros
public import X86.Auto.MlFWalks
public import X86.Auto.MlFWalks2
public import X86.Auto.Outer
public import X86.Auto.PE
public import X86.Auto.PECuts
public import X86.Auto.PEDefs
public import X86.Auto.PEWalks
public import X86.Auto.PVDefs
public import X86.Auto.PfFCalls
public import X86.Auto.PfFCuts
public import X86.Auto.PfFDefs
public import X86.Auto.PfFEntry
public import X86.Auto.PfFInv
public import X86.Auto.Pfx
public import X86.Auto.PfxCuts
public import X86.Auto.PfxDefs
public import X86.Auto.PfxFacts
public import X86.Auto.PfxInv
public import X86.Auto.PfxLeaf
public import X86.Auto.PfxLeaf2
public import X86.Auto.PfxMem
public import X86.Auto.PfxStep
public import X86.Auto.PfxTail
public import X86.Auto.PfxWalks
public import X86.Auto.Pool
public import X86.Auto.PoolFam
public import X86.Auto.PoolNA
public import X86.Auto.PoolTask
public import X86.Auto.PoolWrap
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
public import X86.Auto.RulesCallW
public import X86.Auto.RulesE
public import X86.Auto.RulesH
public import X86.Auto.RulesHD
public import X86.Auto.StdAlloc
public import X86.Auto.StdCall
public import X86.Auto.StdGrow
public import X86.Auto.StdPush
public import X86.Auto.StdVec
public import X86.Auto.Tac
public import X86.Auto.ThSV
public import X86.Auto.ThV
public import X86.Auto.TransportGrow
public import X86.Auto.TransportHost
public import X86.Auto.TransportRen
public import X86.Auto.TransportReserve
public import X86.Auto.Vc
public import X86.Auto.VcL
public import X86.Auto.View
public import X86.Auto.ViewAt
public import X86.Auto.ViewBytes
public import X86.Auto.ViewBytesPfx
public import X86.Auto.ViewCall
public import X86.Auto.ViewETab
public import X86.Auto.ViewETabFreeV
public import X86.Auto.ViewETabKit
public import X86.Auto.ViewETabMCV
public import X86.Auto.ViewETabRecV
public import X86.Auto.ViewETabV
public import X86.Auto.ViewEntry
public import X86.Auto.ViewFn
public import X86.Auto.ViewFree
public import X86.Auto.ViewInv
public import X86.Auto.ViewKOf
public import X86.Auto.ViewLoad
public import X86.Auto.ViewLoop
public import X86.Auto.ViewMatch
public import X86.Auto.ViewMem
public import X86.Auto.ViewPieces
public import X86.Auto.ViewSlice
public import X86.Auto.ViewSpec
public import X86.Auto.ViewVec
public import X86.Auto.WPCuts
public import X86.Auto.WPDefs
public import X86.Auto.WPProbe
public import X86.Auto.WrArith
public import X86.Auto.WrCuts
public import X86.Auto.WrCuts824
public import X86.Auto.WrCutsP
public import X86.Auto.WrCutsP824
public import X86.Auto.WrDefs
public import X86.Auto.WrInfer
public import X86.Auto.WrRules
public import X86.Auto.WrWalks
public import X86.Auto.WrWalks824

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
