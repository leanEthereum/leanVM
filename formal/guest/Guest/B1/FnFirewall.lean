import Guest.B1.Bits.GPowerP
import Guest.B1.Bits.MeaningP
import Guest.B1.Bits.QueryWindowsAll
import Guest.B1.Fs.Message
import Guest.B1.Whir.DataAll
import Guest.B1.Whir.HelperAll
import Guest.B1.Whir.HelperTables
import Guest.B1.Whir.Round
import Guest.B1.Whir.RoundComplete
import Guest.B1.Whir.Loops
import Guest.B1.Whir.SqLoop
import Guest.B1.Whir.ResLoop
import Guest.B1.Whir.LpSound
import Guest.B1.Whir.LqSound
import Guest.B1.Whir.LrSound
import Guest.B1.Sig.Bytes
import Guest.B1.Sig.Codeword
import Guest.B1.Sig.CodewordComplete
import Guest.B1.Sig.CompleteBasic
import Guest.B1.Sig.CompleteKit
import Guest.B1.Sig.CwComplete
import Guest.B1.Sig.CwKeep
import Guest.B1.Sig.Decide
import Guest.B1.Sig.Digest80
import Guest.B1.Sig.Frame
import Guest.B1.Sig.FwdComplete
import Guest.B1.Sig.InterfaceP
import Guest.B1.Sig.KMsgComplete
import Guest.B1.Sig.KeccakMsg
import Guest.B1.Sig.Merkle
import Guest.B1.Sig.MerkleComplete
import Guest.B1.Sig.SeqComplete
import Guest.B1.Sig.Shapes
import Guest.B1.Sig.Shifts
import Guest.B1.Sig.SpWotsCompleteStmt
import Guest.B1.Sig.SpWotsGroups
import Guest.B1.Sig.SpWotsLayout
import Guest.B1.Sig.SpWotsLinks
import Guest.B1.Sig.SpWotsLinks0
import Guest.B1.Sig.SpWotsLinks1
import Guest.B1.Sig.SpWotsLinks2
import Guest.B1.Sig.SpWotsLinks3
import Guest.B1.Sig.SpWotsLinks4
import Guest.B1.Sig.SpWotsLinks5
import Guest.B1.Sig.SpWotsLinksAll
import Guest.B1.Sig.SpWotsRef
import Guest.B1.Sig.SpWotsSound
import Guest.B1.Sig.SpWotsT
import Guest.B1.Sig.SphincsAdrs
import Guest.B1.Sig.SphincsBottomComplete
import Guest.B1.Sig.SphincsBridge
import Guest.B1.Sig.SphincsBridgeCells
import Guest.B1.Sig.SphincsBytes
import Guest.B1.Sig.SphincsBytesComplete
import Guest.B1.Sig.SphincsComplete
import Guest.B1.Sig.SphincsCompleteBlocks
import Guest.B1.Sig.SphincsCompleteConv
import Guest.B1.Sig.SphincsCompleteHolds
import Guest.B1.Sig.SphincsCompleteSpec
import Guest.B1.Sig.SphincsData
import Guest.B1.Sig.SphincsDigestComplete
import Guest.B1.Sig.SphincsDigestT
import Guest.B1.Sig.SphincsFields
import Guest.B1.Sig.SphincsFieldsComplete
import Guest.B1.Sig.SphincsForsComplete
import Guest.B1.Sig.SphincsForsT
import Guest.B1.Sig.SphincsGlue
import Guest.B1.Sig.SphincsHash
import Guest.B1.Sig.SphincsHtComplete
import Guest.B1.Sig.SphincsLayersComplete
import Guest.B1.Sig.SphincsLoads
import Guest.B1.Sig.SphincsPathComplete
import Guest.B1.Sig.SphincsSig
import Guest.B1.Sig.SphincsSound
import Guest.B1.Sig.SphincsSoundAddrs
import Guest.B1.Sig.SphincsSoundBlocks
import Guest.B1.Sig.SphincsSoundDigest
import Guest.B1.Sig.SphincsSoundFors
import Guest.B1.Sig.SphincsSoundHt
import Guest.B1.Sig.SphincsSoundKey
import Guest.B1.Sig.SphincsSoundLayer
import Guest.B1.Sig.SphincsSoundPath
import Guest.B1.Sig.SphincsSoundWots
import Guest.B1.Sig.SphincsStagesComplete
import Guest.B1.Sig.SphincsT
import Guest.B1.Sig.SphincsTopComplete
import Guest.B1.Sig.WotsArm
import Guest.B1.Sig.WotsComplete
import Guest.B1.Sig.WotsCongr
import Guest.B1.Sig.WotsGroup
import Guest.B1.Sig.WotsGroupComplete
import Guest.B1.Sig.WotsSound
import Guest.B1.Sig.WotsT
import Guest.B1.Sig.XmssBound
import Guest.B1.Sig.XmssCore
import Guest.B1.Sig.XmssGroups
import Guest.B1.Sig.XmssLayer
import Guest.B1.Sig.XmssScheme
import Guest.B1.Sig.XmssSegArms
import Guest.B1.Sig.XmssSegCodeC
import Guest.B1.Sig.XmssSegComplete
import Guest.B1.Sig.XmssSegCoreC
import Guest.B1.Sig.XmssSegCwC
import Guest.B1.Sig.XmssSegData
import Guest.B1.Sig.XmssSegDigestC
import Guest.B1.Sig.XmssSegEnds
import Guest.B1.Sig.XmssSegLayerC
import Guest.B1.Sig.XmssSegPath
import Guest.B1.Sig.XmssSegPathC
import Guest.B1.Sig.XmssSegSound
import Guest.B1.Sig.XmssSegStepC
import Guest.B1.Sig.XmssSegT
import Guest.B1.Sig.XmssSegWinSpec
import Guest.B1.Sig.XmssStep
import Guest.B1.Sig.XmssT
import Guest.B1.Sig.XmssWindows

import Guest.B1.Merkle.CapLinks
import Guest.B1.Merkle.CapMaps
import Guest.B1.Merkle.CapRef
import Guest.B1.Merkle.Climb
import Guest.B1.Merkle.Meaning
import Guest.B1.Opening.FoldAlg
import Guest.B1.Opening.Interface
import Guest.B1.Opening.Meaning
import Guest.B1.Opening.NovelEval
import Guest.B1.Opening.NovelSum
import Guest.B1.Opening.QueriesCap
import Guest.B1.Opening.QueriesComplete1
import Guest.B1.Opening.QueriesComplete2
import Guest.B1.Opening.QueriesFlat
import Guest.B1.Opening.QueriesFlatC
import Guest.B1.Opening.QueriesHonest
import Guest.B1.Opening.QueriesLeaf
import Guest.B1.Opening.QueriesMain
import Guest.B1.Opening.QueriesMainW
import Guest.B1.Opening.QueriesPath
import Guest.B1.Opening.QueriesPlaced1
import Guest.B1.Opening.QueriesRow
import Guest.B1.Opening.QueriesSound
import Guest.B1.Opening.QueriesT
import Guest.B1.Opening.QueriesW
import Guest.B1.Opening.QueriesWalk
import Guest.B1.Opening.Residual
import Guest.B1.Opening.WalkDefs
import Guest.B1.Opening.WalkMatch
import Guest.B1.Opening.WalkPath
import Guest.B1.Opening.Witness
import Guest.B1.Sumcheck.MeaningP
import Guest.B1.Sumcheck.Run
import Guest.B1.Fs.TailRoundP
import Guest.B1.Fs.Templates
import Guest.B1.Whir.Bases
import Guest.B1.Whir.CAtoms
import Guest.B1.Whir.CBlk
import Guest.B1.Whir.CCaps
import Guest.B1.Whir.CDisp
import Guest.B1.Whir.CFinB
import Guest.B1.Whir.CFinEval
import Guest.B1.Whir.CFinO
import Guest.B1.Whir.CFinPt
import Guest.B1.Whir.CFinR
import Guest.B1.Whir.CFinRs
import Guest.B1.Whir.CHead
import Guest.B1.Whir.CInv
import Guest.B1.Whir.CInvLadder
import Guest.B1.Whir.CInvLast
import Guest.B1.Whir.CInvLevel
import Guest.B1.Whir.CInvRound
import Guest.B1.Whir.CLevel
import Guest.B1.Whir.CLoop
import Guest.B1.Whir.CLvB
import Guest.B1.Whir.CLvCommit
import Guest.B1.Whir.CLvLam
import Guest.B1.Whir.CLvMsg
import Guest.B1.Whir.CRounds
import Guest.B1.Whir.CRoundsA
import Guest.B1.Whir.CSqLoop
import Guest.B1.Whir.CTail
import Guest.B1.Whir.CVal
import Guest.B1.Whir.Commit
import Guest.B1.Whir.CompleteIface
import Guest.B1.Whir.Config
import Guest.B1.Whir.FinishSplit
import Guest.B1.Whir.Flat
import Guest.B1.Whir.Flatness
import Guest.B1.Whir.Folds
import Guest.B1.Whir.HelperT
import Guest.B1.Whir.HsScale
import Guest.B1.Whir.Interface
import Guest.B1.Whir.InterfaceW
import Guest.B1.Whir.Lam
import Guest.B1.Whir.LastRun
import Guest.B1.Whir.LevelB
import Guest.B1.Whir.LevelRun
import Guest.B1.Whir.LevelSpec
import Guest.B1.Whir.MatPlan
import Guest.B1.Common.Spec
import Guest.B1.Whir.OodW
import Guest.B1.Whir.OqKey
import Guest.B1.Whir.Point
import Guest.B1.Whir.QOpen
import Guest.B1.Whir.RateCfg
import Guest.B1.Whir.RateFree
import Guest.B1.Whir.ResQuery
import Guest.B1.Whir.Residuals
import Guest.B1.Whir.Run
import Guest.B1.Whir.Split
import Guest.B1.Whir.Squeezes
import Guest.B1.Whir.TableKeys
import Guest.B1.Whir.TableKeysLp
import Guest.B1.Whir.TableKeysLq
import Guest.B1.Whir.TableKeysLr
import Guest.B1.Whir.TailRun
import Guest.B1.Whir.Template
import Guest.B1.Whir.Vanish
import Guest.B1.Whir.VanishCert
import Guest.B1.Whir.Witness

import Guest.B1.Opening.QueriesBody0
import Guest.B1.Opening.QueriesBody1
import Guest.B1.Opening.QueriesBody2
import Guest.B1.Opening.QueriesBody3
import Guest.B1.Bits.QueryWindowsBody0
import Guest.B1.Bits.QueryWindowsBody1

import Guest.B1.Eq.EqTree
import Guest.B1.Eq.MeaningP
import Guest.B1.Tables.Base
import Guest.B1.Tables.Basic
import Guest.B1.Tables.CoordPadding
import Guest.B1.Tables.GroupCert
import Guest.B1.Tables.InterfaceP
import Guest.B1.Tables.RunF
import Guest.B1.Tables.Squares
import Guest.B1.Tables.VtC.Agree
import Guest.B1.Tables.VtC.BStack
import Guest.B1.Selectors.IndexMle
import Guest.B1.Selectors.InterfaceP
import Guest.B1.Selectors.LayoutBasic
import Guest.B1.Gkr.EvalC
import Guest.B1.Gkr.Fs
import Guest.B1.Gkr.InterfaceP
import Guest.B1.Gkr.Round
import Guest.B1.Gkr.Spec
import Guest.B1.Gkr.SpecInv
import Guest.B1.KeccakGkr.Algebra
import Guest.B1.KeccakGkr.EqFrame
import Guest.B1.KeccakGkr.EqTreeC
import Guest.B1.KeccakGkr.FoldMath
import Guest.B1.KeccakGkr.FsComplete
import Guest.B1.KeccakGkr.InterfaceP
import Guest.B1.KeccakGkr.KFormMath
import Guest.B1.KeccakGkr.LayerCBlock
import Guest.B1.KeccakGkr.LayerRmfe
import Guest.B1.KeccakGkr.LayerSpec
import Guest.B1.KeccakGkr.Lib
import Guest.B1.KeccakGkr.Mask
import Guest.B1.KeccakGkr.ShiftMath
import Guest.B1.KeccakGkr.VkSpec
import Guest.B1.Da.DualMath
import Guest.B1.Main.FramesP
import Guest.B1.Main.IterK
import Guest.B1.Main.Plan
import Guest.B1.Terminal.Blocks
import Guest.B1.Terminal.Claims
import Guest.B1.Terminal.EqMath
import Guest.B1.Terminal.InterfaceP
import Guest.B1.Terminal.Layout
import Guest.B1.Terminal.Sum
import Guest.B1.Terminal.Template
import Guest.B1.Terminal.Weights
import Guest.B1.Placement.Common
import Guest.B1.Placement.CompleteBase
import Guest.B1.Placement.InterfaceP
import Guest.B1.Placement.Kappas
import Guest.B1.Ring.TargetMath
import Guest.B1.Fwd.Canon
import Guest.B1.Fwd.Eval
import Guest.B1.Fwd.FlatIte
import Guest.B1.Fwd.NotStored
import Guest.B1.VerifySub.RunId
import Guest.B1.VerifySub.Sizes
import Guest.B1.Common.Atoms
import Guest.B1.Common.HashPair
import Guest.B1.Common.Basic
import Guest.B1.Common.Loops
import Guest.B1.Common.MemSize
import Guest.B1.Common.Phase
import Guest.B1.Common.Run
import Guest.B1.Common.Sponge
import Guest.B1.Bits.Templates
import Guest.Ref.Elab
import Guest.Ref.Keccak
import Guest.Ref.Link
import Guest.Ref.Verified

/-! **B1's per-function proofs read their own function's core module alone.** A proof stated for
every program that finds its function (`Finds`, `CoreFind.lean`), or a check of one function's
body, imports the core module holding that function (its pack, `Guest/Pack/P<k>/Core.lean`, or its
own, `Guest/Pack/<key>/Core*.lean`) and no other core IR: not the glue (`Data.Core`, `CoreData`,
`Data.Names`, `CoreIds`), not another pack (the names, `Data.NameStrings`, are allowed). So an
edit of one function rebuilds the proofs of its pack and the glue, not the others' proofs. This
module fails to build if a listed module's imports reach other core IR. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let idx : Std.HashMap Name Nat := (names.zipIdx.toList).foldl (fun m (n, i) => m.insert n i) {}
  -- each family's modules (by prefix, or numbered: `pre` followed by digits), the functions whose
  -- core modules they may read (`none`: generated data over core packs, any),
  -- and the family's glue modules, which state its proofs at `coreProgram`
  let W := `Guest.B1.Whir
  let Q := `Guest.B1.Bits
  -- single modules (not their numbered siblings), and the functions whose core modules each may read
  let single : List (Name × List Name) := [
    (`Guest.B1.Merkle.CapRef, []),
    (`Guest.B1.Merkle.CapMaps, [`verify_merkle_cap__L2, `verify_merkle_cap__L3, `verify_merkle_cap__L4, `verify_merkle_cap__L5, `verify_merkle_cap__L6, `verify_merkle_cap__L7, `verify_merkle_cap__L8]),
    (`Guest.B1.Merkle.CapLinks, [`verify_merkle_cap__L2, `verify_merkle_cap__L3, `verify_merkle_cap__L4, `verify_merkle_cap__L5, `verify_merkle_cap__L6, `verify_merkle_cap__L7, `verify_merkle_cap__L8]),
    (`Guest.B1.Merkle.Climb, []),
    (`Guest.B1.Merkle.Meaning, []),
    (`Guest.B1.Opening.FoldAlg, []),
    (`Guest.B1.Opening.Interface, []),
    (`Guest.B1.Opening.Meaning, []),
    (`Guest.B1.Opening.NovelEval, []),
    (`Guest.B1.Opening.NovelSum, []),
    (`Guest.B1.Opening.QueriesCap, []),
    (`Guest.B1.Opening.QueriesComplete1, []),
    (`Guest.B1.Opening.QueriesComplete2, []),
    (`Guest.B1.Opening.QueriesFlat, []),
    (`Guest.B1.Opening.QueriesFlatC, []),
    (`Guest.B1.Opening.QueriesHonest, []),
    (`Guest.B1.Opening.QueriesLeaf, []),
    (`Guest.B1.Opening.QueriesMain, []),
    (`Guest.B1.Opening.QueriesMainW, []),
    (`Guest.B1.Opening.QueriesPath, []),
    (`Guest.B1.Opening.QueriesPlaced1, []),
    (`Guest.B1.Opening.QueriesRow, []),
    (`Guest.B1.Opening.QueriesSound, []),
    (`Guest.B1.Opening.QueriesT, []),
    (`Guest.B1.Opening.QueriesW, []),
    (`Guest.B1.Opening.QueriesWalk, []),
    (`Guest.B1.Opening.Residual, []),
    (`Guest.B1.Opening.WalkDefs, []),
    (`Guest.B1.Opening.WalkMatch, []),
    (`Guest.B1.Opening.WalkPath, []),
    (`Guest.B1.Opening.Witness, []),
    (`Guest.B1.Sumcheck.MeaningP, []),
    (`Guest.B1.Sumcheck.Run, []),
    (`Guest.B1.Fs.TailRoundP, [`opening_tail_round]),
    (`Guest.B1.Fs.Templates, []),
    (`Guest.B1.Whir.Bases, []),
    (`Guest.B1.Whir.CAtoms, []),
    (`Guest.B1.Whir.CBlk, []),
    (`Guest.B1.Whir.CCaps, []),
    (`Guest.B1.Whir.CDisp, []),
    (`Guest.B1.Whir.CFinB, []),
    (`Guest.B1.Whir.CFinEval, []),
    (`Guest.B1.Whir.CFinO, []),
    (`Guest.B1.Whir.CFinPt, []),
    (`Guest.B1.Whir.CFinR, []),
    (`Guest.B1.Whir.CFinRs, []),
    (`Guest.B1.Whir.CHead, []),
    (`Guest.B1.Whir.CInv, []),
    (`Guest.B1.Whir.CInvLadder, []),
    (`Guest.B1.Whir.CInvLast, [`opening_tail_round]),
    (`Guest.B1.Whir.CInvLevel, []),
    (`Guest.B1.Whir.CInvRound, []),
    (`Guest.B1.Whir.CLevel, []),
    (`Guest.B1.Whir.CLoop, []),
    (`Guest.B1.Whir.CLvB, []),
    (`Guest.B1.Whir.CLvCommit, []),
    (`Guest.B1.Whir.CLvLam, []),
    (`Guest.B1.Whir.CLvMsg, []),
    (`Guest.B1.Whir.CRounds, []),
    (`Guest.B1.Whir.CRoundsA, []),
    (`Guest.B1.Whir.CSqLoop, []),
    (`Guest.B1.Whir.CTail, [`opening_tail_round]),
    (`Guest.B1.Whir.CVal, []),
    (`Guest.B1.Whir.Commit, []),
    (`Guest.B1.Whir.CompleteIface, []),
    (`Guest.B1.Whir.Config, []),
    (`Guest.B1.Whir.FinishSplit, []),
    (`Guest.B1.Whir.Flat, []),
    (`Guest.B1.Whir.Flatness, []),
    (`Guest.B1.Whir.Folds, []),
    (`Guest.B1.Whir.HelperT, []),
    (`Guest.B1.Whir.HsScale, []),
    (`Guest.B1.Whir.Interface, []),
    (`Guest.B1.Whir.InterfaceW, []),
    (`Guest.B1.Whir.Lam, []),
    (`Guest.B1.Whir.LastRun, [`opening_tail_round]),
    (`Guest.B1.Whir.LevelB, []),
    (`Guest.B1.Whir.LevelRun, []),
    (`Guest.B1.Whir.LevelSpec, []),
    (`Guest.B1.Whir.MatPlan, []),
    (`Guest.B1.Common.Spec, []),
    (`Guest.B1.Whir.OodW, []),
    (`Guest.B1.Whir.OqKey, []),
    (`Guest.B1.Whir.Point, []),
    (`Guest.B1.Whir.QOpen, []),
    (`Guest.B1.Whir.RateCfg, []),
    (`Guest.B1.Whir.RateFree, []),
    (`Guest.B1.Whir.ResQuery, []),
    (`Guest.B1.Whir.Residuals, []),
    (`Guest.B1.Whir.Run, []),
    (`Guest.B1.Whir.Split, []),
    (`Guest.B1.Whir.Squeezes, []),
    (`Guest.B1.Whir.TableKeys, []),
    (`Guest.B1.Whir.TableKeysLp, []),
    (`Guest.B1.Whir.TableKeysLq, []),
    (`Guest.B1.Whir.TableKeysLr, []),
    (`Guest.B1.Whir.TailRun, [`opening_tail_round]),
    (`Guest.B1.Whir.Template, []),
    (`Guest.B1.Whir.Vanish, []),
    (`Guest.B1.Whir.VanishCert, []),
    (`Guest.B1.Whir.Witness, []),
    (`Guest.B1.Eq.EqTree, []),
    (`Guest.B1.Eq.MeaningP, []),
    (`Guest.B1.Tables.Base, []),
    (`Guest.B1.Tables.Basic, []),
    (`Guest.B1.Tables.CoordPadding, []),
    (`Guest.B1.Tables.GroupCert, []),
    (`Guest.B1.Tables.InterfaceP, []),
    (`Guest.B1.Tables.RunF, []),
    (`Guest.B1.Tables.Squares, []),
    (`Guest.B1.Tables.VtC.Agree, []),
    (`Guest.B1.Tables.VtC.BStack, []),
    (`Guest.B1.Selectors.IndexMle, []),
    (`Guest.B1.Selectors.InterfaceP, []),
    (`Guest.B1.Selectors.LayoutBasic, []),
    (`Guest.B1.Gkr.EvalC, []),
    (`Guest.B1.Gkr.Fs, []),
    (`Guest.B1.Gkr.InterfaceP, []),
    (`Guest.B1.Gkr.Round, []),
    (`Guest.B1.Gkr.Spec, []),
    (`Guest.B1.Gkr.SpecInv, []),
    (`Guest.B1.KeccakGkr.Algebra, []),
    (`Guest.B1.KeccakGkr.EqFrame, []),
    (`Guest.B1.KeccakGkr.EqTreeC, []),
    (`Guest.B1.KeccakGkr.FoldMath, []),
    (`Guest.B1.KeccakGkr.FsComplete, []),
    (`Guest.B1.KeccakGkr.InterfaceP, []),
    (`Guest.B1.KeccakGkr.KFormMath, []),
    (`Guest.B1.KeccakGkr.LayerCBlock, []),
    (`Guest.B1.KeccakGkr.LayerRmfe, []),
    (`Guest.B1.KeccakGkr.LayerSpec, []),
    (`Guest.B1.KeccakGkr.Lib, []),
    (`Guest.B1.KeccakGkr.Mask, []),
    (`Guest.B1.KeccakGkr.ShiftMath, []),
    (`Guest.B1.KeccakGkr.VkSpec, []),
    (`Guest.B1.Da.DualMath, []),
    (`Guest.B1.Main.FramesP, []),
    (`Guest.B1.Main.IterK, []),
    (`Guest.B1.Main.Plan, []),
    (`Guest.B1.Terminal.Blocks, []),
    (`Guest.B1.Terminal.Claims, []),
    (`Guest.B1.Terminal.EqMath, []),
    (`Guest.B1.Terminal.InterfaceP, []),
    (`Guest.B1.Terminal.Layout, []),
    (`Guest.B1.Terminal.Sum, []),
    (`Guest.B1.Terminal.Template, []),
    (`Guest.B1.Terminal.Weights, []),
    (`Guest.B1.Placement.Common, []),
    (`Guest.B1.Placement.CompleteBase, []),
    (`Guest.B1.Placement.InterfaceP, []),
    (`Guest.B1.Placement.Kappas, []),
    (`Guest.B1.Ring.TargetMath, []),
    (`Guest.B1.Fwd.Canon, []),
    (`Guest.B1.Fwd.Eval, []),
    (`Guest.B1.Fwd.FlatIte, []),
    (`Guest.B1.Fwd.NotStored, []),
    (`Guest.B1.VerifySub.RunId, []),
    (`Guest.B1.VerifySub.Sizes, []),
    (`Guest.B1.Common.Atoms, []),
    (`Guest.B1.Common.HashPair, []),
    (`Guest.B1.Common.Basic, []),
    (`Guest.B1.Common.Loops, []),
    (`Guest.B1.Common.MemSize, []),
    (`Guest.B1.Common.Phase, []),
    (`Guest.B1.Common.Run, []),
    (`Guest.B1.Common.Sponge, []),
    (`Guest.B1.Bits.Templates, []),
    (`Guest.Ref.Lang, []),
    (`Guest.Ref.Elab, []),
    (`Guest.Ref.Keccak, []),
    (`Guest.Ref.Link, []),
    (`Guest.Ref.Verified, [])]
  let families : List (Name × Option (List Name) × List Name) := [
    (Q ++ `GPowerP, some [`g_power_of_word], []),
    (Q ++ `MeaningP, some [], []),
    (Q ++ `QueryWindowsT, some [], []), (Q ++ `QueryWindowsLib, some [], []),
    (Q ++ `QueryWindows, some [], []), (Q ++ `QueryWindowsHonest, some [], []),
    (Q ++ `QueryWindowsComplete, some [], []),
    (`Guest.B1.Fs.Message, some [], []),
    (`Guest.B1.Sig, some [`main_loop2, `sp_wots, `verify_sig_lean_sphincs],
      [`Guest.B1.Sig.Interface]),
    (W ++ `DataSpecP, some [], []), (W ++ `Data, none, []), (W ++ `HelperData, none, []),
    (`Guest.B1.Opening.QueriesBody, none, []),
    (Q ++ `QueryWindowsBody, none, []),
    (W ++ `HelperTables, some [], []),
    (W ++ `Round, some [], []), (W ++ `RoundSound, some [], []),
    (W ++ `RoundComplete, some [], []),
    (W ++ `Loops, some [], []), (W ++ `SqLoop, some [], []), (W ++ `ResLoop, some [], []),
    (W ++ `LpSound, some [], []), (W ++ `LqSound, some [], []), (W ++ `LrSound, some [], [])] ++
    single.map fun (m, ks) ↦ (m, some ks, [])
  let singles : NameSet := single.foldl (fun s (m, _) ↦ s.insert m) {}
  let numbered (pre m : Name) : Bool := match pre, m with
    | .str p s, .str q r => p == q && s.isPrefixOf r && r.length > s.length &&
        (r.toList.drop s.length).all Char.isDigit
    | _, _ => false
  let glue := [`Guest.Data.Core, `Guest.Data.Names, `Guest.CoreData,
    `Guest.CoreIds]
  -- a core module, and the one that holds function `k`
  let isCore (d : Name) : Bool := (`Guest.Pack).isPrefixOf d && match d with
    | .str _ s => s.startsWith "Core"
    | _ => false
  let home (k : Name) : Option Name :=
    (env.getModuleIdxFor? (`LeanVM.Guest.Fn ++ k ++ `core)).map (names[·.toNat]!)
  -- the glue and core modules, numbered, and each module's imports among them, directly or not, as a bit set:
  -- one pass over the import graph, each module after its imports
  let rels : Array Name := names.filter fun d ↦ glue.any (·.isPrefixOf d) || isCore d
  let relIdx : Std.HashMap Name Nat := (rels.zipIdx.toList).foldl (fun m (n, i) => m.insert n i) {}
  let reach : Std.HashMap Nat Nat := Id.run do
    let mut memo : Std.HashMap Nat Nat := {}
    for start in [0:names.size] do
      let mut stack : Array (Nat × Bool) := #[(start, false)]
      while !stack.isEmpty do
        let (x, ready) := stack.back!
        stack := stack.pop
        if memo.contains x then continue
        let ims := data[x]!.imports.filterMap fun i ↦ idx.get? i.module
        if ready then
          let r := ims.foldl (fun r k ↦ r ||| memo.getD k 0 |||
            ((relIdx.get? names[k]!).map (2 ^ ·)).getD 0) 0
          memo := memo.insert x r
        else
          stack := stack.push (x, true)
          for k in ims do
            unless memo.contains k do stack := stack.push (k, false)
    return memo
  for (pre, keys, exempt) in families do
    let isSingle := singles.contains pre
    for m in names do
      unless (pre.isPrefixOf m || (!isSingle && numbered pre m)) && !exempt.contains m do continue
      let r := reach.getD (idx.getD m 0) 0
      let bad := ((List.range rels.size).filter r.testBit).map (rels[·]!) |>.filter fun d ↦ glue.any (·.isPrefixOf d) ||
        (isCore d && !(keys.map fun ks ↦ ks.any fun k ↦
          (`Guest.Pack ++ k).isPrefixOf d || home k == some d).getD true)
      unless bad.isEmpty do
        throwError m!"{m} imports {bad}: a per-function proof reads its own functions' core modules \
          only (see `Guest/B1/FnFirewall.lean`)"
