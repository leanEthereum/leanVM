import Aggregation.Guest.B1.Bits.GPowerP
import Aggregation.Guest.B1.Bits.MeaningP
import Aggregation.Guest.B1.Bits.QueryWindowsAll
import Aggregation.Guest.B1.Fs.Message
import Aggregation.Guest.B1.Whir.DataAll
import Aggregation.Guest.B1.Whir.HelperAll
import Aggregation.Guest.B1.Whir.HelperTables
import Aggregation.Guest.B1.Whir.Round
import Aggregation.Guest.B1.Whir.RoundComplete
import Aggregation.Guest.B1.Whir.Loops
import Aggregation.Guest.B1.Whir.SqLoop
import Aggregation.Guest.B1.Whir.ResLoop
import Aggregation.Guest.B1.Whir.LpSound
import Aggregation.Guest.B1.Whir.LqSound
import Aggregation.Guest.B1.Whir.LrSound
import Aggregation.Guest.B1.Sig.Bytes
import Aggregation.Guest.B1.Sig.Codeword
import Aggregation.Guest.B1.Sig.CodewordComplete
import Aggregation.Guest.B1.Sig.CompleteBasic
import Aggregation.Guest.B1.Sig.CompleteKit
import Aggregation.Guest.B1.Sig.CwComplete
import Aggregation.Guest.B1.Sig.CwKeep
import Aggregation.Guest.B1.Sig.Decide
import Aggregation.Guest.B1.Sig.Digest80
import Aggregation.Guest.B1.Sig.Frame
import Aggregation.Guest.B1.Sig.FwdComplete
import Aggregation.Guest.B1.Sig.InterfaceP
import Aggregation.Guest.B1.Sig.KMsgComplete
import Aggregation.Guest.B1.Sig.KeccakMsg
import Aggregation.Guest.B1.Sig.Merkle
import Aggregation.Guest.B1.Sig.MerkleComplete
import Aggregation.Guest.B1.Sig.SeqComplete
import Aggregation.Guest.B1.Sig.Shapes
import Aggregation.Guest.B1.Sig.Shifts
import Aggregation.Guest.B1.Sig.SpWotsCompleteStmt
import Aggregation.Guest.B1.Sig.SpWotsGroups
import Aggregation.Guest.B1.Sig.SpWotsLayout
import Aggregation.Guest.B1.Sig.SpWotsLinks
import Aggregation.Guest.B1.Sig.SpWotsLinks0
import Aggregation.Guest.B1.Sig.SpWotsLinks1
import Aggregation.Guest.B1.Sig.SpWotsLinks2
import Aggregation.Guest.B1.Sig.SpWotsLinks3
import Aggregation.Guest.B1.Sig.SpWotsLinks4
import Aggregation.Guest.B1.Sig.SpWotsLinks5
import Aggregation.Guest.B1.Sig.SpWotsLinksAll
import Aggregation.Guest.B1.Sig.SpWotsRef
import Aggregation.Guest.B1.Sig.SpWotsSound
import Aggregation.Guest.B1.Sig.SpWotsT
import Aggregation.Guest.B1.Sig.SphincsAdrs
import Aggregation.Guest.B1.Sig.SphincsBottomComplete
import Aggregation.Guest.B1.Sig.SphincsBridge
import Aggregation.Guest.B1.Sig.SphincsBridgeCells
import Aggregation.Guest.B1.Sig.SphincsBytes
import Aggregation.Guest.B1.Sig.SphincsBytesComplete
import Aggregation.Guest.B1.Sig.SphincsComplete
import Aggregation.Guest.B1.Sig.SphincsCompleteBlocks
import Aggregation.Guest.B1.Sig.SphincsCompleteConv
import Aggregation.Guest.B1.Sig.SphincsCompleteHolds
import Aggregation.Guest.B1.Sig.SphincsCompleteSpec
import Aggregation.Guest.B1.Sig.SphincsData
import Aggregation.Guest.B1.Sig.SphincsDigestComplete
import Aggregation.Guest.B1.Sig.SphincsDigestT
import Aggregation.Guest.B1.Sig.SphincsFields
import Aggregation.Guest.B1.Sig.SphincsFieldsComplete
import Aggregation.Guest.B1.Sig.SphincsForsComplete
import Aggregation.Guest.B1.Sig.SphincsForsT
import Aggregation.Guest.B1.Sig.SphincsGlue
import Aggregation.Guest.B1.Sig.SphincsHash
import Aggregation.Guest.B1.Sig.SphincsHtComplete
import Aggregation.Guest.B1.Sig.SphincsLayersComplete
import Aggregation.Guest.B1.Sig.SphincsLoads
import Aggregation.Guest.B1.Sig.SphincsPathComplete
import Aggregation.Guest.B1.Sig.SphincsSig
import Aggregation.Guest.B1.Sig.SphincsSound
import Aggregation.Guest.B1.Sig.SphincsSoundAddrs
import Aggregation.Guest.B1.Sig.SphincsSoundBlocks
import Aggregation.Guest.B1.Sig.SphincsSoundDigest
import Aggregation.Guest.B1.Sig.SphincsSoundFors
import Aggregation.Guest.B1.Sig.SphincsSoundHt
import Aggregation.Guest.B1.Sig.SphincsSoundKey
import Aggregation.Guest.B1.Sig.SphincsSoundLayer
import Aggregation.Guest.B1.Sig.SphincsSoundPath
import Aggregation.Guest.B1.Sig.SphincsSoundWots
import Aggregation.Guest.B1.Sig.SphincsStagesComplete
import Aggregation.Guest.B1.Sig.SphincsT
import Aggregation.Guest.B1.Sig.SphincsTopComplete
import Aggregation.Guest.B1.Sig.WotsArm
import Aggregation.Guest.B1.Sig.WotsComplete
import Aggregation.Guest.B1.Sig.WotsCongr
import Aggregation.Guest.B1.Sig.WotsGroup
import Aggregation.Guest.B1.Sig.WotsGroupComplete
import Aggregation.Guest.B1.Sig.WotsSound
import Aggregation.Guest.B1.Sig.WotsT
import Aggregation.Guest.B1.Sig.XmssBound
import Aggregation.Guest.B1.Sig.XmssCore
import Aggregation.Guest.B1.Sig.XmssGroups
import Aggregation.Guest.B1.Sig.XmssLayer
import Aggregation.Guest.B1.Sig.XmssScheme
import Aggregation.Guest.B1.Sig.XmssSegArms
import Aggregation.Guest.B1.Sig.XmssSegCodeC
import Aggregation.Guest.B1.Sig.XmssSegComplete
import Aggregation.Guest.B1.Sig.XmssSegCoreC
import Aggregation.Guest.B1.Sig.XmssSegCwC
import Aggregation.Guest.B1.Sig.XmssSegData
import Aggregation.Guest.B1.Sig.XmssSegDigestC
import Aggregation.Guest.B1.Sig.XmssSegEnds
import Aggregation.Guest.B1.Sig.XmssSegLayerC
import Aggregation.Guest.B1.Sig.XmssSegPath
import Aggregation.Guest.B1.Sig.XmssSegPathC
import Aggregation.Guest.B1.Sig.XmssSegSound
import Aggregation.Guest.B1.Sig.XmssSegStepC
import Aggregation.Guest.B1.Sig.XmssSegT
import Aggregation.Guest.B1.Sig.XmssSegWinSpec
import Aggregation.Guest.B1.Sig.XmssStep
import Aggregation.Guest.B1.Sig.XmssT
import Aggregation.Guest.B1.Sig.XmssWindows

import Aggregation.Guest.B1.Merkle.CapLinks
import Aggregation.Guest.B1.Merkle.CapMaps
import Aggregation.Guest.B1.Merkle.CapRef
import Aggregation.Guest.B1.Merkle.Climb
import Aggregation.Guest.B1.Merkle.Meaning
import Aggregation.Guest.B1.Opening.FoldAlg
import Aggregation.Guest.B1.Opening.Interface
import Aggregation.Guest.B1.Opening.Meaning
import Aggregation.Guest.B1.Opening.NovelEval
import Aggregation.Guest.B1.Opening.NovelSum
import Aggregation.Guest.B1.Opening.QueriesCap
import Aggregation.Guest.B1.Opening.QueriesComplete1
import Aggregation.Guest.B1.Opening.QueriesComplete2
import Aggregation.Guest.B1.Opening.QueriesFlat
import Aggregation.Guest.B1.Opening.QueriesFlatC
import Aggregation.Guest.B1.Opening.QueriesHonest
import Aggregation.Guest.B1.Opening.QueriesLeaf
import Aggregation.Guest.B1.Opening.QueriesMain
import Aggregation.Guest.B1.Opening.QueriesMainW
import Aggregation.Guest.B1.Opening.QueriesPath
import Aggregation.Guest.B1.Opening.QueriesPlaced1
import Aggregation.Guest.B1.Opening.QueriesRow
import Aggregation.Guest.B1.Opening.QueriesSound
import Aggregation.Guest.B1.Opening.QueriesT
import Aggregation.Guest.B1.Opening.QueriesW
import Aggregation.Guest.B1.Opening.QueriesWalk
import Aggregation.Guest.B1.Opening.Residual
import Aggregation.Guest.B1.Opening.WalkDefs
import Aggregation.Guest.B1.Opening.WalkMatch
import Aggregation.Guest.B1.Opening.WalkPath
import Aggregation.Guest.B1.Opening.Witness
import Aggregation.Guest.B1.Sumcheck.MeaningP
import Aggregation.Guest.B1.Sumcheck.Run
import Aggregation.Guest.B1.Fs.TailRoundP
import Aggregation.Guest.B1.Fs.Templates
import Aggregation.Guest.B1.Whir.Bases
import Aggregation.Guest.B1.Whir.CAtoms
import Aggregation.Guest.B1.Whir.CBlk
import Aggregation.Guest.B1.Whir.CCaps
import Aggregation.Guest.B1.Whir.CDisp
import Aggregation.Guest.B1.Whir.CFinB
import Aggregation.Guest.B1.Whir.CFinEval
import Aggregation.Guest.B1.Whir.CFinO
import Aggregation.Guest.B1.Whir.CFinPt
import Aggregation.Guest.B1.Whir.CFinR
import Aggregation.Guest.B1.Whir.CFinRs
import Aggregation.Guest.B1.Whir.CHead
import Aggregation.Guest.B1.Whir.CInv
import Aggregation.Guest.B1.Whir.CInvLadder
import Aggregation.Guest.B1.Whir.CInvLast
import Aggregation.Guest.B1.Whir.CInvLevel
import Aggregation.Guest.B1.Whir.CInvRound
import Aggregation.Guest.B1.Whir.CLevel
import Aggregation.Guest.B1.Whir.CLoop
import Aggregation.Guest.B1.Whir.CLvB
import Aggregation.Guest.B1.Whir.CLvCommit
import Aggregation.Guest.B1.Whir.CLvLam
import Aggregation.Guest.B1.Whir.CLvMsg
import Aggregation.Guest.B1.Whir.CRounds
import Aggregation.Guest.B1.Whir.CRoundsA
import Aggregation.Guest.B1.Whir.CSqLoop
import Aggregation.Guest.B1.Whir.CTail
import Aggregation.Guest.B1.Whir.CVal
import Aggregation.Guest.B1.Whir.Commit
import Aggregation.Guest.B1.Whir.CompleteIface
import Aggregation.Guest.B1.Whir.Config
import Aggregation.Guest.B1.Whir.FinishSplit
import Aggregation.Guest.B1.Whir.Flat
import Aggregation.Guest.B1.Whir.Flatness
import Aggregation.Guest.B1.Whir.Folds
import Aggregation.Guest.B1.Whir.HelperT
import Aggregation.Guest.B1.Whir.HsScale
import Aggregation.Guest.B1.Whir.Interface
import Aggregation.Guest.B1.Whir.InterfaceW
import Aggregation.Guest.B1.Whir.Lam
import Aggregation.Guest.B1.Whir.LastRun
import Aggregation.Guest.B1.Whir.LevelB
import Aggregation.Guest.B1.Whir.LevelRun
import Aggregation.Guest.B1.Whir.LevelSpec
import Aggregation.Guest.B1.Whir.MatPlan
import Aggregation.Guest.B1.Common.Spec
import Aggregation.Guest.B1.Whir.OodW
import Aggregation.Guest.B1.Whir.OqKey
import Aggregation.Guest.B1.Whir.Point
import Aggregation.Guest.B1.Whir.QOpen
import Aggregation.Guest.B1.Whir.RateCfg
import Aggregation.Guest.B1.Whir.RateFree
import Aggregation.Guest.B1.Whir.ResQuery
import Aggregation.Guest.B1.Whir.Residuals
import Aggregation.Guest.B1.Whir.Run
import Aggregation.Guest.B1.Whir.Split
import Aggregation.Guest.B1.Whir.Squeezes
import Aggregation.Guest.B1.Whir.TableKeys
import Aggregation.Guest.B1.Whir.TableKeysLp
import Aggregation.Guest.B1.Whir.TableKeysLq
import Aggregation.Guest.B1.Whir.TableKeysLr
import Aggregation.Guest.B1.Whir.TailRun
import Aggregation.Guest.B1.Whir.Template
import Aggregation.Guest.B1.Whir.Vanish
import Aggregation.Guest.B1.Whir.VanishCert
import Aggregation.Guest.B1.Whir.Witness

import Aggregation.Guest.B1.Opening.QueriesBody0
import Aggregation.Guest.B1.Opening.QueriesBody1
import Aggregation.Guest.B1.Opening.QueriesBody2
import Aggregation.Guest.B1.Opening.QueriesBody3
import Aggregation.Guest.B1.Bits.QueryWindowsBody0
import Aggregation.Guest.B1.Bits.QueryWindowsBody1

import Aggregation.Guest.B1.Eq.EqTree
import Aggregation.Guest.B1.Eq.MeaningP
import Aggregation.Guest.B1.Tables.Base
import Aggregation.Guest.B1.Tables.Basic
import Aggregation.Guest.B1.Tables.CoordPadding
import Aggregation.Guest.B1.Tables.GroupCert
import Aggregation.Guest.B1.Tables.InterfaceP
import Aggregation.Guest.B1.Tables.RunF
import Aggregation.Guest.B1.Tables.Squares
import Aggregation.Guest.B1.Tables.VtC.Agree
import Aggregation.Guest.B1.Tables.VtC.BStack
import Aggregation.Guest.B1.Selectors.IndexMle
import Aggregation.Guest.B1.Selectors.InterfaceP
import Aggregation.Guest.B1.Selectors.LayoutBasic
import Aggregation.Guest.B1.Gkr.EvalC
import Aggregation.Guest.B1.Gkr.Fs
import Aggregation.Guest.B1.Gkr.InterfaceP
import Aggregation.Guest.B1.Gkr.Round
import Aggregation.Guest.B1.Gkr.Spec
import Aggregation.Guest.B1.Gkr.SpecInv
import Aggregation.Guest.B1.KeccakGkr.Algebra
import Aggregation.Guest.B1.KeccakGkr.EqFrame
import Aggregation.Guest.B1.KeccakGkr.EqTreeC
import Aggregation.Guest.B1.KeccakGkr.FoldMath
import Aggregation.Guest.B1.KeccakGkr.FsComplete
import Aggregation.Guest.B1.KeccakGkr.InterfaceP
import Aggregation.Guest.B1.KeccakGkr.KFormMath
import Aggregation.Guest.B1.KeccakGkr.LayerCBlock
import Aggregation.Guest.B1.KeccakGkr.LayerRmfe
import Aggregation.Guest.B1.KeccakGkr.LayerSpec
import Aggregation.Guest.B1.KeccakGkr.Lib
import Aggregation.Guest.B1.KeccakGkr.Mask
import Aggregation.Guest.B1.KeccakGkr.ShiftMath
import Aggregation.Guest.B1.KeccakGkr.VkSpec
import Aggregation.Guest.B1.Da.DualMath
import Aggregation.Guest.B1.Main.FramesP
import Aggregation.Guest.B1.Main.IterK
import Aggregation.Guest.B1.Main.Plan
import Aggregation.Guest.B1.Terminal.Blocks
import Aggregation.Guest.B1.Terminal.Claims
import Aggregation.Guest.B1.Terminal.EqMath
import Aggregation.Guest.B1.Terminal.InterfaceP
import Aggregation.Guest.B1.Terminal.Layout
import Aggregation.Guest.B1.Terminal.Sum
import Aggregation.Guest.B1.Terminal.Template
import Aggregation.Guest.B1.Terminal.Weights
import Aggregation.Guest.B1.Placement.Common
import Aggregation.Guest.B1.Placement.CompleteBase
import Aggregation.Guest.B1.Placement.InterfaceP
import Aggregation.Guest.B1.Placement.Kappas
import Aggregation.Guest.B1.Ring.TargetMath
import Aggregation.Guest.B1.Fwd.Canon
import Aggregation.Guest.B1.Fwd.Eval
import Aggregation.Guest.B1.Fwd.FlatIte
import Aggregation.Guest.B1.Fwd.NotStored
import Aggregation.Guest.B1.VerifySub.RunId
import Aggregation.Guest.B1.VerifySub.Sizes
import Aggregation.Guest.B1.Common.Atoms
import Aggregation.Guest.B1.Common.HashPair
import Aggregation.Guest.B1.Common.Basic
import Aggregation.Guest.B1.Common.Loops
import Aggregation.Guest.B1.Common.MemSize
import Aggregation.Guest.B1.Common.Phase
import Aggregation.Guest.B1.Common.Run
import Aggregation.Guest.B1.Common.Sponge
import Aggregation.Guest.B1.Bits.Templates
import Aggregation.Guest.Ref.Elab
import Aggregation.Guest.Ref.Keccak
import Aggregation.Guest.Ref.Link
import Aggregation.Guest.Ref.Verified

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
  let W := `Aggregation.Guest.B1.Whir
  let Q := `Aggregation.Guest.B1.Bits
  -- single modules (not their numbered siblings), and the functions whose core modules each may read
  let single : List (Name × List Name) := [
    (`Aggregation.Guest.B1.Merkle.CapRef, []),
    (`Aggregation.Guest.B1.Merkle.CapMaps, [`verify_merkle_cap__L2, `verify_merkle_cap__L3, `verify_merkle_cap__L4, `verify_merkle_cap__L5, `verify_merkle_cap__L6, `verify_merkle_cap__L7, `verify_merkle_cap__L8]),
    (`Aggregation.Guest.B1.Merkle.CapLinks, [`verify_merkle_cap__L2, `verify_merkle_cap__L3, `verify_merkle_cap__L4, `verify_merkle_cap__L5, `verify_merkle_cap__L6, `verify_merkle_cap__L7, `verify_merkle_cap__L8]),
    (`Aggregation.Guest.B1.Merkle.Climb, []),
    (`Aggregation.Guest.B1.Merkle.Meaning, []),
    (`Aggregation.Guest.B1.Opening.FoldAlg, []),
    (`Aggregation.Guest.B1.Opening.Interface, []),
    (`Aggregation.Guest.B1.Opening.Meaning, []),
    (`Aggregation.Guest.B1.Opening.NovelEval, []),
    (`Aggregation.Guest.B1.Opening.NovelSum, []),
    (`Aggregation.Guest.B1.Opening.QueriesCap, []),
    (`Aggregation.Guest.B1.Opening.QueriesComplete1, []),
    (`Aggregation.Guest.B1.Opening.QueriesComplete2, []),
    (`Aggregation.Guest.B1.Opening.QueriesFlat, []),
    (`Aggregation.Guest.B1.Opening.QueriesFlatC, []),
    (`Aggregation.Guest.B1.Opening.QueriesHonest, []),
    (`Aggregation.Guest.B1.Opening.QueriesLeaf, []),
    (`Aggregation.Guest.B1.Opening.QueriesMain, []),
    (`Aggregation.Guest.B1.Opening.QueriesMainW, []),
    (`Aggregation.Guest.B1.Opening.QueriesPath, []),
    (`Aggregation.Guest.B1.Opening.QueriesPlaced1, []),
    (`Aggregation.Guest.B1.Opening.QueriesRow, []),
    (`Aggregation.Guest.B1.Opening.QueriesSound, []),
    (`Aggregation.Guest.B1.Opening.QueriesT, []),
    (`Aggregation.Guest.B1.Opening.QueriesW, []),
    (`Aggregation.Guest.B1.Opening.QueriesWalk, []),
    (`Aggregation.Guest.B1.Opening.Residual, []),
    (`Aggregation.Guest.B1.Opening.WalkDefs, []),
    (`Aggregation.Guest.B1.Opening.WalkMatch, []),
    (`Aggregation.Guest.B1.Opening.WalkPath, []),
    (`Aggregation.Guest.B1.Opening.Witness, []),
    (`Aggregation.Guest.B1.Sumcheck.MeaningP, []),
    (`Aggregation.Guest.B1.Sumcheck.Run, []),
    (`Aggregation.Guest.B1.Fs.TailRoundP, [`opening_tail_round]),
    (`Aggregation.Guest.B1.Fs.Templates, []),
    (`Aggregation.Guest.B1.Whir.Bases, []),
    (`Aggregation.Guest.B1.Whir.CAtoms, []),
    (`Aggregation.Guest.B1.Whir.CBlk, []),
    (`Aggregation.Guest.B1.Whir.CCaps, []),
    (`Aggregation.Guest.B1.Whir.CDisp, []),
    (`Aggregation.Guest.B1.Whir.CFinB, []),
    (`Aggregation.Guest.B1.Whir.CFinEval, []),
    (`Aggregation.Guest.B1.Whir.CFinO, []),
    (`Aggregation.Guest.B1.Whir.CFinPt, []),
    (`Aggregation.Guest.B1.Whir.CFinR, []),
    (`Aggregation.Guest.B1.Whir.CFinRs, []),
    (`Aggregation.Guest.B1.Whir.CHead, []),
    (`Aggregation.Guest.B1.Whir.CInv, []),
    (`Aggregation.Guest.B1.Whir.CInvLadder, []),
    (`Aggregation.Guest.B1.Whir.CInvLast, [`opening_tail_round]),
    (`Aggregation.Guest.B1.Whir.CInvLevel, []),
    (`Aggregation.Guest.B1.Whir.CInvRound, []),
    (`Aggregation.Guest.B1.Whir.CLevel, []),
    (`Aggregation.Guest.B1.Whir.CLoop, []),
    (`Aggregation.Guest.B1.Whir.CLvB, []),
    (`Aggregation.Guest.B1.Whir.CLvCommit, []),
    (`Aggregation.Guest.B1.Whir.CLvLam, []),
    (`Aggregation.Guest.B1.Whir.CLvMsg, []),
    (`Aggregation.Guest.B1.Whir.CRounds, []),
    (`Aggregation.Guest.B1.Whir.CRoundsA, []),
    (`Aggregation.Guest.B1.Whir.CSqLoop, []),
    (`Aggregation.Guest.B1.Whir.CTail, [`opening_tail_round]),
    (`Aggregation.Guest.B1.Whir.CVal, []),
    (`Aggregation.Guest.B1.Whir.Commit, []),
    (`Aggregation.Guest.B1.Whir.CompleteIface, []),
    (`Aggregation.Guest.B1.Whir.Config, []),
    (`Aggregation.Guest.B1.Whir.FinishSplit, []),
    (`Aggregation.Guest.B1.Whir.Flat, []),
    (`Aggregation.Guest.B1.Whir.Flatness, []),
    (`Aggregation.Guest.B1.Whir.Folds, []),
    (`Aggregation.Guest.B1.Whir.HelperT, []),
    (`Aggregation.Guest.B1.Whir.HsScale, []),
    (`Aggregation.Guest.B1.Whir.Interface, []),
    (`Aggregation.Guest.B1.Whir.InterfaceW, []),
    (`Aggregation.Guest.B1.Whir.Lam, []),
    (`Aggregation.Guest.B1.Whir.LastRun, [`opening_tail_round]),
    (`Aggregation.Guest.B1.Whir.LevelB, []),
    (`Aggregation.Guest.B1.Whir.LevelRun, []),
    (`Aggregation.Guest.B1.Whir.LevelSpec, []),
    (`Aggregation.Guest.B1.Whir.MatPlan, []),
    (`Aggregation.Guest.B1.Common.Spec, []),
    (`Aggregation.Guest.B1.Whir.OodW, []),
    (`Aggregation.Guest.B1.Whir.OqKey, []),
    (`Aggregation.Guest.B1.Whir.Point, []),
    (`Aggregation.Guest.B1.Whir.QOpen, []),
    (`Aggregation.Guest.B1.Whir.RateCfg, []),
    (`Aggregation.Guest.B1.Whir.RateFree, []),
    (`Aggregation.Guest.B1.Whir.ResQuery, []),
    (`Aggregation.Guest.B1.Whir.Residuals, []),
    (`Aggregation.Guest.B1.Whir.Run, []),
    (`Aggregation.Guest.B1.Whir.Split, []),
    (`Aggregation.Guest.B1.Whir.Squeezes, []),
    (`Aggregation.Guest.B1.Whir.TableKeys, []),
    (`Aggregation.Guest.B1.Whir.TableKeysLp, []),
    (`Aggregation.Guest.B1.Whir.TableKeysLq, []),
    (`Aggregation.Guest.B1.Whir.TableKeysLr, []),
    (`Aggregation.Guest.B1.Whir.TailRun, [`opening_tail_round]),
    (`Aggregation.Guest.B1.Whir.Template, []),
    (`Aggregation.Guest.B1.Whir.Vanish, []),
    (`Aggregation.Guest.B1.Whir.VanishCert, []),
    (`Aggregation.Guest.B1.Whir.Witness, []),
    (`Aggregation.Guest.B1.Eq.EqTree, []),
    (`Aggregation.Guest.B1.Eq.MeaningP, []),
    (`Aggregation.Guest.B1.Tables.Base, []),
    (`Aggregation.Guest.B1.Tables.Basic, []),
    (`Aggregation.Guest.B1.Tables.CoordPadding, []),
    (`Aggregation.Guest.B1.Tables.GroupCert, []),
    (`Aggregation.Guest.B1.Tables.InterfaceP, []),
    (`Aggregation.Guest.B1.Tables.RunF, []),
    (`Aggregation.Guest.B1.Tables.Squares, []),
    (`Aggregation.Guest.B1.Tables.VtC.Agree, []),
    (`Aggregation.Guest.B1.Tables.VtC.BStack, []),
    (`Aggregation.Guest.B1.Selectors.IndexMle, []),
    (`Aggregation.Guest.B1.Selectors.InterfaceP, []),
    (`Aggregation.Guest.B1.Selectors.LayoutBasic, []),
    (`Aggregation.Guest.B1.Gkr.EvalC, []),
    (`Aggregation.Guest.B1.Gkr.Fs, []),
    (`Aggregation.Guest.B1.Gkr.InterfaceP, []),
    (`Aggregation.Guest.B1.Gkr.Round, []),
    (`Aggregation.Guest.B1.Gkr.Spec, []),
    (`Aggregation.Guest.B1.Gkr.SpecInv, []),
    (`Aggregation.Guest.B1.KeccakGkr.Algebra, []),
    (`Aggregation.Guest.B1.KeccakGkr.EqFrame, []),
    (`Aggregation.Guest.B1.KeccakGkr.EqTreeC, []),
    (`Aggregation.Guest.B1.KeccakGkr.FoldMath, []),
    (`Aggregation.Guest.B1.KeccakGkr.FsComplete, []),
    (`Aggregation.Guest.B1.KeccakGkr.InterfaceP, []),
    (`Aggregation.Guest.B1.KeccakGkr.KFormMath, []),
    (`Aggregation.Guest.B1.KeccakGkr.LayerCBlock, []),
    (`Aggregation.Guest.B1.KeccakGkr.LayerRmfe, []),
    (`Aggregation.Guest.B1.KeccakGkr.LayerSpec, []),
    (`Aggregation.Guest.B1.KeccakGkr.Lib, []),
    (`Aggregation.Guest.B1.KeccakGkr.Mask, []),
    (`Aggregation.Guest.B1.KeccakGkr.ShiftMath, []),
    (`Aggregation.Guest.B1.KeccakGkr.VkSpec, []),
    (`Aggregation.Guest.B1.Da.DualMath, []),
    (`Aggregation.Guest.B1.Main.FramesP, []),
    (`Aggregation.Guest.B1.Main.IterK, []),
    (`Aggregation.Guest.B1.Main.Plan, []),
    (`Aggregation.Guest.B1.Terminal.Blocks, []),
    (`Aggregation.Guest.B1.Terminal.Claims, []),
    (`Aggregation.Guest.B1.Terminal.EqMath, []),
    (`Aggregation.Guest.B1.Terminal.InterfaceP, []),
    (`Aggregation.Guest.B1.Terminal.Layout, []),
    (`Aggregation.Guest.B1.Terminal.Sum, []),
    (`Aggregation.Guest.B1.Terminal.Template, []),
    (`Aggregation.Guest.B1.Terminal.Weights, []),
    (`Aggregation.Guest.B1.Placement.Common, []),
    (`Aggregation.Guest.B1.Placement.CompleteBase, []),
    (`Aggregation.Guest.B1.Placement.InterfaceP, []),
    (`Aggregation.Guest.B1.Placement.Kappas, []),
    (`Aggregation.Guest.B1.Ring.TargetMath, []),
    (`Aggregation.Guest.B1.Fwd.Canon, []),
    (`Aggregation.Guest.B1.Fwd.Eval, []),
    (`Aggregation.Guest.B1.Fwd.FlatIte, []),
    (`Aggregation.Guest.B1.Fwd.NotStored, []),
    (`Aggregation.Guest.B1.VerifySub.RunId, []),
    (`Aggregation.Guest.B1.VerifySub.Sizes, []),
    (`Aggregation.Guest.B1.Common.Atoms, []),
    (`Aggregation.Guest.B1.Common.HashPair, []),
    (`Aggregation.Guest.B1.Common.Basic, []),
    (`Aggregation.Guest.B1.Common.Loops, []),
    (`Aggregation.Guest.B1.Common.MemSize, []),
    (`Aggregation.Guest.B1.Common.Phase, []),
    (`Aggregation.Guest.B1.Common.Run, []),
    (`Aggregation.Guest.B1.Common.Sponge, []),
    (`Aggregation.Guest.B1.Bits.Templates, []),
    (`Aggregation.Guest.Ref.Lang, []),
    (`Aggregation.Guest.Ref.Elab, []),
    (`Aggregation.Guest.Ref.Keccak, []),
    (`Aggregation.Guest.Ref.Link, []),
    (`Aggregation.Guest.Ref.Verified, [])]
  let families : List (Name × Option (List Name) × List Name) := [
    (Q ++ `GPowerP, some [`g_power_of_word], []),
    (Q ++ `MeaningP, some [], []),
    (Q ++ `QueryWindowsT, some [], []), (Q ++ `QueryWindowsLib, some [], []),
    (Q ++ `QueryWindows, some [], []), (Q ++ `QueryWindowsHonest, some [], []),
    (Q ++ `QueryWindowsComplete, some [], []),
    (`Aggregation.Guest.B1.Fs.Message, some [], []),
    (`Aggregation.Guest.B1.Sig, some [`main_loop2, `sp_wots, `verify_sig_lean_sphincs],
      [`Aggregation.Guest.B1.Sig.Interface]),
    (W ++ `DataSpecP, some [], []), (W ++ `Data, none, []), (W ++ `HelperData, none, []),
    (`Aggregation.Guest.B1.Opening.QueriesBody, none, []),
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
  let glue := [`Aggregation.Guest.Data.Core, `Aggregation.Guest.Data.Names, `Aggregation.Guest.CoreData,
    `Aggregation.Guest.CoreIds]
  -- a core module, and the one that holds function `k`
  let isCore (d : Name) : Bool := (`Aggregation.Guest.Pack).isPrefixOf d && match d with
    | .str _ s => s.startsWith "Core"
    | _ => false
  let home (k : Name) : Option Name :=
    (env.getModuleIdxFor? (`Aggregation.Guest.Fn ++ k ++ `core)).map (names[·.toNat]!)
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
          (`Aggregation.Guest.Pack ++ k).isPrefixOf d || home k == some d).getD true)
      unless bad.isEmpty do
        throwError m!"{m} imports {bad}: a per-function proof reads its own functions' core modules \
          only (see `Aggregation/Guest/B1/FnFirewall.lean`)"
