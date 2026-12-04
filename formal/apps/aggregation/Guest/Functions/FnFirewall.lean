import Guest.Functions.Bits.GPowerP
import Guest.Functions.Bits.MeaningP
import Guest.Functions.Bits.QueryWindowsAll
import Guest.Functions.FiatShamir.Message
import Guest.Functions.Whir.DataAll
import Guest.Functions.Whir.HelperAll
import Guest.Functions.Whir.HelperTables
import Guest.Functions.Whir.Round
import Guest.Functions.Whir.RoundComplete
import Guest.Functions.Whir.Loops
import Guest.Functions.Whir.SqLoop
import Guest.Functions.Whir.ResLoop
import Guest.Functions.Whir.LpSound
import Guest.Functions.Whir.LqSound
import Guest.Functions.Whir.LrSound
import Guest.Functions.Sig.Bytes
import Guest.Functions.Sig.Codeword
import Guest.Functions.Sig.CodewordComplete
import Guest.Functions.Sig.CompleteBasic
import Guest.Functions.Sig.CompleteKit
import Guest.Functions.Sig.CwComplete
import Guest.Functions.Sig.CwKeep
import Guest.Functions.Sig.Decide
import Guest.Functions.Sig.Digest80
import Guest.Functions.Sig.Frame
import Guest.Functions.Sig.FwdComplete
import Guest.Functions.Sig.InterfaceP
import Guest.Functions.Sig.KMsgComplete
import Guest.Functions.Sig.KeccakMsg
import Guest.Functions.Sig.Merkle
import Guest.Functions.Sig.MerkleComplete
import Guest.Functions.Sig.SeqComplete
import Guest.Functions.Sig.Shapes
import Guest.Functions.Sig.Shifts
import Guest.Functions.Sig.SpWotsCompleteStmt
import Guest.Functions.Sig.SpWotsGroups
import Guest.Functions.Sig.SpWotsLayout
import Guest.Functions.Sig.SpWotsLinks
import Guest.Functions.Sig.SpWotsLinks0
import Guest.Functions.Sig.SpWotsLinks1
import Guest.Functions.Sig.SpWotsLinks2
import Guest.Functions.Sig.SpWotsLinks3
import Guest.Functions.Sig.SpWotsLinks4
import Guest.Functions.Sig.SpWotsLinks5
import Guest.Functions.Sig.SpWotsLinksAll
import Guest.Functions.Sig.SpWotsRef
import Guest.Functions.Sig.SpWotsSound
import Guest.Functions.Sig.SpWotsT
import Guest.Functions.Sig.SphincsAdrs
import Guest.Functions.Sig.SphincsBottomComplete
import Guest.Functions.Sig.SphincsBridge
import Guest.Functions.Sig.SphincsBridgeCells
import Guest.Functions.Sig.SphincsBytes
import Guest.Functions.Sig.SphincsBytesComplete
import Guest.Functions.Sig.SphincsComplete
import Guest.Functions.Sig.SphincsCompleteBlocks
import Guest.Functions.Sig.SphincsCompleteConv
import Guest.Functions.Sig.SphincsCompleteHolds
import Guest.Functions.Sig.SphincsCompleteSpec
import Guest.Functions.Sig.SphincsData
import Guest.Functions.Sig.SphincsDigestComplete
import Guest.Functions.Sig.SphincsDigestT
import Guest.Functions.Sig.SphincsFields
import Guest.Functions.Sig.SphincsFieldsComplete
import Guest.Functions.Sig.SphincsForsComplete
import Guest.Functions.Sig.SphincsForsT
import Guest.Functions.Sig.SphincsGlue
import Guest.Functions.Sig.SphincsHash
import Guest.Functions.Sig.SphincsHtComplete
import Guest.Functions.Sig.SphincsLayersComplete
import Guest.Functions.Sig.SphincsLoads
import Guest.Functions.Sig.SphincsPathComplete
import Guest.Functions.Sig.SphincsSig
import Guest.Functions.Sig.SphincsSound
import Guest.Functions.Sig.SphincsSoundAddrs
import Guest.Functions.Sig.SphincsSoundBlocks
import Guest.Functions.Sig.SphincsSoundDigest
import Guest.Functions.Sig.SphincsSoundFors
import Guest.Functions.Sig.SphincsSoundHt
import Guest.Functions.Sig.SphincsSoundKey
import Guest.Functions.Sig.SphincsSoundLayer
import Guest.Functions.Sig.SphincsSoundPath
import Guest.Functions.Sig.SphincsSoundWots
import Guest.Functions.Sig.SphincsStagesComplete
import Guest.Functions.Sig.SphincsT
import Guest.Functions.Sig.SphincsTopComplete
import Guest.Functions.Sig.WotsArm
import Guest.Functions.Sig.WotsComplete
import Guest.Functions.Sig.WotsCongr
import Guest.Functions.Sig.WotsGroup
import Guest.Functions.Sig.WotsGroupComplete
import Guest.Functions.Sig.WotsSound
import Guest.Functions.Sig.WotsT
import Guest.Functions.Sig.XmssBound
import Guest.Functions.Sig.XmssCore
import Guest.Functions.Sig.XmssGroups
import Guest.Functions.Sig.XmssLayer
import Guest.Functions.Sig.XmssScheme
import Guest.Functions.Sig.XmssSegArms
import Guest.Functions.Sig.XmssSegCodeC
import Guest.Functions.Sig.XmssSegComplete
import Guest.Functions.Sig.XmssSegCoreC
import Guest.Functions.Sig.XmssSegCwC
import Guest.Functions.Sig.XmssSegData
import Guest.Functions.Sig.XmssSegDigestC
import Guest.Functions.Sig.XmssSegEnds
import Guest.Functions.Sig.XmssSegLayerC
import Guest.Functions.Sig.XmssSegPath
import Guest.Functions.Sig.XmssSegPathC
import Guest.Functions.Sig.XmssSegSound
import Guest.Functions.Sig.XmssSegStepC
import Guest.Functions.Sig.XmssSegT
import Guest.Functions.Sig.XmssSegWinSpec
import Guest.Functions.Sig.XmssStep
import Guest.Functions.Sig.XmssT
import Guest.Functions.Sig.XmssWindows

import Guest.Functions.Merkle.CapLinks
import Guest.Functions.Merkle.CapMaps
import Guest.Functions.Merkle.CapRef
import Guest.Functions.Merkle.Climb
import Guest.Functions.Merkle.Meaning
import Guest.Functions.Opening.FoldAlg
import Guest.Functions.Opening.Interface
import Guest.Functions.Opening.Meaning
import Guest.Functions.Opening.NovelEval
import Guest.Functions.Opening.NovelSum
import Guest.Functions.Opening.QueriesCap
import Guest.Functions.Opening.QueriesComplete1
import Guest.Functions.Opening.QueriesComplete2
import Guest.Functions.Opening.QueriesFlat
import Guest.Functions.Opening.QueriesFlatC
import Guest.Functions.Opening.QueriesHonest
import Guest.Functions.Opening.QueriesLeaf
import Guest.Functions.Opening.QueriesMain
import Guest.Functions.Opening.QueriesMainW
import Guest.Functions.Opening.QueriesPath
import Guest.Functions.Opening.QueriesPlaced1
import Guest.Functions.Opening.QueriesRow
import Guest.Functions.Opening.QueriesSound
import Guest.Functions.Opening.QueriesT
import Guest.Functions.Opening.QueriesW
import Guest.Functions.Opening.QueriesWalk
import Guest.Functions.Opening.Residual
import Guest.Functions.Opening.WalkDefs
import Guest.Functions.Opening.WalkMatch
import Guest.Functions.Opening.WalkPath
import Guest.Functions.Opening.Witness
import Guest.Functions.Sumcheck.MeaningP
import Guest.Functions.Sumcheck.Run
import Guest.Functions.FiatShamir.TailRoundP
import Guest.Functions.FiatShamir.Templates
import Guest.Functions.Whir.Bases
import Guest.Functions.Whir.CAtoms
import Guest.Functions.Whir.CBlk
import Guest.Functions.Whir.CCaps
import Guest.Functions.Whir.CDisp
import Guest.Functions.Whir.CFinB
import Guest.Functions.Whir.CFinEval
import Guest.Functions.Whir.CFinO
import Guest.Functions.Whir.CFinPt
import Guest.Functions.Whir.CFinR
import Guest.Functions.Whir.CFinRs
import Guest.Functions.Whir.CHead
import Guest.Functions.Whir.CInv
import Guest.Functions.Whir.CInvLadder
import Guest.Functions.Whir.CInvLast
import Guest.Functions.Whir.CInvLevel
import Guest.Functions.Whir.CInvRound
import Guest.Functions.Whir.CLevel
import Guest.Functions.Whir.CLoop
import Guest.Functions.Whir.CLvB
import Guest.Functions.Whir.CLvCommit
import Guest.Functions.Whir.CLvLam
import Guest.Functions.Whir.CLvMsg
import Guest.Functions.Whir.CRounds
import Guest.Functions.Whir.CRoundsA
import Guest.Functions.Whir.CSqLoop
import Guest.Functions.Whir.CTail
import Guest.Functions.Whir.CVal
import Guest.Functions.Whir.Commit
import Guest.Functions.Whir.CompleteIface
import Guest.Functions.Whir.Config
import Guest.Functions.Whir.FinishSplit
import Guest.Functions.Whir.Flat
import Guest.Functions.Whir.Flatness
import Guest.Functions.Whir.Folds
import Guest.Functions.Whir.HelperT
import Guest.Functions.Whir.HsScale
import Guest.Functions.Whir.Interface
import Guest.Functions.Whir.InterfaceW
import Guest.Functions.Whir.Lam
import Guest.Functions.Whir.LastRun
import Guest.Functions.Whir.LevelB
import Guest.Functions.Whir.LevelRun
import Guest.Functions.Whir.LevelSpec
import Guest.Functions.Whir.MatPlan
import Guest.Functions.Common.Spec
import Guest.Functions.Whir.OodW
import Guest.Functions.Whir.OqKey
import Guest.Functions.Whir.Point
import Guest.Functions.Whir.QOpen
import Guest.Functions.Whir.RateCfg
import Guest.Functions.Whir.RateFree
import Guest.Functions.Whir.ResQuery
import Guest.Functions.Whir.Residuals
import Guest.Functions.Whir.Run
import Guest.Functions.Whir.Split
import Guest.Functions.Whir.Squeezes
import Guest.Functions.Whir.TableKeys
import Guest.Functions.Whir.TableKeysLp
import Guest.Functions.Whir.TableKeysLq
import Guest.Functions.Whir.TableKeysLr
import Guest.Functions.Whir.TailRun
import Guest.Functions.Whir.Template
import Guest.Functions.Whir.Vanish
import Guest.Functions.Whir.VanishCert
import Guest.Functions.Whir.Witness

import Guest.Functions.Opening.QueriesBody0
import Guest.Functions.Opening.QueriesBody1
import Guest.Functions.Opening.QueriesBody2
import Guest.Functions.Opening.QueriesBody3
import Guest.Functions.Bits.QueryWindowsBody0
import Guest.Functions.Bits.QueryWindowsBody1

import Guest.Functions.Eq.EqTree
import Guest.Functions.Eq.MeaningP
import Guest.Functions.Tables.Base
import Guest.Functions.Tables.Basic
import Guest.Functions.Tables.CoordPadding
import Guest.Functions.Tables.GroupCert
import Guest.Functions.Tables.InterfaceP
import Guest.Functions.Tables.RunF
import Guest.Functions.Tables.Squares
import Guest.Functions.Tables.VerifyTablesComplete.Agree
import Guest.Functions.Tables.VerifyTablesComplete.BStack
import Guest.Functions.Selectors.IndexMle
import Guest.Functions.Selectors.InterfaceP
import Guest.Functions.Selectors.LayoutBasic
import Guest.Functions.Gkr.EvalC
import Guest.Functions.Gkr.Fs
import Guest.Functions.Gkr.InterfaceP
import Guest.Functions.Gkr.Round
import Guest.Functions.Gkr.Spec
import Guest.Functions.Gkr.SpecInv
import Guest.Functions.KeccakGkr.Algebra
import Guest.Functions.KeccakGkr.EqFrame
import Guest.Functions.KeccakGkr.EqTreeC
import Guest.Functions.KeccakGkr.FoldMath
import Guest.Functions.KeccakGkr.FsComplete
import Guest.Functions.KeccakGkr.InterfaceP
import Guest.Functions.KeccakGkr.KFormMath
import Guest.Functions.KeccakGkr.LayerCBlock
import Guest.Functions.KeccakGkr.LayerRmfe
import Guest.Functions.KeccakGkr.LayerSpec
import Guest.Functions.KeccakGkr.Lib
import Guest.Functions.KeccakGkr.Mask
import Guest.Functions.KeccakGkr.ShiftMath
import Guest.Functions.KeccakGkr.VkSpec
import Guest.Functions.Da.DualMath
import Guest.Functions.Main.FramesP
import Guest.Functions.Main.IterK
import Guest.Functions.Main.Plan
import Guest.Functions.Terminal.Blocks
import Guest.Functions.Terminal.Claims
import Guest.Functions.Terminal.EqMath
import Guest.Functions.Terminal.InterfaceP
import Guest.Functions.Terminal.Layout
import Guest.Functions.Terminal.Sum
import Guest.Functions.Terminal.Template
import Guest.Functions.Terminal.Weights
import Guest.Functions.Placement.Common
import Guest.Functions.Placement.CompleteBase
import Guest.Functions.Placement.InterfaceP
import Guest.Functions.Placement.Kappas
import Guest.Functions.Ring.TargetMath
import Guest.Functions.ForwardEval.Canon
import Guest.Functions.ForwardEval.Eval
import Guest.Functions.ForwardEval.FlatIte
import Guest.Functions.ForwardEval.NotStored
import Guest.Functions.VerifySub.RunId
import Guest.Functions.VerifySub.Sizes
import Guest.Functions.Common.Atoms
import Guest.Functions.Common.HashPair
import Guest.Functions.Common.Basic
import Guest.Functions.Common.Loops
import Guest.Functions.Common.MemSize
import Guest.Functions.Common.Phase
import Guest.Functions.Common.Run
import Guest.Functions.Common.Sponge
import Guest.Functions.Bits.Templates
import Guest.Ref.Elab
import Guest.Ref.Keccak
import Guest.Ref.Link
import Guest.Ref.Verified

/-! **The function level's per-function proofs read their own function's core module alone.** A proof stated for
every program that finds its function (`Finds`, `Guest/CoreFind.lean`), or a check of one function's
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
  let W := `Guest.Functions.Whir
  let Q := `Guest.Functions.Bits
  -- single modules (not their numbered siblings), and the functions whose core modules each may read
  let single : List (Name × List Name) := [
    (`Guest.Functions.Merkle.CapRef, []),
    (`Guest.Functions.Merkle.CapMaps, [`verify_merkle_cap__L2, `verify_merkle_cap__L3, `verify_merkle_cap__L4, `verify_merkle_cap__L5, `verify_merkle_cap__L6, `verify_merkle_cap__L7, `verify_merkle_cap__L8]),
    (`Guest.Functions.Merkle.CapLinks, [`verify_merkle_cap__L2, `verify_merkle_cap__L3, `verify_merkle_cap__L4, `verify_merkle_cap__L5, `verify_merkle_cap__L6, `verify_merkle_cap__L7, `verify_merkle_cap__L8]),
    (`Guest.Functions.Merkle.Climb, []),
    (`Guest.Functions.Merkle.Meaning, []),
    (`Guest.Functions.Opening.FoldAlg, []),
    (`Guest.Functions.Opening.Interface, []),
    (`Guest.Functions.Opening.Meaning, []),
    (`Guest.Functions.Opening.NovelEval, []),
    (`Guest.Functions.Opening.NovelSum, []),
    (`Guest.Functions.Opening.QueriesCap, []),
    (`Guest.Functions.Opening.QueriesComplete1, []),
    (`Guest.Functions.Opening.QueriesComplete2, []),
    (`Guest.Functions.Opening.QueriesFlat, []),
    (`Guest.Functions.Opening.QueriesFlatC, []),
    (`Guest.Functions.Opening.QueriesHonest, []),
    (`Guest.Functions.Opening.QueriesLeaf, []),
    (`Guest.Functions.Opening.QueriesMain, []),
    (`Guest.Functions.Opening.QueriesMainW, []),
    (`Guest.Functions.Opening.QueriesPath, []),
    (`Guest.Functions.Opening.QueriesPlaced1, []),
    (`Guest.Functions.Opening.QueriesRow, []),
    (`Guest.Functions.Opening.QueriesSound, []),
    (`Guest.Functions.Opening.QueriesT, []),
    (`Guest.Functions.Opening.QueriesW, []),
    (`Guest.Functions.Opening.QueriesWalk, []),
    (`Guest.Functions.Opening.Residual, []),
    (`Guest.Functions.Opening.WalkDefs, []),
    (`Guest.Functions.Opening.WalkMatch, []),
    (`Guest.Functions.Opening.WalkPath, []),
    (`Guest.Functions.Opening.Witness, []),
    (`Guest.Functions.Sumcheck.MeaningP, []),
    (`Guest.Functions.Sumcheck.Run, []),
    (`Guest.Functions.FiatShamir.TailRoundP, [`opening_tail_round]),
    (`Guest.Functions.FiatShamir.Templates, []),
    (`Guest.Functions.Whir.Bases, []),
    (`Guest.Functions.Whir.CAtoms, []),
    (`Guest.Functions.Whir.CBlk, []),
    (`Guest.Functions.Whir.CCaps, []),
    (`Guest.Functions.Whir.CDisp, []),
    (`Guest.Functions.Whir.CFinB, []),
    (`Guest.Functions.Whir.CFinEval, []),
    (`Guest.Functions.Whir.CFinO, []),
    (`Guest.Functions.Whir.CFinPt, []),
    (`Guest.Functions.Whir.CFinR, []),
    (`Guest.Functions.Whir.CFinRs, []),
    (`Guest.Functions.Whir.CHead, []),
    (`Guest.Functions.Whir.CInv, []),
    (`Guest.Functions.Whir.CInvLadder, []),
    (`Guest.Functions.Whir.CInvLast, [`opening_tail_round]),
    (`Guest.Functions.Whir.CInvLevel, []),
    (`Guest.Functions.Whir.CInvRound, []),
    (`Guest.Functions.Whir.CLevel, []),
    (`Guest.Functions.Whir.CLoop, []),
    (`Guest.Functions.Whir.CLvB, []),
    (`Guest.Functions.Whir.CLvCommit, []),
    (`Guest.Functions.Whir.CLvLam, []),
    (`Guest.Functions.Whir.CLvMsg, []),
    (`Guest.Functions.Whir.CRounds, []),
    (`Guest.Functions.Whir.CRoundsA, []),
    (`Guest.Functions.Whir.CSqLoop, []),
    (`Guest.Functions.Whir.CTail, [`opening_tail_round]),
    (`Guest.Functions.Whir.CVal, []),
    (`Guest.Functions.Whir.Commit, []),
    (`Guest.Functions.Whir.CompleteIface, []),
    (`Guest.Functions.Whir.Config, []),
    (`Guest.Functions.Whir.FinishSplit, []),
    (`Guest.Functions.Whir.Flat, []),
    (`Guest.Functions.Whir.Flatness, []),
    (`Guest.Functions.Whir.Folds, []),
    (`Guest.Functions.Whir.HelperT, []),
    (`Guest.Functions.Whir.HsScale, []),
    (`Guest.Functions.Whir.Interface, []),
    (`Guest.Functions.Whir.InterfaceW, []),
    (`Guest.Functions.Whir.Lam, []),
    (`Guest.Functions.Whir.LastRun, [`opening_tail_round]),
    (`Guest.Functions.Whir.LevelB, []),
    (`Guest.Functions.Whir.LevelRun, []),
    (`Guest.Functions.Whir.LevelSpec, []),
    (`Guest.Functions.Whir.MatPlan, []),
    (`Guest.Functions.Common.Spec, []),
    (`Guest.Functions.Whir.OodW, []),
    (`Guest.Functions.Whir.OqKey, []),
    (`Guest.Functions.Whir.Point, []),
    (`Guest.Functions.Whir.QOpen, []),
    (`Guest.Functions.Whir.RateCfg, []),
    (`Guest.Functions.Whir.RateFree, []),
    (`Guest.Functions.Whir.ResQuery, []),
    (`Guest.Functions.Whir.Residuals, []),
    (`Guest.Functions.Whir.Run, []),
    (`Guest.Functions.Whir.Split, []),
    (`Guest.Functions.Whir.Squeezes, []),
    (`Guest.Functions.Whir.TableKeys, []),
    (`Guest.Functions.Whir.TableKeysLp, []),
    (`Guest.Functions.Whir.TableKeysLq, []),
    (`Guest.Functions.Whir.TableKeysLr, []),
    (`Guest.Functions.Whir.TailRun, [`opening_tail_round]),
    (`Guest.Functions.Whir.Template, []),
    (`Guest.Functions.Whir.Vanish, []),
    (`Guest.Functions.Whir.VanishCert, []),
    (`Guest.Functions.Whir.Witness, []),
    (`Guest.Functions.Eq.EqTree, []),
    (`Guest.Functions.Eq.MeaningP, []),
    (`Guest.Functions.Tables.Base, []),
    (`Guest.Functions.Tables.Basic, []),
    (`Guest.Functions.Tables.CoordPadding, []),
    (`Guest.Functions.Tables.GroupCert, []),
    (`Guest.Functions.Tables.InterfaceP, []),
    (`Guest.Functions.Tables.RunF, []),
    (`Guest.Functions.Tables.Squares, []),
    (`Guest.Functions.Tables.VerifyTablesComplete.Agree, []),
    (`Guest.Functions.Tables.VerifyTablesComplete.BStack, []),
    (`Guest.Functions.Selectors.IndexMle, []),
    (`Guest.Functions.Selectors.InterfaceP, []),
    (`Guest.Functions.Selectors.LayoutBasic, []),
    (`Guest.Functions.Gkr.EvalC, []),
    (`Guest.Functions.Gkr.Fs, []),
    (`Guest.Functions.Gkr.InterfaceP, []),
    (`Guest.Functions.Gkr.Round, []),
    (`Guest.Functions.Gkr.Spec, []),
    (`Guest.Functions.Gkr.SpecInv, []),
    (`Guest.Functions.KeccakGkr.Algebra, []),
    (`Guest.Functions.KeccakGkr.EqFrame, []),
    (`Guest.Functions.KeccakGkr.EqTreeC, []),
    (`Guest.Functions.KeccakGkr.FoldMath, []),
    (`Guest.Functions.KeccakGkr.FsComplete, []),
    (`Guest.Functions.KeccakGkr.InterfaceP, []),
    (`Guest.Functions.KeccakGkr.KFormMath, []),
    (`Guest.Functions.KeccakGkr.LayerCBlock, []),
    (`Guest.Functions.KeccakGkr.LayerRmfe, []),
    (`Guest.Functions.KeccakGkr.LayerSpec, []),
    (`Guest.Functions.KeccakGkr.Lib, []),
    (`Guest.Functions.KeccakGkr.Mask, []),
    (`Guest.Functions.KeccakGkr.ShiftMath, []),
    (`Guest.Functions.KeccakGkr.VkSpec, []),
    (`Guest.Functions.Da.DualMath, []),
    (`Guest.Functions.Main.FramesP, []),
    (`Guest.Functions.Main.IterK, []),
    (`Guest.Functions.Main.Plan, []),
    (`Guest.Functions.Terminal.Blocks, []),
    (`Guest.Functions.Terminal.Claims, []),
    (`Guest.Functions.Terminal.EqMath, []),
    (`Guest.Functions.Terminal.InterfaceP, []),
    (`Guest.Functions.Terminal.Layout, []),
    (`Guest.Functions.Terminal.Sum, []),
    (`Guest.Functions.Terminal.Template, []),
    (`Guest.Functions.Terminal.Weights, []),
    (`Guest.Functions.Placement.Common, []),
    (`Guest.Functions.Placement.CompleteBase, []),
    (`Guest.Functions.Placement.InterfaceP, []),
    (`Guest.Functions.Placement.Kappas, []),
    (`Guest.Functions.Ring.TargetMath, []),
    (`Guest.Functions.ForwardEval.Canon, []),
    (`Guest.Functions.ForwardEval.Eval, []),
    (`Guest.Functions.ForwardEval.FlatIte, []),
    (`Guest.Functions.ForwardEval.NotStored, []),
    (`Guest.Functions.VerifySub.RunId, []),
    (`Guest.Functions.VerifySub.Sizes, []),
    (`Guest.Functions.Common.Atoms, []),
    (`Guest.Functions.Common.HashPair, []),
    (`Guest.Functions.Common.Basic, []),
    (`Guest.Functions.Common.Loops, []),
    (`Guest.Functions.Common.MemSize, []),
    (`Guest.Functions.Common.Phase, []),
    (`Guest.Functions.Common.Run, []),
    (`Guest.Functions.Common.Sponge, []),
    (`Guest.Functions.Bits.Templates, []),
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
    (`Guest.Functions.FiatShamir.Message, some [], []),
    (`Guest.Functions.Sig, some [`main_loop2, `sp_wots, `verify_sig_lean_sphincs],
      [`Guest.Functions.Sig.Interface]),
    (W ++ `DataSpecP, some [], []), (W ++ `Data, none, []), (W ++ `HelperData, none, []),
    (`Guest.Functions.Opening.QueriesBody, none, []),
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
          only (see `Guest/Functions/FnFirewall.lean`)"
