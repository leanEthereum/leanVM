/-
  LeanVM.Guest.B1.Pcs.FinalNode

  `pcs_final`'s node at a valuation: its eight calls, and its shape, its pops and its exactness
  from its callees'.
-/

module

public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.B1.Pcs.PlacedNode
import LeanVM.Guest.Exact.Free

/-!
# `pcs_final`'s node

`completeAt_flatGRBK` gives `pcs_final`'s tree as the node at its honest valuation, every callee's
tree of one predicate. Here that node is read: its callees are the eight of `finalShp`, in call
order, so a predicate that names each callee's function gives the node's shape, its pops and its
exactness (`placedT_flat`).

* `finalFlat_cflat`, `finalFlat_flatND`, `finalFlat_noLoadIte`, `finalFlat_pops`,
  `finalFlat_calls`, `finalFlat_taken`: the body before its `ret` is flat, pops nothing itself and
  sets up eight frames.
* `finalKidNames`, `finalKidShps`, `finalKidPops`: the callees' functions, shapes and pops;
  `FinalKidT`: a tree named as callee `j` is placed at callee `j`'s shape and pops.
* **`finalNode_placedT`**: a valid node at a valuation whose dispatches are in range, at the
  level's three selectors, its path's events exact and its callees' trees of `FinalKidT`, is placed
  at `finalShp n (levelCount n - 1)`, popping the level's Merkle hints.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

/-! ## The body before its `ret` -/

theorem finalFlat_cflat : finalFlat.all LeanVM.Core.Stmt.flat = true := rfl

theorem finalFlat_flatND : finalFlat.all Digest.flatND = true := rfl

theorem finalFlat_noLoadIte : finalFlat.all noLoadIte = true := rfl

/-- The body pops nothing itself: its skeleton is its eight frames. -/
theorem finalFlat_pops : finalFlat.filterMap Digest.popSD = List.replicate 8 none := rfl

/-- The eight frames' functions: the dispatches' arms by their selectors' exponents. -/
theorem finalFlat_calls (σ : Val) :
    (flatCalls finalFlat σ).map (·.f) =
      [foldArms.getD (logG (σ (.n 8))) 0, messageArms.getD (logG (σ (.n 4))) 0,
        positionsArms.getD (logG (σ (.n 10))) 0,
        (scaledTable.map (·.2)).getD (logG (σ (.n 4))) 0, fn_idx% «pcs_tree__L0_L5»,
        (finalFoldsTable.map (·.2.1)).getD (logG (σ (.n 4))) 0,
        (closingTable.map (·.2)).getD (logG (σ (.n 4))) 0,
        (foldFinalMsgNames.map (·.1)).getD (logG (σ (.n 4))) 0] :=
  rfl

/-- Every frame is entered. -/
theorem finalFlat_taken (σ : Val) :
    (flatCalls finalFlat σ).map (·.taken) = List.replicate 8 true := rfl

/-! ## The callees -/

/-- **The callees' functions** at the final level of `2^n` words, in call order. -/
def finalKidNames (n : ℕ) : List FnId :=
  [foldArms.getD (levelFoldGrind n (levelCount n - 1)) 0,
    messageArms.getD (residualVars n - 1) 0,
    positionsArms.getD (levelPair n (levelCount n - 1)) 0,
    (scaledTable.map (·.2)).getD (residualVars n - 1) 0, fn_idx% «pcs_tree__L0_L5»,
    (finalFoldsTable.map (·.2.1)).getD (residualVars n - 1) 0,
    (closingTable.map (·.2)).getD (residualVars n - 1) 0,
    (foldFinalMsgNames.map (·.1)).getD (residualVars n - 1) 0]

/-- **The callees' shapes**: `finalShp`'s. -/
def finalKidShps (n : ℕ) : List Shp :=
  [armShp pcsFoldArms (levelFoldGrind n (levelCount n - 1)) [(5, levelFold (levelCount n - 1))],
    armShp pcsMessageArms (residualVars n - 1) [],
    armShp pcsPositionsArms (levelPair n (levelCount n - 1))
      [(4, levelSqueezes n (levelCount n - 1))],
    armShp pcsScaledArms (residualVars n - 1) [],
    treeShp n (levelCount n - 1),
    armShp pcsFinalFoldsArms (residualVars n - 1) [(2, levelQueries n (levelCount n - 1))],
    armShp pcsClosingArms (residualVars n - 1) [],
    armShp pcsFoldMsgArms (residualVars n - 1) []]

/-- **The callees' pops**: the tree's alone, the level's Merkle hints. -/
def finalKidPops (n : ℕ) (openings : List LeanPcs.Opening) : List (List Pop) :=
  [[], [], [], [], Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings, [], [], []]

/-- **The callees' predicate**: a tree named as callee `j` is placed at callee `j`'s shape and
pops. -/
def FinalKidT (openings : List LeanPcs.Opening) (n : ℕ) (rd : Reader) (t : Tree) : Prop :=
  KidT (finalKidNames n) (finalKidShps n) (finalKidPops n openings) rd t

/-! ## The node -/

/-- **`pcs_final`'s node is placed at its shape**, at the final level of `2^n` words: a valid node
at a valuation whose dispatches are in range, at the level's three selectors, its path's events
exact and its callees' trees of `FinalKidT`, has the shape `finalShp n (levelCount n - 1)`, pops
the level's Merkle hints and is exact at every node. -/
theorem finalNode_placedT {n : ℕ} (openings : List LeanPcs.Opening)
    (hnd : (finalKidNames n).Nodup)
    {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «pcs_final» σ bufs ks).Valid coreProgram rd args rets)
    (hdo : ∀ s ∈ finalFlat, DispOk σ s)
    (hex : ∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ)
    (h8 : logG (σ (.n 8)) = levelFoldGrind n (levelCount n - 1))
    (h4 : logG (σ (.n 4)) = residualVars n - 1)
    (h10 : logG (σ (.n 10)) = levelPair n (levelCount n - 1))
    (hK : KidsT (flatCalls finalFlat σ) (List.replicate 8 (FinalKidT openings n rd)) ks) :
    PlacedT (finalShp n (levelCount n - 1))
      (Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings) rd
      (Memory.Tree.node fn_idx% «pcs_final» σ bufs ks) := by
  obtain ⟨fn, hfind, -, hbody⟩ := pcs_final_body
  have hb : fn.body = finalFlat ⧺ [.ret [.n 116, .n 117]] := hbody
  have hw : walk σ fn.body = .ret (finalFlat.flatMap (flEvs σ)) [.n 116, .n 117] :=
    hb ▸ walk_flat σ [.n 116, .n 117] _ finalFlat_cflat hdo
  have hpops : Main.spliceS rd σ (finalFlat.filterMap Digest.popSD) (finalKidPops n openings) =
      Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings := by
    rw [finalFlat_pops, Digest.spliceS_nones]
    simp only [finalKidPops, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.nil_append]
  rw [← hpops]
  show PlacedT (.node fn_idx% «pcs_final» _ (finalKidShps n)) _ _ _
  exact placedT_flat hfind hb finalFlat_cflat finalFlat_flatND hv hdo
    (exactAt_of_walk hfind hw hex) (kidsSame_of_nodup hnd _ _)
    (by rw [finalFlat_calls, h8, h4, h10]; rfl) rfl hK (forall₂_taken (finalFlat_taken σ)) _

end
end LeanVM.Guest.B1.Pcs
