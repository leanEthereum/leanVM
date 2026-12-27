/-
  LeanVM.Guest.CoreMode.Fam.LeanPcsLevelTreeAt

  The entry set of `lean_pcs_tree` written before a level's call of it and before `lean_pcs_final`'s
  (`CoreMode.SemF.call`), for their core data.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.LeanPcsRecDefs
public import LeanVM.Guest.CoreMode.Fam.LeanPcsLevelTree
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
public import LeanVM.Guest.B1.LeanPcs.LevelBody
public import LeanVM.Guest.B1.LeanPcs.Final
public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreMode.Fam.LeanPcsLevelSemAt
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeQ
import LeanVM.Protocol.LeanPcs.Ladder

/-!
# `lean_pcs_level` and `lean_pcs_final`: `SemF.call` at the tree

Each theorem is the last part of the `call` field of `CoreMode.SemF` at the function's call of
`lean_pcs_tree`, whose entry set is `leanPcsTreeSem`'s, for any core data of the function on an honest frame
(`HonP`). Every cell is behind a windows pointer `level_positions` wrote, and its heap signature
guarantees it: the hypothesis `hwin` names the pointer runs in the signature of each pair's arm
(`FnReg.semPosts`), with the cells of the pair's windows and one more behind each pointer.

* `lean_pcs_level_tree`: a row of `levelTable` at an honest instance, its shape the family's (`ShapeQ`);
* `lean_pcs_final_tree`: `lean_pcs_final` at an honest instance, its shape the last level's.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_level

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Whir (osParams)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs

public section

/-- The windows' cells of a pair's arm are written after its call: its windows, and one cell more.
-/
private theorem arm_written {Cf : CFun} {rd : Reader} {σ' : Val} {pre : List Ev}
    (hwin : ∀ p < leanPcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ p < leanPcsPairs, ∀ dargs drets,
      Ev.call (specId levelPositionsS [pairDepth p, pairCap p]) dargs drets ∈ pre → ∀ y,
      windowsPost (192 / pairDepth p) ((pairDepth p - pairCap p) / qw) rd
          ((dargs ++ drets).map σ') y →
        WrittenS Cf.sigOf Cf.H rd σ' (Cf.fn.params.map σ') pre y :=
  fun p hp _ _ hev _ hq ↦ windowsPost_written (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
    (Nat.lt_succ_self _) (hwin p hp) hev hq

/-- **A level's obligation at its call of its tree** (`SemF.call`'s last part, the callee's entry
set `leanPcsTreeSem`'s), for a row `e` of `levelTable`: for core data of its function at an honest
instance, whose shape is the family's (`ShapeQ`), where the heap signature of each pair's arm of
`level_positions` has the windows' pointer runs. -/
theorem lean_pcs_level_tree {e : ℕ × ℕ × FnId × FnId} (he : e ∈ levelTable) {r : PRef} {I : Inst}
    (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node e.2.2.1 σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? e.2.2.1 = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonP r.img Cf σ')
    (hwin : ∀ p < leanPcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ pre args rets es vs, walk σ' Cf.fn.body = .ret (pre ++ Ev.call e.2.2.2 args rets :: es) vs →
      ∀ y, leanPcsTreeSem.pre r.img.read (args.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨n, l, h16, h32, hl, hsh⟩ := level_shape he hQ hIt hag
  obtain ⟨fn, hf, -, hbody⟩ := levelTable_ok e he
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hh := hB.holds _ _ hw
  rw [hbody] at hw
  exact tree_pre (List.all_eq_true.mp level_scans e he) hw hh h16 h32 (by omega) hsh
    (arm_written hwin) hy

/-- **`lean_pcs_final`'s obligation at its call of `lean_pcs_tree__L0_L5`** (`SemF.call`'s last part, the
callee's entry set `leanPcsTreeSem`'s), at an honest instance, whose shape is the last level's
(`ShapeQ`). -/
theorem lean_pcs_final_tree {r : PRef} {I : Inst} (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree}
    (hIt : I.t = .node fn_idx% «lean_pcs_final» σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? fn_idx% «lean_pcs_final» = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonP r.img Cf σ')
    (hwin : ∀ p < leanPcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ pre args rets es vs,
      walk σ' Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «lean_pcs_tree__L0_L5» args rets :: es) vs →
      ∀ y, leanPcsTreeSem.pre r.img.read (args.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre y ∨
            SemW Cf r.img.read σ' pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨-, -, -, -, -, h6, -⟩ := hQ
  obtain ⟨n, hLA, -⟩ := h6 σ bufs kids hIt
  obtain ⟨h16, h32, hl, hsh⟩ := hLA.shape
  have hsh' : LevelShapeAt r.img.read (σ' (.n 1)) n (levelCount n - 1) := by
    rw [hag (.n 1) (by show 1 < GB; unfold GB; omega)]
    exact hsh
  obtain ⟨fn, hf, -, hbody⟩ := lean_pcs_final_body
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hh := hB.holds _ _ hw
  rw [hbody] at hw
  exact .inl (tree_pre final_scan hw hh h16 h32 hl hsh' (arm_written hwin) hy)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_level
