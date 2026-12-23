/-
  LeanVM.Guest.CoreMode.Fam.PcsLevelTreeAt

  The entry set of `pcs_tree` written before a level's call of it and before `pcs_final`'s
  (`CoreMode.SemF.call`), for their core data.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.CoreMode.Fam.PcsLevelTree
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeDefs
public import LeanVM.Guest.B1.Pcs.LevelBody
public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeQ
import LeanVM.Protocol.Pcs.Ladder

/-!
# `pcs_level` and `pcs_final`: `SemF.call` at the tree

Each theorem is the last part of the `call` field of `CoreMode.SemF` at the function's call of
`pcs_tree`, whose entry set is `pcsTreeSem`'s, for any core data of the function on an honest frame
(`HonB`). Every cell is behind a windows pointer `level_positions` wrote, and its heap signature
guarantees it: the hypothesis `hwin` names the pointer runs in the signature of each pair's arm
(`FnReg.semPosts`), with the cells of the pair's windows and one more behind each pointer.

* `pcs_level_tree_at`: a row of `levelTable`, at a level's shape;
* `pcs_level0_tree`, `pcs_level_tree`: `pcs_level__L1_L6` and `pcs_level__L0_L5` at an honest
  instance, its shape the family's (`ShapeQ`);
* `pcs_final_tree`: `pcs_final` at an honest instance, its shape the last level's.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_level

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Whir (osParams)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs

public section

/-- The windows' cells of a pair's arm are written after its call: its windows, and one cell more.
-/
private theorem arm_written {Cf : CFun} {rd : Reader} {σ' : Val} {pre : List Ev}
    (hwin : ∀ p < pcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ p < pcsPairs, ∀ dargs drets,
      Ev.call (specId levelPositionsS [pairDepth p, pairCap p]) dargs drets ∈ pre → ∀ y,
      windowsPost (192 / pairDepth p) ((pairDepth p - pairCap p) / qw) rd
          ((dargs ++ drets).map σ') y →
        WrittenS Cf.sigOf Cf.H rd σ' (Cf.fn.params.map σ') pre y :=
  fun p hp _ _ hev _ hq ↦ windowsPost_written (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
    (Nat.lt_succ_self _) (hwin p hp) hev hq

/-- **A level's tree's entry set is written before its call**, for a row `e` of `levelTable`: for
core data of its function on an honest frame, at the shape of level `l` of `2^n` words, where the
heap signature of each pair's arm of `level_positions` has the windows' pointer runs. -/
theorem pcs_level_tree_at {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ' : Val}
    {e : ℕ × ℕ × FnId × FnId} (he : e ∈ levelTable) (hfind : coreProgram.find? e.2.2.1 = some Cf.fn)
    (hB : HonB img Cf fp σ') {n l : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hl : l < levelCount n)
    (hsh : LevelShapeAt img.read (σ' (.n 1)) n l)
    (hwin : ∀ p < pcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ pre args rets es vs, walk σ' Cf.fn.body = .ret (pre ++ Ev.call e.2.2.2 args rets :: es) vs →
      ∀ y, pcsTreeSem.pre img.read (args.map σ') y →
        WrittenS Cf.sigOf Cf.H img.read σ' (Cf.fn.params.map σ') pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨fn, hf, -, hbody⟩ := levelTable_ok e he
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hh := hB.holds _ _ hw
  rw [hbody] at hw
  exact tree_pre (List.all_eq_true.mp level_scans e he) hw hh h16 h32 hl hsh (arm_written hwin) hy

/-- **`pcs_level__L1_L6`'s obligation at its call of `pcs_tree__L1_L6`** (`SemF.call`'s last part,
the callee's entry set `pcsTreeSem`'s), at an honest instance, whose shape is level `0`'s
(`ShapeQ`). -/
theorem pcs_level0_tree {r : Ref} {I : Inst} (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree}
    (hIt : I.t = .node fn_idx% «pcs_level__L1_L6» σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? fn_idx% «pcs_level__L1_L6» = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ')
    (hwin : ∀ p < pcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ pre args rets es vs,
      walk σ' Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «pcs_tree__L1_L6» args rets :: es) vs →
      ∀ y, pcsTreeSem.pre r.img.read (args.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre y ∨
            SemW Cf r.img.read σ' pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨-, -, h3, -⟩ := hQ
  obtain ⟨n, hLA⟩ := h3 σ bufs kids hIt
  obtain ⟨h16, h32, hl, hsh⟩ := hLA.shape
  have hsh' : LevelShapeAt r.img.read (σ' (.n 1)) n 0 := by
    rw [hag (.n 1) (by show 1 < GB; unfold GB; omega)]
    exact hsh
  exact .inl (pcs_level_tree_at
    (e := (1, pcsFold0, fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_tree__L1_L6»))
        List.mem_cons_self hfind hB
    h16 h32 hl hsh' hwin pre args rets es vs hw y hy)

/-- **`pcs_level__L0_L5`'s obligation at its call of `pcs_tree__L0_L5`** (`SemF.call`'s last part,
the callee's entry set `pcsTreeSem`'s), at an honest instance, whose shape is a level's between the
first and the final one (`ShapeQ`). -/
theorem pcs_level_tree {r : Ref} {I : Inst} (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree}
    (hIt : I.t = .node fn_idx% «pcs_level__L0_L5» σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? fn_idx% «pcs_level__L0_L5» = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ')
    (hwin : ∀ p < pcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ pre args rets es vs,
      walk σ' Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «pcs_tree__L0_L5» args rets :: es) vs →
      ∀ y, pcsTreeSem.pre r.img.read (args.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre y ∨
            SemW Cf r.img.read σ' pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨-, -, -, h4, -⟩ := hQ
  obtain ⟨n, l, -, -, hLA⟩ := h4 σ bufs kids hIt
  obtain ⟨h16, h32, hl, hsh⟩ := hLA.shape
  have hsh' : LevelShapeAt r.img.read (σ' (.n 1)) n l := by
    rw [hag (.n 1) (by show 1 < GB; unfold GB; omega)]
    exact hsh
  exact .inl (pcs_level_tree_at
    (e := (0, pcsFold, fn_idx% «pcs_level__L0_L5», fn_idx% «pcs_tree__L0_L5»))
    (List.mem_cons_of_mem _ List.mem_cons_self)
        hfind hB h16 h32 hl hsh' hwin pre args rets es vs hw y hy)

/-- **`pcs_final`'s obligation at its call of `pcs_tree__L0_L5`** (`SemF.call`'s last part, the
callee's entry set `pcsTreeSem`'s), at an honest instance, whose shape is the last level's
(`ShapeQ`). -/
theorem pcs_final_tree {r : Ref} {I : Inst} (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree}
    (hIt : I.t = .node fn_idx% «pcs_final» σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? fn_idx% «pcs_final» = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ')
    (hwin : ∀ p < pcsPairs, ∀ q ∈
        windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR) :
    ∀ pre args rets es vs,
      walk σ' Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «pcs_tree__L0_L5» args rets :: es) vs →
      ∀ y, pcsTreeSem.pre r.img.read (args.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre y ∨
            SemW Cf r.img.read σ' pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨-, -, -, -, -, h6, -⟩ := hQ
  obtain ⟨n, hLA, -⟩ := h6 σ bufs kids hIt
  obtain ⟨h16, h32, hl, hsh⟩ := hLA.shape
  have hsh' : LevelShapeAt r.img.read (σ' (.n 1)) n (levelCount n - 1) := by
    rw [hag (.n 1) (by show 1 < GB; unfold GB; omega)]
    exact hsh
  obtain ⟨fn, hf, -, hbody⟩ := pcs_final_body
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hh := hB.holds _ _ hw
  rw [hbody] at hw
  exact .inl (tree_pre final_scan hw hh h16 h32 hl hsh' (arm_written hwin) hy)

end

end LeanVM.Guest.CoreMode.Own.pcs_level
