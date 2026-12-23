/-
  LeanVM.Guest.CoreMode.Fam.PcsLevelSemAt

  The return sets of `pcs_level` and `pcs_final` written at return (`CoreMode.SemF.ret`), for their
  core data.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.CoreMode.Fam.PcsStaticRuns
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeDefs
public import LeanVM.Guest.B1.Pcs.LevelBody
public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreMode.Fam.PcsLevelSem
import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeQ
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.Pcs.Ladder

/-!
# `pcs_level` and `pcs_final`: `SemF.ret`

Each theorem is the `ret` field of `CoreMode.SemF` at the function's return set, for any core data
of the function on an honest frame (`HonB`). Every cell is written by a callee, whose heap signature
guarantees it: the hypotheses name those cells and runs in the callees' signatures
(`FnReg.semPosts`).

* `countRun b off c`: the run of the cells `off + j` behind slot `b`, `j` below the exponent of slot
  `c`'s word: `pcs_fold_rounds`' challenges (`countRun 3 0 5`), `pcs_tree`'s folds
  (`countRun 0 qFold 3`);
* `pcs_final_ret`: `finalPost`;
* `pcs_level_ret_at`: `levelPost folds` for a row of `levelTable`, at a level's shape before the
  final one;
* `pcs_level0_ret`, `pcs_level_ret`: `levelPost 0` of `pcs_level__L1_L6` and `levelPost pcsFold` of
  `pcs_level__L0_L5` at an honest instance, its shape the family's (`ShapeQ`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_level

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Whir (osParams)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs

@[expose] public section

/-- **The run of the cells `off + j` behind slot `b`**, `j` below the exponent of slot `c`'s word.
-/
def countRun (b off c : ℕ) : CRun := ⟨⟨[(b, 1)], off⟩, 1, .num 0, .val c⟩

end

public section

/-! ## The callees' cells -/

/-- **A cell of a counted run**: cell `off + j` behind slot `b`, `j < m`, where slot `c` holds
`g^m`. -/
theorem countRun_set {ws : List E} {b off c m j : ℕ} (hc : slotW ws c = gen ^ m) (hm : m < 2 ^ 32)
    (hj : j < m) :
    (countRun b off c).Set (slotW ws) ((slotW ws b).limb 0 * addressOfIndex (off + j)) := by
  refine ⟨0, m, j, ?_, ?_, Nat.zero_le _, hj, ?_⟩
  · simp only [countRun, idxC, CCell.valW, prodW, one_mul]
    exact rep_of (by decide)
  · have hv : CCell.valW (slotW ws) { bases := [(c, 1)], off := 0 } = ofK (addressOfIndex m) := by
      simp only [CCell.valW, prodW, pow_one, mul_one, hc]
      rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, Value.gen_pow_eq_ofK]
    simp only [countRun, idxC, baseC]
    rw [hv]
    exact rep_of (lt_trans hm (by decide))
  · simp only [countRun, CCell.valW, prodW, pow_one, mul_one, one_mul]
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
        addressOfIndex, ← pow_add]

/-- The address of cell `j` behind slot `b`. -/
theorem cellAddr (ws : List E) (b j : ℕ) :
    (⟨[(b, 1)], j⟩ : CCell).addrW (slotW ws) = (slotW ws b).limb 0 * addressOfIndex j := by
  simp only [CCell.addrW, CCell.valW, prodW, pow_one, mul_one]
  rw [B1.limb0_mul_ofK]

variable {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {g : FnId}
  {args rets : List V}

/-- **The fold rounds' challenges** (`foldRoundsPost`, at the call's words) are written after the
call, where the callee's heap signature has the run of `alphas` up to `rounds_g`'s exponent. -/
theorem foldRoundsPost_written (hq : countRun 3 0 5 ∈ (sigOf g).postR)
    (he : Ev.call g args rets ∈ es) {y : K} (hy : foldRoundsPost rd ((args ++ rets).map σ) y) :
    WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨r, hr, h5, j, hj, rfl⟩ := hy
  have h := countRun_set (ws := (args ++ rets).map σ) (b := 3) (off := 0) h5 hr hj
  rw [Nat.zero_add] at h
  exact writtenS_run he hq h

/-- **The folds a tree leaves** are written after its call, where its heap signature has the run of
the fold cells of `queries` up to `n_g`'s exponent. -/
theorem treeFolds_written (hq : countRun 0 qFold 3 ∈ (sigOf g).postR)
    (he : Ev.call g args rets ∈ es) {y : K}
    (hy : ∃ m < 2 ^ 32, ((args ++ rets).map σ).getD 3 0 = gen ^ m ∧
      Folds (((args ++ rets).map σ).getD 0 0) m y) : WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨m, hm, h3, j, hj, rfl⟩ := hy
  exact writtenS_run he hq
      (countRun_set (ws := (args ++ rets).map σ) (b := 0) (off := qFold) h3 hm hj)

/-- **The closing's challenges** (`pointPost 3 n`, at the call's words) are written after the call,
where the callee's heap signature has the `n` cells behind `tail`. -/
theorem closingPost_written {n : ℕ} (hc : ∀ j < n, (⟨[(3, 1)], j⟩ : CCell) ∈ (sigOf g).post)
    (he : Ev.call g args rets ∈ es) {y : K} (hy : pointPost 3 n rd ((args ++ rets).map σ) y) :
    WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨j, hj, rfl⟩ := hy
  have h := writtenS_cell (sigOf := sigOf) (H := H) (rd := rd) (σ := σ) (ws0 := ws0) he (hc j hj)
  rw [cellAddr] at h
  exact h

/-! ## The final level -/

/-- **`pcs_final`'s return set is written at its return** (`SemF.ret` at `finalPost`): for core data
of it on an honest frame, where the heap signature of each fold arm has the challenges' run and that
of the closing's arm `k` the `k + 1` cells behind `tail`. -/
theorem pcs_final_ret {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ' : Val}
    (hfind : coreProgram.find? fn_idx% «pcs_final» = some Cf.fn) (hB : HonB img Cf fp σ')
    (hfold : ∀ g ∈ foldArms, countRun 3 0 5 ∈ (Cf.sigOf g).postR)
    (hclos : ∀ k (hk : k < closingTable.length), ∀ j < k + 1,
      (⟨[(3, 1)], j⟩ : CCell) ∈ (Cf.sigOf closingTable[k].2).post) :
    ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ y,
      finalPost img.read (Cf.fn.params.map σ' ++ vs.map σ') y →
        WrittenS Cf.sigOf Cf.H img.read σ' (Cf.fn.params.map σ') es y ∨ SemW Cf img.read σ' es y ∨
          (faNeed Cf = true ∧ FAW σ' Cf.H.fas es y) := by
  intro es vs hw y hy
  obtain ⟨fn, hf, hpar, hbody⟩ := pcs_final_body
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hh := hB.holds es vs hw
  rw [hbody] at hw
  rw [hpar] at hy
  exact .inl
      (final_ret (G := fun y ↦ WrittenS Cf.sigOf Cf.H img.read σ' (Cf.fn.params.map σ') es y) hw hh
    (fun g hg _ _ hev _ hp ↦ foldRoundsPost_written (hfold g hg) hev hp)
    (fun k hk _ _ hev _ hp ↦ closingPost_written (hclos k hk) hev hp) hy)

/-! ## A level before the final one -/

/-- **A level's return set is written at its return**, for a row `e` of `levelTable`: for core data
of its function on an honest frame, at the shape of level `l` of `2^n` words before the final one,
where the heap signatures of the fold arms, of the out-of-domain point's arms, of the positions'
arms and of the tree have the runs; the point's two smallest arms state its cells one by one
(`hoodC`), the others its run (`hoodR`). -/
theorem pcs_level_ret_at {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ' : Val}
    {e : ℕ × ℕ × FnId × FnId} (he : e ∈ levelTable) (hfind : coreProgram.find? e.2.2.1 = some Cf.fn)
    (hB : HonB img Cf fp σ') {n l : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hl : l + 1 < levelCount n)
    (hsh : LevelShapeAt img.read (σ' (.n 1)) n l)
    (hfold : ∀ g ∈ foldArms, countRun 3 0 5 ∈ (Cf.sigOf g).postR)
    (hoodC : ∀ m < 2, ∀ j < m + pcsMuMin, (⟨[(2, 1)], j⟩ : CCell) ∈
        (Cf.sigOf (spfName (m + pcsMuMin))).post)
    (hoodR : ∀ m < pcsMus, 2 ≤ m → slotRun 2 (m + pcsMuMin) ∈
        (Cf.sigOf (spfName (m + pcsMuMin))).postR)
    (hpos : ∀ p < pcsPairs, ∀ q ∈ positionsRuns (192 / pairDepth p),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postR)
    (htree : countRun 0 qFold 3 ∈ (Cf.sigOf e.2.2.2).postR) :
    ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ y,
      levelPost e.2.1 img.read (Cf.fn.params.map σ' ++ vs.map σ') y →
        WrittenS Cf.sigOf Cf.H img.read σ' (Cf.fn.params.map σ') es y := by
  intro es vs hw y hy
  obtain ⟨fn, hf, hpar, hbody⟩ := levelTable_ok e he
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hrow := List.all_eq_true.mp levelRows_ok e he
  simp only [levelRowOk, Bool.and_eq_true, Nat.blt_eq] at hrow
  obtain ⟨⟨hFb, hend⟩, hf64⟩ := hrow
  have hh := hB.holds es vs hw
  rw [hbody] at hw
  rw [hpar] at hy
  exact level_ret (G := fun y ↦ WrittenS Cf.sigOf Cf.H img.read σ' (Cf.fn.params.map σ') es y)
      (of_endsRet hend)
    (flatC_of_all hFb) hf64 hw hh h16 h32 hl hsh
    (fun g hg _ _ hev _ hp ↦ foldRoundsPost_written (hfold g hg) hev hp)
    (fun m hm _ _ hev _ hp ↦
      if h2 : m < 2 then pointPost_written_cells (hoodC m h2) hev hp
      else pointPost_written (by unfold pcsMus at hm; unfold pcsMuMin; omega)
          (hoodR m hm (Nat.le_of_not_lt h2))
        hev hp)
    (fun p hp _ _ hev _ hq ↦ positionsPost_written
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)) (hpos p hp) hev hq)
    (fun _ _ hev _ hq ↦ treeFolds_written htree hev hq) hy

/-- **`pcs_level__L1_L6`'s return set is written at its return** (`SemF.ret` at `levelPost 0`), at
an honest instance, whose shape is level `0`'s (`ShapeQ`). -/
theorem pcs_level0_ret {r : Ref} {I : Inst} (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree}
    (hIt : I.t = .node fn_idx% «pcs_level__L1_L6» σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? fn_idx% «pcs_level__L1_L6» = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ')
    (hfold : ∀ g ∈ foldArms, countRun 3 0 5 ∈ (Cf.sigOf g).postR)
    (hoodC : ∀ m < 2, ∀ j < m + pcsMuMin, (⟨[(2, 1)], j⟩ : CCell) ∈
        (Cf.sigOf (spfName (m + pcsMuMin))).post)
    (hoodR : ∀ m < pcsMus, 2 ≤ m → slotRun 2 (m + pcsMuMin) ∈
        (Cf.sigOf (spfName (m + pcsMuMin))).postR)
    (hpos : ∀ p < pcsPairs, ∀ q ∈ positionsRuns (192 / pairDepth p),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postR)
    (htree : countRun 0 qFold 3 ∈ (Cf.sigOf fn_idx% «pcs_tree__L1_L6»).postR) :
    ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ y,
      levelPost 0 r.img.read (Cf.fn.params.map σ' ++ vs.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') es y ∨
            SemW Cf r.img.read σ' es y ∨
          (faNeed Cf = true ∧ FAW σ' Cf.H.fas es y) := by
  intro es vs hw y hy
  obtain ⟨-, -, h3, -⟩ := hQ
  obtain ⟨n, hLA⟩ := h3 σ bufs kids hIt
  obtain ⟨h16, h32, -, hsh⟩ := hLA.shape
  have hsh' : LevelShapeAt r.img.read (σ' (.n 1)) n 0 := by
    rw [hag (.n 1) (by show 1 < GB; unfold GB; omega)]
    exact hsh
  have hc := (levelCount_bounds h16 h32).1
  exact .inl (pcs_level_ret_at
    (e := (1, pcsFold0, fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_tree__L1_L6»))
        List.mem_cons_self hfind hB
    h16 h32 (by omega) hsh' hfold hoodC hoodR hpos htree es vs hw y (levelPost_zero pcsFold0 hy))

/-- **`pcs_level__L0_L5`'s return set is written at its return** (`SemF.ret` at
`levelPost pcsFold`), at an honest instance, whose shape is a level's between the first and the
final one (`ShapeQ`). -/
theorem pcs_level_ret {r : Ref} {I : Inst} (hQ : ShapeQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree}
    (hIt : I.t = .node fn_idx% «pcs_level__L0_L5» σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? fn_idx% «pcs_level__L0_L5» = some Cf.fn) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ')
    (hfold : ∀ g ∈ foldArms, countRun 3 0 5 ∈ (Cf.sigOf g).postR)
    (hoodC : ∀ m < 2, ∀ j < m + pcsMuMin, (⟨[(2, 1)], j⟩ : CCell) ∈
        (Cf.sigOf (spfName (m + pcsMuMin))).post)
    (hoodR : ∀ m < pcsMus, 2 ≤ m → slotRun 2 (m + pcsMuMin) ∈
        (Cf.sigOf (spfName (m + pcsMuMin))).postR)
    (hpos : ∀ p < pcsPairs, ∀ q ∈ positionsRuns (192 / pairDepth p),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postR)
    (htree : countRun 0 qFold 3 ∈ (Cf.sigOf fn_idx% «pcs_tree__L0_L5»).postR) :
    ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ y,
      levelPost pcsFold r.img.read (Cf.fn.params.map σ' ++ vs.map σ') y →
        WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') es y ∨
            SemW Cf r.img.read σ' es y ∨
          (faNeed Cf = true ∧ FAW σ' Cf.H.fas es y) := by
  intro es vs hw y hy
  obtain ⟨-, -, -, h4, -⟩ := hQ
  obtain ⟨n, l, -, hl, hLA⟩ := h4 σ bufs kids hIt
  obtain ⟨h16, h32, -, hsh⟩ := hLA.shape
  have hsh' : LevelShapeAt r.img.read (σ' (.n 1)) n l := by
    rw [hag (.n 1) (by show 1 < GB; unfold GB; omega)]
    exact hsh
  exact .inl (pcs_level_ret_at
    (e := (0, pcsFold, fn_idx% «pcs_level__L0_L5», fn_idx% «pcs_tree__L0_L5»))
    (List.mem_cons_of_mem _ List.mem_cons_self)
        hfind hB h16 h32 hl hsh' hfold hoodC hoodR hpos htree es vs hw y hy)

end

end LeanVM.Guest.CoreMode.Own.pcs_level
