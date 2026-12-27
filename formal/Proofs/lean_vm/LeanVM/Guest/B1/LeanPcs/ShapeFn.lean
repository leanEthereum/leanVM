/-
  LeanVM.Guest.B1.LeanPcs.ShapeFn

  B1 for `lean_pcs_shape` (17 specializations): the shape record of a size.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Records
public import LeanVM.Core.Pow
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Family
public import LeanVM.Core.StmtsAppend

/-!
# `lean_pcs_shape`

`lean_pcs_shape__L{i}(shape)` (`LeanVM/Guest/Program/`) writes the shape record of the opening of
`2^(LEAN_PCS_MIN_VARIABLES + i)` words and returns `0`. Its body is one constant `g^e` and one store a
cell, the cells read from the `LEAN_PCS_*` tables:

* `shapeFns`: the specializations, by `i`: the arms of `lean_pcs_open`'s dispatch;
* `shapeCells i`: the cells it writes, each an offset from `shape` and an exponent, in the body's
  order: the head's three, then a level's eight and, before the final level, two more;
* `shapeBody i`: the template, and `lean_pcs_shape_found`, the kernel's check of the seventeen
  specializations against it;
* **`lean_pcs_shape_holds`**: the relation is `rets = [0]` and each cell holding its power of `g`;
* **`lean_pcs_shape_sound`**: the relation gives the shape record of the size (`ShapeAt`), the tables'
  rows being the verifier's levels (`sizeTables`, `levelTables`); `shapeAt_iff` equates the record with the
  cells.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-! ## The specializations and their cells -/

/-- `lean_pcs_shape`'s specializations, by the size from `LEAN_PCS_MIN_VARIABLES`. -/
def shapeFns : List FnId :=
  [fn_idx% «lean_pcs_shape__L0», fn_idx% «lean_pcs_shape__L1», fn_idx% «lean_pcs_shape__L2»,
    fn_idx% «lean_pcs_shape__L3», fn_idx% «lean_pcs_shape__L4», fn_idx% «lean_pcs_shape__L5»,
    fn_idx% «lean_pcs_shape__L6», fn_idx% «lean_pcs_shape__L7», fn_idx% «lean_pcs_shape__L8»,
    fn_idx% «lean_pcs_shape__L9», fn_idx% «lean_pcs_shape__L10», fn_idx% «lean_pcs_shape__L11»,
    fn_idx% «lean_pcs_shape__L12», fn_idx% «lean_pcs_shape__L13», fn_idx% «lean_pcs_shape__L14»,
    fn_idx% «lean_pcs_shape__L15», fn_idx% «lean_pcs_shape__L16»]

/-- The levels of size index `i`, as the guest's table holds them. -/
def shapeLevels (i : ℕ) : ℕ := leanPcsTab Data.arr_LEAN_PCS_LEVELS i

/-- The head's cells of size index `i`: offset and exponent. -/
def shapeHeadCells (i : ℕ) : List (ℕ × ℕ) :=
  [(shMid, shapeLevels i - 2), (shYr, leanPcsTab Data.arr_LEAN_PCS_YR i - 1),
    (shRest, leanPcsMinVars + i - leanPcsFold0)]

/-- Level `l`'s cells of size index `i`, in the body's order: offset and exponent, from the row
`r` of the per-level tables. -/
def shapeRowCells (r at' : ℕ) (last : Bool) : List (ℕ × ℕ) :=
  [(at' + lsQ, leanPcsTab Data.arr_LEAN_PCS_Q r), (at' + lsQb, leanPcsTab Data.arr_LEAN_PCS_Q r / leanPcsResBatch),
    (at' + lsQr, leanPcsTab Data.arr_LEAN_PCS_Q r % leanPcsResBatch),
    (at' + lsSqz, leanPcsTab Data.arr_LEAN_PCS_SQZ r - 2), (at' + lsGrind, leanPcsTab Data.arr_LEAN_PCS_GRIND r),
    (at' + lsPair, leanPcsTab Data.arr_LEAN_PCS_PAIR r), (at' + lsW, leanPcsTab Data.arr_LEAN_PCS_W r - 1),
    (at' + lsCap, leanPcsTab Data.arr_LEAN_PCS_CAPD r - leanPcsCapMin)] ++
  bif last then [] else
    [(at' + lsMusel, leanPcsTab Data.arr_LEAN_PCS_MU r - leanPcsMuMin), (at' + lsMu, leanPcsTab Data.arr_LEAN_PCS_MU r)]

/-- Level `l`'s cells of size index `i`. -/
def shapeLevelCells (i l : ℕ) : List (ℕ × ℕ) :=
  shapeRowCells (i * leanPcsMaxLevels + l) (leanPcsHead + leanPcsLs * l) (l + 1 == shapeLevels i)

/-- **The cells `lean_pcs_shape__L{i}` writes**, in the body's order. -/
def shapeCells (i : ℕ) : List (ℕ × ℕ) :=
  shapeHeadCells i ++ ((List.range (shapeLevels i)).map (shapeLevelCells i)).flatten

/-! ## The template -/

/-- Cell `j` of `cells`: its constant into the value `1 + j`, stored at its offset. -/
def shapeBlk (cells : List (ℕ × ℕ)) (j : ℕ) : List Stmt :=
  [.atom (.const (.n (1 + j)) (word (Pow.gpowM (cells.getD j (0, 0)).2) 0)),
    .atom (.load (.n (1 + j)) (.n 0) (cells.getD j (0, 0)).1)]

/-- The body that writes `cells` and returns `0`. -/
def shapeBodyOf (cells : List (ℕ × ℕ)) : List Stmt :=
  ((List.range cells.length).map (shapeBlk cells)).flatten ⧺
    [.atom (.const (.n (1 + cells.length)) (word 0 0)), .ret [.n (1 + cells.length)]]

/-- **`lean_pcs_shape__L{i}(shape)`.** -/
def shapeBody (i : ℕ) : List Stmt := shapeBodyOf (shapeCells i)

/-- The deployed `lean_pcs_shape__L{i}`, `i < 17`, are the template. -/
private theorem lean_pcs_shape_found :
    coreRunB (idxs% «lean_pcs_shape__L» 0 17) (shapeFns.getD · 0) (shapeB [.n 0] shapeBody) = true := by
  decide +kernel

/-- Every exponent of a cell is below `2^20`, where `Pow.gpowM` is `g^e`. -/
private theorem shapeCells_lt :
    ((List.range 17).all fun i ↦ (shapeCells i).all fun c ↦ Nat.blt c.2 1048576) = true := by
  decide +kernel

theorem shapeCells_exp_lt {i : ℕ} (hi : i < 17) {c : ℕ × ℕ} (hc : c ∈ shapeCells i) :
    c.2 < 2 ^ 20 :=
  Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp shapeCells_lt i (List.mem_range.mpr hi))
    c hc)

/-! ## The relation -/

/-- **The relation of a body that writes `cells`**: it returns `0` and each cell holds its
constant. -/
theorem shapeBodyOf_iff {P : Core.Program} {f : FnId} {fn : Fn} (hfind : P.find? f = some fn)
    (hparams : fn.params = [.n 0]) {cells : List (ℕ × ℕ)} (hbody : fn.body = shapeBodyOf cells)
    (rd : Reader) (shape : E) (rets : List E) :
    P.Rel rd f [shape] rets ↔ rets = [0] ∧
      ∀ j < cells.length, LoadHolds rd shape (cells.getD j (0, 0)).1
        (word (Pow.gpowM (cells.getD j (0, 0)).2) 0) := by
  rw [rel_iff_sem hfind, hbody, hparams, shapeBodyOf]
  simp only [holdsList_append, holdsList_range_flatten cells.length (shapeBlk cells) (fun _ ↦ rfl),
    shapeBlk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, word_zero,
    and_true]
  constructor
  · rintro ⟨σ, hp, hblk, h0, hret⟩
    obtain rfl : σ (.n 0) = shape := List.head_eq_of_cons_eq hp
    refine ⟨by rw [← hret, h0], fun j hj ↦ ?_⟩
    obtain ⟨hc, hl⟩ := hblk j hj
    rw [← hc]
    exact hl
  · rintro ⟨rfl, hcells⟩
    let σ : Val := fun v ↦
      if v.idx = 0 then shape
      else if v.idx ≤ cells.length then word (Pow.gpowM (cells.getD (v.idx - 1) (0, 0)).2) 0
      else 0
    have e0 : σ (.n 0) = shape := ite_eq_left rfl
    have ej : ∀ j < cells.length,
        σ (.n (1 + j)) = word (Pow.gpowM (cells.getD j (0, 0)).2) 0 := fun j hj ↦ by
      show (if 1 + j = 0 then _ else if 1 + j ≤ cells.length then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have el : σ (.n (1 + cells.length)) = 0 := by
      show (if 1 + cells.length = 0 then _ else if 1 + cells.length ≤ cells.length then _ else _) =
        _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨σ, by rw [e0], fun j hj ↦ ⟨ej j hj, ?_⟩, el, by rw [el]⟩
    rw [e0, ej j hj]
    exact hcells j hj

/-- **`lean_pcs_shape`'s core IR is its cells**, every specialization: it returns `0` and each cell of
`shapeCells i` holds its power of `g`. -/
theorem lean_pcs_shape_holds {i : ℕ} (hi : i < shapeFns.length) (rd : Reader) (shape : E)
    (rets : List E) :
    coreProgram.Rel rd (shapeFns.getD i 0) [shape] rets ↔
      rets = [0] ∧ ∀ c ∈ shapeCells i, LoadHolds rd shape c.1 (gen ^ c.2) := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape lean_pcs_shape_found (i := i) hi
  rw [shapeBodyOf_iff hf hp hb]
  refine and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have := h j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      word_gpowM (shapeCells_exp_lt hi (List.getElem_mem hj))] at this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      word_gpowM (shapeCells_exp_lt hi (List.getElem_mem hj))]
    exact h _ (List.getElem_mem hj)

/-! ## The record -/

/-- A level's cells are among the size's. -/
theorem shapeLevelCells_sub {i l : ℕ} (hl : l < shapeLevels i) {c : ℕ × ℕ}
    (hc : c ∈ shapeLevelCells i l) : c ∈ shapeCells i :=
  List.mem_append_right _ (List.mem_flatten.mpr
    ⟨_, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩, hc⟩)

/-- **A level's cells are its row of the shape record**: level `l` of `2^n` words. -/
theorem levelShapeAt_iff {n l : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hl : l < levelCount n)
    (rd : Reader) (shape : E) :
    (∀ c ∈ shapeLevelCells (n - leanPcsMinVars) l, LoadHolds rd shape c.1 (gen ^ c.2)) ↔
      LevelShapeAt rd (levelShapePtr shape l) n l := by
  have hlev := (sizeTables h16 h32).levels_eq
  have hT := levelTables h16 h32 hl
  have hq := hT.queries_eq
  have hgr := hT.grind_eq
  have hcap := hT.capDepth_eq
  have hw := hT.windows_eq
  have hsq := hT.squeezes_eq
  have hmu := hT.vars_eq
  have hrow : (n - leanPcsMinVars) * leanPcsMaxLevels + l = leanPcsRow n l := rfl
  have hpair : leanPcsTab Data.arr_LEAN_PCS_PAIR (leanPcsRow n l) = levelPair n l := rfl
  simp only [shapeLevelCells, shapeRowCells, shapeLevels, hrow, hlev, hq, hgr, hcap, hw, hsq, hmu,
    hpair, LevelShapeAt, levelShapePtr, loadHolds_mul_gen_pow, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_imp, forall_and, forall_eq]
  by_cases hlast : l + 1 = levelCount n
  · have hb : (l + 1 == levelCount n) = true := beq_iff_eq.mpr hlast
    have hn : ¬ l + 1 < levelCount n := by omega
    simp only [hb, Bool.cond_true, List.not_mem_nil, false_imp_iff, implies_true, and_true, hn]
  · have hb : (l + 1 == levelCount n) = false := beq_false_of_ne hlast
    have hn : l + 1 < levelCount n := by omega
    simp only [hb, Bool.cond_false, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, hn, true_imp_iff, and_assoc]

/-- **The size's cells are its shape record.** -/
theorem shapeAt_iff {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (rd : Reader) (shape : E) :
    (∀ c ∈ shapeCells (n - leanPcsMinVars), LoadHolds rd shape c.1 (gen ^ c.2)) ↔
      ShapeAt rd shape n := by
  have hrow := sizeTables h16 h32
  have hlev := hrow.levels_eq
  have hyr := hrow.yr_eq
  have hsl : shapeLevels (n - leanPcsMinVars) = levelCount n := hlev
  have hn : leanPcsMinVars + (n - leanPcsMinVars) = n := Nat.add_sub_cancel' h16
  rw [ShapeAt, shapeCells]
  simp only [List.mem_append, or_imp, forall_and, List.mem_flatten, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, hsl]
  refine and_congr ?_ ⟨fun h l hl ↦ (levelShapeAt_iff h16 h32 hl rd shape).mp fun c hc ↦
    h c _ l hl rfl hc, fun h c _ l hl hcs hc ↦ ?_⟩
  · simp only [shapeHeadCells, hsl, hyr, hn, ShapeHeadAt, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
  · subst hcs
    exact (levelShapeAt_iff h16 h32 hl rd shape).mpr (h l hl) c hc

/-- **`lean_pcs_shape` is sound**: specialization `i` returns `0` and leaves the shape record of
`2^(LEAN_PCS_MIN_VARIABLES + i)` words at `shape`. -/
theorem lean_pcs_shape_sound {i : ℕ} (hi : i < shapeFns.length) {rd : Reader} {shape : E}
    {rets : List E} (h : coreProgram.Rel rd (shapeFns.getD i 0) [shape] rets) :
    rets = [0] ∧ ShapeAt rd shape (leanPcsMinVars + i) := by
  obtain ⟨hr, hc⟩ := (lean_pcs_shape_holds hi rd shape rets).mp h
  have hi17 : i < 17 := hi
  refine ⟨hr, (shapeAt_iff (Nat.le_add_right _ _) (by show 16 + i ≤ 32; omega) rd shape).mp ?_⟩
  rwa [Nat.add_sub_cancel_left]

/-- **`lean_pcs_shape` on a memory that holds the shape record**: specialization `i` returns `0`. -/
theorem lean_pcs_shape_complete {i : ℕ} (hi : i < shapeFns.length) {rd : Reader} {shape : E}
    (h : ShapeAt rd shape (leanPcsMinVars + i)) :
    coreProgram.Rel rd (shapeFns.getD i 0) [shape] [0] := by
  have hi17 : i < 17 := hi
  refine (lean_pcs_shape_holds hi rd shape [0]).mpr ⟨rfl, ?_⟩
  have := (shapeAt_iff (Nat.le_add_right _ _) (by show 16 + i ≤ 32; omega) rd shape).mpr h
  rwa [Nat.add_sub_cancel_left] at this

end
end LeanVM.Guest.B1.LeanPcs
