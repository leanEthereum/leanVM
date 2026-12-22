module

public import ProverAsm.Model.Bus.Leaves.SpecStack
public import ProverAsm.Model.Bus.Leaves.Frame
import Mathlib.Tactic.Ring

/-!
# Each block's leaves are the specification's table

A block's leaf formula at a real row is `β + Σ_i w_i·c_i(z)` (`leafAt_leafBlock`). For the
boundary state's, the memory's and the bytecode's blocks of `layout_of` that is `stateTabA`,
`memTabA` and `bcTabA` (`state_leaf`, `mem_leaf`, `bc_leaf`); for a table's block whose
coordinates evaluate as the specification's forms (`TableHyp`), `tableTabA` (`table_leaf`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## Sums -/

/-- `Σ_i w_i·l_i` over the list's indices. -/
def wsum (w : Nat → E) (f : Nat → E) (n : Nat) : E := ((List.range n).map fun i ↦ w i * f i).sum

theorem sum_zipIdx {α : Type} [Inhabited α] (F : Nat → α → E) :
    ∀ (l : List α) (n : Nat), ((l.zipIdx n).map fun ci ↦ F ci.2 ci.1).sum =
      ((List.range l.length).map fun i ↦ F (n + i) (l.getD i default)).sum
  | [], _ => by simp
  | x :: l, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_zipIdx F l (n + 1), List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.add_zero, List.getD_cons_zero]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.getD_cons_succ]
    congr 1
    omega

theorem foldl_add_sum (l : List E) (a : E) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- `dot (w.take n) l` is `Σ_i w_i·l_i` over `l`'s indices. -/
theorem dot_take (w : List E) : ∀ (l : List E),
    dot (w.take l.length) l = ((List.range l.length).map fun i ↦ w.getD i 0 * l.getD i 0).sum := by
  unfold dot
  induction w with
  | nil => intro l; simp
  | cons w0 ws ih =>
    intro l
    cases l with
    | nil => simp
    | cons x l =>
      have ih' := ih l
      rw [foldl_add_sum, zero_add] at ih'
      rw [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.foldl_cons, foldl_add_sum,
        ih', List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, zero_add]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]

/-! ## Coordinates and leaves -/

section

variable (cols : Array (Array K)) (z : Nat) (index : K) (pub : Nat)

theorem Coord.val_const (v : K) : (Coord.const v).val cols z index pub = ofK v := by
  simp [Coord.val, Coord.pieces, pieceVal]

theorem Coord.val_col (i : Nat) : (Coord.col i).val cols z index pub = ofK (colAt cols i z) := by
  simp [Coord.val, Coord.pieces, pieceVal, srcVal]

theorem Coord.val_index : Coord.index.val cols z index pub = ofK index := by
  simp [Coord.val, Coord.pieces, pieceVal, srcVal]

theorem Coord.val_public (s : Nat) :
    (Coord.publicCol s).val cols z index pub = ofK (colAt cols (pub + s) z) := by
  simp [Coord.val, Coord.pieces, pieceVal, srcVal]

/-- A laid-out block's leaf at row `z`: `β + Σ_i w_i·c_i(z)` on a real row, `1` on a padding row. -/
theorem leafAt_leafBlock (side offset : Nat) (w : Array E) (β : E) (blk : Block) :
    (leafBlock pub side offset w β blk).leafAt cols z =
      if z < blk.rows then
        β + ((List.range blk.coords.length).map fun i ↦
          w.getD i 0 * (blk.coords.getD i default).val cols z (g ^ z) pub).sum
      else 1 := by
  unfold LeafBlock.leafAt LeafBlock.val
  have h := sum_zipIdx (fun i c ↦ w.getD i 0 * c.val cols z (g ^ z) pub) blk.coords 0
  simp only [Nat.zero_add] at h
  rw [leafBlock_rows, leafBlock_leaf, h]

end

theorem colAt_append (cols pub : Array (Array K)) {i : Nat} (hi : i < cols.size) (z : Nat) :
    colAt (cols ++ pub) i z = colAt cols i z := by
  simp [colAt, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hi]

theorem colAt_append_right (cols pub : Array (Array K)) (i z : Nat) :
    colAt (cols ++ pub) (cols.size + i) z = colAt pub i z := by
  simp [colAt, Array.getD_eq_getD_getElem?, Array.getElem?_append_right]

theorem ofK_g_pow (n : Nat) : ofK (g ^ n) = gpow n := by
  rw [← algebraMap_apply_eq_ofK, map_pow, algebraMap_apply_eq_ofK]; rfl

theorem powsA_getD (a : E) (n : Nat) {i : Nat} (hi : i < n) : (powsA a n).getD i 0 = a ^ i := by
  have key : ∀ m, m ≤ n → (Nat.fold m (fun i (_ : i < m) (acc : Array E × E) ↦ (acc.1.push acc.2, acc.2 * a))
      (Array.emptyWithCapacity n, 1)) = (Array.ofFn (n := m) fun j ↦ a ^ j.1, a ^ m) := by
    intro m _
    induction m with
    | zero => simp [Array.emptyWithCapacity]
    | succ m ih =>
      rw [Nat.fold_succ, ih (by omega)]
      simp only [Prod.mk.injEq, pow_succ, and_true]
      apply Array.ext (by simp)
      intro j h1 _
      simp only [Array.size_push, Array.size_ofFn] at h1
      rw [Array.getElem_push]
      split
      · simp only [Array.getElem_ofFn]
      · rename_i h
        simp only [Array.size_ofFn] at h
        simp only [Array.getElem_ofFn]
        obtain rfl : j = m := by omega
        rfl
  unfold powsA
  rw [key n le_rfl]
  simp [Array.getD_eq_getD_getElem?, hi]

/-! ## The framework's blocks -/

theorem sepState_eq : ofK sepStateK = sepState := rfl
theorem sepMem_eq : ofK sepMemK = sepMem := rfl
theorem sepBytecode_eq : ofK sepBytecodeK = sepBytecode := by
  show ofK (K.ofBits 4) = gen ^ 2
  rw [pow_two]
  show ofK (K.ofBits 4) = ofK (K.ofBits 2) * ofK (K.ofBits 2)
  simp only [← algebraMap_apply_eq_ofK]
  rw [← map_mul]
  congr 1

/-- A block's weighted coordinates, each the specification's value: `dot`. -/
theorem sum_coords_dot (cols : Array (Array K)) (z : Nat) (index : K) (pub : Nat) (w : List E)
    (cs : List Coord) (vs : List E) (hl : cs.length = vs.length)
    (hv : ∀ i < cs.length, (cs.getD i default).val cols z index pub = vs.getD i 0) :
    ((List.range cs.length).map fun i ↦ w.toArray.getD i 0 * (cs.getD i default).val cols z index pub).sum =
      dot (w.take vs.length) vs := by
  rw [dot_take, ← hl]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [hv i hi]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

section

variable (cols pub : Array (Array K)) (w : List E) (β : E)

/-- **The boundary state's leaf** is `stateTabA`'s. -/
theorem state_leaf (side offset : Nat) {pc : K} {pc' : E} (hpc : ofK pc = pc') :
    (leafBlock cols.size side offset w.toArray β (stateBlock pc)).leafAt (cols ++ pub) 0 =
      (stateTabA β w pc').getD 0 1 := by
  rw [leafAt_leafBlock, ite_t (show 0 < (stateBlock pc).rows from Nat.one_pos)]
  rw [sum_coords_dot (vs := [sepState, pc', gpow 0]) (hl := rfl) (hv := fun i hi ↦ by
    match i, hi with
    | 0, _ => exact Coord.val_const ..
    | 1, _ => exact (Coord.val_const ..).trans hpc
    | 2, _ => exact (Coord.val_const ..).trans (by rw [← ofK_g_pow, pow_zero]; rfl))]
  rfl

end

theorem getD_ofFn {n : Nat} (f : Fin n → E) {z : Nat} (h : z < n) (d : E) :
    (Array.ofFn f).getD z d = f ⟨z, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem getD_ofFnA {α : Type} {n : Nat} {f : Fin n → α} {z : Nat} (h : z < n) (d : α) :
    (Array.ofFn f).getD z d = f ⟨z, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem extract_getD {α : Type} (a : Array α) (st en z : Nat) (d : α) (h : st + z < en) :
    (a.extract st en).getD z d = a.getD (st + z) d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases hs : st + z < a.size
  · rw [ite_t (by omega)]
  · rw [Array.getElem?_eq_none (by omega)]; split <;> rfl

/-- A weighted sum over two lists' coordinates, end to end. -/
theorem sum_range_append (f : Nat → E) (a b : Nat) :
    ((List.range (a + b)).map f).sum = ((List.range a).map f).sum + ((List.range b).map fun s ↦ f (a + s)).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  rfl

section

variable (cols pub : Array (Array K)) (w : List E) (β : E)

/-- **The memory's leaf** is `memTabA`'s. -/
theorem mem_leaf (side offset lm : Nat) (count : Coord) (pows : Array E) (cnt : Nat → E)
    (hcols : 3 ≤ cols.size) {z : Nat} (hz : z < 2 ^ lm)
    (hcount : count.val (cols ++ pub) z (g ^ z) cols.size = cnt z) (hpows : pows.getD z 0 = gpow z) :
    (leafBlock cols.size side offset w.toArray β (memBlock lm count)).leafAt (cols ++ pub) z =
      (memTabA cols lm pows β w cnt).getD z 1 := by
  rw [leafAt_leafBlock, ite_t (show z < (memBlock lm count).rows from hz)]
  unfold memTabA
  rw [getD_ofFn _ hz]
  simp only [List.cons_append, List.nil_append]
  rw [sum_coords_dot (vs := [sepMem, pows.getD z 0, cnt z, ofK ((cols.getD memory0 #[]).getD z 0),
      ofK ((cols.getD memory1 #[]).getD z 0), ofK ((cols.getD memory2 #[]).getD z 0)]) (hl := rfl)
    (hv := fun i hi ↦ by
      match i, hi with
      | 0, _ => exact Coord.val_const ..
      | 1, _ => exact (Coord.val_index ..).trans (by rw [ofK_g_pow, hpows]; rfl)
      | 2, _ => exact hcount
      | 3, _ => exact (Coord.val_col ..).trans (by rw [colAt_append _ _ (by unfold memory0; omega)]; rfl)
      | 4, _ => exact (Coord.val_col ..).trans (by rw [colAt_append _ _ (by unfold memory1; omega)]; rfl)
      | 5, _ => exact (Coord.val_col ..).trans (by rw [colAt_append _ _ (by unfold memory2; omega)]; rfl))]
  rfl

end

/-- **The bytecode's leaf** is `bcTabA`'s: the first three slots of the stacked bytecode, which hold
zeros, weigh nothing. -/
theorem bc_leaf (cols : Array (Array K)) (bc : Array K) (w : List E) (β : E) (side offset lb : Nat)
    (count : Coord) (pows : Array E) (cnt : Nat → E)
    (hbc : bc.size = 2 ^ busBits * 2 ^ lb) (hzero : ∀ i < 3 * 2 ^ lb, bc.getD i 0 = 0) {z : Nat} (hz : z < 2 ^ lb)
    (hcount : count.val (cols ++ publicCols bc) z (g ^ z) cols.size = cnt z) (hpows : pows.getD z 0 = gpow z) :
    (leafBlock cols.size side offset w.toArray β (bytecodeBlock lb count)).leafAt (cols ++ publicCols bc) z =
      (bcTabA bc lb pows β w cnt).getD z 1 := by
  rw [leafAt_leafBlock, ite_t (show z < (bytecodeBlock lb count).rows from hz)]
  unfold bcTabA
  rw [getD_ofFn _ hz]
  dsimp only
  congr 1
  have hn : bc.size / 2 ^ busBits = 2 ^ lb := by
    rw [hbc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hlen : (bytecodeBlock lb count).coords.length = 3 + 13 := by simp [bytecodeBlock, busBits]
  rw [hlen, sum_range_append]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h3 := sum_coords_dot (cols ++ publicCols bc) z (g ^ z) cols.size w
      [Coord.const sepBytecodeK, Coord.index, count] [sepBytecode, pows.getD z 0, cnt z] rfl (fun i hi ↦ by
        match i, hi with
        | 0, _ => exact (Coord.val_const ..).trans sepBytecode_eq
        | 1, _ => exact (Coord.val_index ..).trans (by rw [ofK_g_pow, hpows]; rfl)
        | 2, _ => exact hcount)
    refine Eq.trans ?_ h3
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · rw [show (16 : Nat) = 3 + 13 from rfl, sum_range_append]
    have h0 : ((List.range 3).map fun k ↦ w.toArray.getD k 0 * ofK (bc.getD (z + 2 ^ lb * k) 0)).sum = 0 := by
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      rw [hzero _ (by omega), hzero _ (by omega), hzero _ (by omega)]
      simp [← algebraMap_apply_eq_ofK]
    rw [h0, zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    rw [List.mem_range] at hs
    have hget : (bytecodeBlock lb count).coords.getD (3 + s) default = Coord.publicCol (s + 3) := by
      rw [show 3 + s = s + 1 + 1 + 1 by omega]
      simp [bytecodeBlock, List.getD_eq_getElem?_getD, busBits, hs]
    have hc : colAt (publicCols bc) (s + 3) z = bc.getD (z + 2 ^ lb * (3 + s)) 0 := by
      unfold colAt publicCols
      rw [getD_ofFnA (show s + 3 < 2 ^ busBits by unfold busBits; omega), hn,
        extract_getD _ _ _ _ _ (by
          show (s + 3) * 2 ^ lb + z < (s + 3 + 1) * 2 ^ lb
          rw [show (s + 3 + 1) * 2 ^ lb = (s + 3) * 2 ^ lb + 2 ^ lb by ring]; omega),
        show (s + 3) * 2 ^ lb + z = z + 2 ^ lb * (3 + s) by ring]
    rw [hget, Coord.val_public, colAt_append_right, hc]

/-- A table's block of the layout, as the specification's: its log-height, row count, and each
coordinate's value on a real row that of the specification's form on the owner's row. -/
structure TableHyp (cols pub : Array (Array K)) (blk : Block) (b : BusBlock) : Prop where
  kappa : blk.kappa = b.logRows
  rows : blk.rows = b.rows
  len : blk.coords.length = b.coordinates.length
  val : ∀ i < blk.coords.length, ∀ z < b.rows,
    (blk.coords.getD i default).val (cols ++ pub) z (g ^ z) cols.size =
      (b.coordinates.getD i default).evaluate
        (busRowOf cols (globalColumnBases.getD b.owner 0) (tables.getD b.owner default).width z)

/-- **A table's leaf** is `tableTabA`'s, at weights that agree. -/
theorem table_leaf (cols pub : Array (Array K)) (w : Array E) (ws : List E) (β : E) (side offset : Nat)
    (blk : Block) (b : BusBlock) (h : TableHyp cols pub blk b) (hw : ∀ i, w.getD i 0 = ws.getD i 0)
    {z : Nat} (hz : z < 2 ^ b.logRows) :
    (leafBlock cols.size side offset w β blk).leafAt (cols ++ pub) z = (tableTabA cols β ws b).getD z 1 := by
  rw [leafAt_leafBlock]
  unfold tableTabA
  rw [getD_ofFn _ hz]
  dsimp only
  rw [h.rows]
  split
  · rename_i hr
    congr 1
    rw [List.map_map]
    have := sum_zipIdx (fun i (c : Form) ↦ ws.getD i 0 * c.evaluate
      (busRowOf cols (globalColumnBases.getD b.owner 0) (tables.getD b.owner default).width z)) b.coordinates 0
    simp only [Nat.zero_add] at this
    rw [show ((b.coordinates.zipIdx.map ((fun aw ↦ aw.1 * aw.2.evaluate
        (busRowOf cols (globalColumnBases.getD b.owner 0) (tables.getD b.owner default).width z)) ∘
        fun cs ↦ (ws.getD cs.2 0, cs.1)))) = b.coordinates.zipIdx.map (fun ci ↦ ws.getD ci.2 0 *
        ci.1.evaluate (busRowOf cols (globalColumnBases.getD b.owner 0)
        (tables.getD b.owner default).width z)) from rfl, this, ← h.len]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [hw, h.val i hi z hr]
  · rfl

end ProverAsm.Model.Bus.Leaves

end
