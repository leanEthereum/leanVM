module

public import ProverAsm.Model.Bus.Leaves.Equiv
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Model.Bus.Balance.Bytecode
public meta import Spec.Verifier.Layout

/-!
# `build_leaves` on the prover's witness

The tables' blocks of `layout_of` (the Layout model's `blockOf`: each flush form, its terms in key
order, made a coordinate by `tables::coord` and moved to the owner's global columns) meet
`TableHyp` (`tableHyp_blockWith`): a coordinate so made is its form at the row
(`layoutCoordRs_ok`), and a flush form reads only its table's columns (`tablesColsOK`), which lie
among the witness's `210` columns (`basesOK`). The Layout model's framework blocks are this model's (`ofLayout_frameworkPush`,
`ofLayout_frameworkPull`), so `layout_of`'s sides are `balanceSides` (`layoutOf_sides`).

`buildLeaves_busFast_witness`: for `witness? prog input t = some W`, `build_leaves` on `W`'s layout
computes `busFast`'s leaves, with no other hypothesis.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Semantics
  LeanVM.Arithmetization

/-- The Layout model's coordinates and blocks. -/
abbrev LCoord := ProverAsm.Model.Layout.Coord
abbrev LBlock := ProverAsm.Model.Layout.Block

mutual
/-- A Layout model coordinate as this model's (the same `leaf::Coord`). -/
def ofLayout : LCoord → Coord
  | .const c => .const c
  | .col i => .col i
  | .scaled i c => .scaled i c
  | .prod i j c => .prod i j c
  | .index => .index
  | .pub s => .publicCol s
  | .sum cs => .sum (ofLayoutList cs)

/-- `ofLayout` on a list. -/
def ofLayoutList : List LCoord → List Coord
  | [] => []
  | c :: cs => ofLayout c :: ofLayoutList cs
end

theorem ofLayoutList_eq : ∀ cs : List LCoord, ofLayoutList cs = cs.map ofLayout
  | [] => rfl
  | c :: cs => by rw [ofLayoutList, ofLayoutList_eq cs, List.map_cons]

/-- A Layout model block as this model's. -/
def ofLayoutBlock (b : LBlock) : Block := ⟨b.kappa, b.rows, b.coords.map ofLayout⟩

/-! ## A coordinate's value -/

section

variable (cols : Array (Array K)) (z : Nat) (index : K) (pub : Nat)

theorem Coord.val_sum (cs : List Coord) :
    (Coord.sum cs).val cols z index pub = (cs.map fun c ↦ c.val cols z index pub).sum := by
  induction cs with
  | nil => simp [Coord.val, Coord.pieces, Coord.piecesList]
  | cons c cs ih =>
    simp only [Coord.val, Coord.pieces, Coord.piecesList, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- A coordinate other than a sum, the index or a public column. -/
def isAtom : LCoord → Bool
  | .const _ | .col _ | .scaled _ _ | .prod _ _ _ => true
  | _ => false

theorem val_atom {c : LCoord} (h : isAtom c = true) :
    (ofLayout c).val cols z index pub = ofK (c.value fun j ↦ colAt cols j z) := by
  have hm : ∀ a b : K, ofK (a * b) = ofK a * ofK b := fun a b ↦ by
    simp only [← algebraMap_apply_eq_ofK, map_mul]
  cases c with
  | const v =>
    simp only [ofLayout, ProverAsm.Model.Layout.Coord.value]; exact Coord.val_const cols z index pub v
  | col i =>
    simp only [ofLayout, ProverAsm.Model.Layout.Coord.value]; exact Coord.val_col cols z index pub i
  | scaled i v =>
    simp only [ofLayout, Coord.val, Coord.pieces, pieceVal, srcVal, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ProverAsm.Model.Layout.Coord.value, hm]
  | prod i j v =>
    simp only [ofLayout, Coord.val, Coord.pieces, pieceVal, srcVal, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ProverAsm.Model.Layout.Coord.value, hm, mul_assoc]
  | index => simp [isAtom] at h
  | pub _ => simp [isAtom] at h
  | sum _ => simp [isAtom] at h

end

theorem foldl_add_sumK (l : List K) (a : K) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- A coordinate `tables::coord` makes of a shaped term is an atom. -/
theorem coordTerm_atom (t : List Nat × E) (h : t.1.length ≤ 2) :
    isAtom (ProverAsm.Model.Layout.coordTerm t) = true := by
  obtain ⟨m, c⟩ := t
  match m, h with
  | [], _ => rfl
  | [i], _ => simp only [ProverAsm.Model.Layout.coordTerm]; split <;> rfl
  | [i, j], _ => rfl

theorem offset_atom (base : Nat) {c : LCoord} (h : isAtom c = true) :
    isAtom (ProverAsm.Model.Layout.offsetCoord base c) = true := by
  cases c <;> simp [isAtom, ProverAsm.Model.Layout.offsetCoord] at h ⊢

/-- **A table coordinate's value**: `offset_coord(coord(f))`, for a shaped form, is its `K` value. -/
theorem val_offsetCoordOf (cols : Array (Array K)) (z : Nat) (index : K) (pub base : Nat) (f : Form)
    (hf : ProverAsm.Model.Layout.Shaped f) :
    (ofLayout (ProverAsm.Model.Layout.offsetCoord base (ProverAsm.Model.Layout.coordOf f))).val cols z index pub =
      ofK ((ProverAsm.Model.Layout.offsetCoord base (ProverAsm.Model.Layout.coordOf f)).value
        fun j ↦ colAt cols j z) := by
  have hall : ∀ a ∈ (f.terms.filter fun t ↦ t.2 != 0).map ProverAsm.Model.Layout.coordTerm, isAtom a = true := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact coordTerm_atom t (hf t (List.mem_filter.mp ht).1).1
  unfold ProverAsm.Model.Layout.coordOf
  split
  · rename_i a h
    exact val_atom cols z index pub (offset_atom base (hall a (by rw [h]; exact List.mem_singleton_self a)))
  · generalize (f.terms.filter fun t ↦ t.2 != 0).map ProverAsm.Model.Layout.coordTerm = as at hall
    simp only [ProverAsm.Model.Layout.offsetCoord, ofLayout, ofLayoutList_eq, Coord.val_sum, List.map_map,
      ProverAsm.Model.Layout.Coord.value, foldl_add_sumK, zero_add]
    rw [← algebraMap_apply_eq_ofK, map_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp_apply, algebraMap_apply_eq_ofK]
    exact val_atom cols z index pub (offset_atom base (hall a ha))

/-! ## The tables read their own columns -/

/-- Every column a form reads is below `w`. -/
def formColsOK (w : Nat) (f : Form) : Bool := f.terms.all fun t ↦ t.1.all (· < w)

/-- Every flush form of every table reads only the table's columns, and so does every count
column. -/
def tablesColsOK : Bool :=
  tables.all fun t ↦ (t.flushes.push ++ t.flushes.pull).all (·.all (formColsOK t.width)) &&
    t.countColumns.all (· < t.width)

/-- A table's count columns are among its columns, read off `zipIdx` (the kernel does not reduce
`String.startsWith` here). -/
theorem countColumns_lt (t : LeanVM.Protocol.Verifier.Table) :
    t.countColumns.all (· < t.width) = true := by
  simp only [Table.countColumns, Table.width, List.all_eq_true, List.mem_map, List.mem_filter]
  rintro _ ⟨⟨_, i⟩, ⟨h, -⟩, rfl⟩
  exact decide_eq_true (by simpa using (List.mem_zipIdx h).2.1)

theorem tablesColsOK_true : tablesColsOK = true := by
  simp only [tablesColsOK, countColumns_lt, Bool.and_true]
  decide +kernel

/-- Every table's columns lie among the witness's `210`. -/
def basesOK : Bool :=
  (List.range 6).all fun t ↦ globalColumnBases.getD t 0 + (tables.getD t default).width ≤ 210

theorem basesOK_true : basesOK = true := by decide +kernel

theorem tables_opcode : ∀ t ∈ tables, t.opcode < 6 ∧ tables.getD t.opcode default = t := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, rfl⟩

/-- A table block of `busBlocks` reads only its owner's columns, which lie among the `210`. -/
theorem busBlocks_cols {heights rows : List Nat} {b : BusBlock}
    (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++ (busBlocks heights rows).2.2) :
    (∀ f ∈ b.coordinates, formColsOK (tables.getD b.owner default).width f = true) ∧
      globalColumnBases.getD b.owner 0 + (tables.getD b.owner default).width ≤ 210 := by
  have hT := tablesColsOK_true
  have hB := basesOK_true
  unfold tablesColsOK at hT
  unfold basesOK at hB
  rw [List.all_eq_true] at hT hB
  simp only [busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  have key : ∀ t ∈ tables, (∀ f ∈ b.coordinates, formColsOK t.width f = true) → b.owner = t.opcode →
      (∀ f ∈ b.coordinates, formColsOK (tables.getD b.owner default).width f = true) ∧
        globalColumnBases.getD b.owner 0 + (tables.getD b.owner default).width ≤ 210 := by
    intro t ht hf ho
    obtain ⟨h6, hg⟩ := tables_opcode t ht
    rw [ho, hg]
    refine ⟨hf, ?_⟩
    have := hB t.opcode (List.mem_range.mpr h6)
    rw [hg] at this
    exact of_decide_eq_true this
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, hl, rfl⟩
  · have htm := (List.of_mem_zip ht).1
    have := hT t htm
    rw [Bool.and_eq_true, List.all_eq_true] at this
    exact key t htm (fun f hf ↦ List.all_eq_true.mp (this.1 c (List.mem_append_left _ hc)) f hf) rfl
  · have htm := (List.of_mem_zip ht).1
    have := hT t htm
    rw [Bool.and_eq_true, List.all_eq_true] at this
    exact key t htm (fun f hf ↦ List.all_eq_true.mp (this.1 c (List.mem_append_right _ hc)) f hf) rfl
  · have htm := (List.of_mem_zip ht).1
    have := hT t htm
    rw [Bool.and_eq_true, List.all_eq_true] at this
    refine key t htm (fun f hf ↦ ?_) rfl
    simp only [List.mem_singleton] at hf
    subst hf
    have hlt := of_decide_eq_true (List.all_eq_true.mp this.2 l hl)
    simp [formColsOK, Form.col, hlt]

theorem foldl_mul_congr (m : List Nat) (c1 c2 : Nat → E) (h : ∀ i ∈ m, c1 i = c2 i) (a : E) :
    m.foldl (fun acc i ↦ acc * c1 i) a = m.foldl (fun acc i ↦ acc * c2 i) a :=
  List.foldl_ext _ _ _ fun acc i hi ↦ congrArg (acc * ·) (h i hi)

/-- A form reads only the columns it names. -/
theorem evaluate_congr (f : Form) (c1 c2 : Nat → E) (h : ∀ t ∈ f.terms, ∀ i ∈ t.1, c1 i = c2 i) :
    f.evaluate c1 = f.evaluate c2 := by
  unfold Form.evaluate
  congr 1
  exact List.map_congr_left fun t ht ↦ foldl_mul_congr t.1 c1 c2 (h t ht) t.2

/-- A way to make a table's form a coordinate on the global columns from `base`, whose value is the
form's at every row of `K` words. -/
def FormCoordOK (cf : Nat → Form → Coord) : Prop :=
  ∀ (base : Nat) (f : Form), ProverAsm.Model.Layout.Shaped f → ∀ (cols : Array (Array K)) (z : Nat) (pub : Nat),
    (cf base f).val cols z (g ^ z) pub = f.evaluate fun i ↦ ofK (colAt cols (base + i) z)

/-- `offset_coord(coord(f))` with the form's terms as given. -/
def layoutCoord (base : Nat) (f : Form) : Coord :=
  ofLayout (ProverAsm.Model.Layout.offsetCoord base (ProverAsm.Model.Layout.coordOf f))

/-- `offset_coord(coord(f))` with the form's terms in key order, as `layout_of` takes them. -/
def layoutCoordRs (base : Nat) (f : Form) : Coord :=
  layoutCoord base ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩

theorem layoutCoord_ok : FormCoordOK layoutCoord := by
  intro base f hf cols z pub
  unfold layoutCoord
  rw [val_offsetCoordOf _ _ _ _ _ _ hf, ProverAsm.Model.Layout.value_offsetCoord_coordOf _ _ hf]

theorem layoutCoordRs_ok : FormCoordOK layoutCoordRs := by
  intro base f hf cols z pub
  have hs : ProverAsm.Model.Layout.Shaped ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩ :=
    fun t ht ↦ hf t ((ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).mem_iff.mp ht)
  unfold layoutCoordRs
  rw [layoutCoord_ok base _ hs]
  exact ProverAsm.Model.Layout.Verifier.FormRs.evaluate_ofForm f _

/-- A table block with each form made a coordinate by `cf`. -/
def blockWith (cf : Nat → Form → Coord) (b : BusBlock) : Block :=
  ⟨b.logRows, b.rows, b.coordinates.map (cf (globalColumnBases.getD b.owner 0))⟩

/-- **The layout's table blocks meet `TableHyp`**, whatever coordinates of the forms they take. -/
theorem tableHyp_blockWith {cf : Nat → Form → Coord} (hcf : FormCoordOK cf) (cols pub : Array (Array K))
    (hcols : cols.size = 210) {heights rows : List Nat} {b : BusBlock}
    (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++ (busBlocks heights rows).2.2) :
    TableHyp cols pub (blockWith cf b) b := by
  obtain ⟨hfc, hbase⟩ := busBlocks_cols hb
  refine ⟨rfl, rfl, by simp [blockWith], fun i hi z _ ↦ ?_⟩
  have hi' : i < b.coordinates.length := by simpa [blockWith] using hi
  have hget : (blockWith cf b).coords.getD i default = cf (globalColumnBases.getD b.owner 0) b.coordinates[i] := by
    simp [blockWith, List.getD_eq_getElem?_getD, hi']
  have hgetS : b.coordinates.getD i default = b.coordinates[i] := by
    simp [List.getD_eq_getElem?_getD, hi']
  have hf := ProverAsm.Model.Layout.busBlocks_shaped heights rows b hb _ (List.getElem_mem hi')
  rw [hget, hcf _ _ hf, hgetS]
  apply evaluate_congr
  intro t ht j hj
  have hok := hfc _ (List.getElem_mem hi')
  unfold formColsOK at hok
  have hjw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hok t ht) j hj)
  rw [busRowOf, ite_t hjw, colAt_append _ _ (by omega)]
  rfl

/-- The Layout model's table block, as this model's, takes the forms in key order. -/
theorem ofLayout_blockOf (b : BusBlock) :
    ofLayoutBlock (ProverAsm.Model.Layout.blockOf b) = blockWith layoutCoordRs b := by
  simp [ofLayoutBlock, ProverAsm.Model.Layout.blockOf, blockWith, layoutCoordRs, layoutCoord]

/-! ## The witness -/

/-- What `witness?` returns: `buildLayout`'s layout of the bytecode, the memory's log-size and its
row counts, and the `210` columns. -/
theorem witness_build {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {W : Witness} (h : witness? prog input t = some W) :
    (∃ logMemory, buildLayout (bytecodeWords prog) logMemory W.rows = some W.layout) ∧ W.cols.size = 210 := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨⟨_, hl⟩, by simp [buildWitness, colsOf]⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem forall₂_map_self {α β : Type} {R : α → β → Prop} (f : β → α) :
    ∀ l : List β, (∀ b ∈ l, R (f b) b) → List.Forall₂ R (l.map f) l
  | [], _ => List.Forall₂.nil
  | b :: l, h => List.Forall₂.cons (h b List.mem_cons_self)
      (forall₂_map_self f l fun c hc ↦ h c (List.mem_cons_of_mem _ hc))

/-- The tables' blocks of a layout, as this model's. -/
abbrev tableBlocks (bs : List BusBlock) : List Block := bs.map fun b ↦ ofLayoutBlock (ProverAsm.Model.Layout.blockOf b)

/-- **`build_leaves` on the prover's witness computes `busFast`'s leaves**: for `witness? prog input t
= some W`, at any fingerprint `(w, β)`, tree `s` of `build_leaves` on `W`'s layout (`layout_of`'s
blocks, `balanceSides`) and columns holds `busFast`'s `L_s`. -/
theorem buildLeaves_busFast_witness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {W : Witness} (h : witness? prog input t = some W) (w : List E) (β : E) {s : Nat} (hs : s < 3) :
    let L := (busLeaves W.layout W.cols w β).getD s #[]
    let out := buildLeaves (balanceSides W.layout (tableBlocks W.layout.push) (tableBlocks W.layout.pull)
      (tableBlocks W.layout.count) w β) W.cols (publicCols W.layout.bytecode.toArray) s
    let n := out.values.size
    (∀ p < n, out.values[p]? = some (some (L.getD p 1))) ∧ (∀ p, n ≤ p → L.getD p 1 = 1) ∧
      out.fours.size = (n + 3) / 4 ∧
      (∀ q < (n + 3) / 4, out.fours[q]? = some (some (target4 (fun p ↦ L.getD p 1) q))) ∧
      out.sixteens.size = (n + 15) / 16 ∧
      (∀ q < (n + 15) / 16, out.sixteens[q]? = some (some (target4 (target4 (fun p ↦ L.getD p 1)) q))) ∧
      (∀ r ∈ out.ones, ∀ p, r.1 ≤ p → p < r.2 → L.getD p 1 = 1) ∧ out.ones.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  obtain ⟨⟨logMemory, hbl⟩, hsize⟩ := witness_build h
  obtain ⟨-, -, -, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some hbl
  have hmem : ∀ b ∈ W.layout.push ++ W.layout.pull ++ W.layout.count,
      b ∈ (busBlocks W.layout.tableLogHeights W.rows).1 ++ (busBlocks W.layout.tableLogHeights W.rows).2.1 ++
        (busBlocks W.layout.tableLogHeights W.rows).2.2 := by
    rw [hB]; exact fun b hb ↦ hb
  have hyp := fun b hb ↦ (ofLayout_blockOf b).symm ▸
    tableHyp_blockWith layoutCoordRs_ok W.cols (publicCols W.layout.bytecode.toArray) hsize (hmem b hb)
  refine buildLeaves_busFast W.layout W.cols w β _ _ _ (by omega)
    (by rw [Bus.Balance.witness_bytecode_length h, Nat.mul_comm]) (Bus.Balance.witness_bytecode_zero h)
    (forall₂_map_self _ _ fun b hb ↦ hyp b (by simp [hb]))
    (forall₂_map_self _ _ fun b hb ↦ hyp b (by simp [hb]))
    (forall₂_map_self _ _ fun b hb ↦ hyp b (by simp [hb])) hs

/-! ## `layout_of`'s sides -/

theorem sepState_c0 : sepState.c0 = sepStateK := rfl
theorem sepMem_c0 : sepMem.c0 = sepMemK := rfl

theorem sepBytecode_c0 : sepBytecode.c0 = sepBytecodeK := by
  rw [← sepBytecode_eq, E.c0_ofK]

theorem ofLayout_bytecodeBlock (lb : Nat) (count : LCoord) :
    ofLayoutBlock (ProverAsm.Model.Layout.bytecodeBlock lb count) = bytecodeBlock lb (ofLayout count) := by
  simp only [ofLayoutBlock, ProverAsm.Model.Layout.bytecodeBlock, ProverAsm.Model.Layout.Block.full,
    bytecodeBlock, List.map_append, List.map_cons, List.map_nil, List.map_map, List.length_cons,
    List.length_nil, ofLayout, sepBytecode_c0, Block.mk.injEq, true_and]
  congr 1

/-- The Layout model's framework pushes are this model's. -/
theorem ofLayout_frameworkPush (lb lm : Nat) :
    (ProverAsm.Model.Layout.frameworkPush lb lm).map ofLayoutBlock = pushFramework lm lb := by
  simp only [ProverAsm.Model.Layout.frameworkPush, List.map_cons, List.map_nil, ofLayout_bytecodeBlock]
  simp only [pushFramework, ofLayoutBlock, ProverAsm.Model.Layout.Block.full, ofLayout, stateBlock, memBlock,
    sepState_c0, sepMem_c0, Nat.pow_zero, List.map_cons, List.map_nil]

/-- The Layout model's framework pulls are this model's. -/
theorem ofLayout_frameworkPull (lb lm : Nat) :
    (ProverAsm.Model.Layout.frameworkPull lb lm).map ofLayoutBlock = pullFramework lm lb := by
  simp only [ProverAsm.Model.Layout.frameworkPull, List.map_cons, List.map_nil, ofLayout_bytecodeBlock]
  simp only [pullFramework, ofLayoutBlock, ProverAsm.Model.Layout.Block.full, ofLayout, stateBlock, memBlock,
    sepState_c0, sepMem_c0, Nat.pow_zero, List.map_cons, List.map_nil]

/-- **`layout_of`'s sides are `balanceSides`**: on the sizes `buildLayout` accepts, the blocks of
`layout_of`, as this model's, are the framework's then `tableBlocks` of the layout's. -/
theorem layoutOf_sides {bytecode : List K} {logMemory : Nat} {rows : Vector Nat 6} {L : Layout}
    (h : buildLayout bytecode logMemory rows.toList = some L) (w : List E) (β : E) :
    let R := ProverAsm.Model.Layout.layoutOf L.logBytecode logMemory rows
    busSides (R.push.map ofLayoutBlock) (R.pull.map ofLayoutBlock) (R.count.map ofLayoutBlock) w.toArray β =
      balanceSides L (tableBlocks L.push) (tableBlocks L.pull) (tableBlocks L.count) w β := by
  obtain ⟨_, hm, -⟩ := ProverAsm.Model.Layout.buildLayout_some h
  obtain ⟨-, hpush, hpull, hcount, -⟩ := ProverAsm.Model.Layout.layoutOf_eq h
  dsimp only
  rw [hpush, hpull, hcount, List.map_append, List.map_append, ofLayout_frameworkPush, ofLayout_frameworkPull,
    List.map_map, List.map_map, List.map_map, ← hm]
  rfl

end ProverAsm.Model.Bus.Leaves

end
