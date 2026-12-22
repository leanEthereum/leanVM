module

public import ProverAsm.Model.OrchA.Layout
public import ProverAsm.Model.Bus.Balance.Equiv
import ProverAsm.Heavy
public meta import ProverAsm.Model.Bus.Balance.Model
public meta import Spec.Verifier.Layout

/-!
# The bus's contracts, from `prove_balance`'s model

The orchestration's contracts on `leaf::prove_balance` (`Stages.busMoves`, `busFollows`,
`busClaims`), from lane A's model of it (`Bus.Balance.proveBalance`,
`Bus.Balance.proveBalance_eq_busFast_witness`).

The glue:

* `layout_of`'s blocks (`Layout.Block`) and `prove_balance`'s (`Bus.Balance.Block`) are one Rust
  type, `leaf::Block`, which the two models write apart: `blockBal` maps the first to the second,
  and `frameworkPush_bal`, `frameworkPull_bal`, `blockOf_bal` prove `layout_of`'s blocks the
  bus model's;
* `block_owners` of `layout_of`'s sides is the bus model's owners (`blockOwners_eq`);
* `Callees.proveBalance` is `proveBalanceA`: the bus model on the blocks through `toBal`, the
  columns as an array, the program's stacked bytecode (`stacked`) and `build_leaves`' meaning
  (`leaves`), its proof as the orchestration's (`busProofOf`).

`busRelA` is lane A's relation between the verifier's bus result and the Rust's proof: the same
claims and point, and each of the Rust's forms evaluates as the verifier's form of its table and
tree.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Extraction ProverAsm.Model.Orch
open LeanVM.Prover.Script (FollowsUpTo VReturns)

@[expose] public section

variable {T : Types}

/-! ## `leaf::Block`, from `layout_of`'s model to the bus model's -/

/-- `layout_of`'s coordinate as the bus model's. -/
def coordBal : Layout.Coord → Bus.Balance.Coord
  | .const c => .const c
  | .col i => .col i
  | .scaled i c => .scaled i c
  | .prod i j c => .prod i j c
  | .index => .index
  | .pub s => .publicCol s
  | .sum cs => .sum (cs.map coordBal)

/-- `layout_of`'s block as the bus model's. -/
def blockBal (b : Layout.Block) : Bus.Balance.Block := ⟨b.kappa, b.rows, b.coords.map coordBal⟩

theorem sepStateK_eq : sepState.c0 = Bus.Balance.sepStateK := rfl

theorem sepMemK_eq : sepMem.c0 = Bus.Balance.sepMemK := rfl

theorem sepBytecodeK_eq : sepBytecode.c0 = Bus.Balance.sepBytecodeK := by heavy_decide

theorem bytecodeBlock_bal (logBytecode : Nat) (count : Layout.Coord) :
    blockBal (Layout.bytecodeBlock logBytecode count) =
      Bus.Balance.bytecodeBlock logBytecode (coordBal count) := by
  simp only [Layout.bytecodeBlock, Bus.Balance.bytecodeBlock, blockBal, Layout.Block.full,
    Bus.Balance.Block.full, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.length_cons, List.length_nil, List.range'_eq_map_range, sepBytecodeK_eq]
  simp [Function.comp_def, coordBal]

theorem frameworkPush_bal (logBytecode logMem : Nat) :
    (Layout.frameworkPush logBytecode logMem).map blockBal =
      Bus.Balance.frameworkPush logMem logBytecode := by
  simp only [Layout.frameworkPush, Bus.Balance.frameworkPush, List.map_cons, List.map_nil,
    bytecodeBlock_bal]
  simp only [blockBal, Layout.Block.full, Bus.Balance.Block.full, List.map_cons, List.map_nil,
    coordBal, sepStateK_eq, sepMemK_eq]

theorem frameworkPull_bal (logBytecode logMem : Nat) :
    (Layout.frameworkPull logBytecode logMem).map blockBal =
      Bus.Balance.frameworkPull logMem logBytecode := by
  simp only [Layout.frameworkPull, Bus.Balance.frameworkPull, List.map_cons, List.map_nil,
    bytecodeBlock_bal]
  simp only [blockBal, Layout.Block.full, Bus.Balance.Block.full, List.map_cons, List.map_nil,
    coordBal, sepStateK_eq, sepMemK_eq]

/-- `tables::coord`'s coordinate of one term, as the bus model writes it. -/
def termBal (t : List Nat × E) : Bus.Balance.Coord :=
  let c := t.2.c0
  match t.1 with
  | [] => .const c
  | [i] => if c == 1 then .col i else .scaled i c
  | [i, j] => .prod i j c
  | _ => .const 0

/-- A term of degree two or less: `layout_of`'s coordinate, moved to the table's columns, is the
bus model's; and the bus model's is no sum. -/
private theorem term_bal (base : Nat) (t : List Nat × E) (ht : t.1.length ≤ 2) :
    coordBal (Layout.offsetCoord base (Layout.coordTerm t)) =
        Bus.Balance.offsetAtom base (termBal t) ∧
      Bus.Balance.offsetCoord base (termBal t) = Bus.Balance.offsetAtom base (termBal t) := by
  obtain ⟨m, c⟩ := t
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, m⟩⟩⟩
  · simp [Layout.coordTerm, termBal, Layout.offsetCoord, coordBal, Bus.Balance.offsetAtom,
      Bus.Balance.offsetCoord]
  · by_cases h : c.c0 = 1 <;>
      simp [Layout.coordTerm, termBal, h, Layout.offsetCoord, coordBal, Bus.Balance.offsetAtom,
        Bus.Balance.offsetCoord]
  · simp [Layout.coordTerm, termBal, Layout.offsetCoord, coordBal, Bus.Balance.offsetAtom,
      Bus.Balance.offsetCoord]
  · simp at ht

/-- **A flush form's coordinate**, made by `tables::coord` and moved to the table's columns
(`offset_coord`), is the same in both models. -/
theorem coordBal_offsetCoord_coordOf (base : Nat) (f : Form) (hf : Layout.Shaped f) :
    coordBal (Layout.offsetCoord base (Layout.coordOf f)) =
      Bus.Balance.offsetCoord base (Bus.Balance.coordOfForm f) := by
  unfold Bus.Balance.coordOfForm Layout.coordOf
  have hts : ∀ t ∈ f.terms.filter (fun t ↦ t.2 != 0), t.1.length ≤ 2 :=
    fun t ht ↦ (hf t (List.mem_of_mem_filter ht)).1
  generalize f.terms.filter (fun t ↦ t.2 != 0) = ts at hts ⊢
  rw [List.map_congr_left (l := ts) (g := termBal) fun t ht ↦ by
    obtain ⟨m, c⟩ := t
    have := hts _ ht
    rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, m⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp at this]
  rcases ts with _ | ⟨t, _ | ⟨t₂, ts⟩⟩
  · simp [Layout.offsetCoord, coordBal, Bus.Balance.offsetCoord]
  · simp only [List.map_cons, List.map_nil]
    exact (term_bal base t (hts t (.head _))).1.trans (term_bal base t (hts t (.head _))).2.symm
  · simp only [List.map_cons, Layout.offsetCoord, coordBal, Bus.Balance.offsetCoord, List.map_map]
    have hF : ∀ x ∈ t :: t₂ :: ts, coordBal (Layout.offsetCoord base (Layout.coordTerm x)) =
        Bus.Balance.offsetAtom base (termBal x) := fun x hx ↦ (term_bal base x (hts x hx)).1
    refine congrArg Bus.Balance.Coord.sum ?_
    simp only [List.cons.injEq]
    exact ⟨hF t (by simp), hF t₂ (by simp), List.map_congr_left fun x hx ↦ hF x (by simp [hx])⟩

/-- **A table's bus block of `layout_of`** (`blockOf`) is the bus model's (`tableBlock`), each
form's terms in key order. -/
theorem blockOf_bal {heights rows : List Nat} {b : BusBlock}
    (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++
      (busBlocks heights rows).2.2) :
    blockBal (Layout.blockOf b) = Bus.Balance.tableBlock b := by
  simp only [blockBal, Layout.blockOf, Bus.Balance.tableBlock, List.map_map,
    Bus.Balance.Block.mk.injEq, true_and]
  refine List.map_congr_left fun f hf ↦ ?_
  have hs := Layout.busBlocks_shaped heights rows b hb f hf
  exact coordBal_offsetCoord_coordOf _ _
    fun t ht ↦ hs t ((Layout.Verifier.FormRs.ofForm_perm f).mem_iff.1 ht)

/-! ## `block_owners` -/

private theorem takeRuns_three {α : Type} (a b c : List α) :
    takeRuns (a ++ b ++ c) [a.length, b.length, c.length] = [a, b, c] := by
  simp [takeRuns, List.append_assoc, List.drop_left']

private theorem flatMap_zip_fst {α β γ : Type} (l : List α) (m : List β) (F : α → List γ)
    (h : l.length ≤ m.length) : (l.zip m).flatMap (fun p ↦ F p.1) = l.flatMap F := by
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      simp only [List.zip_cons_cons, List.flatMap_cons]
      rw [ih m (by simpa using h)]

/-- The owners of one side's table blocks: each table's flushes on that side, each its table's
and its first column. -/
private theorem owners_side (hs rs : List Nat) (hh : hs.length = 6) (hr : rs.length = 6)
    (side : Flushes → List (List Form)) :
    ((List.zip tables (List.zip hs rs)).flatMap fun p ↦
        (side p.1.flushes).map fun c ↦ (⟨p.2.1, p.2.2, c, p.1.opcode⟩ : BusBlock)).map
      (fun b ↦ some (b.owner, globalColumnBases.getD b.owner 0)) =
      tables.flatMap fun t ↦
        List.replicate (side t.flushes).length
          (some (t.opcode, globalColumnBases.getD t.opcode 0)) := by
  rw [List.map_flatMap]
  simp only [List.map_map, Function.comp_def, List.map_const']
  exact flatMap_zip_fst tables _ (fun t ↦ List.replicate (side t.flushes).length
    (some (t.opcode, globalColumnBases.getD t.opcode 0))) (by simp [hh, hr, tables])

/-- **`block_owners` of `layout_of`'s sides is the bus model's owners**: the framework's blocks
owned by nothing, then each table's blocks by their table. -/
theorem blockOwners_eq (logBytecode : Nat) (hs rs : List Nat) (hh : hs.length = 6)
    (hr : rs.length = 6) :
    blockOwners logBytecode [3 + (busBlocks hs rs).1.length, 3 + (busBlocks hs rs).2.1.length,
        (busBlocks hs rs).2.2.length] =
      [Bus.Balance.ownersOf 3 (busBlocks hs rs).1, Bus.Balance.ownersOf 3 (busBlocks hs rs).2.1,
        Bus.Balance.ownersOf 0 (busBlocks hs rs).2.2] := by
  have hpush := owners_side hs rs hh hr (·.push)
  have hpull := owners_side hs rs hh hr (·.pull)
  have hcount : ((List.zip tables (List.zip hs rs)).flatMap fun p ↦
        p.1.countColumns.map fun l ↦ (⟨p.2.1, p.2.2, [Form.col l], p.1.opcode⟩ : BusBlock)).map
      (fun b ↦ some (b.owner, globalColumnBases.getD b.owner 0)) =
      tables.flatMap fun t ↦
        List.replicate t.countColumns.length
          (some (t.opcode, globalColumnBases.getD t.opcode 0)) := by
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def, List.map_const']
    exact flatMap_zip_fst tables _ (fun t ↦ List.replicate t.countColumns.length
      (some (t.opcode, globalColumnBases.getD t.opcode 0))) (by simp [hh, hr, tables])
  simp only [busBlocks] at hpush hpull hcount ⊢
  have len := fun {α β : Type} (l : List α) (f : α → β) ↦ (List.length_map (as := l) f).symm
  rw [len _ (fun b : BusBlock ↦ some (b.owner, globalColumnBases.getD b.owner 0)), hpush,
    len _ (fun b : BusBlock ↦ some (b.owner, globalColumnBases.getD b.owner 0)), hpull,
    len _ (fun b : BusBlock ↦ some (b.owner, globalColumnBases.getD b.owner 0)), hcount]
  unfold blockOwners blockKappaSources Bus.Balance.ownersOf
  simp only [List.map_append, List.map_flatMap, List.map_replicate, hpush, hpull, hcount]
  rw [show 3 = ([(0, 0), (1, 0), (0, logBytecode)] : List (Nat × Nat)).length from rfl]
  simp only [List.map_cons, List.map_nil]
  exact takeRuns_three _ _ _

/-! ## `prove_balance` as the orchestration calls it -/

/-- `leaf::BusForm` of the bus model as the orchestration's. -/
def busFormOf (f : Bus.Balance.BusForm) : BusForm := ⟨f.coeffs.toList, f.prods, f.constant⟩

/-- `leaf::BusProof` of the bus model as the orchestration's. -/
def busProofOf (p : Bus.Balance.BusProof) : BusProof :=
  ⟨p.claims.map ColumnClaim.ofSpec, p.point, p.forms.map fun fs ↦ fs.toList.map busFormOf⟩

/-- The meaning of `build_leaves`: the three sides' leaf vectors from the blocks, the columns, the
stacked bytecode and the fingerprint `(w, β)`. -/
abbrev Leaves : Type :=
  List Bus.Balance.Block → List Bus.Balance.Block → List Bus.Balance.Block → Array (Array K) →
    Array K → List E → E → Array E × Array E × Array E

/-- **`leaf::prove_balance` as the orchestration calls it** (`Callees.proveBalance`): the bus
model on the blocks through `toBal`, the columns, the program's stacked bytecode `stacked`, and
`build_leaves`' meaning `leaves`. -/
def proveBalanceA (toBal : T.Block → Bus.Balance.Block) (stacked : T.Program → Array K)
    (leaves : Leaves) (push pull count : List T.Block) (cols : List (Array K))
    (program : T.Program) (owners : List (List (Option (Nat × Nat)))) (spans : List (Nat × Nat)) :
    Script BusProof :=
  let P := push.map toBal
  let Q := pull.map toBal
  let R := count.map toBal
  (Bus.Balance.proveBalance P Q R cols.toArray (stacked program) owners spans
    (leaves P Q R cols.toArray (stacked program))).map busProofOf

/-- The bus model at the specification's layout and columns, as `proveBalance_eq_busFast` runs
it. -/
def specBalance (layout : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K))
    (leaves : List E → E → Array E × Array E × Array E) : Script Bus.Balance.BusProof :=
  Bus.Balance.proveBalance
    (Bus.Balance.frameworkPush layout.logMemory layout.logBytecode ++
      layout.push.map Bus.Balance.tableBlock)
    (Bus.Balance.frameworkPull layout.logMemory layout.logBytecode ++
      layout.pull.map Bus.Balance.tableBlock)
    (layout.count.map Bus.Balance.tableBlock) cols layout.bytecode.toArray
    [Bus.Balance.ownersOf 3 layout.push, Bus.Balance.ownersOf 3 layout.pull,
      Bus.Balance.ownersOf 0 layout.count] Bus.Balance.tableSpans leaves

/-- **`build_leaves`' meaning** at the specification's layout and columns: the specification's
leaf vectors (`specLeaves`). The bus leaves' model proves it. -/
def LeavesSpec (leaves : Leaves) (layout : LeanVM.Protocol.Verifier.Layout)
    (cols : Array (Array K)) : Prop :=
  leaves (Bus.Balance.frameworkPush layout.logMemory layout.logBytecode ++
      layout.push.map Bus.Balance.tableBlock)
    (Bus.Balance.frameworkPull layout.logMemory layout.logBytecode ++
      layout.pull.map Bus.Balance.tableBlock)
    (layout.count.map Bus.Balance.tableBlock) cols layout.bytecode.toArray =
    Bus.Balance.specLeaves layout cols

/-- `layout_of`'s blocks and owners, at the layout `buildLayout` derives, through `toBal`: the bus
model's blocks of the specification's layout. -/
theorem layoutOfA_bus (blk : Layout.Block → T.Block) (toBal : T.Block → Bus.Balance.Block)
    (hblk : ∀ b, toBal (blk b) = blockBal b) {bytecode : List K} {logMemory : Nat}
    {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (h : buildLayout bytecode logMemory rows = some L) :
    let l := layoutOfA blk L.logBytecode logMemory rows
    l.push.map toBal = Bus.Balance.frameworkPush L.logMemory L.logBytecode ++
        L.push.map Bus.Balance.tableBlock ∧
      l.pull.map toBal = Bus.Balance.frameworkPull L.logMemory L.logBytecode ++
        L.pull.map Bus.Balance.tableBlock ∧
      l.count.map toBal = L.count.map Bus.Balance.tableBlock ∧
      (busWiring L.logBytecode l).1 = [Bus.Balance.ownersOf 3 L.push,
        Bus.Balance.ownersOf 3 L.pull, Bus.Balance.ownersOf 0 L.count] := by
  obtain ⟨hlen, hm, hH, hB, -⟩ := Layout.buildLayout_some h
  have hrows : (rowsVec rows).toList = rows := toList_rowsVec hlen
  have h' := h
  rw [← hrows] at h'
  obtain ⟨-, hpush, hpull, hcount, -, -⟩ := Layout.layoutOf_eq h'
  have hmem : ∀ b ∈ L.push ++ L.pull ++ L.count,
      b ∈ (busBlocks L.tableLogHeights rows).1 ++ (busBlocks L.tableLogHeights rows).2.1 ++
        (busBlocks L.tableLogHeights rows).2.2 := by
    rw [hB]; exact fun b hb ↦ hb
  have hmap : ∀ (l : List BusBlock), (∀ b ∈ l, b ∈ L.push ++ L.pull ++ L.count) →
      l.map (fun b ↦ blockBal (Layout.blockOf b)) = l.map Bus.Balance.tableBlock := fun l hl ↦
    List.map_congr_left fun b hb ↦ blockOf_bal (hmem b (hl b hb))
  simp only [layoutOfA, layoutOfRs]
  rw [hpush, hpull, hcount, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_map, Function.comp_def, hblk]
    rw [frameworkPush_bal, hmap L.push (fun b hb ↦ by simp [hb])]
  · simp only [List.map_append, List.map_map, Function.comp_def, hblk]
    rw [frameworkPull_bal, hmap L.pull (fun b hb ↦ by simp [hb])]
  · simp only [List.map_map, Function.comp_def, hblk]
    exact hmap L.count (fun b hb ↦ by simp [hb])
  · have hl6 : L.tableLogHeights.length = 6 := by rw [hH]; simp [tableLogFloors, hlen, tables]
    have := blockOwners_eq L.logBytecode L.tableLogHeights rows hl6 (by simpa [tables] using hlen)
    rw [hB] at this
    have e1 : (List.map blk (Layout.frameworkPush L.logBytecode logMemory ++
        List.map Layout.blockOf L.push)).length = 3 + L.push.length := by
      simp only [List.length_map, List.length_append, Layout.frameworkPush, List.length_cons,
        List.length_nil]
    have e2 : (List.map blk (Layout.frameworkPull L.logBytecode logMemory ++
        List.map Layout.blockOf L.pull)).length = 3 + L.pull.length := by
      simp only [List.length_map, List.length_append, Layout.frameworkPull, List.length_cons,
        List.length_nil]
    have e3 : (List.map blk (List.map Layout.blockOf L.count)).length = L.count.length := by
      simp only [List.length_map]
    show blockOwners L.logBytecode [_, _, _] = _
    rw [e1, e2, e3]
    exact this

/-! ## The bus's contracts -/

/-- **The bus's moves** (`Stages.busMoves`): `prove_balance` on `layout_of`'s blocks, its result
forgotten, is `busFast` of the witness, given that the orchestration's `layout_of` and
`prove_balance` are lane A's models (`hlayout`, `hprove`), that `cpu::build` keeps the layout
(`hbuild`), the executor's facts (`hlb`, `hlm`, `hrows`), that `Witness::columns` are the
witness's columns (`hcols`, the witness columns' model), that the program's stacked bytecode is
the layout's (`hbc`), and `build_leaves`' meaning (`hleaves`, the bus leaves' model). -/
theorem busMoves_of (C : Callees T) (blk : Layout.Block → T.Block)
    (toBal : T.Block → Bus.Balance.Block) (hblk : ∀ b, toBal (blk b) = blockBal b)
    (stacked : T.Program → Array K) (leaves : Leaves)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    (hprove : C.proveBalance = proveBalanceA toBal stacked leaves)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    {w : Orch.Witness T} (hw : w = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks)
    (hcols : (C.columns w).toArray = W.cols) (hbc : stacked program = W.layout.bytecode.toArray)
    (hleaves : LeavesSpec leaves W.layout W.cols) :
    C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
        (busWiring (C.logBytecode program) w.layout).1 tableSpans =
      (specBalance W.layout W.cols (Bus.Balance.specLeaves W.layout W.cols)).map busProofOf ∧
    (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
        (busWiring (C.logBytecode program) w.layout).1 tableSpans).map (fun _ ↦ ()) =
      busFast W.layout W.cols := by
  have hL := buildLayout_of_witness hW
  obtain ⟨hp, hq, hr, ho⟩ := layoutOfA_bus blk toBal hblk hL
  have hl : w.layout = layoutOfA blk W.layout.logBytecode t.logMemorySize W.rows := by
    rw [hw, (hbuild _ _ _ _).1, hlayout, hlb, hlm, hrows, (Bus.Balance.witness_layout hW).2]
  have hlb' : C.logBytecode program = W.layout.logBytecode := by
    rw [hlb, (Bus.Balance.witness_layout hW).2]
  have heq : C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring (C.logBytecode program) w.layout).1 tableSpans =
      (specBalance W.layout W.cols (Bus.Balance.specLeaves W.layout W.cols)).map busProofOf := by
    rw [hprove]
    unfold proveBalanceA specBalance
    dsimp only
    rw [hcols, hl, hlb', hp, hq, hr, ho, hbc, ← hleaves]
    rfl
  refine ⟨heq, ?_⟩
  rw [heq, Script.map_map]
  exact Bus.Balance.proveBalance_eq_busFast_witness hW

/-! ## The Rust's proof beside the verifier's result -/

/-- **`leaf::BusForm`'s meaning** on a row whose local column `i` is `col i`: the constant, the
linear part and the products. -/
def busFormEval (f : BusForm) (col : Nat → E) : E :=
  f.constant + sumE (f.coeffs.zipIdx.map fun (c, i) ↦ c * col i) +
    sumE (f.prods.map fun (i, j, k) ↦ k * col i * col j)

/-- **Lane A's relation between the verifier's bus result and the Rust's bus proof**: the same
claims and point; each of the Rust's forms (`forms[tree][table]`) means the verifier's form of
its table and tree (`forms[table][tree]`); and each has a coefficient a column of its table and
products of its table's columns (`BusForm::new(width)`, `accumulate_form`). -/
def busRelA (a : BusResult) (b : BusProof) : Prop :=
  b.claims = a.claims.map ColumnClaim.ofSpec ∧ b.point = a.point ∧
    (∀ s < nTrees, ∀ t < tables.length, ∀ col : Nat → E,
      busFormEval ((b.forms.getD s []).getD t default) col =
        ((a.forms.getD t []).getD s {}).evaluate col) ∧
    ∀ s < nTrees, ∀ t < tables.length,
      ((b.forms.getD s []).getD t default).coeffs.length = (tables.getD t default).width ∧
        ∀ p ∈ ((b.forms.getD s []).getD t default).prods,
          p.1 < (tables.getD t default).width ∧ p.2.1 < (tables.getD t default).width

/-- `Stages.busClaims` of `busRelA`. -/
theorem busClaims_busRelA (a : BusResult) (b : BusProof) (h : busRelA a b) :
    b.claims = a.claims.map ColumnClaim.ofSpec ∧ b.point = a.point :=
  ⟨h.1, h.2.1⟩

/-- Following along `map`. -/
theorem followsUpTo_map {α β γ : Type} {R : α → γ → Prop} {f : β → γ} {P : VerifierProgram α}
    {M : Script β} (h : FollowsUpTo (fun a b ↦ R a (f b)) P M) : FollowsUpTo R P (M.map f) := by
  induction h with
  | ret h => exact .ret h
  | fail M => exact .fail _
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

/-- **The bus model follows the verifier's bus phase** until it fails, its proof related to the
verifier's result by `busRelA`, at the specification's layout and columns and with the
specification's leaves. The bus model's own statement (the GKR's moves along
`verifyGkrGrandProducts`, the decomposition's along the framework reads and `bytecodeShare`, and
the decomposition's forms as `accumulateSide`'s). -/
def BusFollowsSpec (W : LeanVM.Prover.Witness) : Prop :=
  FollowsUpTo (fun a p ↦ busRelA a (busProofOf p)) (verifyBusBalance W.layout)
    (specBalance W.layout W.cols (Bus.Balance.specLeaves W.layout W.cols))

/-- **The bus follows the verifier** (`Stages.busFollows` at `busRelA`), from the bus model's
statement `BusFollowsSpec`, under `busMoves_of`'s glue. -/
theorem busFollows_of (C : Callees T) (blk : Layout.Block → T.Block)
    (toBal : T.Block → Bus.Balance.Block) (hblk : ∀ b, toBal (blk b) = blockBal b)
    (stacked : T.Program → Array K) (leaves : Leaves)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    (hprove : C.proveBalance = proveBalanceA toBal stacked leaves)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    {w : Orch.Witness T} (hw : w = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks)
    (hcols : (C.columns w).toArray = W.cols) (hbc : stacked program = W.layout.bytecode.toArray)
    (hleaves : LeavesSpec leaves W.layout W.cols) (hfollows : BusFollowsSpec W) :
    FollowsUpTo busRelA (verifyBusBalance W.layout)
      (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
        (busWiring (C.logBytecode program) w.layout).1 tableSpans) := by
  rw [(busMoves_of C blk toBal hblk stacked leaves hlayout hbuild hprove hW hlb hlm hrows hw hcols
    hbc hleaves).1]
  exact followsUpTo_map hfollows

end

end ProverAsm.Model.OrchA
