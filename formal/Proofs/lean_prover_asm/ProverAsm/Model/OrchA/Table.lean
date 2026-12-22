module

public import ProverAsm.Model.OrchA.Bus
public import ProverAsm.Model.OrchA.Shape
public import ProverAsm.Model.Table.Witness
import Mathlib.Tactic.Ring
import ProverAsm.Heavy
public meta import Spec.Verifier.Layout

/-!
# The table sumcheck's contracts, from `table_sumcheck::prove`'s model

The orchestration's contracts on `table_sumcheck::prove` (`Stages.tableMoves`, `tableFollows`),
from lane A's model of it (`Table.prove`, `Table.tablePhase_eq`).

The glue: the orchestration's and the model's `BusForm`, `TableInput` and claims are the same
Rust types written apart (`formTab`, `inputTab`, `claimsOrch`); `Callees.tableSumcheck` is
`tableSumcheckA`, the model through them; the orchestration's `table_inputs` (on the columns as a
list and the tables' spans) is the model's (`tableInputs_tab`). The model's hypotheses: the
columns hold the tables' (`ColsOk_colsOf` of the witness), its forms agree with the verifier's
(`formsOk_of`, from `busRelA` and the verifier's forms of degree two, `BusFormsDeg2`), and the bus
point covers the tallest table (`heights_le_point`).

The model does not yet state that it follows the verifier's table sumcheck; that is a hypothesis
(`TableFollowsSpec`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch
open LeanVM.Prover.Script (FollowsUpTo VReturns)

@[expose] public section

variable {T : Types}

/-! ## The glue -/

/-- `leaf::BusForm` as the table model's. -/
def formTab (f : Orch.BusForm) : Table.BusForm := ⟨f.coeffs, f.prods, f.constant⟩

/-- `table_sumcheck::TableInput` as the table model's. -/
def inputTab (i : Orch.TableInput) : Table.TableInput := ⟨i.tau, i.cols, formTab i.form⟩

/-- `table_sumcheck::Claims` of the table model as the orchestration's. -/
def claimsOrch (c : Table.Claims) : TableClaims := ⟨c.chi, c.evals⟩

/-- **`table_sumcheck::prove` as the orchestration calls it** (`Callees.tableSumcheck`). -/
def tableSumcheckA (inputs : List Orch.TableInput) (zeta : List E) : Script (List TableClaims) :=
  (Table.prove (inputs.map inputTab) zeta).map (·.map claimsOrch)

/-- The bus proof's forms as the table model's. -/
def formsTab (b : BusProof) : List (List Table.BusForm) := b.forms.map (·.map formTab)

theorem formTab_scaled (f : Orch.BusForm) (w : E) :
    formTab (f.scaled w) = (formTab f).scaled w := rfl

private theorem zipWith_add (a b : List E) :
    List.zipWith (· + ·) a b = (a.zip b).map fun p ↦ p.1 + p.2 := by
  induction a generalizing b with
  | nil => rfl
  | cons x a ih => cases b <;> simp [ih]

theorem formTab_sum : ∀ fs : List Orch.BusForm,
    formTab (Orch.BusForm.sum fs) = Table.BusForm.sum (fs.map formTab)
  | [] => rfl
  | f :: fs => by
    simp only [Orch.BusForm.sum, Table.BusForm.sum, List.map_cons, List.foldl_map]
    induction fs generalizing f with
    | nil => rfl
    | cons g fs ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp only [formTab, zipWith_add]

theorem formsTab_getD (b : BusProof) (s t : Nat) :
    ((formsTab b).getD s []).getD t default = formTab ((b.forms.getD s []).getD t default) := by
  simp only [formsTab, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases b.forms[s]? with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases row[t]? <;> rfl

/-- **The orchestration's `table_inputs` is the model's**, on six heights, the columns as a
list. -/
theorem tableInputs_tab (taus : List Nat) (htaus : taus.length = 6) (b : BusProof)
    (cols : Array (Array K)) (xi : E) :
    (tableInputs taus b cols.toList tableSpans xi).map inputTab =
      Table.tableInputs taus (formsTab b) cols xi := by
  apply List.ext_getElem (by simp [tableInputs, Table.tableInputs, tableSpans, htaus,
    globalColumnBases_eq, tableWidths_eq])
  intro i h1 h2
  have hi : i < 6 := by simpa [Table.tableInputs] using h2
  have hw := Table.width_tables hi
  simp only [tableInputs, Table.tableInputs, List.getElem_map, List.getElem_zipIdx,
    List.getElem_zip, List.getElem_range, Nat.zero_add, tableSpans, inputTab]
  rw [List.getD_eq_getElem?_getD (l := taus), List.getElem?_eq_getElem (by omega),
    Option.getD_some, hw, List.getD_eq_getElem?_getD (l := globalColumnBases),
    List.getElem?_eq_getElem (by rw [globalColumnBases_eq]; simp; omega), Option.getD_some,
    List.getD_eq_getElem?_getD (l := tableWidths),
    List.getElem?_eq_getElem (by rw [tableWidths_eq]; simp; omega), Option.getD_some,
    formTab_sum]
  simp only [List.map_map, Table.TableInput.mk.injEq, true_and]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  simp only [Function.comp_apply, formTab_scaled, formsTab_getD]

/-! ## The model's hypotheses -/

/-- `busFormEval` is the table model's `eval`. -/
theorem busFormEval_eq (f : Orch.BusForm) (col : Nat → E) :
    busFormEval f col = (formTab f).eval col := by
  rw [busFormEval, Table.BusForm.eval, sumE, sumE, Table.foldl_add_eq, Table.foldl_add_eq,
    zero_add, zero_add, add_assoc]
  refine congrArg (f.constant + ·) (congrArg (_ + ·) (congrArg List.sum
    (List.map_congr_left fun p _ ↦ ?_)))
  obtain ⟨i, j, k⟩ := p
  show k * col i * col j = col i * col j * k
  rw [mul_assoc, mul_comm]

/-- **The verifier's bus forms have degree two**: every monomial of every form the bus phase
returns has at most two columns (lean_vm's `FormsDeg2`,
`LeanVM.Protocol.EndToEnd.Complete.BusSide`). -/
def BusFormsDeg2 (W : LeanVM.Prover.Witness) : Prop :=
  ∀ a, VReturns (verifyBusBalance W.layout) a →
    ∀ t < 6, ∀ g ∈ a.forms.getD t [], ∀ term ∈ g.terms, term.1.length ≤ 2

/-- **The Rust's forms agree with the verifier's** (`FormsOk`), from `busRelA`. -/
theorem formsOk_of_busRelA {W : LeanVM.Prover.Witness} (hdeg : BusFormsDeg2 W) {a : BusResult}
    {b : BusProof} (ha : VReturns (verifyBusBalance W.layout) a) (hab : busRelA a b) :
    Table.FormsOk (formsTab b) a := by
  obtain ⟨-, -, hlen, hrows⟩ := verifyBusBalance_returns ha
  have h6 : tables.length = 6 := rfl
  refine Table.formsOk_of _ _ (fun t ht ↦ ?_) (hdeg a ha) (fun s hs t ht ↦ ?_)
    (fun s hs t ht col ↦ ?_)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hrows t _
  · rw [formsTab_getD]
    exact hab.2.2.2 s hs t (by omega)
  · rw [formsTab_getD, ← busFormEval_eq]
    exact hab.2.2.1 s hs t (by omega) col

set_option maxRecDepth 10000 in
/-- Every table has a push block. -/
theorem tables_push : (tables.all fun t ↦ !t.flushes.push.isEmpty) = true := by heavy_decide

/-- A list's `max` fold is below a bound of its entries. -/
theorem foldl_max_le : ∀ (l : List Nat) (m d : Nat), m ≤ d → (∀ x ∈ l, x ≤ d) → l.foldl max m ≤ d
  | [], _, _, hm, _ => hm
  | y :: l, m, d, hm, h => by
    rw [List.foldl_cons]
    exact foldl_max_le l _ d (max_le hm (h y (.head _))) fun x hx ↦ h x (.tail _ hx)

/-- **The bus point covers the tallest table**: each table's height is the log-size of one of its
push blocks, which the push side's depth covers. -/
theorem heights_le_point {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) {a : BusResult}
    (ha : VReturns (verifyBusBalance W.layout) a) :
    W.layout.tableLogHeights.foldl max 0 ≤ a.point.length := by
  have hB := witness_buildLayout hW
  obtain ⟨hlen, -, -, hBl, -⟩ := Layout.buildLayout_some hB
  have hH := (buildLayout_placements hB).2
  rw [(verifyBusBalance_returns ha).1]
  refine foldl_max_le _ _ _ (Nat.zero_le _) fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hti : i < tables.length := by omega
  -- the table's first push block
  obtain ⟨c, hc⟩ : ∃ c, c ∈ tables[i].flushes.push := by
    have := List.all_eq_true.1 tables_push _ (List.getElem_mem hti)
    cases h : tables[i].flushes.push with
    | nil => rw [h] at this; cases this
    | cons c _ => exact ⟨c, .head _⟩
  have hmem : W.layout.tableLogHeights[i] ∈
      ([0, W.layout.logMemory, W.layout.logBytecode] ++ W.layout.push.map (·.logRows)) := by
    refine List.mem_append_right _ (List.mem_map.2 ⟨⟨W.layout.tableLogHeights[i],
      W.rows[i]'(by omega), c, tables[i].opcode⟩, ?_, rfl⟩)
    rw [show W.layout.push = (busBlocks W.layout.tableLogHeights W.rows).1 by rw [hBl]]
    simp only [busBlocks]
    refine List.mem_flatMap.2 ⟨(tables[i], W.layout.tableLogHeights[i], W.rows[i]'(by omega)),
      ?_, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    have hz : i < (List.zip tables (List.zip W.layout.tableLogHeights W.rows)).length := by
      simp; omega
    have := List.getElem_mem hz
    simpa [List.getElem_zip] using this
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hmem
  have := le_stackOffsets _ hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjx] at this
  exact this

theorem buildWitness_cols {κ : Nat} (img : MemoryImage κ) (acc : Rows) (layout : Layout) :
    (buildWitness img acc layout).cols =
      colsOf img acc (buildWitness img acc layout).layout.tableLogHeights := by
  simp only [buildWitness]

/-- **A witness's columns are its instance's** (`colsOf`) at its layout's heights. -/
theorem witness_cols {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (h : witness? prog input t = some W) :
    ∃ κ, ∃ img : MemoryImage κ, ∃ acc : Rows, W.cols = colsOf img acc W.layout.tableLogHeights := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨_, _, _, buildWitness_cols _ _ _⟩
      · cases h
    · cases h
  · cases h

/-! ## The contracts -/

/-- **The table sumcheck follows the verifier's** until it fails, its claims the verifier's
evaluations: the table model's statement at the specification's heights and columns, on any bus
proof related to the verifier's result by `busRelA`. -/
def TableFollowsSpec (W : LeanVM.Prover.Witness) : Prop :=
  ∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
    FollowsUpTo (fun ev cs ↦ cs.map claimsOrch = claimsOf ev) (tableVerifier W.layout a xi)
      (Table.prove (Table.tableInputs W.layout.tableLogHeights (formsTab b) W.cols xi) a.point)

/-- The witness's table sumcheck inputs are the specification's. -/
private theorem inputs_eq (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    {w : Orch.Witness T} (hw : w = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks)
    (hcols : (C.columns w).toArray = W.cols) :
    w.layout.taus = W.layout.tableLogHeights ∧ C.columns w = W.cols.toList := by
  refine ⟨?_, by rw [← hcols, List.toList_toArray]⟩
  rw [hw, (hbuild _ _ _ _).1, hlayout, hlb, hlm, hrows, ← (Bus.Balance.witness_layout hW).2]
  obtain ⟨hlen, -⟩ := Layout.buildLayout_some (buildLayout_of_witness hW)
  have hL := buildLayout_of_witness hW
  rw [← toList_rowsVec hlen] at hL
  exact (Layout.layoutOf_eq hL).1

/-- **The table sumcheck's contracts** (`Stages.tableMoves`, `tableFollows` at `busRelA`): its
moves from the table model (`Table.tablePhase_eq`), its following of the verifier from the
model's statement `TableFollowsSpec`, under the layout's glue, the witness columns' (`hcols`) and
the verifier's forms of degree two (`hdeg`). -/
theorem table_of (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    (htable : C.tableSumcheck = tableSumcheckA)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    {w : Orch.Witness T} (hw : w = C.build program exec
      (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks)
    (hcols : (C.columns w).toArray = W.cols) (hdeg : BusFormsDeg2 W)
    (hfollows : TableFollowsSpec W) :
    (∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
      (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point).map
        (fun _ ↦ ()) = tableFastAfter W.cols W.layout.tableLogHeights a xi) ∧
    (∀ a b, VReturns (verifyBusBalance W.layout) a → busRelA a b → ∀ xi,
      FollowsUpTo (fun ev tc ↦ tc = claimsOf ev) (tableVerifier W.layout a xi)
        (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point)) := by
  obtain ⟨htaus, hc⟩ := inputs_eq C blk hlayout hbuild hW hlb hlm hrows hw hcols
  have hH : W.layout.tableLogHeights.length = 6 :=
    (buildLayout_placements (witness_buildLayout hW)).2
  have hin : ∀ b xi, (tableInputs w.layout.taus b (C.columns w) tableSpans xi).map inputTab =
      Table.tableInputs W.layout.tableLogHeights (formsTab b) W.cols xi := fun b xi ↦ by
    rw [htaus, hc]; exact tableInputs_tab _ hH b W.cols xi
  refine ⟨fun a b ha hab xi ↦ ?_, fun a b ha hab xi ↦ ?_⟩
  · rw [htable, tableSumcheckA, hin, hab.2.1, Script.map_map]
    obtain ⟨κ, img, acc, hW'⟩ := witness_cols hW
    have hcolsOk : Table.ColsOk W.cols W.layout.tableLogHeights := by
      rw [hW']; exact Table.ColsOk_colsOf img acc _
    have h := Table.tablePhase_eq W.cols W.layout.tableLogHeights (formsTab b) a hH
      (heights_le_point hW ha) hcolsOk (formsOk_of_busRelA hdeg ha hab)
    unfold Table.tablePhase tableFast at h
    rw [Script.bind_assoc] at h
    have h' := congrFun (Script.sample.inj h) xi
    exact h'
  · rw [htable, tableSumcheckA, hin, hab.2.1]
    exact followsUpTo_map (hfollows a b ha hab xi)

end

end ProverAsm.Model.OrchA
