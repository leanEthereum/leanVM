/-
  Zkvm.EndToEnd.Front.TablePhase

  leanVM's bus phase and table sumcheck as the generic wire M3's at leanVM's wire: the boundary
  hook's specification (the memory reads and the bytecode share), the shape of the leanISA
  certificate of the table phase's identities, and its reading as the generic identities.
-/

module

public import Snark.M3.Generic.BusTable
public import ArkLib.Data.CodingTheory.ReedSolomon
public import Clean.Air.FlatEnsemble
public import CompPoly.Multivariate.Eval
public import Zkvm.Verifier.Claims
import Zkvm.Verifier
public import Zkvm.EndToEnd.Front.BusShare
public import Zkvm.EndToEnd.Complete.BusLayout
public import Zkvm.Verifier.Gkr
public import Zkvm.EndToEnd.Front.CommitDoom
public import Zkvm.Piop.Wire

/-!
# leanVM's bus phase and table sumcheck on doom

The bus phase (`verifyBusBalance`) and the table phase (`tablePhaseClaims`) are the generic wire M3's at leanVM's wire (`busTable_eq`, `Zkvm/Piop/Wire.lean`), so their specification is the generic one (`Snark.M3.Generic.busTableSpec`) given two facts of leanVM's:

* **the boundary hook** (`leanVmHookSpec`): the two memory limbs and the two final counters are the typed protocol's boundary values (`leanVmHookFid.vals`, the claims' values), and the bytecode's share returns only the true share (`shareCheckSpec`), the good return (`leanVmHookFid.Good`);
* **the table phase's identities** (`TableFid`, the leanISA certificate's shape at what the bus phase read, `BusWit`): the rounds, the target, the formula and the claims of the program's own computation (`refTableTerms`, `rowsOf`, `cpsOf`, `fpsOf`) are the typed protocol's; `tableFid_gen` reads them as the generic identities (`Snark.M3.Generic.TableFid`) at the read's generic form (`BusWit.toGen`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
open Snark Snark.EndToEnd.Front
open Snark.M3.Generic (OracleInstance HookFid HookSpec toAlpha values_keep)
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

@[expose] public section

/-! ## The program's own computation -/

/-- The per-table loop of `table_sumcheck` on the evaluations read, one list per table. -/
def refTableTerms (constraintPowers formPowers point : List E) :
    List (Table × ℕ × List Form × E) → List (List E) → ℕ → E → List Verifier.ColumnClaim →
      E × List Verifier.ColumnClaim
  | [], _, _, final, claims => (final, claims)
  | _ :: _, [], _, final, claims => (final, claims)
  | (table, height, forms, weight) :: rest, evaluations :: evs, cursor, final, claims =>
    let summand := dot ((constraintPowers.drop cursor).take table.nConstraints)
      (table.constraints evaluations)
    let final := final +
      weight * (summand + dot formPowers (forms.map (·.evaluate (evaluations.getD · 0))))
    let claims := claims ++ evaluations.zipIdx.map fun (value, column) ↦
      ⟨globalColumnBases.getD table.opcode 0 + column, point.take height, value⟩
    refTableTerms constraintPowers formPowers point rest evs (cursor + table.nConstraints) final
      claims

/-- What the loop read: one list per table, of the table's width. -/
def ReadShape (rows : List (Table × ℕ × List Form × E)) (evs : List (List E)) : Prop :=
  List.Forall₂ (fun r ev ↦ ev.length = r.1.width) rows evs

/-- **The final loop is the generic one** at leanVM's vocabulary. -/
theorem refTableTerms_eq_gen (cps fps point : List E) :
    ∀ rows evs cursor final claims,
      refTableTerms cps fps point rows evs cursor final claims =
        Snark.M3.Generic.refTableTerms leanVmVocab cps fps point rows evs cursor final claims
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | (_, _, _, _) :: rest, _ :: evs, _, _, _ => by
    simp only [refTableTerms, Snark.M3.Generic.refTableTerms]
    exact refTableTerms_eq_gen cps fps point rest evs _ _ _

/-- What the bus phase reads after the fingerprint challenges: the sixteen slot weights and `β`,
the grand product's point and values, the boundary values, and the bytecode's share and point. -/
structure BusWit where
  /-- The sixteen slot weights. -/
  alphas : List E
  /-- `β`. -/
  beta : E
  /-- The grand product's point. -/
  point : List E
  /-- The three trees' values there. -/
  values : List E
  /-- The memory columns' values. -/
  memory : List E
  /-- `MEMORY_FINAL_COUNTERS`' value. -/
  mf : E
  /-- `BYTECODE_FINAL_COUNTERS`' value. -/
  bf : E
  /-- The bytecode's share of a bytecode leaf. -/
  share : E
  /-- The point the share's sumcheck leaves the bytecode at. -/
  bytecodePoint : List E

/-- The bus phase's result on what it read (`Complete.busOut`). -/
def BusWit.result (layout : Verifier.Layout) (w : BusWit) : BusResult :=
  Complete.busOut layout w.alphas w.beta w.point w.values w.memory w.mf w.bf w.share
    w.bytecodePoint

/-- **leanVM's wire** at the public-input digest `pd`, with the fixed polynomial's check
`computedBytecodeValue`. -/
abbrev leanVmW (pd : Digest256) : Snark.M3.Generic.Wire Verifier.Layout :=
  leanVmWire computedBytecodeValue
    (fun w p v ↦ (EndToEnd.Sound.moves_computedBytecodeValue w p v).scalarOnly) pd

/-- The read as the generic wire's: the hook's return on the memory values, the final counters,
the share and the bytecode's point. -/
def BusWit.toGen (pd : Digest256) (layout : Verifier.Layout) (w : BusWit) :
    Snark.M3.Generic.BusWit (leanVmW pd) :=
  ⟨w.alphas, w.beta, w.point, w.values,
    leanVmHookRet layout w.alphas w.point w.memory w.mf w.bf w.share w.bytecodePoint⟩

/-- **The generic wire's result is the read's.** -/
theorem result_toGen (pd : Digest256) (layout : Verifier.Layout) (w : BusWit) :
    toBusResult ((w.toGen pd layout).result layout) = w.result layout := rfl

/-- The share and its evaluation, the share's triple taken apart, are `shareProg`. -/
theorem shareProg_bind {β : Type} (weights low : List E) (words : List K)
    (k : E → List E → VerifierProgram β) :
    (bytecodeShare weights low >>= fun x ↦ match x with
      | (share, bytecodePoint, value) =>
        computedBytecodeValue words bytecodePoint value >>= fun _ ↦ k share bytecodePoint) =
      shareProg weights low words >>= fun r ↦ k r.1 r.2.1 := by
  unfold shareProg
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  congr 1

/-! ## The table phase's quantities and identities -/

/-- The number of constraints, `Σ n_constraints`. -/
def nCons : ℕ := (tables.map Table.nConstraints).sum

/-- The constraint powers of `ξ`. -/
def cpsOf (ξ : E) : List E := (powers ξ (nCons + nTrees)).take nCons

/-- The form powers of `ξ`. -/
def fpsOf (ξ : E) : List E := (powers ξ (nCons + nTrees)).drop nCons

/-- The rows of the final loop at the point `point` (the challenges reversed). -/
def rowsOf (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    List (Table × ℕ × List Form × E) :=
  List.zip tables (List.zip layout.tableLogHeights
    (List.zip bus.forms (Verifier.tableWeights layout.tableLogHeights bus.point point)))

/-- The grind before `ξ`: for the batch's degree in `ξ`, its `n_constraints + N_TREES` powers less
one (`lib.rs`). -/
def xiGrindBits : ℕ := grindingBits (nCons + nTrees - 1)

/-- The error of the combiner of leanVM's three trees over at most `L₀` candidates,
`L₀ · 2 / |E|`: `Snark.Piop.lambdaError 3` (`lambdaError_eq`). -/
noncomputable def lambdaError (L₀ : ℕ) : ℝ≥0∞ :=
  L₀ * ((((3 - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

theorem lambdaError_eq (L₀ : ℕ) : lambdaError L₀ = Snark.Piop.lambdaError 3 L₀ := rfl

theorem tables_width_pos : ∀ t ∈ tables, 0 < t.width := by decide

theorem rowsOf_width_pos (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    ∀ r ∈ rowsOf layout bus point, 0 < r.1.width := fun _ hr ↦
  tables_width_pos _ (List.of_mem_zip hr).1

variable (I : OracleInstance) (hI : Bus.Conditions I) (input : I.Stmt) (layout : Verifier.Layout)

/-- The grand product's last statement on what the bus phase read. -/
def BusWit.layer (w : BusWit) : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus :=
  Snark.Piop.layerStmtOf 3 (input, (M3.Generic.toAlpha w.alphas, w.beta)) I.μBus ⟨w.values, w.point⟩

/-- The boundary values as the protocol's message. -/
def BusWit.vals (w : BusWit) : Vector E I.busClaims := vecOf I.busClaims (w.memory ++ [w.mf, w.bf])

/-- The protocol's statement after the bus phase, on what it read. -/
def busStmt (w : BusWit) : I.Stmt × Snark.BusOut I := (input, Bus.busOut hI (w.layer I input) (w.vals I))

/-- The sumcheck's statement after its rounds. -/
def tableStmt (w : BusWit) (ξ : E) (ch : List E) (claim : E) :
    SumcheckRound.Stmt (TableSumcheck.Data I) E I.τmax :=
  ((busStmt I hI input w, ξ), (vecOf I.τmax ch, claim))

/-- **The program's computations are the protocol's**: the identities between the table phase's
target, final check and claims and the protocol's batched claim, formula and output claims, at
what the bus phase read. `colOf` numbers the protocol's columns as the program does. -/
structure TableFid (colOf : I.ColumnId → ℕ) (w : BusWit) : Prop where
  /-- The rounds: `max` of the heights is `τ_max`. -/
  rounds : layout.tableLogHeights.foldl max 0 = I.τmax
  /-- The target is the protocol's batched claim. -/
  target : ∀ ξ, dot (fpsOf ξ) (w.result layout).totals =
    powerBatch (TableSumcheck.claimed I (busStmt I hI input w)) ξ
  /-- The final check's value is the protocol's formula. -/
  formula : ∀ ξ (ch : List E) (evs : List (List E)), ch.length = I.τmax →
    ReadShape (rowsOf layout (w.result layout) ch.reverse) evs →
    (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse (rowsOf layout (w.result layout) ch.reverse) evs
      0 0 []).1 = TableSumcheck.formula I (busStmt I hI input w, ξ) (vecOf I.τmax ch).reverse
        (vecOf I.tableColumns evs.flatten)
  /-- The protocol's output claims are among the program's. -/
  claims : ∀ ξ (ch : List E) (claim : E) (evs : List (List E)), ch.length = I.τmax →
    ReadShape (rowsOf layout (w.result layout) ch.reverse) evs →
    ∀ c ∈ (TableSumcheck.tableOut I (tableStmt I hI input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)).2.columns.toList,
      (⟨colOf c.col, c.point.toList, c.value⟩ : Verifier.ColumnClaim) ∈
        (w.result layout).claims ++ (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse
          (rowsOf layout (w.result layout) ch.reverse) evs 0 0 []).2
  /-- Every table has a row of the loop, so the final values are read after the last round. -/
  rows : ∀ pt, rowsOf layout (w.result layout) pt ≠ []

/-! ## The boundary hook -/

/-- The claims' values of leanVM's hook return: the memory values and the final counters. -/
theorem leanVmHookRet_values (layout : Verifier.Layout) (weights point memory : List E)
    (mf bf share : E) (bytecodePoint : List E) (hm : memory.length = 2) :
    (leanVmHookRet layout weights point memory mf bf share bytecodePoint).1.map
        (·.value) = memory ++ [mf, bf] := by
  match memory, hm with
  | [a, b], _ => rfl

/-- **leanVM's hook read into an instance**: the boundary values are the claims' values (the
memory limbs and the final counters), and a good return is one on two memory limbs whose share is
the bytecode's true share. -/
def leanVmHookFid (pd : Digest256) : HookFid (leanVmW pd) I where
  vals hk := vecOf I.busClaims (hk.1.map (·.value))
  Good layout alphas point hk := ∃ (memory : List E) (mf bf share : E) (bytecodePoint : List E),
    memory.length = 2 ∧
    share = shareTotal (vecOf (2 ^ 4) alphas)
      (slotValues layout.bytecode (point.take layout.logBytecode)) ∧
    hk = leanVmHookRet layout alphas point memory mf bf share bytecodePoint

/-- The boundary values of leanVM's hook return are the memory values and the final counters. -/
theorem vals_leanVmHookRet (pd : Digest256) (layout : Verifier.Layout)
    (weights point memory : List E) (mf bf share : E) (bytecodePoint : List E)
    (hm : memory.length = 2) :
    (leanVmHookFid I pd).vals (leanVmHookRet layout weights point memory mf bf share
      bytecodePoint) = vecOf I.busClaims (memory ++ [mf, bf]) :=
  congrArg (vecOf I.busClaims) (leanVmHookRet_values layout weights point memory mf bf share
    bytecodePoint hm)

/-- The boundary values of a read's generic form are the read's. -/
theorem vals_toGen (pd : Digest256) (w : BusWit) (hm : w.memory.length = 2) :
    (leanVmHookFid I pd).vals (w.toGen pd layout).hook = w.vals I :=
  vals_leanVmHookRet I pd layout _ _ _ _ _ _ _ hm

variable {εmax : ℝ≥0∞} (cands : List Ev → Option (Set (∀ i, TheOracle I i)))

open Classical in
/-- **leanVM's boundary hook's specification**: the memory limbs and the final counters (the
protocol's last message, `values_keep`), then the bytecode's share (`shareCheckSpec`, through one
candidate oracle `o₀`; each of its rounds' challenges at `2/|E|`). The bytecode has
`2 ^ (logBytecode + busBits)` words and its log-size is within the push side's depth, as
`build_layout` makes them. -/
noncomputable def leanVmHookSpec (pd : Digest256) (hs : Snark.EndToEnd.Front.CandsStable cands)
    (o₀ : ∀ i, TheOracle I i) (he : roundError 1 2 + 0 ≤ εmax)
    (hbc : layout.bytecode.length = 2 ^ (layout.logBytecode + busBits))
    (hlb : layout.logBytecode ≤ I.μBus) :
    HookSpec (leanVmW pd) I hI (leanVmHookFid I pd) cands input layout εmax :=
  fun alphas beta point values T hT _ hpl _ ↦
  let ℓ := Snark.Piop.layerStmtOf 3 (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩
  let P : List Ev → Prop := CDoom cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)) ℓ
  have hP : ∀ h x, P h → P (h ++ [Ev.read x]) := fun _ _ hp ↦ hp.append hs _
  Spec.congr (leanVmHook_eq computedBytecodeValue layout alphas point).symm <|
  (readNSuccSpec P hP zero_le 1).bind' fun memory ↦
  (Spec.readE (Post := fun _ h ↦ memory.length = 2 ∧ P h)
    (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) zero_le).bind' fun mf ↦
  let P' : E → List Ev → Prop := fun bf h ↦ memory.length = 2 ∧
    CDoom cands (Seam.bus I) (input, Bus.busOut hI ℓ (vecOf I.busClaims (memory ++ [mf, bf]))) h
  (Spec.readE (Post := P')
    (fun _ bf hp ↦ by
      obtain ⟨hm, C, hC, hR⟩ := hp
      exact ⟨hm, C, hs _ _ C hC, values_keep I hI hR _⟩) zero_le).bind' fun bf ↦
  (shareCheckSpec (T := T) I o₀
      (by rw [hbc, List.length_take, hpl, Nat.min_eq_left hlb]; rfl) (P' bf)
      (fun _ l hp ↦ ⟨hp.1, hp.2.append hs l⟩) hT he).bind' fun r ↦
  (Spec.ret (Post := fun hk h ↦ (leanVmHookFid I pd).Good layout alphas point hk ∧
      CDoom cands (Seam.bus I) (input, Bus.busOut hI ℓ ((leanVmHookFid I pd).vals hk)) h)
    (leanVmHookRet layout alphas point memory mf bf r.1 r.2.1)).mono
    (fun _ hp ↦ ⟨⟨memory, mf, bf, r.1, r.2.1, hp.1.1, hp.2, rfl⟩, by
      rw [vals_leanVmHookRet I pd layout alphas point memory mf bf r.1 r.2.1 hp.1.1]
      exact hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The identities as the generic ones -/

/-- A claim of the protocol as the program's, through a column numbering. -/
def refClaim (colOf : I.ColumnId → ℕ) (c : Snark.ColumnClaim I) : Verifier.ColumnClaim :=
  ⟨colOf c.col, c.point.toList, c.value⟩

/-- **The leanISA identities are the generic ones** at the read's generic form, the memory values
two. -/
theorem tableFid_gen (pd : Digest256) (colOf : I.ColumnId → ℕ) (w : BusWit)
    (hm : w.memory.length = 2) (fid : TableFid I hI input layout colOf w) :
    Snark.M3.Generic.TableFid (leanVmW pd) I hI (leanVmHookFid I pd) input layout
      (refClaim I colOf) (w.toGen pd layout) := by
  have hv := vals_toGen I layout pd w hm
  have hs : Snark.M3.Generic.busStmt (leanVmW pd) I hI (leanVmHookFid I pd) input
      (w.toGen pd layout) = busStmt I hI input w := by
    simp only [Snark.M3.Generic.busStmt, busStmt, hv]
    rfl
  have ht : ∀ ξ ch claim, Snark.M3.Generic.tableStmt (leanVmW pd) I hI (leanVmHookFid I pd) input
      (w.toGen pd layout) ξ ch claim = tableStmt I hI input w ξ ch claim := fun ξ ch claim ↦ by
    simp only [Snark.M3.Generic.tableStmt, tableStmt, hs]
  refine ⟨tables_width_pos, fid.rounds, fun ξ ↦ ?_, fun ξ ch evs hch hsh ↦ ?_,
    fun ξ ch claim evs hch hsh c hc ↦ ?_, fid.rows⟩
  · rw [hs]
    exact fid.target ξ
  · rw [hs, ← refTableTerms_eq_gen]
    exact fid.formula ξ ch evs hch hsh
  · rw [ht] at hc
    rw [← refTableTerms_eq_gen]
    exact fid.claims ξ ch claim evs hch hsh c hc

end
end LeanVM.Protocol.EndToEnd.Front
