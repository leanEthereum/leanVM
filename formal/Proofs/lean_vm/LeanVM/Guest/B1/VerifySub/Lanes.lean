/-
  LeanVM.Guest.B1.VerifySub.Lanes

  The `KECCAK` virtual columns among `verify_tables`' claims: where they are, their point, their
  values.
-/

module

public import LeanVM.Guest.B1.Tables.InterfaceP
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Protocol.Compile.Prog
import Mathlib.Data.List.GetD
import LeanVM.Guest.LitRef
import LeanVM.Facts.LayoutNumbers

/-!
# The virtual columns among the claims

`tablesSeg` returns one claim per column (`claims`), `N_CLAIMS` in `claimColumns`'s order, the
`KECCAK` row's virtual columns among them, at one point (`tablesSeg_lanes`): the slots from
`KECCAK_OUT_POOL` (`Tables.virtAt`) up to `Tables.virtEnd`, in column order, and no other slot is
virtual (`claimColumns_*`, by the kernel).

* `filter_lanes_eq`, `filter_notLanes_eq`: the virtual claims are the slots from `Tables.virtAt`
  up to `Tables.virtEnd`, the rest those before `Tables.virtAt` and from `Tables.virtEnd`.
* `lanes_facts`: `keccakPhaseClaims`' check holds; the virtual claims' point is the table
  sumcheck's, cut to the `KECCAK` table's height `taus[5]`; the output words and the input words
  `keccakClaims` takes are the `nVirtualCols` values at
  `col_eval_words·g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Verifier.Claims

@[expose] public section

variable {rd : Reader}

/-! ## A run's returns -/

/-- **A run returns what every value the program can return is.** -/
theorem runId_of_allRet {α : Type} {P : α → Prop} {p : VerifierProgram α} (hp : AllRet p P) :
    ∀ {st : TypedState} {r : α × TypedState}, runId p st = some r → P r.1 := by
  induction hp with
  | ret h => intro st r e; cases e; exact h
  | fail => intro st r e; cases e
  | read _ ih =>
    intro st r e
    simp only [runId, runTyped] at e
    split at e
    · exact ih _ e
    · cases e
  | sample _ ih => intro st r e; exact ih _ e
  | grind _ ih =>
    intro st r e
    simp only [runId, runTyped] at e
    split at e
    · simp only [bind, pure] at e
      split at e
      · exact ih e
      · cases e
    · cases e
  | commit _ ih =>
    intro st r e
    simp only [runId, runTyped] at e
    split at e
    · split at e
      · exact ih e
      · cases e
    · cases e
  | query _ ih =>
    intro st r e
    simp only [runId, runTyped] at e
    split at e
    · simp only [bind] at e
      split at e
      · exact ih _ e
      · cases e
    · cases e

/-- A carried run returns what every value the program can return is. -/
theorem RunsTo.allRet {α : Type} {P : α → Prop} {p : VerifierProgram α} {s s' : Fs} {xs : List E}
    {a : α} (h : RunsTo p s xs a s') {sp : Sponge} (hs : s.Carries sp) (hp : AllRet p P) : P a := by
  obtain ⟨_, -, e⟩ := h sp hs [] [] []
  exact runId_of_allRet hp e

/-! ## The claims `tablesSeg` returns -/

local macro "allret_chain" : tactic =>
  `(tactic| repeat (first
    | refine AllRet.bind (fun _ _ ↦ ?_) _ (allRet_true _)
    | split))

theorem allRet_busRest (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (weights : List E) (beta : E) (point treeValues : List E) :
    AllRet (Tables.busRest ev layout weights beta point treeValues) BusOk := by
  unfold Tables.busRest
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  allret_chain
  refine .ret ⟨?_, fun c hc ↦ ?_⟩
  · simp only [accumulateSide_length, List.length_map]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with hc | rfl | rfl
    · have := zipWith_columns _ _ _ id c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    · tauto
    · tauto

theorem layoutOf_ok (bytecode : List K) (logMem : ℕ) {rowsN : List ℕ}
    (hlen : rowsN.length = Tables.nTables) : LayoutOk (Tables.layoutOf bytecode logMem rowsN) := by
  refine ⟨?_, fun c hc ↦ placementsOf_isSome (columnKappas_length _ _ _) hc⟩
  show (Tables.tableHeightsOf rowsN).length = tables.length
  simp only [Tables.tableHeightsOf, List.length_zipWith, hlen]
  rfl

/-- **`tablesSeg`'s claims hold the `KECCAK` row's virtual ones**, one per column. -/
theorem allRet_tablesSeg (ev : List K → List E → E → VerifierProgram Unit) {layout : Layout}
    (hl : LayoutOk layout) (pi : Digest256) (weights : List E) (beta : E) (point tv : List E) :
    AllRet (Tables.tablesSeg ev layout pi weights beta point tv) fun r ↦
      ∃ row : List E × List E,
        r.2.filter (fun c ↦ decide (c.column ∈ keccakVirtualColumns)) = laneClaims row := by
  unfold Tables.tablesSeg
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine AllRet.bind (fun bus hb ↦ ?_) _ (allRet_busRest ev layout weights beta point tv)
  rw [tablePhaseClaims_eq, VerifierProgram.bind_assoc]
  refine AllRet.bind (fun rows hr ↦ ?_) _ (allRet_tablePhase hl hb)
  rw [VerifierProgram.ret_bind]
  refine AllRet.bind (fun pc hpc ↦ ?_) _ (allRet_publicInputPhase layout pi)
  exact .ret ⟨_, lanes_eq hb.2 hpc hr⟩

/-! ## The claims' columns -/

theorem claimColumns_length : Tables.claimColumns.length = lit% Tables.nClaims := by decide +kernel

theorem claimColumns_front : ∀ x ∈ Tables.claimColumns.take lit% Tables.virtAt, x ∉ keccakVirtualColumns := by
  decide +kernel

theorem claimColumns_lanes :
    (Tables.claimColumns.drop lit% Tables.virtAt).take lit% nVirtualCols = keccakVirtualColumns := by
  decide +kernel

theorem claimColumns_back : ∀ x ∈ Tables.claimColumns.drop lit% Tables.virtEnd, x ∉ keccakVirtualColumns := by
  decide +kernel

theorem claimKappaSrc_lanes : ∀ k < lit% nVirtualCols, Tables.claimKappaSrc.getD (lit% Tables.virtAt + k) 0 = 7 := by
  decide +kernel

theorem claims_split {claims : List ColumnClaim} :
    claims = claims.take lit% Tables.virtAt ++
      ((claims.drop lit% Tables.virtAt).take lit% nVirtualCols ++ claims.drop lit% Tables.virtEnd) := by
  rw [show claims.drop lit% Tables.virtEnd = (claims.drop lit% Tables.virtAt).drop lit% nVirtualCols by
      simp [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

theorem mem_column {claims l : List ColumnClaim} {f : List ColumnClaim → List ColumnClaim}
    {g : List ℕ → List ℕ} (hf : (f claims).map (·.column) = g (claims.map (·.column)))
    (hl : l = f claims) {c : ColumnClaim} (hc : c ∈ l) :
    c.column ∈ g (claims.map (·.column)) := by
  rw [← hf, ← hl]
  exact List.mem_map_of_mem hc

/-- **The virtual claims are the slots from `Tables.virtAt` up to `Tables.virtEnd`.** -/
theorem filter_lanes_eq {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∈ keccakVirtualColumns) =
      (claims.drop lit% Tables.virtAt).take lit% nVirtualCols := by
  conv_lhs => rw [claims_split (claims := claims)]
  rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2,
    List.filter_eq_nil_iff.2, List.nil_append, List.append_nil]
  · intro c hc
    have := mem_column (f := (·.drop lit% Tables.virtEnd)) (g := (·.drop lit% Tables.virtEnd)) (List.map_drop ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_back _ this
  · intro c hc
    have := mem_column (f := fun l ↦ (l.drop lit% Tables.virtAt).take lit% nVirtualCols)
      (g := fun l ↦ (l.drop lit% Tables.virtAt).take lit% nVirtualCols)
      (by rw [List.map_take, List.map_drop]) rfl hc
    rw [hcol, claimColumns_lanes] at this
    simpa using this
  · intro c hc
    have := mem_column (f := (·.take lit% Tables.virtAt)) (g := (·.take lit% Tables.virtAt)) (List.map_take ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_front _ this

/-- **The claims the opening keeps are the slots before `Tables.virtAt` and from `Tables.virtEnd`.** -/
theorem filter_notLanes_eq {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns) = claims.take lit% Tables.virtAt ++ claims.drop lit% Tables.virtEnd := by
  conv_lhs => rw [claims_split (claims := claims)]
  rw [List.filter_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
    List.filter_eq_self.2, List.nil_append]
  · intro c hc
    have := mem_column (f := (·.drop lit% Tables.virtEnd)) (g := (·.drop lit% Tables.virtEnd)) (List.map_drop ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_back _ this
  · intro c hc
    have := mem_column (f := fun l ↦ (l.drop lit% Tables.virtAt).take lit% nVirtualCols)
      (g := fun l ↦ (l.drop lit% Tables.virtAt).take lit% nVirtualCols)
      (by rw [List.map_take, List.map_drop]) rfl hc
    rw [hcol, claimColumns_lanes] at this
    simpa using this
  · intro c hc
    have := mem_column (f := (·.take lit% Tables.virtAt)) (g := (·.take lit% Tables.virtAt)) (List.map_take ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_front _ this

/-- The words the Keccak reduction's claims take, read off the virtual claims: the output words,
then the input words. -/
abbrev vsKeccakWords (virt : List ColumnClaim) : List E :=
  (List.range keccakOutputWords).map (fun w ↦ (virt.map (·.value)).getD w 0) ++
    (List.range keccakInputWords).map (fun v ↦ (virt.map (·.value)).getD (keccakInw - keccakOut + v) 0)

/-- **The virtual claims**: `keccakPhaseClaims`' check holds; their point is the table sumcheck's
`chis`, cut to the `KECCAK` table's height `taus[5]`; the output words and the input words it hands
`keccakClaims` are the `nVirtualCols` values at `col_eval_words·g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`. -/
theorem lanes_facts {claims : List ColumnClaim} {row : List E × List E}
    (hv : claims.filter (fun c ↦ decide (c.column ∈ keccakVirtualColumns)) = laneClaims row)
    (hcl : claims.length = lit% Tables.nClaims)
    (hcol : claims.map (·.column) = Tables.claimColumns) {chis : List E}
    {logMem : ℕ} {taus : List ℕ}
    (hpts : ∀ j (p : List E), (claims.map (·.point))[j]? = some p →
      (j < Tables.nPooled → p.length = Tables.claimLowDim logMem taus j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length))
    {cew : E}
    (hcew : ReadsAt rd cew (((claims.drop 5).take lit% Tables.nColEvals).map (·.value))) :
    let virt := claims.filter fun c ↦ c.column ∈ keccakVirtualColumns
    (virt.map (·.column) = keccakVirtualColumns ∧ ∀ c ∈ virt, c.point = (virt.headD default).point) ∧
    (virt.headD default).point = chis.take (taus.getD 5 0) ∧
    ReadsAt rd (cew * gen ^ lit% Tables.virtEval) (vsKeccakWords virt) := by
  intro virt
  have hvirt : virt = laneClaims row := hv
  have hdrop : (claims.drop lit% Tables.virtAt).take lit% nVirtualCols = laneClaims row := by
    rw [← filter_lanes_eq hcol]; exact hv
  have hlen : (laneClaims row).length = lit% nVirtualCols := by simp [laneClaims]
  have hk : ∀ k (hk : k < lit% nVirtualCols),
      (laneClaims row)[k]'(by omega) = claims[lit% Tables.virtAt + k]'(by omega) := by
    intro k hk
    have := congrArg (·[k]?) hdrop
    simp only [List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact (Option.some.inj this).symm
  have hpt0 : row.1 = chis.take (taus.getD 5 0) := by
    have e0 : ((laneClaims row)[0]'(by omega)).point = row.1 := rfl
    rw [← e0, hk 0 (by omega)]
    obtain ⟨h1, h2⟩ := hpts lit% Tables.virtAt claims[lit% Tables.virtAt].point (by
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show lit% Tables.virtAt < claims.length by omega),
        Option.map_some])
    have hl := h1 (by decide)
    have hdim : Tables.claimLowDim logMem taus lit% Tables.virtAt = taus.getD 5 0 := by
      simp only [Tables.claimLowDim, claimKappaSrc_lanes 0 (by omega)]
      rw [show Tables.claimKappaAdj lit% Tables.virtAt = 0 by decide +kernel]
      rfl
    rw [h2 (by decide) (by decide), hl, hdim]
  refine ⟨⟨?_, fun c hc ↦ ?_⟩, ?_, ?_⟩
  · rw [hvirt]; simp only [laneClaims, List.map_map, Function.comp_def]; decide +kernel
  · rw [hvirt] at hc ⊢
    obtain ⟨lane, -, rfl⟩ := List.mem_map.mp hc
    rfl
  · rw [hvirt]; exact hpt0
  · obtain ⟨h1, h3⟩ := keccakVirtual_cols
    obtain ⟨c1, c3⟩ := keccakWord_counts
    have hval : ∀ k < lit% nVirtualCols, (virt.map (·.value)).getD k 0 = claims[lit% Tables.virtAt + k]!.value := by
      intro k hk'
      rw [hvirt, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; omega), List.getElem_map,
        hk k hk', getElem!_pos claims (lit% Tables.virtAt + k) (by omega)]
    have heq : vsKeccakWords virt =
        (List.range lit% nVirtualCols).map fun k ↦ claims[lit% Tables.virtAt + k]!.value := by
      rw [show (lit% nVirtualCols : ℕ) = lit% keccakOutputWords + lit% keccakInputWords from rfl,
        List.range_add, List.map_append, List.map_map, vsKeccakWords, c1, c3]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · exact List.map_congr_left fun w hw ↦ hval w (by have := List.mem_range.mp hw; omega)
      · refine List.map_congr_left fun v hv ↦ ?_
        have := List.mem_range.mp hv
        rw [h1, h3, show lit% keccakInw - lit% keccakOut + v = lit% keccakOutputWords + v by omega]
        exact hval (lit% keccakOutputWords + v) (by omega)
    rw [heq, readsAt_gen_pow_mul]
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    have := hcew (lit% Tables.virtEval + k) (by simp [hcl]; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range] at this ⊢
    rw [getElem!_pos claims (lit% Tables.virtAt + k) (by omega)]
    simpa [show 5 + (lit% Tables.virtEval + k) = lit% Tables.virtAt + k by omega] using this

end
end LeanVM.Guest.B1.VerifySub
