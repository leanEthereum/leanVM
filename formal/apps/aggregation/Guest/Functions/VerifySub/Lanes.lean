/-
  Guest.Functions.VerifySub.Lanes

  The `KECCAK` virtual columns among `verify_tables`' claims: where they are, their point, their
  values.
-/

module

public import Guest.Functions.Tables.InterfaceP
public import Zkvm.Verifier.Claims
public import Guest.Functions.Common.Run
import Guest.Functions.KeccakGkr.Lib
import Iop.RoundByRound.Prog
import Mathlib.Data.List.GetD

/-!
# The virtual columns among the claims

`tablesSeg` returns one claim per column (`claims`), `195` in `claimColumns`'s order, the
`KECCAK` row's `56` virtual columns among them, at one point (`tablesSeg_lanes`): slots
`106 .. 161` (from `KECCAK_OUT_POOL`), in column order, and no other slot is virtual
(`claimColumns_*`, by the kernel).

* `filter_lanes_eq`, `filter_notLanes_eq`: the virtual claims are slots `106 .. 161`, the rest
  slots `0 .. 105` and `162 .. 194`.
* `lanes_facts`: `keccakPhaseClaims`' check holds; the virtual claims' point is the table
  sumcheck's, cut to the `KECCAK` table's height `taus[5]`; the output words and the input words
  `keccakClaims` takes are the `56` values at `col_eval_words·g^102`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Protocol.Verifier.Claims
open Common
open Common.Transcript Iop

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
    · exact ih e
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
  simp only [Iop.VerifierProgram.bind_eq, Iop.VerifierProgram.pure_eq]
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
  simp only [Iop.VerifierProgram.bind_eq, Iop.VerifierProgram.pure_eq]
  refine AllRet.bind (fun bus hb ↦ ?_) _ (allRet_busRest ev layout weights beta point tv)
  rw [tablePhaseClaims_eq, Iop.VerifierProgram.bind_assoc]
  refine AllRet.bind (fun rows hr ↦ ?_) _ (allRet_tablePhase hl hb)
  rw [Iop.VerifierProgram.ret_bind]
  refine AllRet.bind (fun pc hpc ↦ ?_) _ (allRet_publicInputPhase layout pi)
  exact .ret ⟨_, lanes_eq hb.2 hpc hr⟩

/-! ## The claims' columns -/

theorem claimColumns_length : Tables.claimColumns.length = 195 := by decide +kernel

theorem claimColumns_front : ∀ x ∈ Tables.claimColumns.take 106, x ∉ keccakVirtualColumns := by
  decide +kernel

theorem claimColumns_lanes : (Tables.claimColumns.drop 106).take 56 = keccakVirtualColumns := by
  decide +kernel

theorem claimColumns_back : ∀ x ∈ Tables.claimColumns.drop 162, x ∉ keccakVirtualColumns := by
  decide +kernel

theorem claimKappaSrc_lanes : ∀ k < 56, Tables.claimKappaSrc.getD (106 + k) 0 = 7 := by
  decide +kernel

theorem claims_split {claims : List ColumnClaim} :
    claims = claims.take 106 ++ ((claims.drop 106).take 56 ++ claims.drop 162) := by
  rw [show claims.drop 162 = (claims.drop 106).drop 56 by simp [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

theorem mem_column {claims l : List ColumnClaim} {f : List ColumnClaim → List ColumnClaim}
    {g : List ℕ → List ℕ} (hf : (f claims).map (·.column) = g (claims.map (·.column)))
    (hl : l = f claims) {c : ColumnClaim} (hc : c ∈ l) :
    c.column ∈ g (claims.map (·.column)) := by
  rw [← hf, ← hl]
  exact List.mem_map_of_mem hc

/-- **The virtual claims are slots `106 .. 161`.** -/
theorem filter_lanes_eq {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∈ keccakVirtualColumns) = (claims.drop 106).take 56 := by
  conv_lhs => rw [claims_split (claims := claims)]
  rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2,
    List.filter_eq_nil_iff.2, List.nil_append, List.append_nil]
  · intro c hc
    have := mem_column (f := (·.drop 162)) (g := (·.drop 162)) (List.map_drop ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_back _ this
  · intro c hc
    have := mem_column (f := fun l ↦ (l.drop 106).take 56) (g := fun l ↦ (l.drop 106).take 56)
      (by rw [List.map_take, List.map_drop]) rfl hc
    rw [hcol, claimColumns_lanes] at this
    simpa using this
  · intro c hc
    have := mem_column (f := (·.take 106)) (g := (·.take 106)) (List.map_take ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_front _ this

/-- **The claims the opening keeps are slots `0 .. 105` and `162 .. 194`.** -/
theorem filter_notLanes_eq {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns) = claims.take 106 ++ claims.drop 162 := by
  conv_lhs => rw [claims_split (claims := claims)]
  rw [List.filter_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
    List.filter_eq_self.2, List.nil_append]
  · intro c hc
    have := mem_column (f := (·.drop 162)) (g := (·.drop 162)) (List.map_drop ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_back _ this
  · intro c hc
    have := mem_column (f := fun l ↦ (l.drop 106).take 56) (g := fun l ↦ (l.drop 106).take 56)
      (by rw [List.map_take, List.map_drop]) rfl hc
    rw [hcol, claimColumns_lanes] at this
    simpa using this
  · intro c hc
    have := mem_column (f := (·.take 106)) (g := (·.take 106)) (List.map_take ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_front _ this

/-- The words the Keccak reduction's claims take, read off the virtual claims: the output words,
then the input words. -/
abbrev vsKeccakWords (virt : List ColumnClaim) : List E :=
  (List.range keccakOutputWords).map (fun w ↦ (virt.map (·.value)).getD w 0) ++
    (List.range keccakInputWords).map (fun v ↦ (virt.map (·.value)).getD (keccakInw - keccakOut + v) 0)

theorem keccakWord_counts : keccakOutputWords = 35 ∧ keccakInputWords = 21 := by
  decide +kernel

/-- **The virtual claims**: `keccakPhaseClaims`' check holds; their point is the table sumcheck's
`chis`, cut to the `KECCAK` table's height `taus[5]`; the output words and the input words it hands
`keccakClaims` are the `56` values at `col_eval_words·g^102`. -/
theorem lanes_facts {claims : List ColumnClaim} {row : List E × List E}
    (hv : claims.filter (fun c ↦ decide (c.column ∈ keccakVirtualColumns)) = laneClaims row)
    (hcl : claims.length = 195)
    (hcol : claims.map (·.column) = Tables.claimColumns) {chis : List E}
    {logMem : ℕ} {taus : List ℕ}
    (hpts : ∀ j (p : List E), (claims.map (·.point))[j]? = some p →
      (j < Tables.nPooled → p.length = Tables.claimLowDim logMem taus j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length))
    {cew : E}
    (hcew : ReadsAt rd cew (((claims.drop 4).take 189).map (·.value))) :
    let virt := claims.filter fun c ↦ c.column ∈ keccakVirtualColumns
    (virt.map (·.column) = keccakVirtualColumns ∧ ∀ c ∈ virt, c.point = (virt.headD default).point) ∧
    (virt.headD default).point = chis.take (taus.getD 5 0) ∧
    ReadsAt rd (cew * gen ^ 102) (vsKeccakWords virt) := by
  intro virt
  have hvirt : virt = laneClaims row := hv
  have hdrop : (claims.drop 106).take 56 = laneClaims row := by
    rw [← filter_lanes_eq hcol]; exact hv
  have hlen : (laneClaims row).length = 56 := by simp [laneClaims]
  have hk : ∀ k (hk : k < 56), (laneClaims row)[k]'(by omega) = claims[106 + k]'(by omega) := by
    intro k hk
    have := congrArg (·[k]?) hdrop
    simp only [List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact (Option.some.inj this).symm
  have hpt0 : row.1 = chis.take (taus.getD 5 0) := by
    have e0 : ((laneClaims row)[0]'(by omega)).point = row.1 := rfl
    rw [← e0, hk 0 (by omega)]
    obtain ⟨h1, h2⟩ := hpts 106 claims[106].point (by
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show 106 < claims.length by omega),
        Option.map_some])
    have hl := h1 (by decide)
    have hdim : Tables.claimLowDim logMem taus 106 = taus.getD 5 0 := by
      simp only [Tables.claimLowDim, claimKappaSrc_lanes 0 (by omega)]
      rw [show Tables.claimKappaAdj 106 = 0 by decide +kernel]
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
    have hval : ∀ k < 56, (virt.map (·.value)).getD k 0 = claims[106 + k]!.value := by
      intro k hk'
      rw [hvirt, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; omega), List.getElem_map,
        hk k hk', getElem!_pos claims (106 + k) (by omega)]
    have heq : vsKeccakWords virt = (List.range 56).map fun k ↦ claims[106 + k]!.value := by
      rw [show (56 : ℕ) = 35 + 21 from rfl, List.range_add, List.map_append, List.map_map,
        vsKeccakWords, c1, c3]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · exact List.map_congr_left fun w hw ↦ hval w (by have := List.mem_range.mp hw; omega)
      · refine List.map_congr_left fun v hv ↦ ?_
        have := List.mem_range.mp hv
        rw [h1, h3, show 76 - 41 + v = 35 + v by omega]
        exact hval (35 + v) (by omega)
    rw [heq, readsAt_gen_pow_mul]
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    have := hcew (102 + k) (by simp [hcl]; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range] at this ⊢
    rw [getElem!_pos claims (106 + k) (by omega)]
    simpa [show 4 + (102 + k) = 106 + k by omega] using this

end
end LeanVM.Guest.Functions.VerifySub
