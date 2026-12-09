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

/-!
# The virtual columns among the claims

`tablesSeg` returns one claim per column (`claims`), the `KECCAK` row's `104` virtual columns among
them, at one point (`tablesSeg_lanes`). The proof sends all but the index's (`sentClaims`), `225`
claims in `claimColumns`'s order; there the virtual columns but the index are slots
`106 .. 208` (from `KECCAK_OUT_POOL`), in column order, and no other slot is virtual
(`claimColumns_*`, by the kernel).

* `filter_lanes_eq`, `filter_notLanes_eq`: of the sent claims, the virtual ones are slots
  `106 .. 208`, the rest slots `0 .. 105` and `209 .. 224`.
* `notLanes_eq`: the claims the opening keeps are those sent claims.
* `lanes_facts`: `keccakPhaseClaims`' check holds; the virtual claims' point is the table
  sumcheck's, cut to the `KECCAK` table's height `taus[5]`; the output words, the previous words
  and the input words `verifyShift` takes are the `103` values at `col_eval_words·g^102`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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

/-! ## The sent claims' columns -/

theorem claimColumns_length : Tables.claimColumns.length = 225 := by decide +kernel

theorem claimColumns_front : ∀ x ∈ Tables.claimColumns.take 106, x ∉ keccakVirtualColumns := by
  decide +kernel

theorem claimColumns_lanes : (Tables.claimColumns.drop 106).take 103 =
    keccakVirtualColumns.take 64 ++ keccakVirtualColumns.drop 65 := by
  decide +kernel

theorem claimColumns_back : ∀ x ∈ Tables.claimColumns.drop 209, x ∉ keccakVirtualColumns := by
  decide +kernel

theorem claimKappaSrc_lanes : ∀ k < 103, Tables.claimKappaSrc.getD (106 + k) 0 = 7 := by
  decide +kernel

theorem idx_virtual : Tables.keccakIdxColumn ∈ keccakVirtualColumns := by decide +kernel

theorem laneCols_idx : ∀ lane < 104,
    (globalColumnBases.getD opKeccak 0 + (keccakOut + lane) = Tables.keccakIdxColumn ↔ lane = 64) := by
  decide +kernel

theorem claims_split {claims : List ColumnClaim} :
    claims = claims.take 106 ++ ((claims.drop 106).take 103 ++ claims.drop 209) := by
  rw [show claims.drop 209 = (claims.drop 106).drop 103 by simp [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

theorem mem_column {claims l : List ColumnClaim} {f : List ColumnClaim → List ColumnClaim}
    {g : List ℕ → List ℕ} (hf : (f claims).map (·.column) = g (claims.map (·.column)))
    (hl : l = f claims) {c : ColumnClaim} (hc : c ∈ l) :
    c.column ∈ g (claims.map (·.column)) := by
  rw [← hf, ← hl]
  exact List.mem_map_of_mem hc

theorem mem_lanes_virtual {x : ℕ} (h : x ∈ keccakVirtualColumns.take 64 ++ keccakVirtualColumns.drop 65) :
    x ∈ keccakVirtualColumns := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop h

/-- **The sent claims' virtual ones are slots `106 .. 208`.** -/
theorem filter_lanes_eq {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∈ keccakVirtualColumns) = (claims.drop 106).take 103 := by
  conv_lhs => rw [claims_split (claims := claims)]
  rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2,
    List.filter_eq_nil_iff.2, List.nil_append, List.append_nil]
  · intro c hc
    have := mem_column (f := (·.drop 209)) (g := (·.drop 209)) (List.map_drop ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_back _ this
  · intro c hc
    have := mem_column (f := fun l ↦ (l.drop 106).take 103) (g := fun l ↦ (l.drop 106).take 103)
      (by rw [List.map_take, List.map_drop]) rfl hc
    rw [hcol, claimColumns_lanes] at this
    simpa using mem_lanes_virtual this
  · intro c hc
    have := mem_column (f := (·.take 106)) (g := (·.take 106)) (List.map_take ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_front _ this

/-- **The sent claims' other ones are slots `0 .. 105` and `209 .. 224`.** -/
theorem filter_notLanes_eq {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns) = claims.take 106 ++ claims.drop 209 := by
  conv_lhs => rw [claims_split (claims := claims)]
  rw [List.filter_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
    List.filter_eq_self.2, List.nil_append]
  · intro c hc
    have := mem_column (f := (·.drop 209)) (g := (·.drop 209)) (List.map_drop ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_back _ this
  · intro c hc
    have := mem_column (f := fun l ↦ (l.drop 106).take 103) (g := fun l ↦ (l.drop 106).take 103)
      (by rw [List.map_take, List.map_drop]) rfl hc
    rw [hcol, claimColumns_lanes] at this
    simpa using mem_lanes_virtual this
  · intro c hc
    have := mem_column (f := (·.take 106)) (g := (·.take 106)) (List.map_take ..) rfl hc
    rw [hcol] at this
    simpa using claimColumns_front _ this

/-! ## From the sent claims to all of them -/

/-- **The claims the opening keeps** are the sent ones, slots `0 .. 105` and `209 .. 224`. -/
theorem notLanes_eq {claims : List ColumnClaim}
    (hcol : (Tables.sentClaims claims).map (·.column) = Tables.claimColumns) :
    claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns) =
      (Tables.sentClaims claims).take 106 ++ (Tables.sentClaims claims).drop 209 := by
  rw [← filter_notLanes_eq hcol, Tables.sentClaims, List.filter_filter]
  refine List.filter_congr fun c _ ↦ ?_
  by_cases h : c.column = Tables.keccakIdxColumn
  · have : c.column ∈ keccakVirtualColumns := h ▸ idx_virtual
    simp [this]
  · simp [h]

theorem laneRange_sent : (List.range 104).filter (fun lane ↦
      globalColumnBases.getD opKeccak 0 + (keccakOut + lane) != Tables.keccakIdxColumn) =
    (List.range 104).take 64 ++ (List.range 104).drop 65 := by
  decide +kernel

theorem laneClaims_sent (row : List E × List E) :
    (laneClaims row).filter (fun c ↦ c.column != Tables.keccakIdxColumn) =
      (laneClaims row).take 64 ++ (laneClaims row).drop 65 := by
  simp only [laneClaims, List.filter_map, Function.comp_def]
  rw [laneRange_sent, List.map_append, List.map_take, List.map_drop]

/-- The values the shift sumcheck takes, read off the virtual claims: the output words, the
previous words and the input words. -/
abbrev vsShiftWords (virt : List ColumnClaim) : List E :=
  (List.range keccakOutputWords).map (fun w ↦ (virt.map (·.value)).getD w 0) ++
    (List.range keccakPrevWords.length).map (fun p ↦ (virt.map (·.value)).getD (keccakPrev - keccakOut + p) 0) ++
    (List.range keccakInputWords).map (fun v ↦ (virt.map (·.value)).getD (keccakInw - keccakOut + v) 0)

theorem shiftWord_counts : keccakOutputWords = 35 ∧ keccakPrevWords.length = 29 ∧ keccakInputWords = 39 := by
  decide +kernel

/-- **The virtual claims**, read off the sent ones: `keccakPhaseClaims`' check holds; their point
is the table sumcheck's `chis`, cut to the `KECCAK` table's height `taus[5]`; the output words, the
previous words and the input words it hands `verifyShift` are the `103` values at
`col_eval_words·g^102`. -/
theorem lanes_facts {claims : List ColumnClaim} {row : List E × List E}
    (hv : claims.filter (fun c ↦ decide (c.column ∈ keccakVirtualColumns)) = laneClaims row)
    (hcl : (Tables.sentClaims claims).length = 225)
    (hcol : (Tables.sentClaims claims).map (·.column) = Tables.claimColumns) {chis : List E}
    {logMem : ℕ} {taus : List ℕ}
    (hpts : ∀ j (p : List E), ((Tables.sentClaims claims).map (·.point))[j]? = some p →
      (j < Tables.nPooled → p.length = Tables.claimLowDim logMem taus j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length))
    {cew : E}
    (hcew : ReadsAt rd cew ((((Tables.sentClaims claims).drop 4).take 219).map (·.value))) :
    let virt := claims.filter fun c ↦ c.column ∈ keccakVirtualColumns
    (virt.map (·.column) = keccakVirtualColumns ∧ ∀ c ∈ virt, c.point = (virt.headD default).point) ∧
    (virt.headD default).point = chis.take (taus.getD 5 0) ∧
    ReadsAt rd (cew * gen ^ 102) (vsShiftWords virt) := by
  intro virt
  have hvirt : virt = laneClaims row := hv
  set sc := Tables.sentClaims claims with hsc
  -- the sent virtual claims are the row's but the index's
  have hsent : (sc.drop 106).take 103 = (laneClaims row).take 64 ++ (laneClaims row).drop 65 := by
    rw [← filter_lanes_eq hcol, ← laneClaims_sent, ← hvirt, hsc, Tables.sentClaims,
      List.filter_filter, List.filter_filter]
    exact List.filter_congr fun c _ ↦ by rw [Bool.and_comm]
  have hlen : (laneClaims row).length = 104 := by simp [laneClaims]
  have hk : ∀ k (hk : k < 103), (laneClaims row)[if k < 64 then k else k + 1]'(by split <;> omega) =
      sc[106 + k]'(by omega) := by
    intro k hk
    have := congrArg (·[k]?) hsent
    simp only [List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop] at this
    rw [List.getElem?_eq_getElem (by omega)] at this
    split
    · rename_i h
      rw [List.getElem?_append_left (by simp [hlen]; omega), List.getElem?_take_of_lt h,
        List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    · rename_i h
      rw [List.getElem?_append_right (by simp [hlen]; omega), List.getElem?_drop,
        List.length_take, hlen, List.getElem?_eq_getElem (by omega)] at this
      simp only [show 65 + (k - min 64 104) = k + 1 by omega] at this
      exact (Option.some.inj this).symm
  have hpt0 : row.1 = chis.take (taus.getD 5 0) := by
    have e0 : ((laneClaims row)[0]'(by omega)).point = row.1 := rfl
    rw [← e0, show ((laneClaims row)[0]'(by omega)) = (laneClaims row)[if 0 < 64 then 0 else 0 + 1]'(by simp [hlen]) from rfl,
      hk 0 (by omega)]
    obtain ⟨h1, h2⟩ := hpts 106 sc[106].point (by
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show 106 < sc.length by omega),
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
  · obtain ⟨h1, h2, h3⟩ := keccakVirtual_cols
    obtain ⟨c1, c2, c3⟩ := shiftWord_counts
    have hval : ∀ k < 103, (virt.map (·.value)).getD (if k < 64 then k else k + 1) 0 = sc[106 + k]!.value := by
      intro k hk'
      rw [hvirt, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; split <;> omega), List.getElem_map,
        hk k hk', getElem!_pos sc (106 + k) (by omega)]
    have heq : vsShiftWords virt = (List.range 103).map fun k ↦ sc[106 + k]!.value := by
      rw [show (103 : ℕ) = 35 + 29 + 39 from rfl, List.range_add, List.range_add, List.map_append,
        List.map_append, List.map_map, List.map_map, vsShiftWords, c1, c2, c3]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
      · refine List.map_congr_left fun w hw ↦ ?_
        have := List.mem_range.mp hw
        have e := hval w (by omega)
        simp only [show w < 64 from by omega, ↓reduceIte] at e
        exact e
      · refine List.map_congr_left fun p hp ↦ ?_
        have := List.mem_range.mp hp
        have e := hval (35 + p) (by omega)
        simp only [show 35 + p < 64 from by omega, ↓reduceIte] at e
        rw [h1, h2, show 76 - 41 + p = 35 + p by omega]
        exact e
      · refine List.map_congr_left fun v hv ↦ ?_
        have := List.mem_range.mp hv
        have e := hval (35 + 29 + v) (by omega)
        simp only [show ¬ 35 + 29 + v < 64 from by omega, ↓reduceIte] at e
        rw [h1, h3, show 106 - 41 + v = 35 + 29 + v + 1 by omega]
        exact e
    rw [heq, readsAt_gen_pow_mul]
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    have := hcew (102 + k) (by simp [hcl]; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range] at this ⊢
    rw [getElem!_pos sc (106 + k) (by omega)]
    simpa [show 4 + (102 + k) = 106 + k by omega] using this

end
end LeanVM.Guest.B1.VerifySub
