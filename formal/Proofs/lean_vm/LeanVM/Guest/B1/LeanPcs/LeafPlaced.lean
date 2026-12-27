/-
  LeanVM.Guest.B1.LeanPcs.LeafPlaced

  `lean_pcs_leaf0` and `lean_pcs_leaf1`, placed: the leaf's node run a call leaves, its pops and its
  exactness.
-/

module

public import LeanVM.Guest.B1.LeanPcs.RunLeaf
public import LeanVM.Guest.B1.LeanPcs.Leaf
public import LeanVM.Guest.Exact.Defs
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Opening.Level0Placed
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf1»
import LeanVM.Core.Value.Tower

/-!
# A row's leaf, placed

A call of `lean_pcs_leaf0` or `lean_pcs_leaf1` on what its rows fold by at `eqw` and the query record at
`query` hashes its hinted row, writes the row's fold in the record's fold cell and returns the
address of its last sponge state, which lies in its frame and whose first three words are the
leaf's node. Its callers read the node, so the state's thirteen words are the call's output
layout.

Each body is a leaf run (`runOk`, `Opening/LeafRun.lean`), then the address of the last state,
copied and returned (`leafEnd`). The run has a valuation from the hinted row (`exists_run`); the
address is set on it.

* `leafState i row`, `leafRunW i row`: the state after a row's cells and the padding, and its
  thirteen cells; `leafState_digest`, `leafRunW_node`: its digest is the row's leaf digest.
* `leafPops row`: the call's pops, the row's `lean_pcs_rows` entry.
* **`lean_pcs_leaf_placedF`**: level `i`'s leaf function is complete placed at every frame pointer,
  within its frame, on what the level's rows fold by at its challenges and the fold cell holding
  the row's fold: it returns the address of its run, which holds `leafRunW i row`, by a tree that
  pops the row and is exact.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest
open LeanVM.Core.Memory LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Core.Value.Keccak
open LeanVM.Guest.B1.Main (MemL RegionL)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ} {i : ℕ} {row : List K}

/-! ## The run a leaf returns -/

/-- **The state of the sponge after a row of level `i`**: after its cells and the padding. -/
def leafState (i : ℕ) (row : List K) : KeccakState :=
  if i = 0 then
    absorbChunks 4 zeroState (cellsBytes (LeanVM.Guest.Prover.leafCells row ++ [padLo, closeHi]))
  else
    absorbChunks 6 zeroState
      (cellsBytes (LeanVM.Guest.Prover.leafCells row ++ [padLo, 0, closeHi]))

/-- **The thirteen cells of that state**, in the odd layout: the run a leaf's call returns. -/
def leafRunW (i : ℕ) (row : List K) : List E :=
  (List.range 13).map fun c ↦ cellsOfState (leafState i row) true (Fin.ofNat 13 c)

theorem getD_leafRunW {c : ℕ} (hc : c < 13) :
    (leafRunW i row).getD c 0 = cellsOfState (leafState i row) true ⟨c, hc⟩ := by
  rw [leafRunW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  exact congrArg (cellsOfState (leafState i row) true) (Fin.ext (Nat.mod_eq_of_lt hc))

/-- A row's cells, as the prover lays them out. -/
theorem leafCells_eq {n : ℕ} (h : row.length = 2 * n) :
    LeanVM.Guest.Prover.leafCells row = (List.range n).map (rowCell row) := by
  show (List.range (row.length / 2)).map _ = _
  rw [h, Nat.mul_div_cancel_left _ (by decide)]
  rfl

/-- **The state's digest is the row's leaf digest.** -/
theorem leafState_digest (hrow : row.length = rowLen (levelBase i) (levelFolds i)) :
    digest320Of (leafState i row) = leafDigest row := by
  rcases i with _ | i
  · have h64 : row.length = 64 := hrow
    have hdig := leafDigest_cells (cs := (List.range 32).map (rowCell row)) (z := 2)
      (cellsBytes_packed row 32 h64) (by rw [h64]; decide) (by rw [h64]) pad2_bytes
    rw [show row.length / 17 + 1 = 4 by rw [h64]] at hdig
    rw [leafState, ite_eq_left rfl, leafCells_eq (n := 32) h64]
    exact hdig.symm
  · have h96 : row.length = 96 := hrow
    have hdig := leafDigest_cells (cs := (List.range 48).map (rowCell row)) (z := 4)
      (cellsBytes_packed row 48 h96) (by rw [h96]; decide) (by rw [h96]) pad3_bytes
    rw [show row.length / 17 + 1 = 6 by rw [h96]] at hdig
    rw [leafState, ite_eq_right (Nat.succ_ne_zero i), leafCells_eq (n := 48) h96]
    exact hdig.symm

/-- **The run starts with the row's leaf digest**, in the odd layout. -/
theorem leafRunW_node (hrow : row.length = rowLen (levelBase i) (levelFolds i)) {j : ℕ}
    (hj : j < 3) : (leafRunW i row).getD j 0 = (digestOdd (leafDigest row)).getD j 0 := by
  rw [getD_leafRunW (by omega), ← leafState_digest hrow]
  exact digestOdd_digest320Of _ ⟨j, by omega⟩ hj

/-! ## A leaf run and its address, placed -/

/-- No atom of the block is late (`isLate`). -/
private def noLateB (sts : List (ℕ × ℕ)) (ss : List Stmt) : Bool :=
  (atomsOf ss).all fun a ↦ !isLate sts a

private theorem notLate_of {sts : List (ℕ × ℕ)} {ss : List Stmt} (h : noLateB sts ss = true)
    {a : Atom} (ha : Stmt.atom a ∈ ss) : isLate sts a = false := by
  have := List.all_eq_true.mp h a (mem_atomsOf.mpr ha)
  simpa using this

/-- **A function whose body is a leaf run `R`, then the address of a run of its frame, is complete
placed**: `R` loads `N` words through its first parameter and stores at its second's fold cell,
its values are numbered below `P` and it hints one row, into the cells `hint`. On the words `ws`
at the first and `fold` at the fold cell, where every valuation of `R` from the hinted words `h`
satisfies its late atoms and holds `run` in the cells from `O`, the function returns the address
of those cells, by a tree that pops `h`'s words and is exact. -/
private theorem leaf_placedF_of (hR : B1.VerifySub.DeployedRuns cert) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hpar : fn.params = leanPcsLeafParams) {R : List Stmt}
    {hint : List V} {P O N : ℕ} (hb : fn.body = (R ⧺ leafEnd P O) ⧺ [.ret [.n (P + 1)]])
    (hok : runOk [(0, 0, N)] [(1, qFold)] (R ⧺ [.ret []]) 2 [] [] = true)
    (hlo : (atomsOf R).all (fun a ↦ a.vals.all (below P)) = true) (hOP : O + 13 ≤ P)
    (hwit : witsOf R = [("lean_pcs_rows", hint)]) {ws run : List E} {fold : E} (hws : ws.length = N)
    (hrun : run.length = 13) {h : Val} (hK : ∀ v, (h v).limb 2 = 0) (eqwE queryE : ℕ)
    (Lin : Main.Layout) (heqw : (eqwE, ws) ∈ Lin) (hq : (queryE + qFold, [fold]) ∈ Lin)
    (hlate : ∀ (rd : Reader) (τ : Val), WordsAt rd (τ (.n 0)) ws →
      LoadHolds rd (τ (.n 1)) qFold fold →
      (∀ a, Stmt.atom a ∈ R → isLate [(1, qFold)] a = false → a.Holds rd τ) →
      (∀ v ∈ hint, τ v = h v) → LimbsAt τ R →
      (∀ a, Stmt.atom a ∈ R → a.Holds rd τ) ∧ ∀ c < 13, τ (.n (O + c)) = run.getD c 0) :
    CompleteAtFBT Deployed.fs cert 16 f (fun _ ↦ Lin)
      [ofK (addressOfIndex eqwE), ofK (addressOfIndex queryE)]
      (fun fp rets Lout ↦ rets = [ofK (addressOfIndex (fp + cert f (.n O)))] ∧
        Lout = [(fp + cert f (.n O), run)])
      (PopsExact [("lean_pcs_rows", hint.map h)]) (Deployed.fs f) := by
  -- the run's atoms: each passes the check, and names values below `P`
  obtain ⟨A, vs, hRA, hA⟩ := runOk_atoms _ _ _ _ hok
  have hR' : R = A.map Stmt.atom := (List.append_inj' hRA rfl).1
  have hAR : AllAtoms R := fun s hs ↦ by
    rw [hR'] at hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨a, rfl⟩
  have hk : ∀ a, Stmt.atom a ∈ R →
      ∃ k zs ts, atomOk [(0, 0, N)] [(1, qFold)] k zs ts a = true := fun a ha ↦ by
    rw [hR'] at ha
    obtain ⟨b, hb', e⟩ := List.mem_map.mp ha
    obtain rfl := Stmt.atom.inj e
    exact hA b hb'
  have hbel : ∀ a, Stmt.atom a ∈ R → ∀ v ∈ a.vals, ∃ j < P, v = .n j := fun a ha v hv ↦
    below_eq (List.all_eq_true.mp (List.all_eq_true.mp hlo a (mem_atomsOf.mpr ha)) v hv)
  have hwm : Stmt.atom (.hint (.witness "lean_pcs_rows" (.stack hint))) ∈ R := by
    have hm : ("lean_pcs_rows", hint) ∈ witsOf R := by rw [hwit]; exact List.mem_singleton_self _
    obtain ⟨a, ha, hw⟩ := List.mem_flatMap.mp hm
    cases a with
    | hint x =>
      cases x with
      | witness s d =>
        cases d with
        | stack cells =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hw)
          exact mem_atomsOf.mp ha
        | heap => simp [atomWit] at hw
      | _ => simp [atomWit] at hw
    | _ => simp [atomWit] at hw
  have mEnd : ∀ {a : Atom}, Stmt.atom a ∈ leafEnd P O →
      a = .frameAddr (.n P) ((List.range 13).map fun c ↦ .n (O + c)) ∨
        a = .copy (.n (P + 1)) (.n P) := fun ha ↦ by
    simpa only [leafEnd, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] using ha
  have hna : ∀ a, Stmt.atom a ∈ R ⧺ leafEnd P O → atomAllocB a = false := fun a ha ↦ by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, zs, ts, hk⟩ := hk a ha
      exact (atomOk_kind hk).1
    · rcases mEnd ha with rfl | rfl <;> rfl
  have hrunA : ∃ a, Stmt.atom a ∈ R ⧺ leafEnd P O ∧ atomRun? a = some (V.n O, 13) :=
    ⟨.frameAddr (.n P) ((List.range 13).map fun c ↦ .n (O + c)),
      List.mem_append_right _ (by simp [leafEnd]), rfl⟩
  have hfit : cert f (.n O) + 13 ≤ Deployed.fs f := by
    obtain ⟨a, ha, hra⟩ := hrunA
    cases a with
    | frameAddr p rn =>
      cases rn with
      | nil => cases hra
      | cons r rs =>
        simp only [atomRun?, Option.some.injEq, Prod.mk.injEq] at hra
        obtain ⟨rfl, hl⟩ := hra
        have := hR.fit f fn hf p (.n O) rs (mem_blockAtoms (by
          rw [hb]
          exact List.mem_append_left _ ha))
        omega
    | _ => cases hra
  refine runLeaf_placedF hf hb (allAtoms_append hAR (leafEnd_atoms P O)) hna hrunA hfit hrun
    fun fp rd _ hLo hLi ↦ ?_
  have hRun := hLo (fp + cert f (.n O), run) (List.mem_singleton_self _)
  have hEq := hLi (eqwE, ws) heqw
  have hFo := hLi (queryE + qFold, [fold]) hq
  have hW : WordsAt rd (ofK (addressOfIndex eqwE)) ws := fun c hc ↦ by
    rw [List.getD_eq_getElem _ _ hc]
    exact hEq c hc
  have hFold : LoadHolds rd (ofK (addressOfIndex queryE)) qFold fold := by
    have h := (hFo 0 (by simp)).2
    rw [Main.addr_ofK, Nat.add_zero] at h
    exact ⟨ofK_isInK _, by rw [Main.addr_ofK]; exact h⟩
  -- the run's valuation, from the arguments and the hinted words
  have hI : RunInv rd [(0, 0, N)] [(1, qFold)] [] [] 2
      (fun v ↦ [ofK (addressOfIndex eqwE), ofK (addressOfIndex queryE)].getD v.idx 0) :=
    ⟨fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; exact Nat.zero_lt_two,
      fun s hs ↦ by obtain rfl := List.mem_singleton.mp hs; exact Nat.one_lt_two,
      fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨ofK_isInK _, fun off _ ho ↦ by
          show (rd ((ofK (addressOfIndex eqwE)).limb 0 * addressOfIndex off)).isSome = true
          rw [(hW off (by rw [hws]; exact ho)).2]
          rfl⟩,
      fun j hj ↦ absurd hj (by simp), fun r hr ↦ absurd hr (by simp)⟩
  obtain ⟨τ', h1, h2, h3, h4⟩ := exists_run (rd := rd) hK (R ⧺ [.ret []]) 2 [] [] _ hok hI
  have e0 : τ' (.n 0) = ofK (addressOfIndex eqwE) := h1 0 (by decide)
  have e1 : τ' (.n 1) = ofK (addressOfIndex queryE) := h1 1 (by decide)
  have mR : ∀ {s : Stmt}, s ∈ R → s ∈ R ⧺ [Stmt.ret []] := fun hs ↦ List.mem_append_left _ hs
  obtain ⟨hall, hrun'⟩ := hlate rd τ' (by rw [e0]; exact hW) (by rw [e1]; exact hFold)
    (fun a ha hs ↦ h2 a (mR ha) hs) (fun v hv ↦ h3 _ _ (mR hwm) v hv)
    (fun w cells hm ↦ h4 w cells (mR hm))
  -- the address, set on the values from `P` on
  obtain ⟨p, hp⟩ : ∃ p : E, p = ofK (addressOfIndex (fp + cert f (.n O))) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Val, τ = fun v ↦ if P ≤ v.idx then p else τ' v := ⟨_, rfl⟩
  have tlo : ∀ j < P, τ (.n j) = τ' (.n j) := fun j hj ↦ by
    rw [hτ]
    show (if P ≤ j then p else τ' (.n j)) = τ' (.n j)
    exact ite_eq_right (Nat.not_le.mpr hj)
  have tP : τ (.n P) = p := by
    rw [hτ]
    show (if P ≤ P then p else τ' (.n P)) = p
    exact ite_eq_left le_rfl
  have tP1 : τ (.n (P + 1)) = p := by
    rw [hτ]
    show (if P ≤ P + 1 then p else τ' (.n (P + 1))) = p
    exact ite_eq_left (Nat.le_succ P)
  have tat : ∀ a, Stmt.atom a ∈ R → ∀ v ∈ a.vals, τ v = τ' v := fun a ha v hv ↦ by
    obtain ⟨j, hj, rfl⟩ := hbel a ha v hv
    exact tlo j hj
  refine ⟨τ, ?_, ?_, fun a ha ↦ ?_, fun a ha q hq' ↦ ?_, fun a ha q hq' ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rw [hpar]
    show [τ (.n 0), τ (.n 1)] = _
    rw [tlo 0 (by omega), tlo 1 (by omega), e0, e1]
  · show [τ (.n (P + 1))] = _
    rw [tP1, hp]
  · rcases List.mem_append.mp ha with ha | ha
    · exact (Sig.atom_congr a (tat a ha)).mpr (hall a ha)
    · rcases mEnd ha with rfl | rfl
      · refine ⟨by rw [tP, hp]; exact ofK_isInK _, fun c hc w hw ↦ ?_⟩
        have hc13 : c < 13 := by simpa using hc
        have hcr : c < run.length := by rw [hrun]; exact hc13
        rw [tP, hp] at hw
        rw [Option.some.inj (hw.symm.trans (hRun c hcr).2), List.getElem_map, List.getElem_range,
          tlo _ (by omega), hrun' c hc13, List.getD_eq_getElem _ _ hcr]
      · show τ (.n (P + 1)) = τ (.n P)
        rw [tP, tP1]
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, zs, ts, hk⟩ := hk a ha
      rw [(atomOk_kind hk).2.1] at hq'
      cases hq'
    · rcases mEnd ha with rfl | rfl
      · obtain rfl : (V.n P, V.n O) = q := Option.some.inj hq'
        show τ (.n P) = ofK (addressOfIndex (fp + cert f (.n O)))
        rw [tP, hp]
      · cases hq'
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, zs, ts, hk⟩ := hk a ha
      rcases (atomOk_kind hk).2.2 q hq' with ⟨r, hr, eq1, -, e3⟩ | ⟨s, hs, eq1, eq2⟩
      · obtain rfl := List.mem_singleton.mp hr
        have e3' : q.2 < N := e3
        refine ⟨eqwE + q.2, ?_, (eqwE, ws), heqw, Nat.le_add_right _ _, ?_⟩
        · rw [eq1]
          show (τ (.n 0)).limb 0 * addressOfIndex q.2 = addressOfIndex (eqwE + q.2)
          rw [tlo 0 (by omega), e0]
          exact Main.addr_ofK _ _
        · show eqwE + q.2 < eqwE + ws.length
          omega
      · obtain rfl := List.mem_singleton.mp hs
        refine ⟨queryE + qFold, ?_, (queryE + qFold, [fold]), hq, le_rfl, ?_⟩
        · rw [eq1, eq2]
          show (τ (.n 1)).limb 0 * addressOfIndex qFold = addressOfIndex (queryE + qFold)
          rw [tlo 1 (by omega), e1]
          exact Main.addr_ofK _ _
        · show queryE + qFold < queryE + qFold + 1
          omega
    · rcases mEnd ha with rfl | rfl <;> cases hq'
  · have hnh : (atomsOf (R ⧺ leafEnd P O)).all (fun a ↦ !heapWitB a) = true :=
      List.all_eq_true.mpr fun a ha ↦ by
        rcases List.mem_append.mp (mem_atomsOf.mp ha) with ha | ha
        · obtain ⟨k, zs, ts, hk⟩ := hk a ha
          cases a with
          | hint x =>
            cases x with
            | witness s d =>
              cases d with
              | stack cells => rfl
              | heap => simp [atomOk] at hk
            | _ => rfl
          | _ => rfl
        · rcases mEnd ha with rfl | rfl <;> rfl
    have hwits : witsOf (R ⧺ leafEnd P O) = [("lean_pcs_rows", hint)] := by
      show (atomsOf (R ++ leafEnd P O)).flatMap atomWit = _
      rw [atomsOf_append, List.flatMap_append]
      exact (congrArg (· ++ (atomsOf (leafEnd P O)).flatMap atomWit) hwit).trans rfl
    rw [popsOf_of_wits rd τ hnh, hwits]
    show [("lean_pcs_rows", hint.map τ)] = _
    rw [List.map_congr_left fun v hv ↦ (tat _ hwm v (by
      simpa [Atom.vals, Hint.vals, Dest.vals] using hv)).trans (h3 _ _ (mR hwm) v hv)]
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, zs, ts, hk⟩ := hk a ha
      cases a with
      | hint x =>
        cases x with
        | witness s d => trivial
        | limbs w cells =>
          show cells.map τ = (List.range cells.length).map fun j ↦
            ofK ([(τ w).limb 0, (τ w).limb 1, (τ w).limb 2].getD j 0)
          refine List.ext_getElem (by simp) fun c hc _ ↦ ?_
          have hc' : c < cells.length := by simpa using hc
          rw [List.getElem_map, List.getElem_map, List.getElem_range,
            tat _ ha cells[c] (by simp [Atom.vals, Hint.vals]),
            tat _ ha w (by simp [Atom.vals, Hint.vals])]
          exact h4 w cells (mR ha) c hc'
        | _ => simp [atomOk] at hk
      | _ => trivial
    · rcases mEnd ha with rfl | rfl <;> trivial

/-! ## The two runs -/

/-- The words a leaf's hint gives the cells from the value `2`: the row's cells. -/
private def leafHint (row : List K) : Val := fun v ↦ rowCell row (v.idx - 2)

private theorem map_leafHint (n : ℕ) :
    ((List.range n).map fun j ↦ V.n (2 + j)).map (leafHint row) =
      (List.range n).map (rowCell row) := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ ↦ congrArg (rowCell row) (Nat.add_sub_cancel_left ..)

/-- A frame's hinted cells are the row's, where its hint gave them. -/
private theorem cells_of_hint {τ : Val} {n : ℕ}
    (hH : ∀ v ∈ (List.range n).map (fun j ↦ V.n (2 + j)), τ v = leafHint row v) :
    ∀ j < n, τ (.n (2 + j)) = rowCell row j := fun j hj ↦ by
  rw [hH _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
  exact congrArg (rowCell row) (Nat.add_sub_cancel_left ..)

private theorem leaf0_run :
    runOk [(0, 0, 24)] [(1, qFold)] (leanPcsLeaf0R ⧺ [.ret []]) 2 [] [] = true :=
  runOk_of_body rfl (by decide +kernel)

private theorem leaf0_below : (atomsOf leanPcsLeaf0R).all
    (fun a ↦ a.vals.all (below (val% «lean_pcs_leaf0» "node"))) = true := by decide +kernel

private theorem leaf0_wits :
    witsOf leanPcsLeaf0R = [("lean_pcs_rows", (List.range 32).map fun j ↦ .n (2 + j))] := by
  decide +kernel

private theorem leaf0_noLate :
    noLateB [(1, qFold)] (leanPcsLeaf0H ⧺ pl0Load) = true := by decide +kernel

/-- **`lean_pcs_leaf0`'s run at an honest row**: on the level's weights and the row's fold in the fold
cell, a valuation from the row's cells satisfies every atom, and its last state is the row's. -/
private theorem leaf0_late (h64 : row.length = 64) {alphas : List E} (hal : alphas.length = 6)
    {rd : Reader} {τ : Val} (hW : WordsAt rd (τ (.n 0)) (l0Weights alphas))
    (hF : LoadHolds rd (τ (.n 1)) qFold (foldRow (lanesOf 1 row) alphas))
    (hns : ∀ a, Stmt.atom a ∈ leanPcsLeaf0R → isLate [(1, qFold)] a = false → a.Holds rd τ)
    (hH : ∀ v ∈ (List.range 32).map (fun j ↦ V.n (2 + j)), τ v = leafHint row v)
    (hl : LimbsAt τ leanPcsLeaf0R) :
    (∀ a, Stmt.atom a ∈ leanPcsLeaf0R → a.Holds rd τ) ∧
      ∀ c < 13, τ (.n (val% «lean_pcs_leaf0» "digest" + c)) = (leafRunW 0 row).getD c 0 := by
  have hc := cells_of_hint hH
  have mH : ∀ {s : Stmt}, s ∈ leanPcsLeaf0H → s ∈ leanPcsLeaf0R := fun h ↦ by
    simp only [leanPcsLeaf0R, List.mem_append]; tauto
  have mL : ∀ {s : Stmt}, s ∈ pl0Load → s ∈ leanPcsLeaf0R := fun h ↦ by
    simp only [leanPcsLeaf0R, List.mem_append]; tauto
  have mF : ∀ {s : Stmt}, s ∈ pl0Fold → s ∈ leanPcsLeaf0R := fun h ↦ by
    simp only [leanPcsLeaf0R, List.mem_append]; tauto
  have hHA : ∀ a, Stmt.atom a ∈ leanPcsLeaf0H → a.Holds rd τ := fun a ha ↦
    hns a (mH ha) (notLate_of leaf0_noLate (List.mem_append_left _ ha))
  have hLA : ∀ a, Stmt.atom a ∈ pl0Load → a.Holds rd τ := fun a ha ↦
    hns a (mL ha) (notLate_of leaf0_noLate (List.mem_append_right _ ha))
  have hFA : ∀ a, Stmt.atom a ∈ pl0Fold → a.Holds rd τ :=
    l0Fold_late (sts := [(1, qFold)]) (fun a ha ↦ hns a (mF ha)) fun w cells h ↦ hl w cells (mF h)
  obtain ⟨hS, htop⟩ := leanPcsLeaf0H_sound hHA
  have hE : FoldTabAt rd 1 (τ (.n 0)) alphas := by
    rw [FoldTabAt, ite_eq_left rfl]
    exact hW
  have hfold := l0Fold_sound (by decide) hFA l0Prep_zero (fun c hc' ↦ htop c hc') hal
    (l0Load_sound hLA hal hE)
  rw [l0Row_of_hint (rd := rd) (z := 0) (b := 2) (by decide) h64 rfl l0Prep_zero fun j hj ↦
    (hc j (show j < 32 from hj)).trans (by rw [Nat.zero_div, Nat.zero_add])] at hfold
  refine ⟨fun a ha ↦ ?_, fun c hc13 ↦ ?_⟩
  · simp only [leanPcsLeaf0R, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
    rcases ha with ((h | h) | h) | rfl
    · exact hHA a h
    · exact hLA a h
    · exact hFA a h
    · show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val 0 (val% «lean_pcs_leaf0» "dot"))))
      rw [hfold]
      exact hF
  · rw [show (List.range 32).map (fun j ↦ τ (.n (2 + j))) = LeanVM.Guest.Prover.leafCells row by
      rw [leafCells_eq (n := 32) h64]
      exact List.map_congr_left fun j hj ↦ hc j (List.mem_range.mp hj)] at hS
    rw [getD_leafRunW hc13, leafState, ite_eq_left rfl]
    exact hS ⟨c, hc13⟩

private theorem leaf1_run :
    runOk [(0, 0, 32)] [(1, qFold)] (leanPcsLeaf1R ⧺ [.ret []]) 2 [] [] = true :=
  runOk_of_body rfl (by decide +kernel)

private theorem leaf1_below : (atomsOf leanPcsLeaf1R).all
    (fun a ↦ a.vals.all (below (val% «lean_pcs_leaf1» "node"))) = true := by decide +kernel

private theorem leaf1_wits :
    witsOf leanPcsLeaf1R = [("lean_pcs_rows", (List.range 48).map fun j ↦ .n (2 + j))] := by
  decide +kernel

private theorem leaf1_noLate :
    noLateB [(1, qFold)] (leanPcsLeaf1H ⧺ pl1Dot) = true := by decide +kernel

/-- A later row off a frame whose hinted cells are the row's. -/
private theorem oqRow_of_hint {τ : Val} (h96 : row.length = 96)
    (hc : ∀ j < 48, τ (.n (2 + j)) = rowCell row j) : oqRow pl1Oq 2 τ = row := by
  have hn : pl1Oq.ncells = 48 := rfl
  refine List.ext_getElem (by rw [length_oqRow, h96]; rfl) fun j h1 h2 ↦ ?_
  have hj : j < 2 * pl1Oq.ncells := by rwa [length_oqRow] at h1
  have hg := getD_oqRow pl1Oq 2 τ hj
  rw [List.getD_eq_getElem _ _ h1, hc _ (by omega)] at hg
  rw [hg, ← List.getD_eq_getElem row 0 h2]
  split
  · show row.getD (2 * (j / 2)) 0 = _
    rw [show 2 * (j / 2) = j by omega]
  · show row.getD (2 * (j / 2) + 1) 0 = _
    rw [show 2 * (j / 2) + 1 = j by omega]

/-- **The lanes' checks in `K` hold** where the hinted limbs are their word's and each pair's
middle cell has a zero top limb. -/
private theorem oqSplits_late {rd : Reader} {τ : Val} {sts : List (ℕ × ℕ)} {s : Oq} {b S : ℕ}
    (hns : ∀ a, Stmt.atom a ∈ oqSplitsT s b S → isLate sts a = false → a.Holds rd τ)
    (hl : LimbsAt τ (oqSplitsT s b S))
    (htop : ∀ q < s.I / 2, (τ (.n (b + 3 * q + 1))).limb 2 = 0) :
    ∀ a, Stmt.atom a ∈ oqSplitsT s b S → a.Holds rd τ := by
  intro a ha
  by_cases hs : isLate sts a = false
  · exact hns a ha hs
  obtain ⟨_, hb, ha'⟩ := List.mem_flatten.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  have hq : q < s.I / 2 := List.mem_range.mp hq
  have mem : ∀ {t : Stmt}, t ∈ oqSplitT b q (S + 10 * q) → t ∈ oqSplitsT s b S := mem_oqSplitsT hq
  have a1 := hns (.add (.n (S + 10 * q + 1)) (.n (b + 3 * q + 1)) (.n (S + 10 * q)))
    (mem (by simp [oqSplitT])) rfl
  have c2 := hns (.const (.n (S + 10 * q + 2)) yInvW) (mem (by simp [oqSplitT])) rfl
  have m3 := hns (.mul (.n (S + 10 * q + 3)) (.n (S + 10 * q + 1)) (.n (S + 10 * q + 2)))
    (mem (by simp [oqSplitT])) rfl
  simp only [Atom.Holds] at a1 c2 m3
  have h0 : τ (.n (S + 10 * q)) = ofK ((τ (.n (b + 3 * q + 1))).limb 0) :=
    hl (.n (b + 3 * q + 1)) [.n (S + 10 * q)] (mem (by simp [oqSplitT])) 0 (by simp)
  have h3 : τ (.n (S + 10 * q + 3)) = ofK ((τ (.n (b + 3 * q + 1))).limb 1) := by
    rw [m3, a1, c2, h0, show yInvW = y⁻¹ from word_y_inv]
    exact split_hi (htop q hq)
  unfold oqSplitT at ha'
  simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals exact absurd rfl hs
  exact ⟨h0 ▸ ofK_isInK _, h3 ▸ ofK_isInK _⟩

/-- **`lean_pcs_leaf1`'s run at an honest row**: on the eq table and the row's fold in the fold cell,
a valuation from the row's cells satisfies every atom, and its last state is the row's. -/
private theorem leaf1_late (h96 : row.length = 96) {alphas : List E} (hal : alphas.length = 5)
    {rd : Reader} {τ : Val} (hW : WordsAt rd (τ (.n 0)) (eqKernel alphas))
    (hF : LoadHolds rd (τ (.n 1)) qFold (foldRow (lanesOf 0 row) alphas))
    (hns : ∀ a, Stmt.atom a ∈ leanPcsLeaf1R → isLate [(1, qFold)] a = false → a.Holds rd τ)
    (hH : ∀ v ∈ (List.range 48).map (fun j ↦ V.n (2 + j)), τ v = leafHint row v)
    (hl : LimbsAt τ leanPcsLeaf1R) :
    (∀ a, Stmt.atom a ∈ leanPcsLeaf1R → a.Holds rd τ) ∧
      ∀ c < 13, τ (.n (val% «lean_pcs_leaf1» "digest" + c)) = (leafRunW (i + 1) row).getD c 0 := by
  have hc := cells_of_hint hH
  have mH : ∀ {s : Stmt}, s ∈ leanPcsLeaf1H → s ∈ leanPcsLeaf1R := fun h ↦ by
    simp only [leanPcsLeaf1R, List.mem_append]; tauto
  have mS : ∀ {s : Stmt}, s ∈ pl1Splits → s ∈ leanPcsLeaf1R := fun h ↦ by
    simp only [leanPcsLeaf1R, List.mem_append]; tauto
  have mD : ∀ {s : Stmt}, s ∈ pl1Dot → s ∈ leanPcsLeaf1R := fun h ↦ by
    simp only [leanPcsLeaf1R, List.mem_append]; tauto
  have hHA : ∀ a, Stmt.atom a ∈ leanPcsLeaf1H → a.Holds rd τ := fun a ha ↦
    hns a (mH ha) (notLate_of leaf1_noLate (List.mem_append_left _ ha))
  have hDA : ∀ a, Stmt.atom a ∈ pl1Dot → a.Holds rd τ := fun a ha ↦
    hns a (mD ha) (notLate_of leaf1_noLate (List.mem_append_right _ ha))
  obtain ⟨hS, htop⟩ := leanPcsLeaf1H_sound hHA
  have hSA : ∀ a, Stmt.atom a ∈ pl1Splits → a.Holds rd τ :=
    oqSplits_late (sts := [(1, qFold)]) (fun a ha ↦ hns a (mS ha))
      (fun w cells h ↦ hl w cells (mS h)) fun q hq ↦ by
        rw [Nat.add_assoc]
        exact htop _ (by have : pl1Oq.I = 32 := rfl; omega)
  have hE : EqwAt rd (τ (.n 0)) alphas := fun l hl' ↦
    hW l (by rw [eqKernel_length]; exact hl')
  have hfold := oqFold_sound (s := pl1Oq) (by decide) (by decide) hSA hDA (fun j hj ↦ htop j (by
    have : pl1Oq.ncells = 48 := rfl
    omega)) hal hE
  rw [oqRow_of_hint h96 hc] at hfold
  refine ⟨fun a ha ↦ ?_, fun c hc13 ↦ ?_⟩
  · simp only [leanPcsLeaf1R, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
    rcases ha with ((h | h) | h) | rfl
    · exact hHA a h
    · exact hSA a h
    · exact hDA a h
    · show LoadHolds rd (τ (.n 1)) qFold
        (τ (.n (dotAcc (val% «lean_pcs_leaf1» "dot") (pl1Oq.I - 1))))
      rw [hfold]
      exact hF
  · rw [show (List.range 48).map (fun j ↦ τ (.n (2 + j))) = LeanVM.Guest.Prover.leafCells row by
      rw [leafCells_eq (n := 48) h96]
      exact List.map_congr_left fun j hj ↦ hc j (List.mem_range.mp hj)] at hS
    rw [getD_leafRunW hc13, leafState, ite_eq_right (Nat.succ_ne_zero i)]
    exact hS ⟨c, hc13⟩

/-! ## The functions, placed -/

/-- **A leaf's pops**: the row's `lean_pcs_rows` entry, its cells. -/
def leafPops (row : List K) : List Pop := [("lean_pcs_rows", LeanVM.Guest.Prover.leafCells row)]

/-- **Level `i`'s leaf function, placed**: on what its rows fold by at the challenges `alphas`
(`foldTabW`) at `eqwE` and the fold cell of the record at `queryE`, which holds the row's
fold. -/
theorem lean_pcs_leaf_placedF (hR : B1.VerifySub.DeployedRuns cert) (i : ℕ) {row : List K}
    (hrow : row.length = rowLen (levelBase i) (levelFolds i)) {alphas : List E}
    (hal : alphas.length = levelFolds i) (eqwE queryE : ℕ) (Lin : Main.Layout)
    (heqw : (eqwE, foldTabW (levelBase i) alphas) ∈ Lin)
    (hq : (queryE + qFold, [foldRow (lanesOf (levelBase i) row) alphas]) ∈ Lin) :
    CompleteAtFBT Deployed.fs cert 16 (leafFn i) (fun _ ↦ Lin)
      [ofK (addressOfIndex eqwE), ofK (addressOfIndex queryE)]
      (fun fp rets Lout ↦
        rets = [ofK (addressOfIndex (fp + cert (leafFn i) (.n (leafOut i))))] ∧
        Lout = [(fp + cert (leafFn i) (.n (leafOut i)), leafRunW i row)])
      (PopsExact (leafPops row)) (Deployed.fs (leafFn i)) := by
  have hrun : (leafRunW i row).length = 13 := by simp [leafRunW]
  rcases i with _ | i
  · obtain ⟨fn, hf, hp, hb⟩ := lean_pcs_leaf_fn (i := 0) (by decide)
    have h64 : row.length = 64 := hrow
    have hal6 : alphas.length = 6 := hal
    have heqw' : (eqwE, l0Weights alphas) ∈ Lin := heqw
    have hq' : (queryE + qFold, [foldRow (lanesOf 1 row) alphas]) ∈ Lin := hq
    rw [leafPops, leafCells_eq (n := 32) h64, ← map_leafHint]
    exact leaf_placedF_of hR (f := leafFn 0) hf hp (R := leanPcsLeaf0R)
      (P := val% «lean_pcs_leaf0» "node") (O := val% «lean_pcs_leaf0» "digest") (by rw [hb]; rfl) leaf0_run
      leaf0_below (by decide) leaf0_wits (length_l0Weights hal6) hrun
      (fun _ ↦ rowCell_limb2 _ _) eqwE queryE Lin heqw' hq'
      fun _ _ hW hF hns hH hl ↦ leaf0_late h64 hal6 hW hF hns hH hl
  · obtain ⟨fn, hf, hp, hb⟩ := lean_pcs_leaf_fn (i := 1) (by decide)
    have h96 : row.length = 96 := hrow
    have hal5 : alphas.length = 5 := hal
    have heqw' : (eqwE, eqKernel alphas) ∈ Lin := heqw
    have hq' : (queryE + qFold, [foldRow (lanesOf 0 row) alphas]) ∈ Lin := hq
    have eF : leafFn (i + 1) = leanPcsLeafNames.getD 1 0 := by
      rw [leafFn, ite_eq_right (Nat.succ_ne_zero i)]
      rfl
    have eO : leafOut (i + 1) = val% «lean_pcs_leaf1» "digest" := by
      rw [leafOut, ite_eq_right (Nat.succ_ne_zero i)]
    have hN : (eqKernel alphas).length = 32 := by
      have h := eqKernel_length alphas
      rw [hal5] at h
      exact h
    rw [eF, eO, leafPops, leafCells_eq (n := 48) h96, ← map_leafHint]
    exact leaf_placedF_of hR (f := leanPcsLeafNames.getD 1 0) hf hp (R := leanPcsLeaf1R)
      (P := val% «lean_pcs_leaf1» "node") (O := val% «lean_pcs_leaf1» "digest") (by rw [hb]; rfl) leaf1_run
      leaf1_below (by decide) leaf1_wits hN hrun (fun _ ↦ rowCell_limb2 _ _) eqwE queryE
      Lin heqw' hq' fun _ _ hW hF hns hH hl ↦ leaf1_late h96 hal5 hW hF hns hH hl

end
end LeanVM.Guest.B1.LeanPcs
