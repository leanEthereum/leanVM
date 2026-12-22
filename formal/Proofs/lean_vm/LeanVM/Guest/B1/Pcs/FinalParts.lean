/-
  LeanVM.Guest.B1.Pcs.FinalParts

  B1 for `pcs_final_scaled` and `pcs_final_folds`: the final polynomial scaled by its basis'
  normalizers, and every query checked against it.
-/

module

public import LeanVM.Guest.B1.Whir.FfSound
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Whir.Vanish
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD

/-!
# `pcs_final_scaled`, `pcs_final_folds`

The final level of leanPCS's opening checks every query's row against the final polynomial, of
`yr` variables, `1 ≤ yr ≤ PCS_YR_CAP` (`guests/lean_ethereum.py`):

* `pcs_final_scaled(msg, hs, yr)` writes at `hs` the polynomial's `2^yr` coefficients, coefficient
  `c` times the normalizers of the basis elements whose bits `c` has (`hsNorm`), a product of the
  table's inverses folded into one constant. `scaledBody yr` is its body, a template over `yr`
  (`scaledTable_ok`); `MeaningFinalScaled yr`; **`pcs_final_scaled_sound`**, and its converse
  **`pcs_final_scaled_complete`** on a memory that holds both copies (`scaledVals`, the honest
  values): together `pcs_final_scaled_holds`.
* `pcs_final_folds(queries, hs, n_g, yr)` calls `final_folds__L{yr}`: every query's fold is the
  scaled polynomial's value at its position (`MeaningFinalFolds`). **`pcs_final_folds_sound`**;
  `pcs_final_folds_complete`: it holds where its `final_folds` does.
* **`final_check`**: together, on the polynomial `fold` at `msg`, a query at the position `q` has
  the fold `novelEval fold (subspaceAt yr (K.ofBits q))`, what the verifier requires.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams hsScale lrVo ffTable ffTable_ok ffBody ffLoopBody
  MeaningFinalFolds ff_sound ffVal ffVal_eq_novelEval osVals osVals_getD vanish_cols vanish_val
  ofBits_hsScale_norm)

@[expose] public section

/-- A constant of `K` is the word of its bits. -/
private theorem word0_ofK (n : ℕ) : word n 0 = ofK (K.ofBits n) := by
  simp only [word, K.ofBits_zero]
  exact (ofK_eq_ofLimbs _).symm

/-! ## `pcs_final_scaled` -/

/-- `pcs_final_scaled`'s steps from the coefficient `c`, `f` of them left, the next value `k`: a
coefficient whose scale is `1` is read and stored as it is, another is read into `k`, its scale
set at `k + 1` and their product at `k + 2` stored; then `0` returned. -/
def scaledSteps (vo yr : ℕ) : ℕ → ℕ → ℕ → List Stmt
  | 0, _, k => [.atom (.const (.n k) (word 0 0)), .ret [.n k]]
  | f + 1, c, k =>
    if hsScale vo yr c 1 = 1 then
      .atom (.load (.n k) (.n 0) c) :: .atom (.load (.n k) (.n 1) c) ::
        scaledSteps vo yr f (c + 1) (k + 1)
    else
      .atom (.load (.n k) (.n 0) c) :: .atom (.const (.n (k + 1)) (word (hsScale vo yr c 1) 0)) ::
        .atom (.mul (.n (k + 2)) (.n k) (.n (k + 1))) :: .atom (.load (.n (k + 2)) (.n 1) c) ::
          scaledSteps vo yr f (c + 1) (k + 3)

/-- **`pcs_final_scaled`'s body** at `yr` variables. -/
def scaledBody (yr : ℕ) : List Stmt := scaledSteps (lrVo yr) yr (2 ^ yr) 0 2

/-- The specializations `pcs_final_scaled__L{yr}`, each with its `yr`. -/
def scaledTable : List (ℕ × FnId) :=
  [(1, fn_idx% «pcs_final_scaled__L1»), (2, fn_idx% «pcs_final_scaled__L2»),
    (3, fn_idx% «pcs_final_scaled__L3»), (4, fn_idx% «pcs_final_scaled__L4»),
    (5, fn_idx% «pcs_final_scaled__L5»)]

/-- **Every specialization's core function is its template.** -/
theorem scaledTable_ok : ∀ e ∈ scaledTable, FnIs e.2 (osParams 2) (scaledBody e.1) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_scaled__L1», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_scaled__L2», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_scaled__L3», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_scaled__L4», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_scaled__L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩

theorem scaledTable_yr : ∀ e ∈ scaledTable, 1 ≤ e.1 ∧ e.1 ≤ 5 := by decide

/-- **`pcs_final_scaled(msg, hs)`** at `yr` variables: it returns `0`, and coefficient `c` at
`hs` is coefficient `c` at `msg` times its normalizer. -/
def MeaningFinalScaled (yr : ℕ) (rd : Reader) : List E → List E → Prop
  | [msg, hs], rets => rets = [0] ∧ ∀ c < 2 ^ yr, ∃ v : E, LoadHolds rd msg c v ∧
      LoadHolds rd hs c (v * ofK (hsNorm yr yr c))
  | _, _ => False

/-- The steps from the coefficient `c`: each coefficient from `c` on at the second parameter is
the one at the first times its scale, and `0` is returned. -/
theorem scaledSteps_sound {C : CallRel} {rd : Reader} {σ : Val} (vo yr : ℕ)
    (kret : List E → Prop) : ∀ (f c k : ℕ),
      Stmt.HoldsList C rd σ (scaledSteps vo yr f c k) False kret →
      (∀ j, c ≤ j → j < c + f → ∃ v : E, LoadHolds rd (σ (.n 0)) j v ∧
        LoadHolds rd (σ (.n 1)) j (v * word (hsScale vo yr j 1) 0)) ∧ kret [0]
  | 0, c, k, h => by
    simp only [scaledSteps, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil] at h
    obtain ⟨e, hk⟩ := h
    rw [e, word_zero] at hk
    exact ⟨fun j h1 h2 ↦ absurd h2 (by omega), hk⟩
  | f + 1, c, k, h => by
    unfold scaledSteps at h
    split at h
    · rename_i hone
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
      obtain ⟨l0, l1, hrest⟩ := h
      obtain ⟨ih, hk⟩ := scaledSteps_sound vo yr kret f (c + 1) (k + 1) hrest
      refine ⟨fun j h1 h2 ↦ ?_, hk⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact ⟨_, l0, by rw [hone, word_one, mul_one]; exact l1⟩
      · exact ih j h1' (by omega)
    · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
      obtain ⟨l0, e1, e2, l1, hrest⟩ := h
      obtain ⟨ih, hk⟩ := scaledSteps_sound vo yr kret f (c + 1) (k + 3) hrest
      refine ⟨fun j h1 h2 ↦ ?_, hk⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact ⟨_, l0, by rw [← e1, ← e2]; exact l1⟩
      · exact ih j h1' (by omega)

/-- **`pcs_final_scaled` is sound**, at every specialization. -/
theorem pcs_final_scaled_sound : ∀ e ∈ scaledTable, ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd e.2 args rets → MeaningFinalScaled e.1 rd args rets := by
  intro e he rd args rets h
  obtain ⟨fn, hfind, hps, hbody⟩ := scaledTable_ok e he
  obtain ⟨σ, hargs, hb⟩ := (rel_iff_fnSem hfind _ _).mp h
  obtain rfl : args = [σ (.n 0), σ (.n 1)] := by rw [← hargs, hps]; rfl
  rw [hbody, scaledBody] at hb
  obtain ⟨hco, hret⟩ := scaledSteps_sound (lrVo e.1) e.1 _ (2 ^ e.1) 0 2 hb
  refine ⟨hret.symm, fun c hc ↦ ?_⟩
  obtain ⟨v, hv, hs⟩ := hco c (Nat.zero_le _) (by omega)
  refine ⟨v, hv, ?_⟩
  rwa [word0_ofK, ofBits_hsScale_norm (vanish_cols e.1 (by have := (scaledTable_yr e he).2; omega))
    (Nat.le_succ _), show K.ofBits 1 = 1 from rfl, one_mul] at hs

/-- The honest values of the steps from the coefficient `c`, `f` of them left: the coefficient
`v c`, and where its scale is not `1` the scale and their product; then the returned `0`. -/
def scaledVals (vo yr : ℕ) (v : ℕ → E) : ℕ → ℕ → List E
  | 0, _ => [0]
  | f + 1, c =>
    if hsScale vo yr c 1 = 1 then v c :: scaledVals vo yr v f (c + 1)
    else v c :: word (hsScale vo yr c 1) 0 :: v c * word (hsScale vo yr c 1) 0 ::
      scaledVals vo yr v f (c + 1)

/-- **The steps hold on an honest memory**: where each coefficient `v j` from `c` on is at the
first parameter and its scaled copy at the second, at a valuation holding the honest values from
`k` on, and `0` is returned. -/
theorem scaledSteps_complete {C : CallRel} {rd : Reader} (vo yr : ℕ) (v : ℕ → E) {σ : Val} :
    ∀ (f c k : ℕ),
      (∀ j, c ≤ j → j < c + f → LoadHolds rd (σ (.n 0)) j (v j) ∧
        LoadHolds rd (σ (.n 1)) j (v j * word (hsScale vo yr j 1) 0)) →
      (∀ i < (scaledVals vo yr v f c).length,
        σ (.n (k + i)) = (scaledVals vo yr v f c).getD i 0) →
      Stmt.HoldsList C rd σ (scaledSteps vo yr f c k) False fun rs ↦ rs = [0]
  | 0, c, k, _, hσ => by
    have h0 : σ (.n k) = 0 := hσ 0 (by simp [scaledVals])
    simp only [scaledSteps, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
    exact ⟨by rw [h0, word_zero], by rw [h0]⟩
  | f + 1, c, k, hl, hσ => by
    obtain ⟨la, lb⟩ := hl c le_rfl (by omega)
    have hrest : ∀ j, c + 1 ≤ j → j < c + 1 + f → LoadHolds rd (σ (.n 0)) j (v j) ∧
        LoadHolds rd (σ (.n 1)) j (v j * word (hsScale vo yr j 1) 0) :=
      fun j h1 h2 ↦ hl j (by omega) (by omega)
    unfold scaledSteps
    unfold scaledVals at hσ
    by_cases hone : hsScale vo yr c 1 = 1
    · simp only [hone, ↓reduceIte, List.length_cons] at hσ ⊢
      have h0 : σ (.n k) = v c := hσ 0 (by omega)
      rw [hone, word_one, mul_one] at lb
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
      refine ⟨by rw [h0]; exact la, by rw [h0]; exact lb,
        scaledSteps_complete vo yr v f (c + 1) (k + 1) hrest fun i hi ↦ ?_⟩
      have := hσ (i + 1) (by omega)
      rwa [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega] at this
    · simp only [hone, ↓reduceIte, List.length_cons] at hσ ⊢
      have h0 : σ (.n k) = v c := hσ 0 (by omega)
      have h1 : σ (.n (k + 1)) = word (hsScale vo yr c 1) 0 := hσ 1 (by omega)
      have h2 : σ (.n (k + 2)) = v c * word (hsScale vo yr c 1) 0 := hσ 2 (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
      refine ⟨by rw [h0]; exact la, h1, by rw [h2, h0, h1], by rw [h2]; exact lb,
        scaledSteps_complete vo yr v f (c + 1) (k + 3) hrest fun i hi ↦ ?_⟩
      have := hσ (i + 3) (by omega)
      rwa [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        show k + (i + 3) = k + 3 + i by omega] at this

/-- **`pcs_final_scaled` is complete**, at every specialization: on a memory holding the
coefficients `v c` at `msg` and each times its normalizer at `hs`, it returns `0`. -/
theorem pcs_final_scaled_complete : ∀ e ∈ scaledTable, ∀ (rd : Reader) {msg hs : E} (v : ℕ → E),
    (∀ c < 2 ^ e.1, LoadHolds rd msg c (v c) ∧
      LoadHolds rd hs c (v c * ofK (hsNorm e.1 e.1 c))) →
    coreProgram.Rel rd e.2 [msg, hs] [0] := by
  intro e he rd msg hs v hl
  obtain ⟨fn, hfind, hps, hbody⟩ := scaledTable_ok e he
  have hvan := vanish_cols e.1 (by have := (scaledTable_yr e he).2; omega)
  rw [rel_iff_fnSem hfind]
  refine ⟨Val.ofArgs (msg :: hs :: scaledVals (lrVo e.1) e.1 v (2 ^ e.1) 0), by rw [hps]; rfl, ?_⟩
  rw [hbody, scaledBody]
  refine scaledSteps_complete (lrVo e.1) e.1 v (2 ^ e.1) 0 2 (fun j _ hj ↦ ?_) fun i _ ↦ ?_
  · obtain ⟨la, lb⟩ := hl j (by omega)
    refine ⟨la, ?_⟩
    rw [word0_ofK, ofBits_hsScale_norm hvan (Nat.le_succ _), show K.ofBits 1 = 1 from rfl,
      one_mul]
    exact lb
  · rw [ofArgs_n, Nat.add_comm, List.getD_cons_succ, List.getD_cons_succ]

open Classical in
/-- **`pcs_final_scaled`'s core IR is its meaning**, at every specialization. -/
theorem pcs_final_scaled_holds : ∀ e ∈ scaledTable, ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd e.2 args rets ↔ MeaningFinalScaled e.1 rd args rets := by
  intro e he rd args rets
  refine ⟨pcs_final_scaled_sound e he rd args rets, fun h ↦ ?_⟩
  rcases args with _ | ⟨msg, _ | ⟨hs, _ | ⟨_, _⟩⟩⟩ <;> try exact h.elim
  obtain ⟨rfl, hc⟩ := h
  exact pcs_final_scaled_complete e he rd
    (fun c ↦ if h : c < 2 ^ e.1 then (hc c h).choose else 0) fun c h ↦ by
      rw [dite_eq_left h]
      exact (hc c h).choose_spec

/-! ## `pcs_final_folds` -/

/-- **`pcs_final_folds`'s body**: `final_folds` at its variables, then `0` returned. -/
def finalFoldsBody (ff : FnId) : List Stmt :=
  [.call ff [.n 0, .n 1, .n 2] [], .atom (.const (.n 3) (word 0 0)), .ret [.n 3]]

/-- The specializations `pcs_final_folds__L{yr}`, each with its `yr` and its `final_folds`. -/
def finalFoldsTable : List (ℕ × FnId × FnId) :=
  [(1, fn_idx% «pcs_final_folds__L1», fn_idx% «final_folds__L1»),
    (2, fn_idx% «pcs_final_folds__L2», fn_idx% «final_folds__L2»),
    (3, fn_idx% «pcs_final_folds__L3», fn_idx% «final_folds__L3»),
    (4, fn_idx% «pcs_final_folds__L4», fn_idx% «final_folds__L4»),
    (5, fn_idx% «pcs_final_folds__L5», fn_idx% «final_folds__L5»)]

/-- **Every specialization's core function is its template.** -/
theorem finalFoldsTable_ok :
    ∀ e ∈ finalFoldsTable, FnIs e.2.1 (osParams 3) (finalFoldsBody e.2.2) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_folds__L1», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_folds__L2», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_folds__L3», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_folds__L4», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_final_folds__L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩

/-- Each one's `final_folds` is the stock table's entry of its variables. -/
theorem finalFoldsTable_ff : ∀ e ∈ finalFoldsTable, ∃ t ∈ ffTable, t.1 = e.2.2 ∧ t.2.1 = e.1 ∧
    1 ≤ e.1 := by decide

/-- **`pcs_final_folds(queries, hs, n_g)`** at `yr` variables: it returns `0`, and `final_folds`'
check holds of its arguments. -/
def MeaningPcsFinalFolds (yr : ℕ) (rd : Reader) : List E → List E → Prop
  | [queries, hs, ng], rets => rets = [0] ∧ MeaningFinalFolds yr rd [queries, hs, ng] []
  | _, _ => False

/-- **`pcs_final_folds` is sound**, at every specialization. -/
theorem pcs_final_folds_sound : ∀ e ∈ finalFoldsTable, ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd e.2.1 args rets → MeaningPcsFinalFolds e.1 rd args rets := by
  intro e he rd args rets h
  obtain ⟨fn, hfind, hps, hbody⟩ := finalFoldsTable_ok e he
  obtain ⟨σ, hargs, hb⟩ := (rel_iff_fnSem hfind _ _).mp h
  obtain rfl : args = [σ (.n 0), σ (.n 1), σ (.n 2)] := by rw [← hargs, hps]; rfl
  rw [hbody] at hb
  simp only [finalFoldsBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨hcall, e3, hret⟩ := hb
  obtain ⟨t, ht, ht1, ht2, hyr⟩ := finalFoldsTable_ff e he
  rw [e3, word_zero] at hret
  refine ⟨hret.symm, ?_⟩
  rw [← ht1] at hcall
  have := ff_sound (ffTable_ok t ht).1 (ffTable_ok t ht).2 (by rw [ht2]; exact hyr) hcall
  rwa [ht2] at this

/-- **`pcs_final_folds` is complete**, at every specialization: it holds where its `final_folds`
does, and returns `0`. -/
theorem pcs_final_folds_complete : ∀ e ∈ finalFoldsTable, ∀ (rd : Reader) {queries hs ng : E},
    coreProgram.Rel rd e.2.2 [queries, hs, ng] [] →
    coreProgram.Rel rd e.2.1 [queries, hs, ng] [0] := by
  intro e he rd queries hs ng h
  obtain ⟨fn, hfind, hps, hbody⟩ := finalFoldsTable_ok e he
  rw [rel_iff_fnSem hfind]
  refine ⟨Val.ofArgs [queries, hs, ng, 0], by rw [hps]; rfl, ?_⟩
  rw [hbody]
  simp only [finalFoldsBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
  exact ⟨h, word_zero.symm, rfl⟩

/-! ## The final check -/

/-- **The final level's check of a query**: on the polynomial `fold` at `msg`, scaled at `hs`
(`MeaningFinalScaled`) and checked against the `n` queries at `queries` (`MeaningFinalFolds`), a
query whose position word is `ofK (K.ofBits q)` and whose fold cell holds `v` has
`v = novelEval fold (subspaceAt yr (K.ofBits q))`. -/
theorem final_check {yr : ℕ} (h1 : 1 ≤ yr) (h5 : yr ≤ 5) {rd : Reader} {msg hs queries : E}
    {r1 : List E} (hsc : MeaningFinalScaled yr rd [msg, hs] r1) {n : ℕ} (hn0 : 0 < n)
    (hn : n < ordG) (hff : MeaningFinalFolds yr rd [queries, hs, gen ^ n] [])
    {fold : List E} (hfl : fold.length = 2 ^ yr) (hmsg : ReadsAt rd msg fold) {s q : ℕ}
    (hsn : s < n) (hpos : LoadHolds rd queries s (ofK (K.ofBits q))) {v : E}
    (hv : LoadHolds rd queries (qFold + s) v) :
    v = novelEval fold (subspaceAt yr (K.ofBits q)) := by
  obtain ⟨-, hsc⟩ := hsc
  set hsv : List E := (List.range fold.length).map fun c ↦
    fold.getD c 0 * ofK (hsNorm yr yr c) with hhsvd
  have hhsv : ∀ c < fold.length, hsv.getD c 0 = fold.getD c 0 * ofK (hsNorm yr yr c) :=
    fun c hc ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa [hsv] using hc)]
      simp [hsv]
  have hload : ∀ c < 2 ^ yr, LoadHolds rd hs c (hsv.getD c 0) := fun c hc ↦ by
    obtain ⟨w, hw1, hw2⟩ := hsc c hc
    have hc' : c < fold.length := by rw [hfl]; exact hc
    have ew : w = fold.getD c 0 := by
      rw [List.getD_eq_getElem _ _ hc']
      exact loadHolds_unique hw1 (hmsg c hc')
    rw [hhsv c hc', ← ew]
    exact hw2
  obtain ⟨x, hx1, hx2⟩ := hff n hn0 hn rfl hsv (by simp [hsv, hfl]) hload s hsn
  have ex : x = ofK (K.ofBits q) := loadHolds_unique hx1 hpos
  have hvan := vanish_cols yr (by omega)
  have hvals : ∀ i < yr, (osVals (lrVo yr) yr).getD i 0 = ofK ((subspaceRoots yr).getD i 0) :=
    fun i hi ↦ by rw [osVals_getD hi, word0_ofK, vanish_val hvan i hi.le]
  rw [loadHolds_unique hv hx2, ex]
  exact ffVal_eq_novelEval (by omega) _ fold hsv hvals hfl (by simp [hsv]) hhsv

end
end LeanVM.Guest.B1.Pcs
