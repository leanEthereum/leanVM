/-
  LeanVM.Guest.B1.LeanPcs.FinalParts

  B1 for `lean_pcs_final_folds`: the final polynomial scaled by its basis' normalizers, and every query
  checked against it.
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
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD

/-!
# `lean_pcs_final_folds`

The final level of leanPCS's opening checks every query's row against the final polynomial, of
`yr` variables, `1 ≤ yr ≤ LEAN_PCS_YR_CAP` (`LeanVM/Guest/Program/`).
`lean_pcs_final_folds(queries, msg, n_g, yr)` allocates `2^yr` cells, writes there the polynomial's
coefficients at `msg`, coefficient `c` times the normalizers of the basis elements whose bits `c`
has (`hsNorm`), a product of the table's inverses folded into one constant, and calls
`final_folds__L{yr}` on that copy: every query's fold is the scaled polynomial's value at its
position (`MeaningFinalFolds`).

* `scaledSteps`: the copy's statements, by recursion on the coefficients; `scaledEnd`: the next
  value after them; `mem_scaledSteps`: a step is a load, a constant or a product.
* `finalFoldsPre yr ff`, `finalFoldsBody yr ff`: the body, a template over `yr`
  (`finalFoldsTable_ok`, the kernel's check of the specializations).
* `MeaningLeanPcsFinalFolds yr`; **`lean_pcs_final_folds_sound`**.
* `scaledVals`, `scaledSteps_complete`: the copy's honest values, at which its statements hold on
  a memory that holds both copies; `scaledW`: the copy; `finalFoldsVal`,
  `finalFoldsPre_complete`: the body's honest valuation, at which it holds.
* **`final_check`**: on the polynomial `fold` at `msg`, a query at the position `q` has the fold
  `novelEval fold (subspaceAt yr (K.ofBits q))`, what the verifier requires.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams hsScale lrVo ffTable ffTable_ok ffBody ffLoopBody
  MeaningFinalFolds ff_sound ffVal ffVal_eq_novelEval osVals osVals_getD vanish_cols vanish_val
  ofBits_hsScale_norm AllOk StmtOk allOk_append allOk_cons allOk_nil holdsList_flat_ret)

@[expose] public section

/-- A constant of `K` is the word of its bits. -/
private theorem word0_ofK (n : ℕ) : word n 0 = ofK (K.ofBits n) := by
  simp only [word, K.ofBits_zero]
  exact (ofK_eq_ofLimbs _).symm

/-! ## The scaled copy -/

/-- The scaling steps from the coefficient `c`, `f` of them left, the next value `k`: a
coefficient whose scale is `1` is read at `msg` (the value `1`) and stored at the copy (the value
`3`) as it is, another is read into `k`, its scale set at `k + 1` and their product at `k + 2`
stored. -/
def scaledSteps (vo yr : ℕ) : ℕ → ℕ → ℕ → List Stmt
  | 0, _, _ => []
  | f + 1, c, k =>
    if hsScale vo yr c 1 = 1 then
      .atom (.load (.n k) (.n 1) c) :: .atom (.load (.n k) (.n 3) c) ::
        scaledSteps vo yr f (c + 1) (k + 1)
    else
      .atom (.load (.n k) (.n 1) c) :: .atom (.const (.n (k + 1)) (word (hsScale vo yr c 1) 0)) ::
        .atom (.mul (.n (k + 2)) (.n k) (.n (k + 1))) :: .atom (.load (.n (k + 2)) (.n 3) c) ::
          scaledSteps vo yr f (c + 1) (k + 3)

/-- The next value after the scaling steps. -/
def scaledEnd (vo yr : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => k
  | f + 1, c, k =>
    if hsScale vo yr c 1 = 1 then scaledEnd vo yr f (c + 1) (k + 1)
    else scaledEnd vo yr f (c + 1) (k + 3)

/-- **A scaling step** is a load of a coefficient in range at `msg` or at the copy, a constant or
a product. -/
theorem mem_scaledSteps {vo yr : ℕ} {s : Stmt} : ∀ {f c k : ℕ}, s ∈ scaledSteps vo yr f c k →
    (∃ x j, c ≤ j ∧ j < c + f ∧ (s = .atom (.load x (.n 1) j) ∨ s = .atom (.load x (.n 3) j))) ∨
      (∃ x w, s = .atom (.const x w)) ∨ ∃ x a b, s = .atom (.mul x a b)
  | 0, _, _, h => absurd h List.not_mem_nil
  | f + 1, c, k, h => by
    have hrec : ∀ k', s ∈ scaledSteps vo yr f (c + 1) k' →
        (∃ x j, c ≤ j ∧ j < c + (f + 1) ∧
          (s = .atom (.load x (.n 1) j) ∨ s = .atom (.load x (.n 3) j))) ∨
        (∃ x w, s = .atom (.const x w)) ∨ ∃ x a b, s = .atom (.mul x a b) := fun k' h' ↦
      (mem_scaledSteps h').imp_left fun ⟨x, j, h1, h2, hs⟩ ↦ ⟨x, j, by omega, by omega, hs⟩
    unfold scaledSteps at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact Or.inl ⟨_, c, le_rfl, by omega, Or.inl rfl⟩
      · exact Or.inl ⟨_, c, le_rfl, by omega, Or.inr rfl⟩
      · exact hrec _ h
    · simp only [List.mem_cons] at h
      rcases h with rfl | rfl | rfl | rfl | h
      · exact Or.inl ⟨_, c, le_rfl, by omega, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
      · exact Or.inl ⟨_, c, le_rfl, by omega, Or.inr rfl⟩
      · exact hrec _ h

/-- The steps from the coefficient `c`: each coefficient from `c` on at the copy is the one at
`msg` times its scale. -/
theorem scaledSteps_sound {C : CallRel} {rd : Reader} {σ : Val} (vo yr : ℕ) : ∀ (f c k : ℕ),
    AllOk C rd σ (scaledSteps vo yr f c k) →
    ∀ j, c ≤ j → j < c + f → ∃ v : E, LoadHolds rd (σ (.n 1)) j v ∧
      LoadHolds rd (σ (.n 3)) j (v * word (hsScale vo yr j 1) 0)
  | 0, c, k, _ => fun j h1 h2 ↦ absurd h2 (by omega)
  | f + 1, c, k, h => by
    unfold scaledSteps at h
    intro j h1 h2
    split at h
    · rename_i hone
      simp only [allOk_cons, StmtOk, Atom.Holds] at h
      obtain ⟨l0, l1, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact ⟨_, l0, by rw [hone, word_one, mul_one]; exact l1⟩
      · exact scaledSteps_sound vo yr f (c + 1) (k + 1) hrest j h1' (by omega)
    · simp only [allOk_cons, StmtOk, Atom.Holds] at h
      obtain ⟨l0, e1, e2, l1, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact ⟨_, l0, by rw [← e1, ← e2]; exact l1⟩
      · exact scaledSteps_sound vo yr f (c + 1) (k + 3) hrest j h1' (by omega)

/-- The honest values of the steps from the coefficient `c`, `f` of them left: the coefficient
`v c`, and where its scale is not `1` the scale and their product; then the `0` set after
them. -/
def scaledVals (vo yr : ℕ) (v : ℕ → E) : ℕ → ℕ → List E
  | 0, _ => [0]
  | f + 1, c =>
    if hsScale vo yr c 1 = 1 then v c :: scaledVals vo yr v f (c + 1)
    else v c :: word (hsScale vo yr c 1) 0 :: v c * word (hsScale vo yr c 1) 0 ::
      scaledVals vo yr v f (c + 1)

/-- **The steps hold on an honest memory**: where each coefficient `v j` from `c` on is at `msg`
and its scaled copy at the copy, at a valuation holding the honest values from `k` on, whose last
is the value after the steps. -/
theorem scaledSteps_complete {C : CallRel} {rd : Reader} (vo yr : ℕ) (v : ℕ → E) {σ : Val} :
    ∀ (f c k : ℕ),
      (∀ j, c ≤ j → j < c + f → LoadHolds rd (σ (.n 1)) j (v j) ∧
        LoadHolds rd (σ (.n 3)) j (v j * word (hsScale vo yr j 1) 0)) →
      (∀ i < (scaledVals vo yr v f c).length,
        σ (.n (k + i)) = (scaledVals vo yr v f c).getD i 0) →
      AllOk C rd σ (scaledSteps vo yr f c k) ∧ σ (.n (scaledEnd vo yr f c k)) = 0
  | 0, c, k, _, hσ => by
    have h0 : σ (.n k) = 0 := hσ 0 (by simp [scaledVals])
    unfold scaledSteps scaledEnd
    exact ⟨allOk_nil, h0⟩
  | f + 1, c, k, hl, hσ => by
    obtain ⟨la, lb⟩ := hl c le_rfl (by omega)
    have hrest : ∀ j, c + 1 ≤ j → j < c + 1 + f → LoadHolds rd (σ (.n 1)) j (v j) ∧
        LoadHolds rd (σ (.n 3)) j (v j * word (hsScale vo yr j 1) 0) :=
      fun j h1 h2 ↦ hl j (by omega) (by omega)
    unfold scaledSteps scaledEnd
    unfold scaledVals at hσ
    by_cases hone : hsScale vo yr c 1 = 1
    · simp only [hone, ↓reduceIte, List.length_cons] at hσ ⊢
      have h0 : σ (.n k) = v c := hσ 0 (by omega)
      rw [hone, word_one, mul_one] at lb
      obtain ⟨ih, hend⟩ := scaledSteps_complete (C := C) vo yr v f (c + 1) (k + 1) hrest
        fun i hi ↦ by
          have := hσ (i + 1) (by omega)
          rwa [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega] at this
      refine ⟨?_, hend⟩
      simp only [allOk_cons, StmtOk, Atom.Holds]
      exact ⟨by rw [h0]; exact la, by rw [h0]; exact lb, ih⟩
    · simp only [hone, ↓reduceIte, List.length_cons] at hσ ⊢
      have h0 : σ (.n k) = v c := hσ 0 (by omega)
      have h1 : σ (.n (k + 1)) = word (hsScale vo yr c 1) 0 := hσ 1 (by omega)
      have h2 : σ (.n (k + 2)) = v c * word (hsScale vo yr c 1) 0 := hσ 2 (by omega)
      obtain ⟨ih, hend⟩ := scaledSteps_complete (C := C) vo yr v f (c + 1) (k + 3) hrest
        fun i hi ↦ by
          have := hσ (i + 3) (by omega)
          rwa [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
            show k + (i + 3) = k + 3 + i by omega] at this
      refine ⟨?_, hend⟩
      simp only [allOk_cons, StmtOk, Atom.Holds]
      exact ⟨by rw [h0]; exact la, h1, by rw [h2, h0, h1], by rw [h2]; exact lb, ih⟩

/-! ## `lean_pcs_final_folds` -/

/-- The value `lean_pcs_final_folds` returns, at `yr` variables. -/
def finalFoldsRet (yr : ℕ) : ℕ := scaledEnd (lrVo yr) yr (2 ^ yr) 0 4

/-- `lean_pcs_final_folds`' body before its `ret`: the copy's buffer at the value `3`, the polynomial
scaled into it, `final_folds` at its variables on it, and `0`. -/
def finalFoldsPre (yr : ℕ) (ff : FnId) : List Stmt :=
  .atom (.hint (.alloc (.n 3) (2 ^ yr))) :: scaledSteps (lrVo yr) yr (2 ^ yr) 0 4 ⧺
    [.call ff [.n 0, .n 3, .n 2] [], .atom (.const (.n (finalFoldsRet yr)) (word 0 0))]

/-- **`lean_pcs_final_folds`'s body**. -/
def finalFoldsBody (yr : ℕ) (ff : FnId) : List Stmt :=
  finalFoldsPre yr ff ⧺ [.ret [.n (finalFoldsRet yr)]]

/-- **A statement before the `ret`** is the buffer's hint, a scaling step, the call or the final
constant. -/
theorem mem_finalFoldsPre {yr : ℕ} {ff : FnId} {s : Stmt} (h : s ∈ finalFoldsPre yr ff) :
    s = .atom (.hint (.alloc (.n 3) (2 ^ yr))) ∨ s = .call ff [.n 0, .n 3, .n 2] [] ∨
      (∃ x j, j < 2 ^ yr ∧ (s = .atom (.load x (.n 1) j) ∨ s = .atom (.load x (.n 3) j))) ∨
      (∃ x w, s = .atom (.const x w)) ∨ ∃ x a b, s = .atom (.mul x a b) := by
  rw [finalFoldsPre, List.mem_append, List.mem_cons] at h
  rcases h with (rfl | h) | h
  · exact Or.inl rfl
  · rcases mem_scaledSteps h with ⟨x, j, -, hj, hs⟩ | hs
    · exact Or.inr (Or.inr (Or.inl ⟨x, j, by omega, hs⟩))
    · exact Or.inr (Or.inr (Or.inr hs))
  · rw [List.mem_cons, List.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))

theorem finalFoldsPre_flat (yr : ℕ) (ff : FnId) :
    (finalFoldsPre yr ff).all Whir.Stmt.flat = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    rcases mem_finalFoldsPre hs with rfl | rfl | ⟨x, j, -, rfl | rfl⟩ | ⟨x, w, rfl⟩ |
      ⟨x, a, b, rfl⟩ <;> rfl

/-- The specializations `lean_pcs_final_folds__L{yr}`, each with its `yr` and its `final_folds`. -/
def finalFoldsTable : List (ℕ × FnId × FnId) :=
  [(1, fn_idx% «lean_pcs_final_folds__L1», fn_idx% «final_folds__L1»),
    (2, fn_idx% «lean_pcs_final_folds__L2», fn_idx% «final_folds__L2»),
    (3, fn_idx% «lean_pcs_final_folds__L3», fn_idx% «final_folds__L3»),
    (4, fn_idx% «lean_pcs_final_folds__L4», fn_idx% «final_folds__L4»),
    (5, fn_idx% «lean_pcs_final_folds__L5», fn_idx% «final_folds__L5»)]

/-- **Every specialization's core function is its template.** -/
theorem finalFoldsTable_ok :
    ∀ e ∈ finalFoldsTable, FnIs e.2.1 (osParams 3) (finalFoldsBody e.1 e.2.2) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_final_folds__L1», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_final_folds__L2», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_final_folds__L3», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_final_folds__L4», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_final_folds__L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩

/-- Each one's `final_folds` is `ffTable`'s entry of its variables, `1` to `5`. -/
theorem finalFoldsTable_ff : ∀ e ∈ finalFoldsTable, ∃ t ∈ ffTable, t.1 = e.2.2 ∧ t.2.1 = e.1 ∧
    1 ≤ e.1 ∧ e.1 ≤ 5 := by decide

/-- **`lean_pcs_final_folds(queries, msg, n_g)`** at `yr` variables: it returns `0`, and at some
pointer `hs` coefficient `c` is coefficient `c` at `msg` times its normalizer and `final_folds`'
check holds of the queries. -/
def MeaningLeanPcsFinalFolds (yr : ℕ) (rd : Reader) : List E → List E → Prop
  | [queries, msg, ng], rets => rets = [0] ∧ ∃ hs : E,
      (∀ c < 2 ^ yr, ∃ v : E, LoadHolds rd msg c v ∧
        LoadHolds rd hs c (v * ofK (hsNorm yr yr c))) ∧
      MeaningFinalFolds yr rd [queries, hs, ng] []
  | _, _ => False

/-- **`lean_pcs_final_folds` is sound**, at every specialization. -/
theorem lean_pcs_final_folds_sound : ∀ e ∈ finalFoldsTable, ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd e.2.1 args rets → MeaningLeanPcsFinalFolds e.1 rd args rets := by
  intro e he rd args rets h
  obtain ⟨fn, hfind, hps, hbody⟩ := finalFoldsTable_ok e he
  obtain ⟨σ, hargs, hb⟩ := (rel_iff_fnSem hfind _ _).mp h
  obtain rfl : args = [σ (.n 0), σ (.n 1), σ (.n 2)] := by rw [← hargs, hps]; rfl
  rw [hbody, finalFoldsBody, holdsList_flat_ret _ (finalFoldsPre_flat _ _)] at hb
  obtain ⟨hok, hret⟩ := hb
  rw [finalFoldsPre, allOk_append, allOk_cons] at hok
  obtain ⟨⟨-, hsteps⟩, hend⟩ := hok
  simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
    List.map_nil] at hend hret
  obtain ⟨hcall, e0⟩ := hend
  obtain ⟨t, ht, ht1, ht2, hyr, hy5⟩ := finalFoldsTable_ff e he
  rw [e0, word_zero] at hret
  refine ⟨hret.symm, σ (.n 3), fun c hc ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hs⟩ := scaledSteps_sound (lrVo e.1) e.1 _ 0 4 hsteps c (Nat.zero_le _)
      (by omega)
    refine ⟨v, hv, ?_⟩
    rwa [word0_ofK, ofBits_hsScale_norm (vanish_cols e.1 (by omega)) (Nat.le_succ _),
      show K.ofBits 1 = 1 from rfl, one_mul] at hs
  · rw [← ht1] at hcall
    have := ff_sound (ffTable_ok t ht).1 (ffTable_ok t ht).2 (by rw [ht2]; exact hyr) hcall
    rwa [ht2] at this

/-! ## The body at its honest valuation -/

/-- The scaled copy of the polynomial `fold` at `yr` variables: each coefficient times its
normalizer. -/
def scaledW (yr : ℕ) (fold : List E) : List E :=
  (List.range (2 ^ yr)).map fun c ↦ fold.getD c 0 * ofK (hsNorm yr yr c)

theorem length_scaledW (yr : ℕ) (fold : List E) : (scaledW yr fold).length = 2 ^ yr := by
  rw [scaledW, List.length_map, List.length_range]

theorem scaledW_getD (yr : ℕ) (fold : List E) {c : ℕ} (hc : c < 2 ^ yr) :
    (scaledW yr fold).getD c 0 = fold.getD c 0 * ofK (hsNorm yr yr c) := by
  rw [scaledW, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hc),
    List.getElem_map, List.getElem_range]

/-- **`lean_pcs_final_folds`' honest valuation**: its arguments, the copy's pointer `hs`, then the
scaling steps' values on the coefficients `v`. -/
def finalFoldsVal (yr : ℕ) (queries msg ng hs : E) (v : ℕ → E) : Val :=
  Val.ofArgs (queries :: msg :: ng :: hs :: scaledVals (lrVo yr) yr v (2 ^ yr) 0)

/-- **The statements before the `ret` hold at the honest valuation**, where the value returned is
`0`: on a memory holding the coefficients `v c` at `msg` and each times its normalizer at `hs`,
under a call relation that holds of `final_folds` on the copy. -/
theorem finalFoldsPre_complete {C : CallRel} {rd : Reader} {yr : ℕ} (h5 : yr ≤ 5) {ff : FnId}
    {queries msg ng hs : E} (v : ℕ → E)
    (hl : ∀ c < 2 ^ yr, LoadHolds rd msg c (v c) ∧ LoadHolds rd hs c (v c * ofK (hsNorm yr yr c)))
    (hcall : C ff [queries, hs, ng] []) :
    AllOk C rd (finalFoldsVal yr queries msg ng hs v) (finalFoldsPre yr ff) ∧
      finalFoldsVal yr queries msg ng hs v (.n (finalFoldsRet yr)) = 0 := by
  have hvan := vanish_cols yr (by omega)
  obtain ⟨hsteps, hend⟩ := scaledSteps_complete (C := C) (rd := rd) (lrVo yr) yr v
    (σ := finalFoldsVal yr queries msg ng hs v) (2 ^ yr) 0 4
    (fun j _ hj ↦ by
      obtain ⟨la, lb⟩ := hl j (by omega)
      refine ⟨la, ?_⟩
      rw [word0_ofK, ofBits_hsScale_norm hvan (Nat.le_succ _), show K.ofBits 1 = 1 from rfl,
        one_mul]
      exact lb)
    (fun i _ ↦ by
      show Val.ofArgs _ (.n (4 + i)) = _
      rw [ofArgs_n, Nat.add_comm, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ])
  refine ⟨?_, hend⟩
  rw [finalFoldsPre, allOk_append, allOk_cons]
  refine ⟨⟨trivial, hsteps⟩, ?_⟩
  simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons, List.map_nil]
  exact ⟨hcall, by rw [word_zero]; exact hend⟩

/-! ## The final check -/

/-- **The final level's check of a query**: on the polynomial `fold` at `msg`, scaled and checked
against the `n` queries at `queries` (`MeaningLeanPcsFinalFolds`), a query whose position word is
`ofK (K.ofBits q)` and whose fold cell holds `v` has
`v = novelEval fold (subspaceAt yr (K.ofBits q))`. -/
theorem final_check {yr : ℕ} (h1 : 1 ≤ yr) (h5 : yr ≤ 5) {rd : Reader} {msg queries : E}
    {r1 : List E} {n : ℕ} (hn0 : 0 < n) (hn : n < ordG)
    (hck : MeaningLeanPcsFinalFolds yr rd [queries, msg, gen ^ n] r1)
    {fold : List E} (hfl : fold.length = 2 ^ yr) (hmsg : ReadsAt rd msg fold) {s q : ℕ}
    (hsn : s < n) (hpos : LoadHolds rd queries s (ofK (K.ofBits q))) {v : E}
    (hv : LoadHolds rd queries (qFold + s) v) :
    v = novelEval fold (subspaceAt yr (K.ofBits q)) := by
  obtain ⟨-, hs, hsc, hff⟩ := hck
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
end LeanVM.Guest.B1.LeanPcs
