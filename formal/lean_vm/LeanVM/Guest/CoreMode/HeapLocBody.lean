/-
  LeanVM.Guest.CoreMode.HeapLocBody

  A body the lean heap check accepts: its walk, and every row of its tables holding at each position a path runs.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocDefC
public import LeanVM.Guest.CoreMode.HeapLocFact

/-!
# The rows of an accepted body

`okBody_wk`, `okLoop_wk`: the walk of a body `okBody` or `okLoop` accepts (`Wk`). `good_of`: on a path of a walked
body that does not get stuck, its events holding, from the parameters' words, the termination facts and the
residuals, every row live at a position the path runs, the calls before having their callees' returned words, holds
there (`GoodAt`); `body_good` for `okBody`.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq natSeq_eq PowTree)

@[expose] public noncomputable section

variable {T : Tabs} {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}

theorem done_spec {st : WS} (h : done T st = true) :
    st.I = [] ∧ st.nW = T.nW ∧ st.nR = T.nR ∧ st.nF = T.nF ∧ st.nE = T.nE ∧ st.nA = T.nA := by
  simp only [done, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1.1, beq_t h.1.1.1.1.2, beq_t h.1.1.1.2, beq_t h.1.1.2, beq_t h.1.2, beq_t h.2⟩

/-- **The walk of a body** from its entry state to its end, every item checked and the entry runs' rows full. -/
theorem wk_of {g : G} {ss : List Stmt} {n m : ℕ} {ends I : List ℕ} {st : WS} (hit : items g.T I = true)
    (he : entryOk g.T n m H = true)
    (hw : walk g ss n ends (cut I [] 0 H.sig.preR.length 0 0 0) = some (n, st)) (hd : done g.T st = true) :
    n = sizeL ss ∧ ∃ W : Wk g ss, W.I0 = I ∧ W.nR0 = H.sig.preR.length := by
  obtain ⟨ht, -, -, hpr, -⟩ := entryOk_parts he
  obtain ⟨-, h0, hn, -⟩ := tabsOk_parts ht
  obtain ⟨hp, F, hF0, hs, hx⟩ := walk_spec hw
  obtain ⟨hI, h1, h2, h3, h4, h5⟩ := done_spec hd
  subst hp
  refine ⟨rfl, ⟨F, I, H.sig.preR.length, st, hn, hF0, hs, hx, fun x hx ↦ items_mem hit x hx, fun i hi ↦ ?_,
    fun r hr ↦ ?_⟩, rfl, rfl⟩
  · match i, hi with
    | 0, _ => exact h1
    | 1, _ => exact h2
    | 2, _ => exact h3
    | 3, _ => exact h4
    | 4, _ => exact h5
  · exact (HFact.run_preRow h0 hpr hr (rd := fun _ ↦ none) (σ := fun _ ↦ 0) (W := fun _ ↦ True)
      fun _ _ ↦ trivial).2

/-- **The walk of a body `okBody` accepts.** -/
theorem okBody_wk (h : okBody T pows sigOf f H n ends I = true) :
    n = sizeL f.body ∧ ∃ W : Wk (gOf T pows sigOf f H) f.body, W.I0 = I ∧ W.nR0 = H.sig.preR.length := by
  obtain ⟨hit, -, -, -, -, -, he, st, hw, hd⟩ := okBody_parts h
  exact wk_of hit he hw hd

/-- **The walk of a loop helper `okLoop` accepts.** -/
theorem okLoop_wk (h : okLoop T pows sigOf f H n ends I = true) :
    n = sizeL f.body ∧ ∃ W : Wk (gOf T pows sigOf f H) f.body, W.I0 = I ∧ W.nR0 = H.sig.preR.length := by
  obtain ⟨hit, -, -, -, -, -, -, -, -, he, -, st, hw, hd⟩ := okLoop_parts h
  exact wk_of hit he hw hd

/-- The path of `f`'s body at the memory `rd` and the valuation `σ`. -/
def semOf (sigOf : String → HSig) (H : HCert) (rd : Reader) (σ : Val) (f : Fn) : Sem :=
  ⟨sigOf, H, rd, σ, f.params.map σ, f.body⟩

/-- The own preconditions are written at every position. -/
theorem pre_written {rd : Reader} {σ : Val} (hpar : f.params = (List.range f.params.length).map V.n) (q : ℕ) :
    ∀ x, PreSet rd H.sig (slotsOf σ f.params.length H.sig) x → (semOf sigOf H rd σ f).W q x := fun x hx ↦ .inl (by
  have e : f.params.map σ = (List.range f.params.length).map (vw σ) := by
    conv_lhs => rw [hpar]
    rw [List.map_map]; rfl
  show PreSet rd H.sig (f.params.map σ ++ ownG H.sig σ) x
  rw [e]; exact hx)

/-- **On a path of a walked body, the rows live at a position it runs hold there**, its termination facts holding
at the parameters' words and the calls before having their callees' returned words. -/
theorem good_of (W : Wk (gOf T pows sigOf f H) f.body) (hR0 : W.nR0 = H.sig.preR.length)
    (he : entryOk T n f.params.length H = true) (hpar : f.params = (List.range f.params.length).map V.n)
    (hpw : pows.Ok) {rd : Reader} {σ : Val} (hterm : ∀ p ∈ H.sig.term, LtF (vw σ) (idxC p.1) (idxC p.2))
    (hS : (semOf sigOf H rd σ f).Ok) (hres : ResF H σ) {q : ℕ} (hr : (semOf sigOf H rd σ f).Runs q)
    (hm : (semOf sigOf H rd σ f).HM q) : GoodAt T (semOf sigOf H rd σ f) q := by
  obtain ⟨ht, hp, hpre, hpr, -⟩ := entryOk_parts he
  obtain ⟨-, h0, -, hnW⟩ := tabsOk_parts ht
  have hW := pre_written (sigOf := sigOf) (H := H) (rd := rd) (σ := σ) hpar
  have hP : ∀ k < T.nP, ∀ q, (semOf sigOf H rd σ f).Hd (.w (dec T (lane T.P k))) q := fun k hk q ↦
    HFact.w_preRow hpre hk (hW q)
  have rows := rows_ok (S := semOf sigOf H rd σ f) W hnW hP
    (fun r hr q ↦ (HFact.run_preRow h0 hpr (hR0 ▸ hr) (hW q)).1)
    (fun _ _ _ _ _ _ _ hf hE hrun ↦ fact_ok (S := semOf sigOf H rd σ f) W h0 hterm hres hf hE hrun)
    (fun _ _ _ _ _ hi hrc hd hG hrun hm ↦ def_ok W hS hpw h0 hp hnW rfl hi hrc hd hG hrun hm)
  exact goodAt_of (fun i hi r hrc hl ↦ (rows i hi r hrc).1 q (live_iff.mp hl).1 (live_iff.mp hl).2 hr hm)
    fun k hk ↦ hP k hk q

/-- **On a path of a body `okBody` accepts, the rows live at a position it runs hold there.** -/
theorem body_good (h : okBody T pows sigOf f H n ends I = true) (hpw : pows.Ok) {rd : Reader} {σ : Val}
    (hS : (semOf sigOf H rd σ f).Ok) (hres : ResF H σ) {q : ℕ} (hr : (semOf sigOf H rd σ f).Runs q)
    (hm : (semOf sigOf H rd σ f).HM q) : GoodAt T (semOf sigOf H rd σ f) q := by
  obtain ⟨-, W, -, hR0⟩ := okBody_wk h
  obtain ⟨-, -, -, -, -, hterm, he, -⟩ := okBody_parts h
  exact good_of W hR0 he (okBody_params h) hpw (fun p hp ↦ by rw [hterm] at hp; cases hp) hS hres hr hm

end

end LeanVM.Guest.CoreMode.HLoc
