/-
  LeanVM.Guest.CoreMode.HeapLocBody

  A body the lean heap check accepts: its walk, and every row of its tables holding at each position a path runs.
-/

module

import LeanVM.Guest.CoreMode.HeapLocDefC
import LeanVM.Guest.CoreMode.HeapLocFact
public import LeanVM.Guest.CoreMode.HeapLocDef
import LeanVM.Guest.CoreMode.HeapLocSpec

/-!
# The rows of an accepted body

`okBody_wk`, `okLoop_wk`, `okArm_wk`: the walk of a body `okBody`, `okLoop` or `okArm` accepts (`Wk`), from the
root's conditions (`gRoot`). `good_of`: on a path of a walked body that does not get stuck, its events holding, from
the parameters' words, the termination facts, the residuals and the root's conditions, every row live at a position
the path runs, the calls before having their callees' returned words, holds there (`GoodAt`); `body_good` for
`okBody`, `arm_good` for `okArm`.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq natSeq_eq PowTree)

@[expose] public noncomputable section

variable {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}

theorem done_spec {st : WS} (h : done T st = true) :
    st.I = [] ∧ ∀ i ≤ 7, ctr i (cs st) = cnt T i := by
  simp only [done, Bool.and_eq_true, List.isEmpty_iff] at h
  refine ⟨h.1.1.1.1.1.1.1.1, fun i hi ↦ ?_⟩
  match i, hi with
  | 0, _ => exact beq_t h.1.1.1.1.1.1.1.2
  | 1, _ => exact beq_t h.1.1.1.1.1.1.2
  | 2, _ => exact beq_t h.1.1.1.1.1.2
  | 3, _ => exact beq_t h.1.1.1.1.2
  | 4, _ => exact beq_t h.1.1.1.2
  | 5, _ => exact beq_t h.1.1.2
  | 6, _ => exact beq_t h.1.2
  | 7, _ => exact beq_t h.2

/-- The walk's entry state: the stream, the entry runs, pointer facts and pointer runs. -/
def st0 (I : List ℕ) (G : HSig) : WS := cut I [] 0 G.preR.length 0 0 0 G.preP.length G.prePR.length 0

/-- **The entry rows** of a walk from `st0`: each a precondition at the parameters and ghosts (`preROk`, `prePOk`,
`preQOk`), live everywhere. -/
theorem entry_rows {m : ℕ} {G : HSig} (h0 : B0 T) (hr : preROk T m G.ghosts G.preR = true)
    (hp : prePOk T m G.ghosts G.preP = true) (hq : preQOk T m G.ghosts G.prePR = true) {rd : Reader} {σ : Val}
    {W : K → Prop} (hW : ∀ x, PreSet rd G (slotsOf σ m G) x → W x) {I : List ℕ} :
    ∀ i ≤ 7, ∀ r < ctr i (cs (st0 I G)), (rowF T i r).Holds rd W σ ∧ scOf T i r = FULL
  | 1, _, _, h => HFact.run_preRow h0 hr h hW
  | 5, _, _, h => HFact.ptr_preRow hp h hW
  | 6, _, _, h => HFact.ptrRun_preRow h0 hq h hW
  | 0, _, _, h | 2, _, _, h | 3, _, _, h | 4, _, _, h | 7, _, _, h => absurd h (Nat.not_lt_zero _)

/-- **The walk of a body** from its entry state to its end, every item checked and the entry rows live everywhere. -/
theorem wk_of {g : G} {ss : List Stmt} {n m : ℕ} {ends I : List ℕ} {st : WS} (hit : items g.T I = true)
    (he : entryOk g.T n m H = true) (hw : walk g ss n ends (st0 I H.sig) = some (n, st)) (hd : done g.T st = true) :
    n = sizeL ss ∧ ∃ W : Wk g ss, W.F 0 = st0 I H.sig := by
  obtain ⟨ht, -, -, hpr, hpp, hpq, -⟩ := entryOk_parts he
  obtain ⟨h0, hn, -⟩ := tabsOk_parts ht
  obtain ⟨hp, F, hF0, hs, hx⟩ := walk_spec hw
  obtain ⟨-, hc⟩ := done_spec hd
  subst hp
  refine ⟨rfl, ⟨F, I, st, hn, by rw [hF0]; rfl, by rw [hF0]; rfl, hs, hx, fun x hx ↦ items_mem hit x hx, hc,
    fun i hi r hr ↦ ?_⟩, hF0⟩
  rw [hF0] at hr
  exact (entry_rows h0 hpr hpp hpq (rd := Reader.freeOf fun _ ↦ none) (σ := fun _ ↦ 0) (W := fun _ ↦ True)
    (fun _ _ ↦ trivial) i hi r hr).2

/-- **The walk of a body `okBody` accepts.** -/
theorem okBody_wk (h : okBody T pows sigOf f H n ends I = true) :
    n = sizeL (bodyC H.dups f.body) ∧ ∃ W : Wk (gOf T pows sigOf f H) (bodyC H.dups f.body), W.F 0 = st0 I H.sig := by
  obtain ⟨hit, -, -, -, -, he, st, hw, hd⟩ := okBody_parts h
  exact wk_of hit he hw hd

/-- **The walk of a loop helper `okLoop` accepts.** -/
theorem okLoop_wk (h : okLoop T pows sigOf f H n ends I = true) :
    n = sizeL (bodyC H.dups f.body) ∧ ∃ W : Wk (gOf T pows sigOf f H) (bodyC H.dups f.body), W.F 0 = st0 I H.sig := by
  obtain ⟨hit, -, -, hd, -, -, -, -, -, he, -, st, hw, hdn⟩ := okLoop_parts h
  rw [hd]
  exact wk_of hit he hw hdn

/-- **What the walk of `f`'s body reads**, the path holding `R` from the root: `gOf`'s for `[]`, `gArm`'s for an arm. -/
def gRoot (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (R : List CCond) : G :=
  { gOf T pows sigOf f H with root := R }

/-- **The walk of a dispatch arm `okArm` accepts**: the function at the arm, from the root `arm x r`. -/
theorem okArm_wk {x r : ℕ} (h : okArm T pows sigOf f H x r n ends I = true) :
    n = sizeL (bodyC H.dups (selF x r f).body) ∧
      ∃ W : Wk (gRoot T pows sigOf (selF x r f) H [.arm x r]) (bodyC H.dups (selF x r f).body),
        W.F 0 = st0 I H.sig := by
  obtain ⟨hit, hpre, hw⟩ := okArm_parts h
  obtain ⟨st, hw, hd⟩ := walkOk_spec hw
  exact wk_of hit (preBody_parts hpre).2.2.2.2 hw hd

/-- The path of `f`'s body at the memory `rd` and the valuation `σ`, the continuations `H.dups` lists in each
branch (`bodyC`, walking as the body). -/
def semOf (sigOf : FnId → HSig) (H : HCert) (rd : Reader) (σ : Val) (f : Fn) : Sem :=
  ⟨sigOf, H, rd, σ, f.params.map σ, bodyC H.dups f.body⟩

/-- The own preconditions are written at every position. -/
theorem pre_written {rd : Reader} {σ : Val} (hpar : f.params = (List.range f.params.length).map V.n) (q : ℕ) :
    ∀ x, PreSet rd H.sig (slotsOf σ f.params.length H.sig) x → (semOf sigOf H rd σ f).W q x := fun x hx ↦ by
  have e : f.params.map σ = (List.range f.params.length).map (vw σ) := by
    conv_lhs => rw [hpar]
    rw [List.map_map]; rfl
  refine .inl (.inl ?_)
  show PreSet rd H.sig (f.params.map σ ++ ownG H.sig σ) x
  rw [e]; exact hx

/-- **On a path of a walked body, the rows live at a position it runs hold there**, its termination facts holding
at the parameters' words, the root's conditions holding (none a zero arm) and the calls before having their callees'
returned words. -/
theorem good_of {R : List CCond} (W : Wk (gRoot T pows sigOf f H R) (bodyC H.dups f.body)) (hW0 : W.F 0 = st0 I H.sig)
    (he : entryOk T n f.params.length H = true) (hpar : f.params = (List.range f.params.length).map V.n)
    (hpw : pows.Ok) {rd : Reader} {σ : Val} (hterm : ∀ p ∈ H.sig.term, LtF (vw σ) (idxC p.1) (idxC p.2))
    (hS : (semOf sigOf H rd σ f).Ok) (hres : ResF H σ) (hroot : ∀ cd ∈ R, cd.Holds σ)
    (hz0 : ∀ v, CCond.zero v ∉ R) (hgw : GwOk H.sig rd σ) {q : ℕ} (hr : (semOf sigOf H rd σ f).Runs q)
    (hm : (semOf sigOf H rd σ f).HM q) : GoodAt T (semOf sigOf H rd σ f) q := by
  obtain ⟨ht, hp, hpre, hpr, hpp, hpq, hqr, -⟩ := entryOk_parts he
  obtain ⟨h0, -, hnW⟩ := tabsOk_parts ht
  have hW := pre_written (sigOf := sigOf) (H := H) (rd := rd) (σ := σ) hpar
  have hP : ∀ k < T.nP, ∀ q, (semOf sigOf H rd σ f).Hd (.w (dec T (lane T.P k))) q := fun k hk q ↦
    HFact.w_preRow hpre hk (hW q)
  have hQR : ∀ r < T.nQR, ∀ q, (semOf sigOf H rd σ f).Hd (qrngOf T r) q := fun r hr q ↦
    HFact.qrng_preRow h0 hpq hqr hr (hW q)
  have rows := rows_ok (S := semOf sigOf H rd σ f) W hnW h0 hP hQR
    (fun i hi r hr q ↦ (entry_rows h0 hpr hpp hpq (hW q) i hi r (hW0 ▸ hr)).1)
    (fun _ _ _ _ _ _ _ hf hE hrun ↦ fact_ok (S := semOf sigOf H rd σ f) W h0 hterm hres hroot hf hE hrun)
    (fun _ _ _ _ _ hi hrc hd hG hrun hm ↦ def_ok W hS hgw hpw h0 hp hnW rfl rfl (fun r hr ↦ hres r hr) (fun cd hcd ↦ hroot cd hcd) hi hrc hd hG hrun hm)
    (fun _ _ _ _ hrc hd hE hrun _ ↦ (ret_def (i := 0) W hp hnW rfl (by omega) hrc hd hE hrun).2)
    (fun _ _ _ _ _ _ _ hea hE hA hrun ↦ eq_ok W hroot hea hE hA hrun)
    (fun _ _ _ _ _ _ _ hsa hrun ↦ sel_ok W h0 hroot hsa hrun) hz0
  exact goodAt_of (fun i hi r hrc hl ↦ (rows i hi r hrc).1 q (live_iff.mp hl).1 (live_iff.mp hl).2 hr hm)
    (fun k hk ↦ hP k hk q) fun r hr ↦ hQR r hr q

/-- **On a path of a body `okBody` accepts, the rows live at a position it runs hold there.** -/
theorem body_good (h : okBody T pows sigOf f H n ends I = true) (hpw : pows.Ok) {rd : Reader} {σ : Val}
    (hS : (semOf sigOf H rd σ f).Ok) (hres : ResF H σ) (hgw : GwOk H.sig rd σ) {q : ℕ}
    (hr : (semOf sigOf H rd σ f).Runs q) (hm : (semOf sigOf H rd σ f).HM q) : GoodAt T (semOf sigOf H rd σ f) q := by
  obtain ⟨-, W, hW0⟩ := okBody_wk h
  obtain ⟨-, -, -, -, hterm, he, -⟩ := okBody_parts h
  exact good_of (R := []) W hW0 he (okBody_params h) hpw (fun p hp ↦ by rw [hterm] at hp; cases hp) hS hres
    nofun nofun hgw hr hm

/-- **On a path of a dispatch arm `okArm` accepts, the rows live at a position it runs hold there**, the selector's
word `g^r`. -/
theorem arm_good {x r : ℕ} (h : okArm T pows sigOf f H x r n ends I = true) (hpw : pows.Ok) {rd : Reader} {σ : Val}
    (hx : σ (V.n x) = ofK (addressOfIndex r)) (hS : (semOf sigOf H rd σ (selF x r f)).Ok) (hres : ResF H σ)
    (hgw : GwOk H.sig rd σ) {q : ℕ} (hr : (semOf sigOf H rd σ (selF x r f)).Runs q)
    (hm : (semOf sigOf H rd σ (selF x r f)).HM q) : GoodAt T (semOf sigOf H rd σ (selF x r f)) q := by
  obtain ⟨-, W, hW0⟩ := okArm_wk h
  obtain ⟨hpar, -, -, hterm, he⟩ := preBody_parts (okArm_parts h).2.1
  exact good_of W hW0 he hpar hpw (fun p hp ↦ by rw [hterm] at hp; cases hp) hS hres
    (fun cd hcd ↦ by rw [List.mem_singleton.mp hcd]; exact hx) (fun _ h ↦ by simp at h) hgw hr hm

end

end LeanVM.Guest.CoreMode.HLoc
