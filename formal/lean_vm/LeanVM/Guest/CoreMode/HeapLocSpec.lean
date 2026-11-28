/-
  LeanVM.Guest.CoreMode.HeapLocSpec

  The lean heap check's entry point `HLoc.okBody`, what it checks, and the parts of `HeapCSpec` it gives.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocItem
public import LeanVM.Guest.CoreMode.HeapCSpec

/-!
# `okBody` and `okLoop` toward `HeapCSpec`

`okBody_parts`, `okLoop_parts`, `preBody_parts`, `entryOk_parts`, `tabsOk_parts`: what `HLoc.okBody`, `HLoc.okLoop`
and a dispatch arm (`HLoc.okArm`) check, one conjunct each (`items_mem`, `item_wit`, `item_def` split the item check
by kind); `walk_spec`: the walk's states. `okBody_params` and `okBody_loop` are `HeapCSpec`'s first two fields,
`okLoop_params` the first for `okLoop`; `okBody_spec`, `okSel_spec` (`HeapLocSound.lean`) and `okLoop_spec`
(`HeapLocLoop.lean`) give the whole.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Exec (natSeq natSeq_eq PowTree)

@[expose] public noncomputable section

variable {T : Tabs}

/-- **Every item of the stream passes its check.** -/
theorem items_mem : ∀ {L : List ℕ}, items T L = true → ∀ x ∈ L, item T x = true
  | [], _, _, hx => by cases hx
  | y :: L, h, x, hx => by
    have h' : cond (item T y) (items T L) false = true := h
    cases hy : item T y
    · rw [hy] at h'; cases h'
    · rw [hy, Bool.cond_true] at h'
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hy, items_mem h' x hx]

/-- A witness item (kind below 7) passes `witItem`. -/
theorem item_wit {x : ℕ} (h : item T x = true) (hk : x % 32 < 7) :
    witItem T x (x % 32) (fld x 5 1048576) (fld x 89 1048576) (fld x 25 18446744073709551616) = true := by
  simp only [item, natSeq_eq] at h
  have e : Nat.blt (Nat.mod x 32) 7 = true := Nat.ble_eq ▸ hk
  rw [e, Bool.cond_true] at h
  exact h

/-- Any other item passes `defItem`. -/
theorem item_def {x : ℕ} (h : item T x = true) (hk : 7 ≤ x % 32) :
    defItem T x (x % 32) (fld x 5 1048576) (fld x 89 1048576) (fld x 25 18446744073709551616) = true := by
  simp only [item, natSeq_eq] at h
  have e : Nat.blt (Nat.mod x 32) 7 = false := by
    cases e : Nat.blt (Nat.mod x 32) 7
    · rfl
    · exact absurd (blt_t e) (by simpa [nmod] using hk)
  rw [e, Bool.cond_false] at h
  exact h

/-- **What `entryOk` checks.** -/
theorem entryOk_parts {n m : ℕ} {H : HCert} (h : entryOk T n m H = true) :
    tabsOk T n = true ∧ prodsOk T = true ∧ preOk T m H.sig.pre = true ∧
      preROk T m H.sig.ghosts H.sig.preR = true ∧ prePOk T m H.sig.ghosts H.sig.preP = true ∧
      preQOk T m H.sig.ghosts H.sig.prePR = true ∧ preQROk T H.sig.prePR = true ∧ T.nK = H.reads.length ∧
      keysGo T H.reads 0 0 = true := by
  simp only [entryOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht, hp⟩, hpre⟩, hr⟩, hpp⟩, hq⟩, hqr⟩, hk⟩, hkg⟩ := h
  exact ⟨ht, hp, hpre, hr, hpp, hq, hqr, beq_t hk, hkg⟩

/-- **What `tabsOk` checks.** -/
theorem tabsOk_parts {n : ℕ} (h : tabsOk T n = true) : B0 T ∧ n < 1048575 ∧ T.nW ≤ 1048575 := by
  simp only [tabsOk, Bool.and_eq_true] at h
  exact ⟨by simpa [B0, nmod] using beq_t h.1.1, blt_t h.1.2, ble_t h.2⟩

/-- **A walk reaching the body's end** from its start. -/
theorem walkOk_spec {g : G} {ss : List Stmt} {n : ℕ} {st0 : WS} {ends : List ℕ} (h : walkOk g ss n 0 st0 ends = true) :
    ∃ st, walk g ss n ends st0 = some (n, st) ∧ done g.T st = true := by
  unfold walkOk at h
  split at h
  · rename_i p st hw
    simp only [Bool.and_eq_true] at h
    rw [beq_t h.1] at hw
    exact ⟨st, hw, h.2⟩
  · cases h

/-- **What `preBody` checks.** -/
theorem preBody_parts {f : Fn} {H : HCert} {n : ℕ} (h : preBody T f H n = true) :
    f.params = (List.range f.params.length).map V.n ∧
      faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas = true ∧ H.arms = [] ∧ H.sig.term = [] ∧
      entryOk T n f.params.length H = true := by
  simp only [preBody, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hp, hfa⟩, ha⟩, ht⟩, he⟩ := h
  refine ⟨?_, hfa, ha, ht, he⟩
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 hp

/-- **What `okBody` checks.** -/
theorem okBody_parts {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) :
    items T I = true ∧ paramsN f.params 0 = true ∧ faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas = true ∧
      H.arms = [] ∧ H.sig.term = [] ∧ entryOk T n f.params.length H = true ∧
      ∃ st, walk (gOf T pows sigOf f H) (bodyC H.dups f.body) n ends
        (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) = some (n, st) ∧
        done T st = true := by
  simp only [okBody, okBodyW, preBody, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hit, ⟨⟨⟨⟨⟨hp, hfa⟩, ha⟩, ht⟩, he⟩, hw⟩⟩ := h
  exact ⟨hit, hp, hfa, ha, ht, he, walkOk_spec hw⟩

/-- **What `okLoop` checks.** -/
theorem okLoop_parts {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okLoop T pows sigOf f H n ends I = true) :
    items T I = true ∧ paramsN f.params 0 = true ∧ H.fas = [] ∧ H.dups = [] ∧ H.arms = [] ∧ H.sig.retM = [] ∧
      H.sig.postV = [] ∧ H.sig.retEq = [] ∧ H.sig.postQ = [] ∧ entryOk T n f.params.length H = true ∧
      (∃ ip ei endc, lpOf f H = some (ip, ei) ∧ endOf ei = some endc ∧ (loopShape f endc).isSome = true) ∧
      ∃ st, walk (gOf T pows sigOf f H) f.body n ends
        (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) = some (n, st) ∧
        done T st = true := by
  simp only [okLoop, okLoopW, preLoop, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hit, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfa⟩, hd⟩, ha⟩, hrm⟩, hpv⟩, hre⟩, hpq⟩, he⟩, hl⟩, hw⟩⟩ := h
  refine ⟨hit, hp, hfa, hd, ha, hrm, hpv, hre, hpq, he, ?_, walkOk_spec hw⟩
  split at hl
  · rename_i ip ei hlp
    split at hl
    · rename_i endc hend
      exact ⟨ip, ei, endc, hlp, hend, loopShapeR_eq f endc ▸ hl⟩
    · cases hl
  · cases hl

/-- **`HeapCSpec.params`** from `okBody`. -/
theorem okBody_params {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) : f.params = (List.range f.params.length).map V.n := by
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 (okBody_parts h).2.1

/-- **`HeapCSpec.params`** from `okLoop`. -/
theorem okLoop_params {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okLoop T pows sigOf f H n ends I = true) : f.params = (List.range f.params.length).map V.n := by
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 (okLoop_parts h).2.1

/-- **`HeapCSpec.loop`** from `okBody`: no termination fact, so not a loop helper. -/
theorem okBody_loop {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) (ei : CIdx) (ht : H.sig.term = [(.val 0, ei)]) :
    H.sig.retM = [] ∧ H.sig.postV = [] ∧ H.sig.retEq = [] ∧ H.sig.postQ = [] := by
  rw [(okBody_parts h).2.2.2.2.1] at ht
  cases ht

/-- **The walk of a body**: the fold of its positions, a state before each (`Local.foldL_spec`), then the exit's
step. -/
theorem walk_spec {g : G} {ss : List Stmt} {n : ℕ} {ends : List ℕ} {st0 : WS} {p : ℕ} {st : WS}
    (h : walk g ss n ends st0 = some (p, st)) :
    p = Local.sizeL ss ∧ ∃ F : ℕ → WS, F 0 = st0 ∧
      (∀ q s c, Local.AtL (root n) 0 ss q s c → step g (F q) q s c = some (F (q + 1))) ∧
      stepWith g n 0 (root n) noItem Cur.e (fun _ _ => true) (fun _ => []) (F p) = some st := by
  unfold walk walkFrom at h
  split at h
  · rename_i p' st1 hf
    obtain ⟨st', hx, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨hp, F, hF0, hF1, hFs⟩ := Local.foldL_spec ss hf
    simp only at hp hF1
    refine ⟨by omega, F, hF0, hFs, ?_⟩
    rw [hF1]; exact hx
  · cases h

end

end LeanVM.Guest.CoreMode.HLoc
