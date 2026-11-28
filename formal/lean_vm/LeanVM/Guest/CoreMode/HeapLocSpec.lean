/-
  LeanVM.Guest.CoreMode.HeapLocSpec

  The lean heap check's entry point `HLoc.okBody`, what it checks, and the parts of `HeapCSpec` it gives.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocItem
public import LeanVM.Guest.CoreMode.HeapCSpec

/-!
# `okBody` toward `HeapCSpec`

`okBody_parts`: what `HLoc.okBody` checks, one conjunct each (`items_mem`, `item_wit`, `item_def` split the item
check by kind). `okBody_params` and `okBody_loop` are `HeapCSpec`'s first two fields; its soundness field is the
walk's (`HeapLocRow.lean`, `HeapLocItem.lean`).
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
    witItem T x (x % 32) (fld x 5 1048576) (fld x 25 1048576) (fld x 105 18446744073709551616) = true := by
  simp only [item, natSeq_eq] at h
  have e : Nat.blt (Nat.mod x 32) 7 = true := Nat.ble_eq ▸ hk
  rw [e, Bool.cond_true] at h
  exact h

/-- Any other item passes `defItem`. -/
theorem item_def {x : ℕ} (h : item T x = true) (hk : 7 ≤ x % 32) :
    defItem T x (x % 32) (fld x 5 1048576) (fld x 25 1048576) (fld x 105 18446744073709551616) = true := by
  simp only [item, natSeq_eq] at h
  have e : Nat.blt (Nat.mod x 32) 7 = false := by
    cases e : Nat.blt (Nat.mod x 32) 7
    · rfl
    · exact absurd (blt_t e) (by simpa [nmod] using hk)
  rw [e, Bool.cond_false] at h
  exact h

/-- The walk's data of a body. -/
def gOf (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) : G :=
  ⟨T, pows, H.readT, H.res, H.sig.term, sigOf, H.sig, f.params.length, H.gargs⟩

/-- **What `okBody` checks.** -/
theorem okBody_parts {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) :
    paramsN f.params 0 = true ∧ tabsOk T n = true ∧ H.fas = [] ∧ H.dups = [] ∧ H.arms = [] ∧ H.sig.term = [] ∧ prodsOk T = true ∧
      preOk T f.params.length H.sig.pre = true ∧ preROk T f.params.length H.sig.ghosts H.sig.preR = true ∧
      items T I = true ∧ ∃ st, walk (gOf T pows sigOf f H) f.body n ends ⟨I, [], 0, H.sig.preR.length, 0, 0⟩ =
        some (n, st) ∧ done T st = true := by
  simp only [okBody, natSeq_eq, Bool.and_eq_true, List.isEmpty_iff, Exec.Trie.seq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfa⟩, hd⟩, ha⟩, ht⟩, htb⟩, hpr⟩, hpre⟩, hpreR⟩, hit⟩, hw⟩ := h
  refine ⟨hp, htb, hfa, hd, ha, ht, hpr, hpre, hpreR, hit, ?_⟩
  split at hw
  · rename_i p st hwk
    simp only [Bool.and_eq_true] at hw
    rw [← beq_t hw.1] at hwk ⊢
    exact ⟨st, hwk, hw.2⟩
  · cases hw

/-- **`HeapCSpec.params`** from `okBody`. -/
theorem okBody_params {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) : f.params = (List.range f.params.length).map V.n := by
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 (okBody_parts h).1

/-- **`HeapCSpec.loop`** from `okBody`: no termination fact, so not a loop helper. -/
theorem okBody_loop {pows : PowTree} {sigOf : String → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) (ei : CIdx) (ht : H.sig.term = [(.val 0, ei)]) :
    H.sig.retM = [] ∧ H.sig.postV = [] ∧ H.sig.retEq = [] ∧ H.sig.postQ = [] := by
  rw [(okBody_parts h).2.2.2.2.2.1] at ht
  cases ht

/-- **The walk of a body**: the fold of its positions, a state before each (`Local.foldL_spec`), then the items at
its end. -/
theorem walk_spec {g : G} {ss : List Stmt} {n : ℕ} {ends : List ℕ} {st0 : WS} {p : ℕ} {st : WS}
    (h : walk g ss n ends st0 = some (p, st)) :
    p = Local.sizeL ss ∧ ∃ (f : ℕ → WS) (I : List ℕ) (cn : Cn), f 0 = st0 ∧
      (∀ q s c, Local.AtL ⟨n, 1048575, 0⟩ 0 ss q s c → step g (f q) q s c = some (f (q + 1))) ∧
      run g n none ⟨n, 1048575, 0⟩ (f p).fr [] (f p).I ⟨(f p).nW, (f p).nR, (f p).nF, (f p).nE, 0⟩ = some (I, cn) ∧
      st = ⟨I, [], cn.nW, cn.nR, cn.nF, cn.nE⟩ := by
  unfold walk at h
  split at h
  · rename_i p' st1 hf
    split at h
    · rename_i I cn hr
      cases h
      obtain ⟨hp, f, hf0, hf1, hfs⟩ := Local.foldL_spec ss hf
      simp only at hp hf1
      refine ⟨by omega, f, I, cn, hf0, hfs, ?_, rfl⟩
      rw [hf1]; exact hr
    · cases h
  · cases h

end

end LeanVM.Guest.CoreMode.HLoc
