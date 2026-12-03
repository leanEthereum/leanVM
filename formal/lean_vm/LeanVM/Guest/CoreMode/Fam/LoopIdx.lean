/-
  LeanVM.Guest.CoreMode.Fam.LoopIdx

  Every function's loop facts, checked once by the kernel and read by index, and the families' checks reading them.
-/

module

public import LeanVM.Guest.Memory.GuestLoops.All

/-!
# The loop facts by index

The checks of several families read a function's loop flag (`Fn.loop`) and loop end (`endOfFn`), which the kernel
evaluates on its whole body, again in every check. `Data.loopsJ j` lists them by index (`Memory/GuestLoops`, written by
`scripts/count/gen.py`), checked once by the kernel (`Memory.loops_all`, by `loopFactsF`); `loopsJ_of`: they are
`loopFacts` of function `j`. The checks of the loops (`termChkT`), of the vector and scalar families (`chkVT`, `chkST`)
and of a certificate's tail (`CertV.tailT`, `Cert.tailT`) read them, and give the checks they replace (`termRange_of`,
`chkV_range`, `chkS_range`, `CertV.tail_of_at`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

public section

/-- **Function `j`'s loop facts are `Data.loopsJ j`.** -/
theorem loopsJ_of {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn) : Data.loopsJ j = loopFacts fn := by
  have h := Memory.loops_all.get (Nat.zero_le j) (by simpa using (List.getElem?_eq_some_iff.mp hj).1) hj
  simp only [loopFactsF_eq, beq_iff_eq] at h
  exact h.symm

theorem loop_of_at {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn) : fn.loop = (Data.loopsJ j).1 := by
  rw [loopsJ_of hj]; rfl

theorem bodyOf_at {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn) :
    bodyOf fn = bif (Data.loopsJ j).1 then dropLast2 fn.body else fn.body := by
  rw [← loop_of_at hj, bodyOf, loopBody_eq, Bool.cond_eq_ite]

end

/-! ## The families' checks, the loop facts read from `Data.loopsJ` -/

@[expose] public section

/-- `runB` on the recursors, for the kernel (`runBK_eq`): the equation compiler's `brecOn` and `match` cost more per
statement. -/
noncomputable def runBK {σ A : Type} (add : A → A → A) (zero : A) (step : Stmt → σ → Option (A × Option σ))
    (l : List Stmt) (ρ : σ) : Option A :=
  List.rec (motive := fun _ => σ → Option A) (fun _ => some zero)
    (fun s _ ih ρ => Option.rec none (fun q => Prod.casesOn q fun r o =>
      Option.rec (some r) (fun ρ' => Option.rec none (fun t => some (add r t)) (ih ρ')) o) (step s ρ)) l ρ

/-- `termChk` with the loop facts `lf`, `entL` by the recursor. -/
noncomputable def termChkT (lf : Bool × Option (Option ℕ)) (fn : Fn) : Bool :=
  (!lf.1 || isLoop fn.id && lf.2.isSome) && entLK lf.1 (bif lf.1 then dropLast2 fn.body else fn.body) []

/-- A vector family's check of function `j` (`chkV`), its loop facts read from `Data.loopsJ`: a loop helper's end
compared with its certificate's, its body but its tail walked (`runBK`). -/
noncomputable def chkVT (cert : ℕ → CertV) (om : ℕ → Vec) (j : ℕ) (fn : Fn) : Bool :=
  match cert j with
  | .loop endc .. => (Data.loopsJ j).2 == some endc &&
      match runBK AccV.addK AccV.zero (stepV cert j fn) (dropLast2 fn.body) ([], []) with
      | some r => (cert j).final (om j) r
      | none => false
  | _ => chkV cert om j fn

/-- A scalar family's check of function `j` (`chkS`), its loop facts read from `Data.loopsJ`. -/
noncomputable def chkST (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) : Bool :=
  match cert j with
  | .loop endc .. => (Data.loopsJ j).2 == some endc &&
      match runBK Acc.addK Acc.zero (stepS α cert om j fn) (dropLast2 fn.body) ([], []) with
      | some r => (cert j).final (om j) r
      | none => false
  | _ => chkS α cert om j fn

/-- A vector certificate's tail from the loop end `en`. -/
def _root_.LeanVM.Guest.Memory.CertV.tailT (en : Option (Option ℕ)) : CertV → Bool
  | .loop endc .. => en == some endc
  | _ => true

/-- A scalar certificate's tail from the loop end `en`. -/
def _root_.LeanVM.Guest.Memory.Cert.tailT (en : Option (Option ℕ)) : Cert → Bool
  | .loop endc .. => en == some endc
  | _ => true

end

public section

theorem runBK_eq {σ A : Type} (add : A → A → A) (zero : A) (step : Stmt → σ → Option (A × Option σ)) :
    ∀ (l : List Stmt) (ρ : σ), runBK add zero step l ρ = runB add zero step l ρ
  | [], _ => rfl
  | s :: ss, ρ => by
    show Option.rec (motive := fun _ => Option A) none (fun q => Prod.casesOn (motive := fun _ => Option A) q
      fun r o => Option.rec (motive := fun _ => Option A) (some r) (fun ρ' => Option.rec
        (motive := fun _ => Option A) none (fun t => some (add r t)) (runBK add zero step ss ρ')) o) (step s ρ) = _
    rw [runB]
    rcases step s ρ with _ | ⟨r, _ | ρ'⟩
    · rfl
    · rfl
    · show Option.rec (motive := fun _ => Option A) none (fun t => some (add r t)) (runBK add zero step ss ρ') =
        Option.map (add r) (runB add zero step ss ρ')
      rw [runBK_eq add zero step ss ρ']
      cases runB add zero step ss ρ' <;> rfl

theorem termChkT_eq (fn : Fn) : termChkT (loopFacts fn) fn = termChk fn := by
  simp only [termChkT, loopFacts, termChk, bodyOf, entLK_eq, loopBody_eq, Bool.cond_eq_ite]

/-- **`termChk` over a range**, from `termChkT` over the loop facts by index. -/
theorem termRange_of {a n : ℕ} (h : RangeOk (fun j fn => termChkT (Data.loopsJ j) fn) a n) :
    RangeOk (fun _ fn => termChk fn) a n :=
  h.mono fun _ _ hj hc => by rwa [loopsJ_of hj, termChkT_eq] at hc

/-- `termChk` of function `j` from its loop facts by index and its walk. -/
theorem termChk_at {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn)
    (h : (Data.loopsJ j).1 = true → isLoop fn.id = true ∧ (Data.loopsJ j).2.isSome = true)
    (he : entL fn.loop [] (bodyOf fn) = true) : termChk fn = true := by
  rw [loopsJ_of hj] at h
  exact termChk_of h he

theorem CertV.tail_of_at {j : ℕ} {fn : Fn} {c : CertV} (hj : coreProgram[j]? = some fn)
    (h : c.tailT (Data.loopsJ j).2 = true) : c.tail fn = true := by
  rw [loopsJ_of hj] at h
  cases c with
  | loop endc pre b ks => exact endOfFn_tail (by simpa [CertV.tailT, loopFacts] using h)
  | _ => rfl

theorem Cert.tail_of_at {j : ℕ} {fn : Fn} {c : Cert} (hj : coreProgram[j]? = some fn)
    (h : c.tailT (Data.loopsJ j).2 = true) : c.tail fn = true := by
  rw [loopsJ_of hj] at h
  cases c with
  | loop endc pre b ks => exact endOfFn_tail (by simpa [Cert.tailT, loopFacts] using h)
  | _ => rfl

theorem chkV_of_T {cert : ℕ → CertV} {om : ℕ → Vec} {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn)
    (h : chkVT cert om j fn = true) : chkV cert om j fn = true := by
  unfold chkVT at h
  split at h
  · rename_i endc pre b ks hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨he, hr⟩ := h
    split at hr
    · rename_i r hrun
      rw [runBK_eq, AccV.addK_eq] at hrun
      refine chkV_of_run (CertV.tail_of_at hj (by rw [hc, CertV.tailT, he]; exact beq_self_eq_true _)) ?_ hr
      rwa [hc, CertV.walk, loopBody_eq]
    · cases hr
  · exact h

theorem chkS_of_T {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ} {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn)
    (h : chkST α cert om j fn = true) : chkS α cert om j fn = true := by
  unfold chkST at h
  split at h
  · rename_i endc pre b ks hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨he, hr⟩ := h
    split at hr
    · rename_i r hrun
      rw [runBK_eq, Acc.addK_eq] at hrun
      refine chkS_of_run (Cert.tail_of_at hj (by rw [hc, Cert.tailT, he]; exact beq_self_eq_true _)) ?_ hr
      rwa [hc, Cert.walk, loopBody_eq]
    · cases hr
  · exact h

/-- **A vector family's ranges**, from `chkVT`. -/
theorem chkV_range {cert : ℕ → CertV} {om : ℕ → Vec} {a n : ℕ} (h : RangeOk (chkVT cert om) a n) :
    RangeOk (chkV cert om) a n :=
  h.mono fun _ _ hj hc => chkV_of_T hj hc

/-- **A scalar family's ranges**, from `chkST`. -/
theorem chkS_range {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ} {a n : ℕ} (h : RangeOk (chkST α cert om) a n) :
    RangeOk (chkS α cert om) a n :=
  h.mono fun _ _ hj hc => chkS_of_T hj hc

end

end LeanVM.Guest.Res
