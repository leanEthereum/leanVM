/-
  LeanVM.Guest.CoreMode.Fam.LoopIdx

  Every function's loop facts, checked once by the kernel and read by index, and the families' checks reading them.
-/

module

import LeanVM.Guest.Memory.GuestLoops.All
import LeanVM.KernelRfl
public import LeanVM.Guest.CoreMode.Fam.LoopFast
public import LeanVM.Guest.Memory.StaticCut
public import LeanVM.Guest.Memory.GuestLoops.Data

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

/-- **Function `j`'s loop end is `Data.loopsJ j`'s**, the function read at `j` by the recursors (`elemR`), as a kernel
check states it. -/
theorem endOfFn_at {j : ℕ} {fn : Fn} (hj : j < coreProgram.length) (h : elemR coreProgram j default = fn) :
    endOfFn fn = (Data.loopsJ j).2 := by
  rw [loopsJ_of (fn := fn) (by rw [← h, elemR_eq]; exact nth_eq_getElem? default hj)]; rfl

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

/-! ### The walks' kernel twins

`stmtR`, `blockR` and their vector forms wrap each statement's bound with `Option.map`, which the kernel unfolds
through its `match` at every statement. The twins below write the same steps with `Option.rec`; each is its readable
form by the kernel's `rfl` (`stmtRK_eq`, `blockRK_eq`, `stmtRVK_eq`, `blockRVK_eq`: the elaborator's stops at
`Option.map`'s match on a variable), and the checks the kernel evaluates
(`chkFnK`, `chkFnVK`, `stepSK`, `stepVK`) read them. -/

/-- `stmtR` on `Option.rec` (`stmtRK_eq`). -/
noncomputable def stmtRK (cert : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (ks : List (V × ℕ))
    (ps : List V) (self : FnId) :
    Stmt → Env × BEnv → Option (Acc × Option (Env × BEnv)) :=
  @Stmt.rec (fun _ => Env × BEnv → Option (Acc × Option (Env × BEnv))) (fun _ => Env × BEnv → Option Acc)
    (fun _ => Env × BEnv → Option Acc)
    (fun a ρ => Option.rec none (fun q => some (q.1, some q.2)) (atomB α ks ps ρ a))
    (fun _ _ _ hz hn ρ => Option.rec none (fun r => some (r, some ρ)) (Option.maxAccK (hz ρ) (hn ρ)))
    (fun _ _ ha ρ => Option.rec none (fun r => some (r, some ρ)) (ha ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteB cert wl α ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ)) (Option.addAcc (siteBC cert wl α ρ ps c g args) (phB wl α g)))
    (fun _ gs args _ ρ => Option.rec none (fun r => some (r, some ρ)) (maxB (fun g => siteB cert wl α ρ.1 ps g args) gs))
    (fun _ _ => some (Acc.zero, none))
    (fun _ => some Acc.zero)
    (fun _ _ hs hss ρ => consK Acc.addK (hs ρ) hss)
    (fun _ => some Acc.zero)
    (fun _ _ ha has ρ => Option.maxAccK (ha ρ) (has ρ))

/-- `blockR` on `Option.rec` (`blockRK_eq`). -/
noncomputable def blockRK (cert : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (ks : List (V × ℕ))
    (ps : List V) (self : FnId) :
    List Stmt → Env × BEnv → Option Acc :=
  @Stmt.rec_1 (fun _ => Env × BEnv → Option (Acc × Option (Env × BEnv))) (fun _ => Env × BEnv → Option Acc)
    (fun _ => Env × BEnv → Option Acc)
    (fun a ρ => Option.rec none (fun q => some (q.1, some q.2)) (atomB α ks ps ρ a))
    (fun _ _ _ hz hn ρ => Option.rec none (fun r => some (r, some ρ)) (Option.maxAccK (hz ρ) (hn ρ)))
    (fun _ _ ha ρ => Option.rec none (fun r => some (r, some ρ)) (ha ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteB cert wl α ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ)) (Option.addAcc (siteBC cert wl α ρ ps c g args) (phB wl α g)))
    (fun _ gs args _ ρ => Option.rec none (fun r => some (r, some ρ)) (maxB (fun g => siteB cert wl α ρ.1 ps g args) gs))
    (fun _ _ => some (Acc.zero, none))
    (fun _ => some Acc.zero)
    (fun _ _ hs hss ρ => consK Acc.addK (hs ρ) hss)
    (fun _ => some Acc.zero)
    (fun _ _ ha has ρ => Option.maxAccK (ha ρ) (has ρ))

/-- `stmtRV` on `Option.rec` (`stmtRVK_eq`). -/
noncomputable def stmtRVK (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    Stmt → Env × BEnv → Option (AccV × Option (Env × BEnv)) :=
  @Stmt.rec (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ _ _ hz hn ρ => Option.rec none (fun r => some (r, some ρ)) (Option.maxAccVK (hz ρ) (hn ρ)))
    (fun _ _ ha ρ => Option.rec none (fun r => some (r, some ρ)) (ha ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteBV cert ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ)) (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)))
    (fun _ gs args _ ρ => Option.rec none (fun r => some (r, some ρ)) (maxBV (fun g => siteBV cert ρ.1 ps g args) gs))
    (fun _ _ => some (AccV.zero, none))
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => consK AccV.addK (hs ρ) hss)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ))

/-- `blockRV` on `Option.rec` (`blockRVK_eq`). -/
noncomputable def blockRVK (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    List Stmt → Env × BEnv → Option AccV :=
  @Stmt.rec_1 (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ _ _ hz hn ρ => Option.rec none (fun r => some (r, some ρ)) (Option.maxAccVK (hz ρ) (hn ρ)))
    (fun _ _ ha ρ => Option.rec none (fun r => some (r, some ρ)) (ha ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteBV cert ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ)) (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)))
    (fun _ gs args _ ρ => Option.rec none (fun r => some (r, some ρ)) (maxBV (fun g => siteBV cert ρ.1 ps g args) gs))
    (fun _ _ => some (AccV.zero, none))
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => consK AccV.addK (hs ρ) hss)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ))

/-- `chkFn` reading `blockRK` (`chkFnK_eq`). -/
noncomputable def chkFnK (look : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (own : Cert) (w : ℕ)
    (fn : Fn) : Bool :=
  let stat (pre : List (ℕ × ℕ)) (b : Aff) (ks : List (V × ℕ)) (body : List Stmt) : Bool :=
    match blockRK look wl α ks fn.params fn.id body ([], []) with
    | some r => Aff.leB ⟨w + r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre)
    | none => false
  match own with
  | .none => true
  | .stat pre b ks => stat pre b ks fn.body || selSplit fn.body (stat pre b ks)
  | .loop endc pre b ks =>
      match loopShape fn endc with
      | some pre' => match blockRK look wl α ks fn.params fn.id pre' ([], []) with
        | some r => Aff.leB ⟨w + r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre) &&
            b.cs.all (·.1 ≠ 0) && pre.all (·.1 ≠ 0)
        | none => false
      | none => false

/-- `chkFnV` reading `blockRVK` (`chkFnVK_eq`). -/
noncomputable def chkFnVK (look : FnId → CertV) (own : CertV) (w : Vec) (fn : Fn) : Bool :=
  let stat (pre : List (ℕ × ℕ)) (b : AffV) (ks : List (V × ℕ)) (body : List Stmt) : Bool :=
    match blockRVK look ks fn.params fn.id body ([], []) with
    | some r => AffV.leB ⟨w.add r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre)
    | none => false
  match own with
  | .none => true
  | .stat pre b ks => stat pre b ks fn.body || selSplit fn.body (stat pre b ks)
  | .loop endc pre b ks =>
      match loopShape fn endc with
      | some pre' => match blockRVK look ks fn.params fn.id pre' ([], []) with
        | some r => AffV.leB ⟨w.add r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre) &&
            b.cs.all (·.1 ≠ 0) && pre.all (·.1 ≠ 0)
        | none => false
      | none => false

/-- `stepS` reading `stmtRK` (`stepSK_eq`). -/
noncomputable def stepSK (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) :
    Stmt → Env × BEnv → Option (Acc × Option (Env × BEnv)) :=
  (cert j).guard (stmtRK (lookS cert) (omLookS om j) α (cert j).ks fn.params fn.id)

/-- `stepV` reading `stmtRVK` (`stepVK_eq`). -/
noncomputable def stepVK (cert : ℕ → CertV) (j : ℕ) (fn : Fn) :
    Stmt → Env × BEnv → Option (AccV × Option (Env × BEnv)) :=
  (cert j).guard (stmtRVK (lookV cert) (cert j).ks fn.params fn.id)

/-- `termChk` with the loop facts `lf`, `entL` by the recursor. -/
noncomputable def termChkT (lf : Bool × Option (Option ℕ)) (fn : Fn) : Bool :=
  (!lf.1 || isLoop fn.id && lf.2.isSome) && entLK lf.1 (bif lf.1 then dropLast2 fn.body else fn.body) []

/-- A vector family's check of function `j` (`chkV`), its loop facts read from `Data.loopsJ`: a loop helper's end
compared with its certificate's, its body but its tail walked (`runBK`). -/
noncomputable def chkVT (cert : ℕ → CertV) (om : ℕ → Vec) (j : ℕ) (fn : Fn) : Bool :=
  match cert j with
  | .loop endc .. => (Data.loopsJ j).2 == some endc &&
      match runBK AccV.addK AccV.zero (stepVK cert j fn) (dropLast2 fn.body) ([], []) with
      | some r => (cert j).final (om j) r
      | none => false
  | _ => chkFnVK (lookV cert) (cert j) (om j) fn

/-- A scalar family's check of function `j` (`chkS`), its loop facts read from `Data.loopsJ`. -/
noncomputable def chkST (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) : Bool :=
  match cert j with
  | .loop endc .. => (Data.loopsJ j).2 == some endc &&
      match runBK Acc.addK Acc.zero (stepSK α cert om j fn) (dropLast2 fn.body) ([], []) with
      | some r => (cert j).final (om j) r
      | none => false
  | _ => chkFnK (lookS cert) (omLookS om j) α (cert j) (om j) fn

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

theorem stmtRK_eq (cert : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (ks : List (V × ℕ)) (ps : List V)
    (self : FnId) : stmtRK cert wl α ks ps self = stmtR cert wl α ks ps self := by
  kernel_rfl

theorem blockRK_eq (cert : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (ks : List (V × ℕ)) (ps : List V)
    (self : FnId) : blockRK cert wl α ks ps self = blockR cert wl α ks ps self := by
  kernel_rfl

theorem stmtRVK_eq (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    stmtRVK cert ks ps self = stmtRV cert ks ps self := by
  kernel_rfl

theorem blockRVK_eq (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId) :
    blockRVK cert ks ps self = blockRV cert ks ps self := by
  kernel_rfl

theorem chkFnK_eq (look : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (own : Cert) (w : ℕ) (fn : Fn) :
    chkFnK look wl α own w fn = chkFn look wl α own w fn := by
  kernel_rfl

theorem chkFnVK_eq (look : FnId → CertV) (own : CertV) (w : Vec) (fn : Fn) :
    chkFnVK look own w fn = chkFnV look own w fn := by
  kernel_rfl

theorem stepSK_eq (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) :
    stepSK α cert om j fn = stepS α cert om j fn := by
  kernel_rfl

theorem stepVK_eq (cert : ℕ → CertV) (j : ℕ) (fn : Fn) : stepVK cert j fn = stepV cert j fn := by
  kernel_rfl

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
      rw [runBK_eq, AccV.addK_eq, stepVK_eq] at hrun
      refine chkV_of_run (CertV.tail_of_at hj (by rw [hc, CertV.tailT, he]; exact beq_self_eq_true _)) ?_ hr
      rwa [hc, CertV.walk, loopBody_eq]
    · cases hr
  · rwa [chkFnVK_eq] at h

theorem chkS_of_T {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ} {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn)
    (h : chkST α cert om j fn = true) : chkS α cert om j fn = true := by
  unfold chkST at h
  split at h
  · rename_i endc pre b ks hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨he, hr⟩ := h
    split at hr
    · rename_i r hrun
      rw [runBK_eq, Acc.addK_eq, stepSK_eq] at hrun
      refine chkS_of_run (Cert.tail_of_at hj (by rw [hc, Cert.tailT, he]; exact beq_self_eq_true _)) ?_ hr
      rwa [hc, Cert.walk, loopBody_eq]
    · cases hr
  · rwa [chkFnK_eq] at h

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
