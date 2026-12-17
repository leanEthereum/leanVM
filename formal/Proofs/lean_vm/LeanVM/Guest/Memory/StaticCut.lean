/-
  LeanVM.Guest.Memory.StaticCut

  A family's check of a guest function from its walk's result, the walk cut into ranges
  (`StaticRun`): the steps of either family (`chkS`, `chkV`), and a body at an arm for the kernel (`selLR`).
-/

module

public import LeanVM.Guest.Memory.StaticRun
public import LeanVM.Guest.Memory.Family

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core LeanVM.Guest

@[expose] public section

/-! ### A block at an arm, for the kernel -/

/-- `selS`, with `selLR`'s blocks. -/
noncomputable def selSR (x r : ℕ) : Stmt → List Stmt :=
  Stmt.rec (motive_1 := fun _ ↦ List Stmt) (motive_2 := fun _ ↦ List Stmt) (motive_3 := fun _ ↦ List (List Stmt))
    (fun a ↦ [.atom a]) (fun c _ _ rz rn ↦ [.ite c rz rn])
    (fun y _ ra ↦ bif selIs x y && Nat.blt r ra.length then ra.getD r [] else [.match_ y ra])
    (fun f args rets ↦ [.call f args rets]) (fun c f args ↦ [.callIf c f args])
    (fun y fs args rets ↦ bif selIs x y && Nat.blt r fs.length then [.call (fs.getD r 0) args rets]
      else [.dispatch y fs args rets])
    (fun vs ↦ [.ret vs]) [] (fun _ _ a b ↦ List.rec b (fun h _ t ↦ h :: t) a) [] (fun _ _ a b ↦ a :: b)

/-- **A block at arm `r`** (`selL`), its statements' blocks joined on the list recursor, for the kernel: `++` takes
several steps of its `brecOn` per statement (`selLR_eq`). -/
noncomputable def selLR (x r : ℕ) : List Stmt → List Stmt :=
  Stmt.rec_1 (motive_1 := fun _ ↦ List Stmt) (motive_2 := fun _ ↦ List Stmt) (motive_3 := fun _ ↦ List (List Stmt))
    (fun a ↦ [.atom a]) (fun c _ _ rz rn ↦ [.ite c rz rn])
    (fun y _ ra ↦ bif selIs x y && Nat.blt r ra.length then ra.getD r [] else [.match_ y ra])
    (fun f args rets ↦ [.call f args rets]) (fun c f args ↦ [.callIf c f args])
    (fun y fs args rets ↦ bif selIs x y && Nat.blt r fs.length then [.call (fs.getD r 0) args rets]
      else [.dispatch y fs args rets])
    (fun vs ↦ [.ret vs]) [] (fun _ _ a b ↦ List.rec b (fun h _ t ↦ h :: t) a) [] (fun _ _ a b ↦ a :: b)

/-- `selA`, with `selLR`'s blocks. -/
noncomputable def selAR (x r : ℕ) : List (List Stmt) → List (List Stmt) :=
  Stmt.rec_2 (motive_1 := fun _ ↦ List Stmt) (motive_2 := fun _ ↦ List Stmt) (motive_3 := fun _ ↦ List (List Stmt))
    (fun a ↦ [.atom a]) (fun c _ _ rz rn ↦ [.ite c rz rn])
    (fun y _ ra ↦ bif selIs x y && Nat.blt r ra.length then ra.getD r [] else [.match_ y ra])
    (fun f args rets ↦ [.call f args rets]) (fun c f args ↦ [.callIf c f args])
    (fun y fs args rets ↦ bif selIs x y && Nat.blt r fs.length then [.call (fs.getD r 0) args rets]
      else [.dispatch y fs args rets])
    (fun vs ↦ [.ret vs]) [] (fun _ _ a b ↦ List.rec b (fun h _ t ↦ h :: t) a) [] (fun _ _ a b ↦ a :: b)

theorem selLR_eq (x r : ℕ) (l : List Stmt) : selLR x r l = selL x r l :=
  Stmt.rec_1 (motive_1 := fun s ↦ selSR x r s = selS x r s) (motive_2 := fun l ↦ selLR x r l = selL x r l)
    (motive_3 := fun as ↦ selAR x r as = selA x r as)
    (fun _ ↦ rfl)
    (fun c z n hz hn ↦ by
      show [Stmt.ite c (selLR x r z) (selLR x r n)] = [Stmt.ite c (selL x r z) (selL x r n)]
      rw [hz, hn])
    (fun y arms ha ↦ by
      show (bif selIs x y && Nat.blt r (selAR x r arms).length then (selAR x r arms).getD r []
        else [.match_ y (selAR x r arms)]) = (bif selIs x y && Nat.blt r (selA x r arms).length
          then (selA x r arms).getD r [] else [.match_ y (selA x r arms)])
      rw [ha])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl) rfl
    (fun s ss hs hss ↦ by
      show (List.rec (selLR x r ss) (fun h _ t ↦ h :: t) (selSR x r s) : List Stmt) = selS x r s ++ selL x r ss
      rw [hs, hss]
      induction selS x r s with
      | nil => rfl
      | cons h t ih => exact congrArg (h :: ·) ih)
    rfl
    (fun a as ha has ↦ by
      show selLR x r a :: selAR x r as = selL x r a :: selA x r as
      rw [ha, has])
    l

/-- The step of function `j`'s check in a scalar family (`chkS`). -/
noncomputable def stepS (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) :
    Stmt → Env × BEnv → Option (Acc × Option (Env × BEnv)) :=
  (cert j).guard (stmtR (lookS cert) (omLookS om j) α (cert j).ks fn.params fn.id)

/-- The step of function `j`'s check in a vector family (`chkV`). -/
noncomputable def stepV (cert : ℕ → CertV) (j : ℕ) (fn : Fn) :
    Stmt → Env × BEnv → Option (AccV × Option (Env × BEnv)) :=
  (cert j).guard (stmtRV (lookV cert) (cert j).ks fn.params fn.id)

theorem chkS_of_run {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ} {j : ℕ} {fn : Fn} {r : Acc}
    (ht : (cert j).tail fn = true)
    (hb : runB Acc.add Acc.zero (stepS α cert om j fn) ((cert j).walk fn) ([], []) = some r)
    (hc : (cert j).final (om j) r = true) : chkS α cert om j fn = true :=
  chkFn_of_run ht hb hc

theorem chkV_of_run {cert : ℕ → CertV} {om : ℕ → Vec} {j : ℕ} {fn : Fn} {r : AccV}
    (ht : (cert j).tail fn = true)
    (hb : runB AccV.add AccV.zero (stepV cert j fn) ((cert j).walk fn) ([], []) = some r)
    (hc : (cert j).final (om j) r = true) : chkV cert om j fn = true :=
  chkFnV_of_run ht hb hc

/-- **A function's scalar check split at its first top-level selector** (`selSplit`): each arm's walk, its result
passing the certificate's final check. -/
theorem chkS_of_split {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ} {j : ℕ} {fn : Fn} {x n : ℕ}
    {pre : List (ℕ × ℕ)} {b : Aff} {ks : List (V × ℕ)} (hj : cert j = .stat pre b ks)
    (hs : topSel fn.body = some (x, n))
    (hc : (Nat.blt 0 n && Nat.blt n 4611686018427387904 && armLeL x n fn.body) = true)
    (harms : ∀ r < n, ∃ acc, runB Acc.add Acc.zero (stepS α cert om j fn) (selL x r fn.body) ([], []) = some acc ∧
      (cert j).final (om j) acc = true) : chkS α cert om j fn = true := by
  unfold chkS chkFn
  rw [hj]
  dsimp only
  rw [Bool.or_eq_true]; right
  unfold selSplit
  rw [hs]
  dsimp only
  rw [hc, Bool.true_and, List.all_eq_true]
  intro r hr
  obtain ⟨acc, hrun, hfin⟩ := harms r (List.mem_range.mp hr)
  simp only [stepS, hj, Cert.guard, Cert.ks] at hrun
  rw [hj] at hfin
  unfold statB
  rw [blockR_run, hrun]
  exact hfin

/-- **A function's vector check split at its first top-level selector** (`selSplit`). -/
theorem chkV_of_split {cert : ℕ → CertV} {om : ℕ → Vec} {j : ℕ} {fn : Fn} {x n : ℕ}
    {pre : List (ℕ × ℕ)} {b : AffV} {ks : List (V × ℕ)} (hj : cert j = .stat pre b ks)
    (hs : topSel fn.body = some (x, n))
    (hc : (Nat.blt 0 n && Nat.blt n 4611686018427387904 && armLeL x n fn.body) = true)
    (harms : ∀ r < n, ∃ acc, runB AccV.add AccV.zero (stepV cert j fn) (selL x r fn.body) ([], []) = some acc ∧
      (cert j).final (om j) acc = true) : chkV cert om j fn = true := by
  unfold chkV chkFnV
  rw [hj]
  dsimp only
  rw [Bool.or_eq_true]; right
  unfold selSplit
  rw [hs]
  dsimp only
  rw [hc, Bool.true_and, List.all_eq_true]
  intro r hr
  obtain ⟨acc, hrun, hfin⟩ := harms r (List.mem_range.mp hr)
  simp only [stepV, hj, CertV.guard, CertV.ks] at hrun
  rw [hj] at hfin
  unfold statBV
  rw [blockRV_run, hrun]
  exact hfin

end
end LeanVM.Guest.Memory
