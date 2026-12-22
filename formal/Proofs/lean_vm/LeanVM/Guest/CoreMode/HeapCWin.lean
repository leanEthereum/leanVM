/-
  LeanVM.Guest.CoreMode.HeapCWin

  The heap check in windows, what a function's (`HeapCWinF`) builds on: blocks by the recursors, the pass over a
  concatenation, the context stated once.
-/

module

public import LeanVM.Guest.CoreMode.HeapC

/-!
# The heap check in windows

`heapOkC` is one kernel evaluation over the whole body; for a long body that evaluation runs past the build's
memory cap. The pass is linear: over `ss₁ ++ ss₂`, `ss₁` without a top-level `ret`, it is the pass over `ss₁` then
over `ss₂` from where it ended (`chkC_append`). `HeapCWinF` splits a function's body there, at stated states; the
context's tries are stated once (`cxOf_lit`, `withCx_cx`). Loop helpers take the lean items' check
(`HeapLocLoop`), never windows.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie PowTree natSeq)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-! ## Equality of states, for the kernel -/

/-- Two tries equal, by the recursor (the derived `DecidableEq` does not reduce in the kernel). -/
noncomputable def trieEq {α : Type} [DecidableEq α] (a : Trie α) : Trie α → Bool :=
  Trie.rec (motive := fun _ ↦ Trie α → Bool)
    (fun b ↦ Trie.casesOn (motive := fun _ ↦ Bool) b true fun _ _ _ ↦ false)
    (fun v _ _ il ir b ↦ Trie.casesOn (motive := fun _ ↦ Bool) b false fun v' l' r' ↦
      decide (v = v') && il l' && ir r') a

theorem trieEq_iff {α : Type} [DecidableEq α] : ∀ (a b : Trie α), trieEq a b = true ↔ a = b
  | .nil, .nil => by simp [trieEq]
  | .nil, .node _ _ _ => by simp [trieEq]
  | .node _ _ _, .nil => by simp [trieEq]
  | .node v l r, .node v' l' r' => by
    have hl := trieEq_iff l l'
    have hr := trieEq_iff r r'
    simp only [trieEq] at hl hr ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, hl, hr, Trie.node.injEq, and_assoc]

noncomputable section

instance trieDecEq {α : Type} [DecidableEq α] : DecidableEq (Trie α) := fun a b ↦
  decidable_of_iff _ (trieEq_iff a b)

deriving instance DecidableEq for PRun
deriving instance DecidableEq for CdA
deriving instance DecidableEq for CdE
deriving instance DecidableEq for CSt

end

/-- **The context `heapOkC` builds** for `f` and its certificate, on the path `root` (`heapOkC1`'s: empty, or an
arm's condition). -/
noncomputable def cxOf (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (root : List CCond := []) : CX :=
  ⟨pows, H.readT, trieFrom H.sig.pre 0 .nil, trieFrom H.calls 0 .nil, trieFrom H.rets 0 .nil,
    trieFrom H.res 0 .nil, keysT H.divs .nil, keysT H.hvs .nil, H.gargs, sigOf, H.sig, f.params, root,
    keysT H.eqs .nil, H.fas, H.ders, H.fac, H.far⟩

/-- `k (cxOf pows sigOf f H root)`, the context's tries evaluated first (as `heapOkC` does). -/
noncomputable def withCx {β : Type} (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (k : CX → β)
    (root : List CCond := []) : β :=
  H.readT.seq fun R ↦ (trieFrom H.sig.pre 0 .nil).seq fun P ↦ (trieFrom H.calls 0 .nil).seq fun C ↦
    (trieFrom H.rets 0 .nil).seq fun T ↦ (trieFrom H.res 0 .nil).seq fun RS ↦ (keysT H.divs .nil).seq fun DV ↦
      (keysT H.hvs .nil).seq fun HV ↦ (keysT H.eqs .nil).seq fun EQ ↦
        k ⟨pows, R, P, C, T, RS, DV, HV, H.gargs, sigOf, H.sig, f.params, root, EQ, H.fas, H.ders, H.fac, H.far⟩

theorem withCx_eq {β : Type} (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (k : CX → β)
    (root : List CCond) : withCx pows sigOf f H k root = k (cxOf pows sigOf f H root) := by
  simp only [withCx, Trie.seq_eq, cxOf]


/-! ## Blocks by the recursors -/

/-- A value below the words at cells' and the ghosts' numbers (`DB`). -/
def okV (v : V) : Bool := Nat.blt v.idx DB

/-- No value a block names is a ghost's. -/
def noGhostL (ss : List Stmt) : Bool := (Stmt.usesList ss ++ Stmt.tmpsList ss).all okV

/-- Every value below the ghosts', by the recursor. -/
noncomputable def allV (l : List V) : Bool := List.rec (motive := fun _ ↦ Bool) true (fun v _ r ↦ okV v && r) l

theorem allV_eq (l : List V) : allV l = l.all okV := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [allV] at ih ⊢; simp only [List.all_cons, ih]

/-- An atom's values below the ghosts'. -/
noncomputable def atomOkV (a : Atom) : Bool := allV (atomUses a ++ atomTmps a)

theorem atomOkV_eq (a : Atom) : atomOkV a = ((atomUses a).all okV && (atomTmps a).all okV) := by
  cases a <;> simp [atomOkV, allV_eq, atomUses, atomTmps, List.all_append, Bool.and_assoc]

/-- No ghost value in a statement, by the recursor. -/
noncomputable def ngS : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomOkV a) (fun c _ _ rz rn ↦ okV c && rz && rn)
    (fun x _ ra ↦ okV x && ra) (fun _ args rets ↦ allV args && allV rets) (fun c _ args ↦ okV c && allV args)
    (fun x _ args rets ↦ okV x && allV args && allV rets) (fun vs ↦ allV vs) true (fun _ _ a b ↦ a && b)
    true (fun _ _ a b ↦ a && b)

/-- No ghost value in a block, by the recursor. -/
noncomputable def ngL : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomOkV a) (fun c _ _ rz rn ↦ okV c && rz && rn)
    (fun x _ ra ↦ okV x && ra) (fun _ args rets ↦ allV args && allV rets) (fun c _ args ↦ okV c && allV args)
    (fun x _ args rets ↦ okV x && allV args && allV rets) (fun vs ↦ allV vs) true (fun _ _ a b ↦ a && b)
    true (fun _ _ a b ↦ a && b)

/-- No ghost value in arms, by the recursor. -/
noncomputable def ngA : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomOkV a) (fun c _ _ rz rn ↦ okV c && rz && rn)
    (fun x _ ra ↦ okV x && ra) (fun _ args rets ↦ allV args && allV rets) (fun c _ args ↦ okV c && allV args)
    (fun x _ args rets ↦ okV x && allV args && allV rets) (fun vs ↦ allV vs) true (fun _ _ a b ↦ a && b)
    true (fun _ _ a b ↦ a && b)

theorem ngL_eq (ss : List Stmt) : ngL ss = noGhostL ss := by
  have h := Stmt.rec_1 (motive_1 := fun s ↦ ngS s = ((Stmt.uses s).all okV && (Stmt.tmps s).all okV))
    (motive_2 := fun ss ↦ ngL ss = ((Stmt.usesList ss).all okV && (Stmt.tmpsList ss).all okV))
    (motive_3 := fun as ↦ ngA as = ((Stmt.usesArms as).all okV && (Stmt.tmpsArms as).all okV))
    (fun _ ↦ by simp [ngS, Stmt.uses, Stmt.tmps, atomOkV_eq])
    (fun _ _ _ hz hn ↦ by
      show (okV _ && ngL _ && ngL _) = _
      rw [hz, hn]; simp only [Stmt.uses, Stmt.tmps, List.all_cons, List.all_append]
      cases okV _ <;> cases (Stmt.usesList _).all okV <;> cases (Stmt.usesList _).all okV <;>
        cases (Stmt.tmpsList _).all okV <;> cases (Stmt.tmpsList _).all okV <;> rfl)
    (fun _ _ ha ↦ by
      show (okV _ && ngA _) = _
      rw [ha]; simp only [Stmt.uses, Stmt.tmps, List.all_cons, Bool.and_assoc])
    (fun _ _ _ ↦ by simp [ngS, Stmt.uses, Stmt.tmps, allV_eq, List.all_append])
    (fun _ _ _ ↦ by simp [ngS, Stmt.uses, Stmt.tmps, allV_eq])
    (fun _ _ _ _ ↦ by simp [ngS, Stmt.uses, Stmt.tmps, Bool.and_assoc, allV_eq, List.all_append])
    (fun _ ↦ by simp [ngS, Stmt.uses, Stmt.tmps, allV_eq])
    (by simp [ngL, Stmt.usesList, Stmt.tmpsList])
    (fun _ _ hs hl ↦ by
      show (ngS _ && ngL _) = _
      rw [hs, hl]; simp only [Stmt.usesList, Stmt.tmpsList, List.all_append]
      cases (Stmt.uses _).all okV <;> cases (Stmt.usesList _).all okV <;>
        cases (Stmt.tmps _).all okV <;> cases (Stmt.tmpsList _).all okV <;> rfl)
    (by simp [ngA, Stmt.usesArms, Stmt.tmpsArms])
    (fun _ _ hs hl ↦ by
      show (ngL _ && ngA _) = _
      rw [hs, hl]; simp only [Stmt.usesArms, Stmt.tmpsArms, List.all_append]
      cases (Stmt.usesList _).all okV <;> cases (Stmt.usesArms _).all okV <;>
        cases (Stmt.tmpsList _).all okV <;> cases (Stmt.tmpsArms _).all okV <;> rfl) ss
  rw [h, noGhostL, List.all_append]

theorem noGhostL_append (a b : List Stmt) : noGhostL (a ++ b) = (noGhostL a && noGhostL b) := by
  simp only [noGhostL, usesList_append, tmpsList_append, List.all_append]
  cases (Stmt.usesList a).all okV <;> cases (Stmt.usesList b).all okV <;>
    cases (Stmt.tmpsList a).all okV <;> cases (Stmt.tmpsList b).all okV <;> rfl

/-! ## The pass over a concatenation -/

/-- **The pass is linear**: over `ss₁ ++ ss₂`, `ss₁` without a top-level `ret`, the pass over `ss₁`, then
over `ss₂` from its end. -/
theorem chkC_append (X : CX) : ∀ (ss₁ ss₂ : List Stmt) (st : CSt), endsRet ss₁ = false →
    chkC X (ss₁ ++ ss₂) st = (chkC X ss₁ st).bind (chkC X ss₂)
  | [], _, _, _ => by simp [chkC]
  | s :: ss₁, ss₂, st, h => by
    have ih : ∀ st, chkC X (ss₁ ++ ss₂) st = (chkC X ss₁ st).bind (chkC X ss₂) := fun st ↦
      chkC_append X ss₁ ss₂ st (by cases s <;> simp_all [endsRet])
    cases s with
    | ret _ => simp [endsRet] at h
    | atom a =>
      simp only [List.cons_append, chkC]
      cases atomC X st a <;> simp [CSt.seq_eq, ih]
    | ite c z n =>
      simp only [List.cons_append, chkC]
      cases h1 : chkC (X.ext (czero c)) z (zeroEq st c) with
      | none => rfl
      | some s1 =>
        simp only
        split <;> simp [CSt.seq_eq, ih]
    | match_ x arms =>
      simp only [List.cons_append, chkC]
      cases chkArmsC X x 0 arms st <;> simp [CSt.seq_eq, ih]
    | call g args rets =>
      simp only [List.cons_append, chkC]
      cases callC X st g args rets <;> simp [CSt.seq_eq, ih]
    | callIf c g args =>
      simp only [List.cons_append, chkC]
      cases callIfC X st c g args <;> simp [CSt.seq_eq, ih]
    | dispatch x fs args rets =>
      simp only [List.cons_append, chkC]
      cases dispC X st x fs args rets <;> simp [CSt.seq_eq, ih]

/-! ## Windows -/

/-- The last cut point and state. -/
def lastW : List (ℕ × CSt) → ℕ × CSt → ℕ × CSt
  | [], p => p
  | p :: l, _ => lastW l p

/-! ## The context stated

Every window builds `cxOf`'s tries from the certificate (`withCx`), which for a large certificate costs more than
the window's pass. The tries can be stated once instead, as literals (`cxOf_lit`, each equation decided once),
after which a window reads them at no building cost (`withCx_cx`). -/

/-- The entry at a position of a list, by the recursors: what a stated context's tries hold, read from the
certificate's lists (a literal of the trie's shape, each entry a position of a list in the certificate). -/
noncomputable def nthO {α : Type} (l : List α) : ℕ → Option α :=
  List.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun a _ ih n ↦ Nat.rec (motive := fun _ ↦ Option α) (some a) (fun m _ ↦ ih m) n) l

/-- A list without its first `n` entries, by the recursors: where a long list's positions are read from
(`nthO`), so that no reading walks far. -/
noncomputable def dropO {α : Type} (l : List α) (n : ℕ) : List α :=
  Nat.rec (motive := fun _ ↦ List α → List α) (fun l ↦ l)
    (fun _ ih l ↦ ih (List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) l)) n l

/-- **The context with its tries stated.** -/
theorem cxOf_lit {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {root : List CCond}
    {R : Trie (List (ℕ × ℕ × Wit))} {P : Trie CCell} {C T : Trie (List Wit)} {RS : Trie CRes} {DV HV EQ : Trie Unit}
    (hR : H.readT = R) (hP : trieFrom H.sig.pre 0 .nil = P) (hC : trieFrom H.calls 0 .nil = C)
    (hT : trieFrom H.rets 0 .nil = T) (hRS : trieFrom H.res 0 .nil = RS) (hDV : keysT H.divs .nil = DV)
    (hHV : keysT H.hvs .nil = HV) (hEQ : keysT H.eqs .nil = EQ) :
    cxOf pows sigOf f H root =
      ⟨pows, R, P, C, T, RS, DV, HV, H.gargs, sigOf, H.sig, f.params, root, EQ, H.fas, H.ders, H.fac, H.far⟩ := by
  subst hR hP hC hT hRS hDV hHV hEQ; rfl

/-- `withCx` at a stated context. -/
theorem withCx_cx {β : Type} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {root : List CCond}
    {X0 : CX} (h : cxOf pows sigOf f H root = X0) (k : CX → β) : withCx pows sigOf f H k root = k X0 := by
  rw [withCx_eq, h]

end

end LeanVM.Guest.CoreMode
