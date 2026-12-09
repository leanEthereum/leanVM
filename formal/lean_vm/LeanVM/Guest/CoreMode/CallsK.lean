/-
  LeanVM.Guest.CoreMode.CallsK

  The calls' checks (`callsB`, `callsBL`) with the body's constants and the residuals' bounds as tries, for the kernel.
-/

module

public import LeanVM.Guest.CoreMode.ResTab
public import LeanVM.Guest.CoreMode.CoreLoopC
import LeanVM.Guest.CoreMode.CoreFacts
import LeanVM.Guest.TrieFacts
public import LeanVM.Guest.CoreMode.HeapCSound

/-!
# The calls' checks, by tries

`callsB` and `callsBL` ask, at each call, that each run bound of the callee's preconditions have an exponent
(`idxPowC`, `idxPowG`): an argument a top-level constant sets (`constOf`, a scan of the body) or one a residual bounds
(`resArg`, a scan of the residuals). `callsBK` and `callsBLK` build the body's constants (`constT`) and each value's
least residual bound (`resBGo`) as tries once, and read them at each call (`idxPowK`, `resArgK`); they give the checks
(`callsB_of_K`, `callsBL_of_K`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-! ## A pass's check at its views -/

/-- `sigOfL` at the views of kind `κ` (`HSig.view`): the views of `sigOfL`. -/
theorem sigOfL_view (κ : Bool) (id : FnId) (G : HSig) (l : List (FnId × HSig)) :
    sigOfL id (G.view κ) (l.map fun p ↦ (p.1, p.2.view κ)) = sigK κ (sigOfL id G l) := by
  funext f
  show (Bool.rec (sigLookup (l.map fun p ↦ (p.1, p.2.view κ)) f) (G.view κ) (Nat.beq f id) : HSig) =
    (Bool.rec (sigLookup l f) G (Nat.beq f id) : HSig).view κ
  cases Nat.beq f id
  · show sigLookup (l.map fun p ↦ (p.1, p.2.view κ)) f = (sigLookup l f).view κ
    induction l with
    | nil => cases κ <;> rfl
    | cons p l ih =>
      show (Bool.rec (sigLookup _ f) (p.2.view κ) (Nat.beq p.1 f) : HSig) =
        (Bool.rec (sigLookup l f) p.2 (Nat.beq p.1 f) : HSig).view κ
      cases Nat.beq p.1 f
      · exact ih
      · rfl
  · rfl

/-- **A pass's check, decided at its views** (a function's windows over `sigOfL` at the views of kind `κ`, its
callees' copies `l` and its certificate's view `H.atK κ`): the pass's `HeapCSpec`. -/
theorem heapOkC_specK {pows : Exec.PowTree} {κ : Bool} {f : Fn} {H : HCert} {l : List (FnId × HSig)}
    (hok : heapOkC pows (sigOfL f.id (H.atK κ).sig (l.map fun p ↦ (p.1, p.2.view κ))) f (H.atK κ) = true) :
    HeapCSpec pows (sigK κ (sigOfL f.id H.sig l)) f (H.atK κ) := by
  have h : (H.atK κ).sig = H.sig.view κ := by cases κ <;> rfl
  rw [h, sigOfL_view] at hok
  exact heapOkC_spec hok

/-! ## The tries -/

/-- A residual `e(k) < n`: its value number and bound. -/
def ltKey : CRes → Option (ℕ × ℕ)
  | .lt (.val k) (.num n) => some (k, n)
  | _ => none

/-- Each value's least bound among the residuals (`ltKey`), keys below the tries' depth, over `t`. -/
noncomputable def resBGo : List CRes → Trie ℕ → Trie ℕ
  | [], t => t
  | r :: rs, t => match ltKey r with
    | some (k, n) => bif Nat.blt (k + 1) (2 ^ Exec.indexDepth) then
        (match getF t k with
          | some m => bif Nat.blt n m then setF n Exec.indexDepth t k else t
          | none => setF n Exec.indexDepth t k).seq fun t ↦ resBGo rs t
      else resBGo rs t
    | none => resBGo rs t

theorem ltKey_eq {r : CRes} {k n : ℕ} (h : ltKey r = some (k, n)) : r = .lt (.val k) (.num n) := by
  unfold ltKey at h
  split at h
  · cases h; rfl
  · cases h

theorem getF_setF_of {β : Type} {t : Trie β} {i x : ℕ} {c : β} (hi : i + 1 < 2 ^ Exec.indexDepth) :
    getF (setF c Exec.indexDepth t i) x = if x = i then some c else getF t x := by
  rw [Check.getF_eq, Check.setF_eq, Check.get_set_eq c _ t i x hi, ← Check.getF_eq]

theorem resBGo_spec {k n : ℕ} : ∀ (rs : List CRes) (t : Trie ℕ), getF (resBGo rs t) k = some n →
    getF t k = some n ∨ CRes.lt (.val k) (.num n) ∈ rs
  | [], _, h => .inl h
  | r :: rs, t, h => by
    unfold resBGo at h
    cases hr : ltKey r with
    | none =>
      rw [hr] at h
      exact (resBGo_spec rs t h).imp_right (List.mem_cons_of_mem _)
    | some p =>
      obtain ⟨i, c⟩ := p
      rw [hr] at h
      simp only at h
      have hre := ltKey_eq hr
      cases hb : Nat.blt (i + 1) (2 ^ Exec.indexDepth)
      · rw [hb, Bool.cond_false] at h
        exact (resBGo_spec rs t h).imp_right (List.mem_cons_of_mem _)
      · rw [hb, Bool.cond_true, Exec.Trie.seq_eq] at h
        have hi : i + 1 < 2 ^ Exec.indexDepth := Nat.blt_eq.mp hb
        rcases resBGo_spec rs _ h with h | h
        · by_cases hx : k = i
          · subst hx
            cases ht : getF t k with
            | none =>
              rw [ht, getF_setF_of hi] at h
              simp only [↓reduceIte, Option.some.injEq] at h
              subst h
              exact .inr (hre ▸ List.mem_cons_self)
            | some m =>
              rw [ht] at h
              simp only at h
              cases hnm : Nat.blt c m
              · rw [hnm, Bool.cond_false, ht] at h
                exact .inl h
              · rw [hnm, Bool.cond_true, getF_setF_of hi] at h
                simp only [↓reduceIte, Option.some.injEq] at h
                subst h
                exact .inr (hre ▸ List.mem_cons_self)
          · have hg : getF (match getF t i with
                | some m => bif Nat.blt c m then setF c Exec.indexDepth t i else t
                | none => setF c Exec.indexDepth t i) k = getF t k := by
              split
              · cases Nat.blt c _
                · rfl
                · rw [Bool.cond_true, getF_setF_of hi]; simp [hx]
              · rw [getF_setF_of hi]; simp [hx]
            exact .inl (hg ▸ h)
        · exact .inr (List.mem_cons_of_mem _ h)

/-- The residuals' least bounds, by value number. -/
noncomputable def resBT (res : List CRes) : Trie ℕ := resBGo res .nil

theorem mem_of_resBT {res : List CRes} {k n : ℕ} (h : getF (resBT res) k = some n) :
    CRes.lt (.val k) (.num n) ∈ res := by
  rcases resBGo_spec res .nil h with h | h
  · cases h
  · exact h

theorem constOf_of_res : ∀ {body : List Stmt} {n : ℕ} {w : E},
    Res.constOf (Res.topAtoms body) (V.n n) = some w → constOf body n = some w
  | [], _, _, h => by simp [Res.topAtoms, Res.constOf] at h
  | s :: ss, n, w, h => by
    cases s with
    | atom a =>
      simp only [Res.topAtoms, Res.constOf, List.findSome?_cons] at h
      cases a with
      | const d c =>
        by_cases hd : d = V.n n
        · subst hd
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          simp [constOf, vnum]
        · simp only [hd, ↓reduceIte] at h
          have ih := constOf_of_res (body := ss) h
          unfold constOf
          cases hv : vnum d with
          | none => exact ih
          | some n' =>
            have hn : n' ≠ n := fun e ↦ hd (by rw [← e]; exact vnum_eq hv)
            have hb' : Nat.beq n' n = false := by
              cases h' : Nat.beq n' n
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true h') hn
            simp only [hb', Bool.cond_false]
            exact ih
      | _ => exact constOf_of_res (body := ss) h
    | ret vs => simp [Res.topAtoms, Memory.noRetR, Res.constOf] at h
    | _ =>
      unfold Res.topAtoms at h
      split at h
      · exact constOf_of_res (body := ss) h
      · simp [Res.constOf] at h

theorem constOf_of_T {body : List Stmt} {n : ℕ} {w : E} (hn : n + 1 < 2 ^ Exec.indexDepth)
    (h : getF (constT body) n = some w) : constOf body n = some w :=
  constOf_of_res (constOf_first (firstGo_nil hn h))

/-! ## The bounds -/

/-- The top-level constant of value number `n`, read in `C` (`constT`). -/
noncomputable def constK (C : Trie E) (n : ℕ) : Option E :=
  bif Nat.blt (n + 1) (2 ^ Exec.indexDepth) then getF C n else none

theorem constOf_of_K {body : List Stmt} {n : ℕ} {w : E} (h : constK (constT body) n = some w) :
    constOf body n = some w := by
  unfold constK at h
  cases hb : Nat.blt (n + 1) (2 ^ Exec.indexDepth)
  · rw [hb] at h; cases h
  · rw [hb, Bool.cond_true] at h
    exact constOf_of_T (Nat.blt_eq.mp hb) h

/-- `idxPow`, the body's constants read in `C` (`constT`). -/
noncomputable def idxPowK (pows : Exec.PowTree) (C : Trie E) (args : List V) : CIdx → Bool
  | .num n => decide (n < 2 ^ 62)
  | .val b => match args[b]? with
    | some v => match vnum v with
      | some n => match constK C n with
        | some c => match powOf pows c with
          | some e => decide (e < 2 ^ 62)
          | none => false
        | none => false
      | none => false
    | none => false
  | .mono c => match c.bases with
    | [(b, 1)] => match args[b]? with
      | some v => match vnum v with
        | some n => match constK C n with
          | some w => match powOf pows w with
            | some e => decide (e + c.off < 2 ^ 62)
            | none => false
          | none => false
        | none => false
      | none => false
    | _ => false

theorem idxPow_of_K {pows : Exec.PowTree} {body : List Stmt} {args : List V} {i : CIdx}
    (h : idxPowK pows (constT body) args i = true) : idxPow pows body args i = true := by
  cases i with
  | num n => exact h
  | val b =>
    simp only [idxPowK] at h
    simp only [idxPow]
    cases hv : args[b]? with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h ⊢
      unfold constPow
      cases hn : vnum v with
      | none => simp [hn] at h
      | some n =>
        simp only [hn] at h ⊢
        cases hc : constK (constT body) n with
        | none => simp [hc] at h
        | some c =>
          simp only [hc] at h
          rw [constOf_of_K hc]
          exact h
  | mono c =>
    simp only [idxPowK] at h
    simp only [idxPow]
    split at h
    · rename_i b hcb
      simp only [hcb]
      cases hv : args[b]? with
      | none => simp [hv] at h
      | some v =>
        simp only [hv] at h ⊢
        cases hn : vnum v with
        | none => simp [hn] at h
        | some n =>
          simp only [hn] at h ⊢
          cases hw : constK (constT body) n with
          | none => simp [hw] at h
          | some w =>
            simp only [hw] at h
            rw [constOf_of_K hw]
            exact h
    · cases h

/-- `resArg`, the residuals' least bounds read in `R` (`resBT`). -/
noncomputable def resArgK (R : Trie ℕ) (args : List V) : CIdx → Bool
  | .val b => match args[b]? with
    | some v => match vnum v with
      | some k => match getF R k with
        | some n => decide (n < capE)
        | none => false
      | none => false
    | none => false
  | .mono c => match c.bases with
    | [(b, 1)] => match args[b]? with
      | some v => match vnum v with
        | some k => match getF R k with
          | some n => decide (n + c.off < capE)
          | none => false
        | none => false
      | none => false
    | _ => false
  | .num _ => false

theorem resArg_of_K {res : List CRes} {args : List V} {i : CIdx} (h : resArgK (resBT res) args i = true) :
    resArg res args i = true := by
  cases i with
  | num n => cases h
  | val b =>
    simp only [resArgK] at h
    simp only [resArg]
    cases hv : args[b]? with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h ⊢
      cases hk : vnum v with
      | none => simp [hk] at h
      | some k =>
        simp only [hk] at h ⊢
        cases hn : getF (resBT res) k with
        | none => simp [hn] at h
        | some n =>
          simp only [hn] at h
          exact List.any_eq_true.mpr ⟨_, mem_of_resBT hn, by simpa using h⟩
  | mono c =>
    simp only [resArgK] at h
    simp only [resArg]
    split at h
    · rename_i b hcb
      simp only [hcb]
      cases hv : args[b]? with
      | none => simp [hv] at h
      | some v =>
        simp only [hv] at h ⊢
        cases hk : vnum v with
        | none => simp [hk] at h
        | some k =>
          simp only [hk] at h ⊢
          cases hn : getF (resBT res) k with
          | none => simp [hn] at h
          | some n =>
            simp only [hn] at h
            exact List.any_eq_true.mpr ⟨_, mem_of_resBT hn, by simpa using h⟩
    · cases h

/-- `idxPowC`, by the tries. -/
noncomputable def idxPowCK (Cf : CFun) (C : Trie E) (R : Trie ℕ) (args : List V) (i : CIdx) : Bool :=
  idxPowK Cf.pows C args i || expArg Cf.xc Cf.fn.params.length args i || resArgK R args i

/-- `idxPowG`, by the tries. -/
noncomputable def idxPowGK (Cf : CFun) (C : Trie E) (R : Trie ℕ) (f : FnId) (args : List V) (i : CIdx) : Bool :=
  idxPowCK Cf C R args i || ghostArg Cf f args i

theorem idxPowC_of_K {Cf : CFun} {args : List V} {i : CIdx}
    (h : idxPowCK Cf (constT Cf.fn.body) (resBT Cf.H.res) args i = true) : idxPowC Cf args i = true := by
  simp only [idxPowCK, Bool.or_eq_true] at h
  simp only [idxPowC, Bool.or_eq_true]
  rcases h with (h | h) | h
  · exact .inl (.inl (idxPow_of_K h))
  · exact .inl (.inr h)
  · exact .inr (resArg_of_K h)

theorem idxPowG_of_K {Cf : CFun} {f : FnId} {args : List V} {i : CIdx}
    (h : idxPowGK Cf (constT Cf.fn.body) (resBT Cf.H.res) f args i = true) : idxPowG Cf f args i = true := by
  simp only [idxPowGK, Bool.or_eq_true] at h
  simp only [idxPowG, Bool.or_eq_true]
  exact h.imp_left idxPowC_of_K

/-! ## The calls -/

/-- `callChk`, by the tries. -/
noncomputable def callChkK (Cf : CFun) (C : Trie E) (R : Trie ℕ) (g : FnId) (args : List V) : Bool :=
  !(g == Cf.fn.id) && ((Cf.hcs.lookup g).isSome || (Cf.sigOf g).retM.isEmpty && (Cf.sigOf g).postV.isEmpty &&
    (Cf.sigOf g).retEq.isEmpty) && ((Cf.hcs.lookup g).isNone || Nat.beq (Cf.sigOf g).ghosts 0) &&
    ((Cf.sigOf g).preR.all fun q ↦ idxPowCK Cf C R args q.lo && idxPowCK Cf C R args q.hi) &&
    (Cf.sigOf g).prePR.all fun p ↦ idxPowCK Cf C R args p.1.lo && idxPowCK Cf C R args p.1.hi

/-- `callChkM`, by the tries. -/
noncomputable def callChkMK (Cf : CFun) (C : Trie E) (R : Trie ℕ) (g : FnId) (args : List V) : Bool :=
  !(g == Cf.fn.id) && ((Cf.hcs.lookup g).isSome || (Cf.sigOf g).postV.isEmpty &&
    (Cf.sigOf g).retEq.isEmpty) && ((Cf.hcs.lookup g).isNone || Nat.beq (Cf.sigOf g).ghosts 0) &&
    ((Cf.sigOf g).preR.all fun q ↦ idxPowGK Cf C R g args q.lo && idxPowGK Cf C R g args q.hi) &&
    (Cf.sigOf g).prePR.all fun p ↦ idxPowGK Cf C R g args p.1.lo && idxPowGK Cf C R g args p.1.hi

theorem all_imp {α : Type} {p q : α → Bool} (hpq : ∀ a, p a = true → q a = true) {l : List α}
    (h : l.all p = true) : l.all q = true :=
  List.all_eq_true.mpr fun a ha ↦ hpq a (List.all_eq_true.mp h a ha)

theorem callChk_of_K {Cf : CFun} {g : FnId} {args : List V}
    (h : callChkK Cf (constT Cf.fn.body) (resBT Cf.H.res) g args = true) : callChk Cf g args = true := by
  simp only [callChkK, Bool.and_eq_true] at h
  simp only [callChk, Bool.and_eq_true]
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, all_imp (fun q hq ↦ ?_) h2⟩, all_imp (fun p hp ↦ ?_) h3⟩
  · simp only [Bool.and_eq_true] at hq ⊢
    exact ⟨idxPowC_of_K hq.1, idxPowC_of_K hq.2⟩
  · simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨idxPowC_of_K hp.1, idxPowC_of_K hp.2⟩

theorem callChkM_of_K {Cf : CFun} {g : FnId} {args : List V}
    (h : callChkMK Cf (constT Cf.fn.body) (resBT Cf.H.res) g args = true) : callChkM Cf g args = true := by
  simp only [callChkMK, Bool.and_eq_true] at h
  simp only [callChkM, Bool.and_eq_true]
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, all_imp (fun q hq ↦ ?_) h2⟩, all_imp (fun p hp ↦ ?_) h3⟩
  · simp only [Bool.and_eq_true] at hq ⊢
    exact ⟨idxPowG_of_K hq.1, idxPowG_of_K hq.2⟩
  · simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨idxPowG_of_K hp.1, idxPowG_of_K hp.2⟩

/-- **`callsB` by the tries**, built once (`callsB_of_K`). -/
noncomputable def callsBK (Cf : CFun) : Bool :=
  (constT Cf.fn.body).seq fun C ↦ (resBT Cf.H.res).seq fun R ↦ stmtsAll (fun s ↦ match s with
    | .call g args _ => callChkMK Cf C R g args
    | .callIf _ g args => callChkMK Cf C R g args
    | .dispatch _ fs args rets => fs.all (callChkMK Cf C R · args) &&
        Cf.dsp.all fun p ↦ (Cf.X.siteAt p.1 args rets).isNone || p.2 == fs
    | _ => true) Cf.fn.body

/-- **`callsBL` by the tries**, built once (`callsBL_of_K`). -/
noncomputable def callsBLK (Cf : CFun) : Bool :=
  (constT Cf.fn.body).seq fun C ↦ (resBT Cf.H.res).seq fun R ↦ stmtsAll (fun s ↦ match s with
    | .call g args _ => callChkK Cf C R g args
    | .callIf _ g args => g == Cf.fn.id || callChkK Cf C R g args
    | .dispatch _ fs args rets => fs.all (callChkK Cf C R · args) &&
        Cf.dsp.all fun p ↦ (Cf.X.siteAt p.1 args rets).isNone || p.2 == fs
    | _ => true) Cf.fn.body

theorem callsB_of_K {Cf : CFun} (h : callsBK Cf = true) : callsB Cf = true := by
  rw [callsBK, Exec.Trie.seq_eq, Exec.Trie.seq_eq, stmtsAll_eq] at h
  rw [callsB, stmtsAll_eq]
  refine all_imp (fun s hs ↦ ?_) h
  cases s with
  | call g args rets => exact callChkM_of_K hs
  | callIf c g args => exact callChkM_of_K hs
  | dispatch x fs args rets =>
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨all_imp (fun _ ↦ callChkM_of_K) hs.1, hs.2⟩
  | _ => rfl

theorem callsBL_of_K {Cf : CFun} (h : callsBLK Cf = true) : callsBL Cf = true := by
  rw [callsBLK, Exec.Trie.seq_eq, Exec.Trie.seq_eq, stmtsAll_eq] at h
  rw [callsBL, stmtsAll_eq]
  refine all_imp (fun s hs ↦ ?_) h
  cases s with
  | call g args rets => exact callChk_of_K hs
  | callIf c g args =>
    simp only [Bool.or_eq_true] at hs ⊢
    exact hs.imp_right callChk_of_K
  | dispatch x fs args rets =>
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨all_imp (fun _ ↦ callChk_of_K) hs.1, hs.2⟩
  | _ => rfl

end

end LeanVM.Guest.CoreMode
