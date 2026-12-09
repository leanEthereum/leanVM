/-
  LeanVM.Guest.CoreMode.HeapCSpec

  What the core route takes of a function's heap check with calls and loops, whichever checker decided it.
-/

module

public import LeanVM.Guest.CoreMode.HeapTok

/-!
# The heap check's interface

`HeapCSpec pows sigOf f H`: what the route's proofs (`CoreFacts.lean`, `CoreLoopC.lean`) take of a function's heap
check with calls and loops, at its callees' signatures `sigOf` and its certificate `H`: its parameters are `V.n 0`,
`V.n 1`, …; a loop helper (`term = [(.val 0, ei)]`) names no returned word, word at return, equation or run at a word;
and on every returning path whose events hold, given its entry facts, residuals, words at cells and parameter words,
every event's needs are written before it and, every call having its callee's returned words, its guarantees at return
(`heapOkC_soundP`'s conclusion). The kernel-checked checkers prove it: `heapOkC` (`HeapCSound.lean`, `heapOkC_spec`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **The heap check with calls and loops, as the route takes it.** -/
structure HeapCSpec (pows : Exec.PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) : Prop where
  params : f.params = (List.range f.params.length).map V.n
  loop : ∀ ei, H.sig.term = [(.val 0, ei)] →
    H.sig.retM = [] ∧ H.sig.postV = [] ∧ H.sig.retEq = [] ∧ H.sig.postQ = []
  sound : pows.Ok → sigOf f.id = H.sig → ∀ {σ : Val} {rd : Reader} {es : List Ev} {vs : List V},
    walk σ f.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → EntryF H (f.params.map σ) → ResF H σ →
    DerOk H rd σ → GwOk H.sig rd σ →
    ReadsOkP sigOf H rd σ (f.params.map σ) es ∧ ((∀ e ∈ es, EvM sigOf rd σ e) →
      (PostOkC sigOf H rd σ (f.params.map σ) es vs ∧ (H.fas = [] → PostOkW sigOf H rd σ (f.params.map σ) es vs)) ∧
      RetMOk H.sig (f.params.map σ) (vs.map σ) ∧ RetVOk rd H.sig (f.params.map σ ++ vs.map σ) ∧
      RetEqOk H.sig (f.params.map σ ++ vs.map σ))

namespace HeapCSpec

variable {pows : Exec.PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert}

/-- Every event's needs written before it, the guarantees written at return. -/
theorem sound_all (h : HeapCSpec pows sigOf f H) (hp : pows.Ok) (hself : sigOf f.id = H.sig) {σ : Val}
    {rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ f.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    (hM : ∀ e ∈ es, EvM sigOf rd σ e) (hE : EntryF H (f.params.map σ)) (hR : ResF H σ) (hD : DerOk H rd σ)
    (hG : GwOk H.sig rd σ) :
    ReadsOkC sigOf H rd σ (f.params.map σ) es ∧ PostOkC sigOf H rd σ (f.params.map σ) es vs ∧
      RetMOk H.sig (f.params.map σ) (vs.map σ) ∧ RetVOk rd H.sig (f.params.map σ ++ vs.map σ) ∧
      RetEqOk H.sig (f.params.map σ ++ vs.map σ) :=
  have h := h.sound hp hself hw hh hE hR hD hG
  ⟨readsOkC_of_P h.1 hM, (h.2 hM).1.1, (h.2 hM).2⟩

/-- No frame run cell guaranteed (`H.fas` empty): the guarantees written by the events. -/
theorem soundW (h : HeapCSpec pows sigOf f H) (hp : pows.Ok) (hself : sigOf f.id = H.sig) {σ : Val}
    {rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ f.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    (hM : ∀ e ∈ es, EvM sigOf rd σ e) (hE : EntryF H (f.params.map σ)) (hR : ResF H σ) (hD : DerOk H rd σ)
    (hG : GwOk H.sig rd σ) (hn : H.fas = []) : PostOkW sigOf H rd σ (f.params.map σ) es vs :=
  ((h.sound hp hself hw hh hE hR hD hG).2 hM).1.2 hn

end HeapCSpec

/-- **The token pass, as the route takes it**: on every returning path whose events hold, given its entry facts,
residuals and parameter words, every event's token needs hold a token before it (`TokC`'s reads and calls), and,
every call having its callee's returned words, its token guarantees at return. -/
structure HeapTokSpec (pows : Exec.PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) : Prop where
  sound : pows.Ok → sigOf f.id = H.sig → ∀ {σ : Val} {rd : Reader} {es : List Ev} {vs : List V},
    walk σ f.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → EntryF H (f.params.map σ) → ResF H σ → GwOk H.sig rd σ →
    ReadsOkP (sigK true sigOf) (H.atK true) rd σ (f.params.map σ) es ∧ ((∀ e ∈ es, EvM (sigK false sigOf) rd σ e) →
      PostOkW (sigK true sigOf) (H.atK true) rd σ (f.params.map σ) es vs)

/-- The token pass's check meets `HeapTokSpec`. -/
theorem HeapTokSpec.of_spec {pows : Exec.PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert}
    (h : HeapCSpec pows (sigK true sigOf) f (H.atK true)) : HeapTokSpec pows sigOf f H := by
  refine ⟨fun hp hself σ rd es vs hw hh hE hR hG ↦ ?_⟩
  have hE' : EntryF (H.atK true) (f.params.map σ) := fun p hp ↦ hE p (by
    simpa [HCert.atK, HSig.view_term] using hp)
  have hG' : GwOk (H.atK true).sig rd σ := fun c j hc ↦ hG c j (by simpa [HCert.atK, HSig.view_gw] using hc)
  have h1 := h.sound hp (sigK_self hself true) hw hh hE' hR (derOk_nil (by simp [HCert.atK]) rd σ) hG'
  exact ⟨h1.1, fun hM ↦ ((h1.2 fun e he ↦ evM_tok (hM e he)).1.2 (by simp [HCert.atK]))⟩

/-- **No token in sight**: the token pass of a certificate with no token value, at signatures with no token entry,
needs and guarantees nothing. -/
theorem HeapTokSpec.of_none {pows : Exec.PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} (htv : H.tv = [])
    (hs : ∀ g, (sigOf g).tk = []) (hH : H.sig.tk = []) : HeapTokSpec pows sigOf f H := by
  refine ⟨fun _ _ σ rd es vs _ _ _ _ _ ↦ ⟨fun es1 e es2 _ _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · cases e with
    | atom a =>
      intro hk x hx
      cases a with
      | load d p off =>
        simp only [HCert.kindOk, HCert.atK, kindB, isTvL, htv] at hk
        cases hv : vnum d <;> simp_all [memN]
      | _ => simp_all [HCert.kindOk, HCert.atK, kindB, Reads]
    | call g args rets =>
      refine ⟨fun k _ c hc ↦ by simp [HCert.atK] at hc, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · simp [sigK, HSig.view, hs g, gargsOf, HCert.atK]
      · simp [SigOk, sigK, HSig.view, hs g]
      · intro x hx
        simp [PtrSigSet, sigK, HSig.view, hs g] at hx
    | _ => trivial
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [SigOk, HCert.atK, HSig.view, hH]
    · intro x hx
      simp [PtrSigSet, HCert.atK, HSig.view, hH] at hx
    · intro x hx
      simp [QSet, HCert.atK, HSig.view, hH] at hx
    · simp [SigOk, HCert.atK, HSig.view, hH]

/-- **A function's heap check, per kind**: the word pass (`HeapCSpec` at `HCert.atK false` and the callees' word
views) and the token pass (`HeapTokSpec`). -/
structure HeapCSpecK (pows : Exec.PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) : Prop where
  word : HeapCSpec pows (sigK false sigOf) f (H.atK false)
  tok : HeapTokSpec pows sigOf f H

/-- **A function's heap check with no token in sight**: its word pass is the check. -/
theorem HeapCSpecK.of_none {pows : Exec.PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert}
    (h : HeapCSpec pows sigOf f H) (htv : H.tv = []) (htok : H.tok = false) (hs : ∀ g, (sigOf g).tk = [])
    (hH : H.sig.tk = []) : HeapCSpecK pows sigOf f H := by
  have h1 : sigK false sigOf = sigOf := funext fun g ↦ by simp [sigK, HSig.view_false_nil (hs g)]
  have h2 : H.atK false = H := by
    cases H; simp_all [HCert.atK, HSig.view_false_nil]
  refine ⟨?_, HeapTokSpec.of_none htv hs hH⟩
  rw [h1, h2]
  exact h

end

end LeanVM.Guest.CoreMode
