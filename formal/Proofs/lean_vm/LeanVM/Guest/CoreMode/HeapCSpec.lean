/-
  LeanVM.Guest.CoreMode.HeapCSpec

  What the core route takes of a function's heap check with calls and loops, whichever checker decided it.
-/

module

public import LeanVM.Guest.CoreMode.HeapCSig

/-!
# The heap check's interface

`HeapCSpec pows sigOf f H`: what the route's proofs take of a function's heap check with calls and loops, at its
callees' signatures `sigOf` and its certificate `H`: its parameters are `V.n 0`, `V.n 1`, …; a loop helper (`term =
[(.val 0, ei)]`) names no returned word, word at return, equation or run at a word; and on every returning path whose
events hold, given its entry facts, residuals, words at cells and parameter words, every event's needs are written
before it and, every call having its callee's returned words, its guarantees at return (`heapOkC_soundP`'s conclusion).
The kernel-checked checkers prove it: `heapOkC` (`HeapCSound.lean`, `heapOkC_spec`) and the lean items
(`HeapLocSound.lean`, `HeapLocLoop.lean`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory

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

end

end LeanVM.Guest.CoreMode
