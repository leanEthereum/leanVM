/-
  Aggregation.Guest.CoreMode.HeapCSplit

  A heap check split at a selector meets the heap check's interface by its arms.
-/

module

public import Aggregation.Guest.CoreMode.HeapC
public import Aggregation.Guest.CoreMode.HeapCSpec
public import Aggregation.Guest.CoreMode.WalkS

/-!
# A certificate split at a selector

A certificate split at a selector (`HCert.arms`) is checked by its shared checks (`splitOk`) and, for each arm `r`,
the function at that arm (`selF`) by the arm's certificate (`HCert.arm`). On a path, the arm the selector's word picks
walks as the body (`exists_sel`, `walk_sel`), and its reads cover the certificate's (`readsArms_get`,
`readsOkP_arm`). `HeapCSpec.of_arms`: the function meets `HeapCSpec` if each arm does, whichever checker decided
the arms.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)

public section

variable {σ : Val}

theorem readsArms_get {R : Trie (List (ℕ × ℕ × Wit))} {f : Fn} {H : HCert} :
    ∀ (arms : List HArm) (r0 i : ℕ) {a : HArm}, readsArms R f H r0 arms = true → arms[i]? = some a →
      readsIn R (H.arm a).readT (selL H.sel (r0 + i) f.body) = true
  | [], _, _, _, _, h => by simp at h
  | b :: as, r0, 0, a, h, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simp only [readsArms, Bool.and_eq_true, Trie.seq_eq] at h
    simpa using h.1
  | b :: as, r0, i + 1, a, h, ha => by
    simp only [List.getElem?_cons_succ] at ha
    simp only [readsArms, Bool.and_eq_true] at h
    have := readsArms_get as (r0 + 1) i h.2 ha
    rwa [show r0 + 1 + i = r0 + (i + 1) by omega] at this

/-- **A read for the certificate is one for the arm**, where the arm's reads cover the certificate's. -/
theorem reads_arm {H H' : HCert} {b : Atom} {x : K}
    (hl : ∀ d p off, b = .load d p off → (H.readWit d p off).isSome = true → (H'.readWit d p off).isSome = true)
    (h : Reads H σ b x) : Reads H' σ b x := by
  cases b
  case load d p off => exact ⟨hl d p off rfl h.1, h.2⟩
  case hint hn =>
    cases hn
    case log2Ceil bits nbits fl dst => cases bits <;> exact h
    all_goals exact h
  all_goals exact h

/-- **The needs of an arm's events are the certificate's**, where the arm's reads cover the certificate's on its
events. -/
theorem readsOkP_arm {sigOf : FnId → HSig} {H : HCert} {a : HArm} {rd : Reader} {ws : List E} {es : List Ev}
    (h : ReadsOkP sigOf (H.arm a) rd σ ws es)
    (hl : ∀ d p off, Ev.atom (.load d p off) ∈ es → (H.readWit d p off).isSome = true →
      ((H.arm a).readWit d p off).isSome = true) :
    ReadsOkP sigOf H rd σ ws es := by
  intro es1 e es2 he hm
  have h1 := h es1 e es2 he hm
  cases e with
  | atom b =>
    intro x hx
    exact h1 x (reads_arm (fun d p off hb hs ↦ hl d p off (by rw [he, ← hb]; simp) hs) hx)
  | inK c => exact h1
  | call g args rets => exact h1
  | skip g args => exact h1

/-- **A split meets `HeapCSpec` by its arms**: its shared checks, and the function at each arm meeting it by the arm's
certificate. -/
theorem HeapCSpec.of_arms {pows : Exec.PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert}
    (hs : splitOk f H = true) (ha : ∀ r a, H.arms[r]? = some a → HeapCSpec pows sigOf (selF H.sel r f) (H.arm a)) :
    HeapCSpec pows sigOf f H := by
  obtain ⟨-, -, -, -, hn0, hncap, hle, hrd⟩ := splitOk_spec hs
  have h0 := ha 0 H.arms[0] (List.getElem?_eq_getElem hn0)
  refine ⟨h0.params, h0.loop, fun hp hself σ rd es vs hw hh hE hR hD hG ↦ ?_⟩
  obtain ⟨r, hr, hu⟩ := exists_sel (σ := σ) H.sel hn0 hncap
  have hw' : walk σ (selL H.sel r f.body) = .ret es vs := by
    rcases walk_sel hu f.body hle with h | h
    · rw [h, hw]
    · rw [hw] at h; cases h
  have haget := List.getElem?_eq_getElem hr
  have hin := readsArms_get H.arms 0 r hrd haget
  rw [Nat.zero_add] at hin
  have h := (ha r _ haget).sound hp hself hw' hh hE hR hD hG
  refine ⟨readsOkP_arm h.1 fun d p off hm hs ↦ ?_, h.2⟩
  have hst := Bridge.walk_atomS (σ := σ) (selL H.sel r f.body) (by rw [hw']; exact hm)
  have hall := List.all_eq_true.mp hin _ hst
  simp only [HCert.readWit] at hs ⊢
  simpa [hs] using hall

end

end LeanVM.Guest.CoreMode
