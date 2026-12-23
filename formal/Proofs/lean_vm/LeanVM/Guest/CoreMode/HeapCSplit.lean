/-
  LeanVM.Guest.CoreMode.HeapCSplit

  A heap check split at a selector meets the heap check's interface by its arms.
-/

module

public import LeanVM.Guest.CoreMode.HeapC
public import LeanVM.Guest.CoreMode.HeapCSpec
import LeanVM.Guest.CoreMode.WalkS
import LeanVM.Guest.Bridge.Track
import LeanVM.Guest.Memory.StaticSound

/-!
# A certificate split at a selector

A certificate split at a selector (`HCert.arms`) is checked by its shared checks (`splitOk`) and, for each arm `r`,
the function at that arm (`selF`) by the arm's certificate (`HCert.arm`). On a returning path, the arm the selector's
word picks walks as the body, and where the path reads the selector (`selRuns`) its word is `g^r` for that arm `r`
(`selRuns_sel`, `sel_arm`); the arm's reads cover the certificate's (`readsArms_get`, `readsOkP_arm`).
`HeapCSpec.of_arms`: the function meets `HeapCSpec` if each arm does, whichever checker decided the arms.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)

public section

variable {σ : Val}

/-! ## The arm a returning path takes -/

/-- **A dispatch a path passes picks a callee**: the selector's word is the `g`-power of an index below their
count. -/
theorem pick_pow {y : V} {a r : List V} : ∀ (fs : List FnId) (j : ℕ), pick σ y a r j fs ≠ .stuck →
    ∃ i < fs.length, σ y = ofK (addressOfIndex (j + i))
  | [], _, h => absurd rfl h
  | f :: fs, j, h => by
    unfold pick at h
    split_ifs at h with hy
    · exact ⟨0, by simp, by simpa using hy⟩
    · obtain ⟨i, hi, hy'⟩ := pick_pow fs (j + 1) h
      exact ⟨i + 1, by simpa using hi, by rw [hy']; congr 2; omega⟩

/-- **A `match` a path passes takes an arm**: the selector's word is the `g`-power of an index below their count. -/
theorem walkArms_pow {y : V} : ∀ (arms : List (List Stmt)) (j : ℕ), walkArms σ y j arms ≠ .stuck →
    ∃ i < arms.length, σ y = ofK (addressOfIndex (j + i))
  | [], _, h => by simp [walkArms] at h
  | a :: as, j, h => by
    unfold walkArms at h
    split_ifs at h with hy
    · exact ⟨0, by simp, by simpa using hy⟩
    · obtain ⟨i, hi, hy'⟩ := walkArms_pow as (j + 1) h
      exact ⟨i + 1, by simpa using hi, by rw [hy']; congr 2; omega⟩

/-- The statement a block that `selRuns` starts with: the `match` or the `dispatch` on `V.n x`, or one with no `ret`
before a block that `selRuns`. -/
theorem selRuns_cons {x : ℕ} {s : Stmt} {ss : List Stmt} (h : selRuns x (s :: ss) = true) :
    (∃ arms, s = .match_ (V.n x) arms) ∨ (∃ fs a r, s = .dispatch (V.n x) fs a r) ∨
      (Memory.Stmt.noRet s = true ∧ selRuns x ss = true) := by
  cases s with
  | match_ y arms =>
    have h' : (selIs x y || Memory.Stmt.noRet (.match_ y arms) && selRuns x ss) = true := h
    by_cases hy : y = V.n x
    · exact .inl ⟨arms, by rw [hy]⟩
    · rw [show selIs x y = false from decide_eq_false hy, Bool.false_or, Bool.and_eq_true] at h'
      exact .inr (.inr h')
  | dispatch y fs a r =>
    have h' : (selIs x y || selRuns x ss) = true := h
    by_cases hy : y = V.n x
    · exact .inr (.inl ⟨fs, a, r, by rw [hy]⟩)
    · rw [show selIs x y = false from decide_eq_false hy, Bool.false_or] at h'
      exact .inr (.inr ⟨rfl, h'⟩)
  | _ => simp only [selRuns, Bool.and_eq_true] at h; exact .inr (.inr h)

/-- **The selector `V.n x` is read on a returning walk** (`selRuns`): its word is the `g`-power of an index below `n`,
where every `match` and `dispatch` on it has at most `n` arms (`armLeL`). -/
theorem selRuns_sel {x n : ℕ} : ∀ {ss : List Stmt} {es : List Ev} {vs : List V}, selRuns x ss = true →
    armLeL x n ss = true → walk σ ss = .ret es vs → ∃ i < n, σ (V.n x) = ofK (addressOfIndex i)
  | [], _, _, h, _, _ => absurd h Bool.false_ne_true
  | s :: ss, _, _, h, hle, hw => by
    have hle' : (armLeS x n s && armLeL x n ss) = true := hle
    simp only [Bool.and_eq_true] at hle'
    rw [walk] at hw
    rcases selRuns_cons h with ⟨arms, rfl⟩ | ⟨fs, a, r, rfl⟩ | ⟨hn, h'⟩
    · have hne : walkArms σ (V.n x) 0 arms ≠ .stuck := fun h1 ↦ by
        rw [walk1, h1] at hw
        cases hw
      have hl : ((!selIs x (V.n x) || Nat.ble arms.length n) && armLeA x n arms) = true := hle'.1
      rw [show selIs x (V.n x) = true from decide_eq_true rfl] at hl
      obtain ⟨i, hi, hx⟩ := walkArms_pow arms 0 hne
      exact ⟨i, by simp at hl; omega, by simpa using hx⟩
    · have hne : pick σ (V.n x) a r 0 fs ≠ .stuck := fun h1 ↦ by
        rw [walk1, h1] at hw
        cases hw
      have hl : (!selIs x (V.n x) || Nat.ble fs.length n) = true := hle'.1
      rw [show selIs x (V.n x) = true from decide_eq_true rfl] at hl
      obtain ⟨i, hi, hx⟩ := pick_pow fs 0 hne
      exact ⟨i, by simp at hl; omega, by simpa using hx⟩
    · rcases Bridge.seq_eq_ret hw with ⟨_, _, -, hw', -⟩ | h1
      · exact selRuns_sel h' hle'.2 hw'
      · rcases Memory.walk1_noRet (σ := σ) s hn with ⟨_, h2⟩ | h2 <;> rw [h2] at h1 <;> cases h1

/-- **The arm a returning path takes**: the block at some arm `r` walks as the block (`exists_sel`, `walk_sel`), and
the selector's word is `g^r` where the path reads it (`selRuns`). -/
theorem sel_arm {x n : ℕ} {ss : List Stmt} {es : List Ev} {vs : List V} (h0 : 0 < n)
    (hn : n < 4611686018427387904) (hle : armLeL x n ss = true) (hw : walk σ ss = .ret es vs) :
    ∃ r < n, walk σ (selL x r ss) = .ret es vs ∧
      (selRuns x ss = true → σ (V.n x) = ofK (addressOfIndex r)) := by
  obtain ⟨r, hr, hu⟩ := exists_sel (σ := σ) x h0 hn
  refine ⟨r, hr, ?_, fun hsr ↦ ?_⟩
  · rcases walk_sel hu ss hle with h | h
    · rw [h, hw]
    · rw [hw] at h; cases h
  · obtain ⟨i, hi, hxi⟩ := selRuns_sel hsr hle hw
    rw [← hu i hi hxi]
    exact hxi

/-! ## The arm's reads -/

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
  obtain ⟨-, -, -, -, hn0, hncap, hle, -, hrd⟩ := splitOk_spec hs
  have h0 := ha 0 H.arms[0] (List.getElem?_eq_getElem hn0)
  refine ⟨h0.params, h0.loop, fun hp hself σ rd es vs hw hh hE hR hD hG ↦ ?_⟩
  obtain ⟨r, hr, hw', -⟩ := sel_arm (σ := σ) hn0 hncap hle hw
  have haget := List.getElem?_eq_getElem hr
  have hin := readsArms_get H.arms 0 r hrd haget
  rw [Nat.zero_add] at hin
  have h := (ha r _ haget).sound hp hself hw' hh hE (fun q hq ↦ hR q (H.arm_res_sub _ hq))
    hD hG
  refine ⟨readsOkP_arm h.1 fun d p off hm hs ↦ ?_, h.2⟩
  have hst := Bridge.walk_atomS (σ := σ) (selL H.sel r f.body) (by rw [hw']; exact hm)
  have hall := List.all_eq_true.mp hin _ hst
  simp only [HCert.readWit] at hs ⊢
  simpa [hs] using hall

end

end LeanVM.Guest.CoreMode
