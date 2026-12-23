/-
  LeanVM.Guest.CoreMode.Fn.pcs_open.Line

  The events of a path before a conditional call of its body, read off the body by Bool tests the
  kernel decides.
-/

module

public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.CoreMode.Fam.SelDefs
import LeanVM.Guest.Memory.Eval
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop

/-!
# The statements before a conditional call

`pcs_open` and its loops are lines of atoms, calls, conditional calls and dispatches. A semantic
obligation at one of their conditional calls (`CoreMode.SemF`) names the events before it.
`before p body` is the body's statements before the first one `p` accepts, and `walk_before` splits
a returning path there: the events of `before p body`, the conditional call's, the rest. Which
statements lie before is a Bool test on the body (`isCall`, `isIf`, `isDisp`, decided by the kernel
on the deployed body), and a statement of a block that falls through has its events on the path
(`call_walk`, `callIf_walk`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_open

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode.Own.opening_queries (callIf_mem)

@[expose] public section

/-- The values of a list are the values `V.n k` of a list of numbers. -/
def vsB : List V → List ℕ → Bool
  | [], [] => true
  | v :: vs, k :: ks => vBeq v (.n k) && vsB vs ks
  | _, _ => false

/-- The call of `g` on the values `args`, returning `rets`. -/
def isCall (g : FnId) (args rets : List ℕ) : Stmt → Bool
  | .call f as rs => Nat.beq f g && vsB as args && vsB rs rets
  | _ => false

/-- The call of `g` on the values `args` unless the value `c` is zero. -/
def isIf (c : ℕ) (g : FnId) (args : List ℕ) : Stmt → Bool
  | .callIf c' f as => vBeq c' (.n c) && Nat.beq f g && vsB as args
  | _ => false

/-- The dispatch on the value `x` over `fs`, on the values `args`, returning `rets`. -/
def isDisp (x : ℕ) (fs : List FnId) (args rets : List ℕ) : Stmt → Bool
  | .dispatch x' fs' as rs => vBeq x' (.n x) && decide (fs' = fs) && vsB as args && vsB rs rets
  | _ => false

/-- The statements of a body before the first one `p` accepts. -/
def before (p : Stmt → Bool) (body : List Stmt) : List Stmt := body.takeWhile fun s ↦ !p s

end

public section

variable {σ : Val}

theorem vsB_sound : ∀ {vs : List V} {ks : List ℕ}, vsB vs ks = true → vs = ks.map V.n
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [vsB] at h
  | _ :: _, [], h => by simp [vsB] at h
  | v :: vs, k :: ks, h => by
    rw [vsB, Bool.and_eq_true] at h
    rw [vBeq_iff.mp h.1, vsB_sound h.2]
    rfl

theorem isCall_sound {g : FnId} {args rets : List ℕ} {s : Stmt} (h : isCall g args rets s = true) :
    s = .call g (args.map V.n) (rets.map V.n) := by
  cases s <;> simp only [isCall, Bool.false_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hf, ha⟩, hr⟩ := h
  rw [Nat.eq_of_beq_eq_true hf, vsB_sound ha, vsB_sound hr]

theorem isIf_sound {c : ℕ} {g : FnId} {args : List ℕ} {s : Stmt} (h : isIf c g args s = true) :
    s = .callIf (.n c) g (args.map V.n) := by
  cases s <;> simp only [isIf, Bool.false_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hf⟩, ha⟩ := h
  rw [vBeq_iff.mp hc, Nat.eq_of_beq_eq_true hf, vsB_sound ha]

theorem isDisp_sound {x : ℕ} {fs : List FnId} {args rets : List ℕ} {s : Stmt}
    (h : isDisp x fs args rets s = true) :
    s = .dispatch (.n x) fs (args.map V.n) (rets.map V.n) := by
  cases s <;> simp only [isDisp, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx, hf⟩, ha⟩, hr⟩ := h
  rw [vBeq_iff.mp hx, hf, vsB_sound ha, vsB_sound hr]

/-- A statement a Bool test finds in a block, the test accepting one statement only. -/
theorem mem_of_any {P : List Stmt} {q : Stmt → Bool} {t : Stmt} (hq : ∀ s, q s = true → s = t)
    (h : P.any q = true) : t ∈ P := by
  obtain ⟨s, hs, hqs⟩ := List.any_eq_true.mp h
  rw [← hq s hqs]
  exact hs

/-- **A statement of a block that falls through**: it fell through, and its events are the block's.
-/
theorem stmt_walk {s : Stmt} : ∀ {ss : List Stmt} {es : List Ev}, walk σ ss = .fall es → s ∈ ss →
    ∃ es1, walk1 σ s = .fall es1 ∧ ∀ e ∈ es1, e ∈ es
  | [], _, _, hm => by simp at hm
  | t :: ss, es, h, hm => by
    rw [walk] at h
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨e1, h1, fun e he ↦ List.mem_append_left _ he⟩
    · obtain ⟨es1, hs1, hsub⟩ := stmt_walk h2 hm
      exact ⟨es1, hs1, fun e he ↦ List.mem_append_right _ (hsub e he)⟩

/-- A call of a block that falls through is an event of it. -/
theorem call_walk {ss : List Stmt} {es : List Ev} (h : walk σ ss = .fall es) {g : FnId}
    {args rets : List V} (hm : Stmt.call g args rets ∈ ss) : Ev.call g args rets ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := stmt_walk h hm
  rw [walk1_straight σ _ rfl, Out.fall.injEq] at h1
  subst h1
  exact hsub _ (List.mem_singleton_self _)

/-- A conditional call of a block that falls through is entered where its condition is not zero. -/
theorem callIf_walk {ss : List Stmt} {es : List Ev} (h : walk σ ss = .fall es) {c : V} {g : FnId}
    {args : List V} (hm : Stmt.callIf c g args ∈ ss) (hc : σ c ≠ 0) : Ev.call g args [] ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := stmt_walk h hm
  rw [walk1_straight σ _ rfl, Out.fall.injEq] at h1
  subst h1
  exact hsub _ (callIf_mem hc)

/-- **A returning path at a conditional call**: the statements before the first one `p` accepts,
each free of `ret`, fall through, then come the conditional call's events and the rest's. -/
theorem walk_before {p : Stmt → Bool} {c : V} {f : FnId} {args : List V}
    (hp : ∀ s, p s = true → s = .callIf c f args) :
    ∀ {body : List Stmt} {es : List Ev} {vs : List V}, body.any p = true →
      (before p body).all Memory.Stmt.noRet = true → walk σ body = .ret es vs →
      ∃ esP esR, walk σ (before p body) = .fall esP ∧ es = esP ++
          (slEvs σ (.callIf c f args) ++ esR)
  | [], _, _, h, _, _ => by simp at h
  | s :: ss, es, vs, hany, hnr, hw => by
    cases hs : p s with
    | true =>
      obtain rfl := hp s hs
      have hb : before p (.callIf c f args :: ss) = [] := by simp [before, hs]
      obtain ⟨es1, es2, h1, -, rfl⟩ := Res.walk_cons_noRet (s := .callIf c f args) rfl hw
      rw [walk1_straight σ _ rfl, Out.fall.injEq] at h1
      subst h1
      exact ⟨[], es2, by rw [hb]; rfl, rfl⟩
    | false =>
      have hb : before p (s :: ss) = s :: before p ss := by simp [before, hs]
      rw [hb, List.all_cons, Bool.and_eq_true] at hnr
      rw [List.any_cons, hs, Bool.false_or] at hany
      obtain ⟨es1, es2, h1, h2, rfl⟩ := Res.walk_cons_noRet hnr.1 hw
      obtain ⟨esP, esR, hP, rfl⟩ := walk_before hp hany hnr.2 h2
      refine ⟨es1 ++ esP, esR, ?_, by rw [List.append_assoc]⟩
      rw [hb, walk, h1, hP]
      rfl

end

end LeanVM.Guest.CoreMode.Own.pcs_open
