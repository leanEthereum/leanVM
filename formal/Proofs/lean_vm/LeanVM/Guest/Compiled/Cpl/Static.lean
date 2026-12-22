/-
  LeanVM.Guest.Compiled.Cpl.Static

  The values of a function's frame runs, and the values a path of its body returns.
-/

module

public import LeanVM.Compiler.Piece
public import LeanVM.Compiler.Sound.Assembled
public import LeanVM.Compiler.Complete.Spec
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Core.Memory.Fresh
public import LeanVM.Core.Memory.Alloc

/-!
# The values of frame runs and of returns

`runVals` lists the values of the frame runs among atoms. The values a path of a body returns are those of one of its
`return`s (`walk_ret`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- The values of the frame runs among the atoms. -/
def runVals : List Atom → List V
  | [] => []
  | .frameAddr _ rs :: as => rs ++ runVals as
  | _ :: as => runVals as

theorem mem_runVals : ∀ {as : List Atom} {p : V} {rs : List V} {v : V}, Atom.frameAddr p rs ∈ as →
    v ∈ rs → v ∈ runVals as
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | a :: as, p, rs, v, h, hv => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [runVals, hv]
    · have := mem_runVals h hv
      cases a <;> simp [runVals, this]

/-! ## The returned values of a path -/

theorem pre_ret {es : List Ev} {o : Out} {es' : List Ev} {vs : List V} (h : o.pre es = .ret es' vs) :
    ∃ es0, o = .ret es0 vs := by
  cases o with
  | fall _ => cases h
  | ret es0 vs0 => cases h; exact ⟨es0, rfl⟩
  | stuck => cases h

theorem seq_ret {o k : Out} {es : List Ev} {vs : List V} (h : o.seq k = .ret es vs) :
    (∃ e, o = .ret e vs) ∨ ∃ e, k = .ret e vs := by
  cases o with
  | fall e0 =>
    obtain ⟨e1, he⟩ := pre_ret h
    exact Or.inr ⟨e1, he⟩
  | ret e0 vs0 =>
    simp only [Out.seq, Out.ret.injEq] at h
    exact Or.inl ⟨e0, by rw [h.2]⟩
  | stuck => cases h

theorem pick_not_ret {σ : Val} {x : V} {args rets : List V} {es : List Ev} {vs : List V} :
    ∀ (fs : List FnId) (j : ℕ), pick σ x args rets j fs ≠ .ret es vs
  | [], _, h => by simp [pick] at h
  | f :: fs, j, h => by
    unfold pick at h
    split at h
    · cases h
    · exact pick_not_ret fs (j + 1) h

mutual
theorem walk1_ret {σ : Val} : ∀ (s : Stmt) {es : List Ev} {vs : List V}, walk1 σ s = .ret es vs →
    vs ∈ retS s
  | .atom _, _, _, h => by simp [walk1] at h
  | .ite c z n, es, vs, h => by
    simp only [walk1] at h
    obtain ⟨es0, h0⟩ := pre_ret h
    simp only [retS, List.mem_append]
    split_ifs at h0
    · exact Or.inl (walk_ret z h0)
    · exact Or.inr (walk_ret n h0)
  | .match_ x arms, es, vs, h => by
    simp only [walk1] at h
    exact walkArms_ret x arms 0 h
  | .call .., _, _, h => by simp [walk1] at h
  | .callIf .., _, _, h => by simp [walk1] at h
  | .dispatch x fs args rets, _, _, h => by simp only [walk1] at h; exact absurd h (pick_not_ret fs 0)
  | .ret vs', es, vs, h => by
    simp only [walk1, Out.ret.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [retS]

theorem walk_ret {σ : Val} : ∀ (ss : List Stmt) {es : List Ev} {vs : List V}, walk σ ss = .ret es vs →
    vs ∈ retL ss
  | [], _, _, h => by simp [walk] at h
  | s :: ss, es, vs, h => by
    simp only [walk] at h
    simp only [retL, List.mem_append]
    rcases seq_ret h with ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (walk1_ret s he)
    · exact Or.inr (walk_ret ss he)

theorem walkArms_ret {σ : Val} (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {es : List Ev} {vs : List V},
    walkArms σ x j arms = .ret es vs → vs ∈ retA arms
  | [], _, _, _, h => by simp [walkArms] at h
  | a :: as, j, es, vs, h => by
    unfold walkArms at h
    simp only [retA, List.mem_append]
    split_ifs at h
    · exact Or.inl (walk_ret a h)
    · exact Or.inr (walkArms_ret x as (j + 1) h)
end

end
end LeanVM.Guest.Compiled.Cpl
