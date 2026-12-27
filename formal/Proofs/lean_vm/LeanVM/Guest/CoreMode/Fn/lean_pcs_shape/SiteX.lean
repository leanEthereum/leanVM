/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.SiteX

  The call sites of a body, a dispatch's callees with their selector and place: every call of a path
  is at a site, and a dispatch's is the callee at its selector's exponent.
-/

module

public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.CoreMode.StmtWalk
import LeanVM.Guest.Bridge.Track
import LeanVM.Core.Memory.StaticSound
import LeanVM.Core.Memory.SizeTotal

/-!
# Call sites that know their dispatch

`Res.sitesB p body` checks every call statement of a body, but a dispatch's callees all alike.
`sitesXB p body` gives the check the dispatch's selector `x` and the callee's place `j` in its list
(`some (x, j)`; `none` at a plain call). On a path, a call is at a site, and a dispatch's is the
callee at `σ x = g^j` (`walk_sitesX`): so a callee's identity fixes the selector's exponent at its
caller's instance.

`retIs n`, checked on every statement of a body (`stmtsAll`), gives every returning path `n` values (`retIs_len`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- The callees of a dispatch on `x` from place `j` satisfy `p`. -/
noncomputable def allIdx (p : Option (V × ℕ) → FnId → List V → List V → Bool) (x : V)
    (args rets : List V) :
    ℕ → List FnId → Bool
  | _, [] => true
  | j, f :: fs => p (some (x, j)) f args rets && allIdx p x args rets (j + 1) fs

/-- Every call site of a statement satisfies `p`, by the recursor. -/
noncomputable def sitesXS (p : Option (V × ℕ) → FnId → List V → List V → Bool) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ bz bn => bz && bn) (fun _ _ ba => ba)
        (fun f args rets => p none f args rets)
    (fun _ f args => p none f args []) (fun x fs args rets => allIdx p x args rets 0 fs)
        (fun _ => true)
    true (fun _ _ b bs => b && bs) true (fun _ _ b bs => b && bs) s

/-- Every call site of a block satisfies `p`. -/
noncomputable def sitesXB (p : Option (V × ℕ) → FnId → List V → List V → Bool) (ss : List Stmt) :
    Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ bz bn => bz && bn) (fun _ _ ba => ba)
        (fun f args rets => p none f args rets)
    (fun _ f args => p none f args []) (fun x fs args rets => allIdx p x args rets 0 fs)
        (fun _ => true)
    true (fun _ _ b bs => b && bs) true (fun _ _ b bs => b && bs) ss

/-- Every call site of a list of arms satisfies `p`. -/
noncomputable def sitesXA (p : Option (V × ℕ) → FnId → List V → List V → Bool)
    (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ bz bn => bz && bn) (fun _ _ ba => ba)
        (fun f args rets => p none f args rets)
    (fun _ f args => p none f args []) (fun x fs args rets => allIdx p x args rets 0 fs)
        (fun _ => true)
    true (fun _ _ b bs => b && bs) true (fun _ _ b bs => b && bs) as

/-- **A call of a path at a site**: `p` holds of it at some dispatch place, where the selector's
word is that place's power of `g`. -/
def AtSite (σ : Val) (p : Option (V × ℕ) → FnId → List V → List V → Bool) (c : Call) : Prop :=
  ∃ o, p o c.f c.args c.rets = true ∧ ∀ x j, o = some (x, j) → σ x = ofK (addressOfIndex j)

end

public section

variable {σ : Val} {p : Option (V × ℕ) → FnId → List V → List V → Bool}

theorem pick_sitesX {x : V} {args rets : List V} : ∀ (gs : List FnId) (j : ℕ),
    allIdx p x args rets j gs = true → ∀ c ∈ calls (pick σ x args rets j gs).evs, AtSite σ p c
  | [], _, _, c, h => by simp [pick, Out.evs, calls] at h
  | g :: gs, j, hg, c, h => by
    rw [allIdx, Bool.and_eq_true] at hg
    unfold pick at h
    split_ifs at h with hx
    · simp only [Out.evs, calls, List.filterMap_cons, Ev.call?, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h
      subst h
      refine ⟨some (x, j), hg.1, fun y k e ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact hx
    · exact pick_sitesX gs (j + 1) hg.2 c h

mutual
/-- **A statement's path calls only at its sites.** -/
theorem walk1_sitesX : ∀ (s : Stmt), sitesXS p s = true → ∀ c ∈ calls (walk1 σ s).evs, AtSite σ p c
  | .atom a, _, c, h => by simp [walk1, Out.evs, calls, Ev.call?] at h
  | .ite b z m, hs, c, h => by
    rw [walk1, Out.calls_pre_inK] at h
    replace hs : (sitesXB p z && sitesXB p m) = true := hs
    simp only [Bool.and_eq_true] at hs
    split_ifs at h
    · exact walk_sitesX z hs.1 c h
    · exact walk_sitesX m hs.2 c h
  | .match_ x arms, hs, c, h => by
    rw [walk1] at h
    exact walkArms_sitesX x arms 0 (show sitesXA p arms = true from hs) c h
  | .call f args rets, hs, c, h => by
    simp only [walk1, Out.evs, calls, List.filterMap_cons, Ev.call?, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact ⟨none, (show p none f args rets = true from hs), fun _ _ e ↦ by cases e⟩
  | .callIf b f args, hs, c, h => by
    replace hs : p none f args [] = true := hs
    rw [walk1] at h
    split_ifs at h <;>
      simp only [Out.evs, calls, List.filterMap_cons, Ev.call?, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h <;>
      subst h <;> exact ⟨none, hs, fun _ _ e ↦ by cases e⟩
  | .dispatch x gs args rets, hs, c, h => by
    rw [walk1] at h
    exact pick_sitesX gs 0 (show allIdx p x args rets 0 gs = true from hs) c h
  | .ret _, _, c, h => by simp [walk1, Out.evs, calls] at h

/-- **A block's path calls only at its sites.** -/
theorem walk_sitesX :
    ∀ (ss : List Stmt), sitesXB p ss = true → ∀ c ∈ calls (walk σ ss).evs, AtSite σ p c
  | [], _, c, h => by simp [walk, Out.evs, calls] at h
  | s :: ss, hs, c, h => by
    rw [walk] at h
    replace hs : (sitesXS p s && sitesXB p ss) = true := hs
    simp only [Bool.and_eq_true] at hs
    rcases Out.calls_seq h with h | h
    · exact walk1_sitesX s hs.1 c h
    · exact walk_sitesX ss hs.2 c h

theorem walkArms_sitesX (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), sitesXA p arms = true →
    ∀ c ∈ calls (walkArms σ x j arms).evs, AtSite σ p c
  | [], _, _, c, h => by simp [walkArms, Out.evs, calls] at h
  | a :: as, j, hs, c, h => by
    unfold walkArms at h
    replace hs : (sitesXB p a && sitesXA p as) = true := hs
    simp only [Bool.and_eq_true] at hs
    split_ifs at h
    · exact walk_sitesX a hs.1 c h
    · exact walkArms_sitesX x as (j + 1) hs.2 c h
end

/-- **The calls of a returning path are at the body's sites**, a dispatch's at its selector's place.
-/
theorem calls_sitesX {body : List Stmt} {es : List Ev} {vs : List V} (hs : sitesXB p body = true)
    (hw : walk σ body = .ret es vs) : ∀ c ∈ calls es, AtSite σ p c := by
  intro c hc
  exact walk_sitesX body hs c (by rw [hw]; exact hc)

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Bridge

@[expose] public section

/-- A `ret` returns `n` values. -/
def retIs (n : ℕ) : Stmt → Bool
  | .ret vs => vs.length == n
  | _ => true

end

public section

variable {σ : Val}

mutual
theorem walk1_retS : ∀ (s : Stmt) {es : List Ev} {vs : List V}, walk1 σ s = .ret es vs →
    Stmt.ret vs ∈ s :: stmtsSub s
  | .atom _, _, _, h => by simp [walk1] at h
  | .ite c z n, _, _, h => by
    rw [walk1] at h
    split_ifs at h
    · obtain ⟨es', h', -⟩ := pre_eq_ret h
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (walk_retS z h'))
    · obtain ⟨es', h', -⟩ := pre_eq_ret h
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (walk_retS n h'))
  | .match_ x arms, _, _, h => List.mem_cons_of_mem _ (walkArms_retS x arms 0 h)
  | .call .., _, _, h => by simp [walk1] at h
  | .callIf .., _, _, h => by simp [walk1] at h
  | .dispatch x fs args rets, _, _, h => by
    rw [walk1] at h
    rcases pick_noRet (σ := σ) (x := x) (a := args) (r := rets) fs 0 with ⟨es', he⟩ | he <;>
      rw [he] at h <;> cases h
  | .ret vs', _, _, h => by
    simp only [walk1, Out.ret.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact List.mem_cons_self

/-- **A path's return** is a statement of the block, nested ones included. -/
theorem walk_retS : ∀ (ss : List Stmt) {es : List Ev} {vs : List V}, walk σ ss = .ret es vs →
    Stmt.ret vs ∈ stmtsOf ss
  | [], _, _, h => by simp [walk] at h
  | s :: ss, _, _, h => by
    rw [walk] at h
    simp only [stmtsOf, List.mem_cons, List.mem_append]
    rcases seq_eq_ret h with ⟨es1, es2, -, h2, -⟩ | h1
    · exact Or.inr (Or.inr (walk_retS ss h2))
    · rcases List.mem_cons.mp (walk1_retS s h1) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

theorem walkArms_retS (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {es : List Ev} {vs : List V},
    walkArms σ x j arms = .ret es vs → Stmt.ret vs ∈ stmtsArms arms
  | [], _, _, _, h => by simp [walkArms] at h
  | b :: as, j, _, _, h => by
    unfold walkArms at h
    split_ifs at h
    · exact List.mem_append_left _ (walk_retS b h)
    · exact List.mem_append_right _ (walkArms_retS x as (j + 1) h)
end

theorem retIs_len {body : List Stmt} {n : ℕ} (hn : stmtsAll (retIs n) body = true)
    {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs) : vs.length = n := by
  rw [stmtsAll_eq] at hn
  simpa [retIs] using List.all_eq_true.mp hn _ (walk_retS body hw)

end

end LeanVM.Guest.CoreMode
