/-
  LeanVM.Guest.CoreMode.StmtWalk

  A body's statements, nested ones included, walked by the recursor without building their list.
-/

module

public import LeanVM.Core.Memory.Alloc

/-!
# Walks of a body's statements, for the kernel

A check `(stmtsOf body).all p` builds the list of a body's statements, nested ones included, by `++`
and the compiled form of structural recursion, then walks it; the kernel reduces both slowly, and a
core certificate runs such a check on a long body several times. `stmtsFold g body acc` is
`(stmtsOf body).foldr g acc` in one pass of the recursor, `stmtsFold_eq` the equality. The check `stmtsAll`
(`(stmtsOf body).all p`) is its instance. `stmtsOf body` lists every statement of a body, nested ones
included.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Core

@[expose] public section

mutual
/-- Every statement of a block, nested ones included. -/
def stmtsOf : List Stmt → List Stmt
  | [] => []
  | s :: ss => s :: (stmtsSub s ++ stmtsOf ss)

/-- The statements nested in a statement. -/
def stmtsSub : Stmt → List Stmt
  | .ite _ z n => stmtsOf z ++ stmtsOf n
  | .match_ _ arms => stmtsArms arms
  | _ => []

/-- The statements of arms. -/
def stmtsArms : List (List Stmt) → List Stmt
  | [] => []
  | a :: as => stmtsOf a ++ stmtsArms as
end

end

public section

theorem mem_stmtsOf {s : Stmt} : ∀ {ss : List Stmt}, s ∈ ss → s ∈ stmtsOf ss
  | _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_stmtsOf h))

mutual
theorem sub_stmtsOf {s t : Stmt} : ∀ {ss : List Stmt}, s ∈ stmtsOf ss → t ∈ stmtsSub s → t ∈ stmtsOf ss
  | s' :: ss, hs, ht => by
    rw [stmtsOf, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ ht)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (sub_stmtsSub hs ht))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (sub_stmtsOf hs ht))

theorem sub_stmtsSub {s t : Stmt} : ∀ {s' : Stmt}, s ∈ stmtsSub s' → t ∈ stmtsSub s → t ∈ stmtsSub s'
  | .ite _ z n, hs, ht => by
    rw [stmtsSub, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inl (sub_stmtsOf hs ht)
    · exact Or.inr (sub_stmtsOf hs ht)
  | .match_ _ arms, hs, ht => sub_stmtsArms hs ht
  | .atom _, hs, _ | .call .., hs, _ | .callIf .., hs, _ | .dispatch .., hs, _ | .ret _, hs, _ => by
    simp [stmtsSub] at hs

theorem sub_stmtsArms {s t : Stmt} : ∀ {arms : List (List Stmt)}, s ∈ stmtsArms arms → t ∈ stmtsSub s →
    t ∈ stmtsArms arms
  | a :: as, hs, ht => by
    rw [stmtsArms, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inl (sub_stmtsOf hs ht)
    · exact Or.inr (sub_stmtsArms hs ht)
end

end

end LeanVM.Guest.Bridge

namespace LeanVM.Guest.CoreMode

open LeanVM.Core LeanVM.Guest.Bridge

/-- `Stmt`'s recursor `r` (`Stmt.rec`, `rec_1` or `rec_2`) with the minor premises of a right fold
by `g : Stmt → γ → γ`. -/
local macro "stmt_fold% " r:ident γ:term:max g:term:max : term =>
  `($r (motive_1 := fun _ ↦ $γ → $γ) (motive_2 := fun _ ↦ $γ → $γ) (motive_3 := fun _ ↦ $γ → $γ)
    (fun _ acc ↦ acc) (fun _ _ _ hz hn acc ↦ hz (hn acc)) (fun _ _ ha ↦ ha) (fun _ _ _ acc ↦ acc)
    (fun _ _ _ acc ↦ acc) (fun _ _ _ _ acc ↦ acc) (fun _ acc ↦ acc) (fun acc ↦ acc)
    (fun s _ hs hss acc ↦ $g s (hs (hss acc))) (fun acc ↦ acc) (fun _ _ ha has acc ↦ ha (has acc)))

variable {γ : Type}

@[expose] public section

/-- `(stmtsOf l).foldr g acc`, by the recursor. -/
noncomputable def stmtsFold (g : Stmt → γ → γ) : List Stmt → γ → γ := stmt_fold% Stmt.rec_1 γ g

/-- `(stmtsSub s).foldr g acc`, by the recursor. -/
noncomputable def subFold (g : Stmt → γ → γ) : Stmt → γ → γ := stmt_fold% Stmt.rec γ g

/-- `(stmtsOf l).all p`, by the recursor. -/
noncomputable def stmtsAll (p : Stmt → Bool) (l : List Stmt) : Bool := stmtsFold (fun s acc ↦ p s && acc) l true

end

section

private noncomputable def armsFold (g : Stmt → γ → γ) : List (List Stmt) → γ → γ := stmt_fold% Stmt.rec_2 γ g

variable (g : Stmt → γ → γ)

mutual
private theorem subFold_eq' : ∀ s acc, subFold g s acc = (stmtsSub s).foldr g acc
  | .atom _, _ => rfl
  | .ite _ z n, acc => by
    change stmtsFold g z (stmtsFold g n acc) = _
    rw [stmtsFold_eq' z, stmtsFold_eq' n, stmtsSub, List.foldr_append]
  | .match_ _ arms, acc => by
    change armsFold g arms acc = _
    rw [armsFold_eq arms, stmtsSub]
  | .call .., _ => rfl
  | .callIf .., _ => rfl
  | .dispatch .., _ => rfl
  | .ret _, _ => rfl

private theorem stmtsFold_eq' : ∀ l acc, stmtsFold g l acc = (stmtsOf l).foldr g acc
  | [], _ => rfl
  | s :: ss, acc => by
    change g s (subFold g s (stmtsFold g ss acc)) = _
    rw [subFold_eq' s, stmtsFold_eq' ss, stmtsOf, List.foldr_cons, List.foldr_append]

private theorem armsFold_eq : ∀ as acc, armsFold g as acc = (stmtsArms as).foldr g acc
  | [], _ => rfl
  | a :: as, acc => by
    change stmtsFold g a (armsFold g as acc) = _
    rw [stmtsFold_eq' a, armsFold_eq as, stmtsArms, List.foldr_append]
end

private theorem foldr_and (p : Stmt → Bool) : ∀ L : List Stmt, L.foldr (fun s acc ↦ p s && acc) true = L.all p
  | [] => rfl
  | _ :: L => by rw [List.foldr_cons, foldr_and p L, List.all_cons]

end

public section

theorem stmtsFold_eq (g : Stmt → γ → γ) (l : List Stmt) (acc : γ) : stmtsFold g l acc = (stmtsOf l).foldr g acc :=
  stmtsFold_eq' g l acc

theorem stmtsAll_eq (p : Stmt → Bool) (l : List Stmt) : stmtsAll p l = (stmtsOf l).all p := by
  rw [stmtsAll, stmtsFold_eq, foldr_and]

end

end LeanVM.Guest.CoreMode
