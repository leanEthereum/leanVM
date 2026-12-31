/-
  LeanVM.Guest.CoreMode.CoreGhost

  An honest valuation with ghost words: a function naming no ghost value keeps its path and its events when its ghost
  values are set (`setG`).
-/

module

public import LeanVM.Guest.CoreMode.Core
import LeanVM.Core.Memory.Retemp
public import LeanVM.Guest.CoreMode.StmtWalk
public import LeanVM.Guest.ListK

/-!
# Ghost words on the core route

A heap signature's ghost slot `j` is the value `V.n (GB + j)` of the function's own pass, a value its
body never names (`ngB`). So the valuation of an honest instance can be given any ghost words `gw`
(`setG σ gw`): its path and its events are the same, and only its residuals (which may name ghosts) are to be shown at
the new valuation.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (stmtsOf stmtsSub stmtsArms mem_stmtsOf sub_stmtsOf)

public section

/-- **A valuation with ghost words**: the values `V.n (GB + j)`, `j` below their count, hold `gw[j]`. -/
@[expose] def setG (σ : Val) (gw : List E) : Val := fun v ↦
  if v.path = [] ∧ v.tag = 0 ∧ GB ≤ v.idx then (gw[v.idx - GB]?).getD (σ v) else σ v

theorem setG_eq {σ : Val} {gw : List E} {v : V} (h : v.idx < GB) : setG σ gw v = σ v := by
  unfold setG
  split_ifs with h'
  · omega
  · rfl

theorem ownG_setG {σ : Val} {gw : List E} {G : HSig} (h : gw.length = G.ghosts) : ownG G (setG σ gw) = gw := by
  refine List.ext_getElem (by simp [ownG, h]) fun j h1 h2 ↦ ?_
  simp only [ownG, List.getElem_map, List.getElem_range, vw, setG, V.n]
  simp [h2]

end

@[expose] public section

variable {κ : ℕ}

/-- The values and temporaries a statement names itself, those of the statements nested in it apart. -/
def ownVars : Stmt → List V
  | .atom a => atomUses a ++ atomTmps a
  | .ite c _ _ => [c]
  | .match_ x _ => [x]
  | .call _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: (args ++ rets)
  | .ret vs => vs

/-- A value below `GB`. -/
def ltGB (v : V) : Bool := Nat.blt v.idx GB

/-- An atom's values and temporaries below `GB`, tested in place (`ngStmtG_eq`). -/
noncomputable def ngAtomG (a : Atom) : Bool :=
  Atom.casesOn (motive := fun _ ↦ Bool) a (fun d _ ↦ ltGB d) (fun d a b ↦ ltGB d && ltGB a && ltGB b)
    (fun d a b ↦ ltGB d && ltGB a && ltGB b) (fun d s ↦ ltGB d && ltGB s) (fun d p _ ↦ ltGB d && ltGB p)
    (fun a b ↦ ltGB a && ltGB b) (fun x i p ↦ ltGB x && ltGB i && ltGB p)
    (fun x y t1 t2 k ↦ ltGB x && ltGB y && ltGB k && ltGB t1 && ltGB t2) (fun a b ↦ ltGB a && ltGB b)
    (fun ins outs _ ↦ ListK.allK ins ltGB && ListK.allK outs ltGB)
    (fun p run ↦ ltGB p && ListK.allK run ltGB)
    (fun h ↦ ListK.allK (hintUses h) ltGB) (fun t p ↦ ltGB p && ltGB t)

/-- **A statement's own values below `GB`** (`ownVars`), tested in place rather than listed (`ngStmtG_eq`). -/
noncomputable def ngStmtG (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s ngAtomG (fun c _ _ ↦ ltGB c) (fun x _ ↦ ltGB x)
    (fun _ args rets ↦ ListK.allK args ltGB && ListK.allK rets ltGB) (fun c _ args ↦ ltGB c && ListK.allK args ltGB)
    (fun x _ args rets ↦ ltGB x && ListK.allK args ltGB && ListK.allK rets ltGB) (fun vs ↦ ListK.allK vs ltGB)

theorem ngStmtG_eq (s : Stmt) : ngStmtG s = (ownVars s).all ltGB := by
  cases s with
  | atom a => cases a <;> simp [ngStmtG, ngAtomG, ownVars, atomUses, atomTmps, ListK.allK_eq, Bool.and_assoc]
  | _ => simp [ngStmtG, ownVars, ListK.allK_eq, Bool.and_assoc]

/-- **The function names no ghost value**: fewer than `GB` parameters, and every value and temporary each statement
of its body names, below `GB`: one walk of the statements by the recursor (`ngB_spec`). -/
noncomputable def ngB (fn : Fn) : Bool :=
  Nat.blt fn.params.length GB && stmtsAll ngStmtG fn.body

mutual
/-- A value or temporary a statement names, its nested ones' included, is one some statement within it names itself. -/
theorem ownVars_of {v : V} : ∀ {s : Stmt}, v ∈ Stmt.uses s ∨ v ∈ Stmt.tmps s → ∃ t ∈ stmtsOf [s], v ∈ ownVars t
  | .atom a, h => ⟨_, mem_stmtsOf List.mem_cons_self, by
      simpa [ownVars, Stmt.uses, Stmt.tmps] using h⟩
  | .ite c z n, h => by
    have hz : ∀ {t}, t ∈ stmtsOf z → t ∈ stmtsOf [.ite c z n] := fun ht ↦ by simp [stmtsOf, stmtsSub, ht]
    have hn : ∀ {t}, t ∈ stmtsOf n → t ∈ stmtsOf [.ite c z n] := fun ht ↦ by simp [stmtsOf, stmtsSub, ht]
    simp only [Stmt.uses, Stmt.tmps, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h | h) | h | h
    · exact ⟨_, mem_stmtsOf List.mem_cons_self, by simp [ownVars]⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := z) (Or.inl h); exact ⟨t, hz ht, hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := n) (Or.inl h); exact ⟨t, hn ht, hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := z) (Or.inr h); exact ⟨t, hz ht, hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := n) (Or.inr h); exact ⟨t, hn ht, hv⟩
  | .match_ x arms, h => by
    have ha : ∀ {t}, t ∈ stmtsArms arms → t ∈ stmtsOf [.match_ x arms] := fun ht ↦ by simp [stmtsOf, stmtsSub, ht]
    simp only [Stmt.uses, Stmt.tmps, List.mem_cons] at h
    rcases h with (rfl | h) | h
    · exact ⟨_, mem_stmtsOf List.mem_cons_self, by simp [ownVars]⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofArms (as := arms) (Or.inl h); exact ⟨t, ha ht, hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofArms (as := arms) (Or.inr h); exact ⟨t, ha ht, hv⟩
  | .call f args rets, h => ⟨_, mem_stmtsOf List.mem_cons_self, by simpa [ownVars, Stmt.uses, Stmt.tmps] using h⟩
  | .callIf c f args, h => ⟨_, mem_stmtsOf List.mem_cons_self, by simpa [ownVars, Stmt.uses, Stmt.tmps] using h⟩
  | .dispatch x t args rets, h => ⟨_, mem_stmtsOf List.mem_cons_self, by
      simpa [ownVars, Stmt.uses, Stmt.tmps] using h⟩
  | .ret vs, h => ⟨_, mem_stmtsOf List.mem_cons_self, by simpa [ownVars, Stmt.uses, Stmt.tmps] using h⟩

/-- `ownVars_of` for a block. -/
theorem ownVars_ofList {v : V} : ∀ {l : List Stmt}, v ∈ Stmt.usesList l ∨ v ∈ Stmt.tmpsList l →
    ∃ t ∈ stmtsOf l, v ∈ ownVars t
  | [], h => by simp [Stmt.usesList, Stmt.tmpsList] at h
  | s :: l, h => by
    simp only [Stmt.usesList, Stmt.tmpsList, List.mem_append] at h
    rcases h with (h | h) | (h | h)
    · obtain ⟨t, ht, hv⟩ := ownVars_of (s := s) (Or.inl h)
      exact ⟨t, by simp only [stmtsOf, List.mem_cons, List.mem_append, List.append_nil] at ht ⊢; tauto, hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := l) (Or.inl h)
      exact ⟨t, by simp [stmtsOf, ht], hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_of (s := s) (Or.inr h)
      exact ⟨t, by simp only [stmtsOf, List.mem_cons, List.mem_append, List.append_nil] at ht ⊢; tauto, hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := l) (Or.inr h)
      exact ⟨t, by simp [stmtsOf, ht], hv⟩

/-- `ownVars_of` for arms. -/
theorem ownVars_ofArms {v : V} : ∀ {as : List (List Stmt)}, v ∈ Stmt.usesArms as ∨ v ∈ Stmt.tmpsArms as →
    ∃ t ∈ stmtsArms as, v ∈ ownVars t
  | [], h => by simp [Stmt.usesArms, Stmt.tmpsArms] at h
  | a :: as, h => by
    simp only [Stmt.usesArms, Stmt.tmpsArms, List.mem_append] at h
    rcases h with (h | h) | (h | h)
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := a) (Or.inl h)
      exact ⟨t, by simp [stmtsArms, ht], hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofArms (as := as) (Or.inl h)
      exact ⟨t, by simp [stmtsArms, ht], hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofList (l := a) (Or.inr h)
      exact ⟨t, by simp [stmtsArms, ht], hv⟩
    · obtain ⟨t, ht, hv⟩ := ownVars_ofArms (as := as) (Or.inr h)
      exact ⟨t, by simp [stmtsArms, ht], hv⟩
end

/-- **What `ngB` says**: fewer than `GB` parameters, every value and temporary of the body, and every value of each
of its statements, below `GB`. -/
theorem ngB_spec {fn : Fn} (h : ngB fn = true) :
    (fn.params.length < GB ∧ ∀ v ∈ Stmt.usesList fn.body ++ Stmt.tmpsList fn.body, v.idx < GB) ∧
      ∀ s ∈ stmtsOf fn.body, ∀ v ∈ Stmt.uses s, v.idx < GB := by
  simp only [ngB, ngStmtG_eq, ltGB, Bool.and_eq_true, Nat.blt_eq, stmtsAll_eq, List.all_eq_true] at h
  obtain ⟨hp, hs⟩ := h
  refine ⟨⟨hp, fun v hv ↦ ?_⟩, fun s hs' v hv ↦ ?_⟩
  · obtain ⟨t, ht, hvt⟩ := ownVars_ofList (List.mem_append.mp hv)
    exact hs t ht v hvt
  · obtain ⟨t, ht, hvt⟩ := ownVars_of (s := s) (Or.inl hv)
    simp only [stmtsOf, List.mem_cons, List.append_nil] at ht
    rcases ht with rfl | ht
    · exact hs t hs' v hvt
    · exact hs t (sub_stmtsOf hs' ht) v hvt

end

end LeanVM.Guest.CoreMode
