/-
  LeanVM.Guest.CoreMode.CoreGhost

  An honest valuation with ghost words: a function naming no ghost value keeps every fact of
  `HonB` (`HonF` but its residuals and linked cells) when its ghost values are set (`setG`).
-/

module

public import LeanVM.Guest.CoreMode.Core
import LeanVM.Guest.Memory.Retemp
public import LeanVM.Guest.CoreMode.StmtWalk
public import LeanVM.Guest.ListK
import LeanVM.Guest.Bridge.JumpCellsSound

/-!
# Ghost words on the core route

A heap signature's ghost slot `j` is the value `V.n (GB + j)` of the function's own pass, a value its
body never names (`ngB`). So the valuation of an honest instance can be given any ghost words `gw`
(`setG σ gw`): its path, its events, its cells and its jumps are the same (`honB_setG`), and only its
residuals (which may name ghosts) and its linked cells (`GlF`, which pin the ghost words to the caller's
cells) are to be shown at the new valuation.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (stmtsOf stmtsSub stmtsArms Zip zok_stmts mem_stmtsOf sub_stmtsOf)

public section

/-- **A valuation with ghost words**: the values `V.n (GB + j)`, `j` below their count, hold `gw[j]`. -/
def setG (σ : Val) (gw : List E) : Val := fun v ↦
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

/-- A heap hint's pointer is a value it names. -/
theorem hintHeap_uses {h : Hint} {p : V} {off len : ℕ} (hh : hintHeap h = some (p, off, len)) : p ∈ hintUses h := by
  cases h <;> simp only [hintHeap] at hh <;> (try split at hh) <;> simp_all [hintUses, destUses]

/-- An event's check depends only on the values it names. -/
theorem holds_congr {rd : Reader} {σ σ' : Val} {e : Ev} (h : ∀ v ∈ e.uses ++ e.tmps, σ' v = σ v) :
    e.Holds rd σ' ↔ e.Holds rd σ := by
  cases e with
  | atom a => exact Memory.atom_holds_congr a h
  | inK c => simp only [Ev.Holds, h c (by simp [Ev.uses])]
  | call _ _ _ => exact Iff.rfl
  | skip _ _ => exact Iff.rfl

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

/-- A value below `B`. -/
def ltB (B : ℕ) (v : V) : Bool := Nat.blt v.idx B

/-- An atom's values and temporaries below `B`, tested in place (`ngStmtB_eq`). -/
noncomputable def ngAtomB (B : ℕ) (a : Atom) : Bool :=
  Atom.casesOn (motive := fun _ ↦ Bool) a (fun d _ ↦ ltB B d) (fun d a b ↦ ltB B d && ltB B a && ltB B b)
    (fun d a b ↦ ltB B d && ltB B a && ltB B b) (fun d s ↦ ltB B d && ltB B s) (fun d p _ ↦ ltB B d && ltB B p)
    (fun a b ↦ ltB B a && ltB B b) (fun x i p ↦ ltB B x && ltB B i && ltB B p)
    (fun x y t1 t2 k ↦ ltB B x && ltB B y && ltB B k && ltB B t1 && ltB B t2) (fun a b ↦ ltB B a && ltB B b)
    (fun ins outs _ _ ↦ ListK.allK ins (ltB B) && ListK.allK outs (ltB B))
    (fun ins outs _ ↦ ListK.allK ins (ltB B) && ListK.allK outs (ltB B))
    (fun p run ↦ ltB B p && ListK.allK run (ltB B))
    (fun h ↦ ListK.allK (hintUses h) (ltB B)) (fun t p ↦ ltB B p && ltB B t)

/-- **A statement's own values below `B`** (`ownVars`), tested in place rather than listed (`ngStmtB_eq`). -/
noncomputable def ngStmtB (B : ℕ) (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (ngAtomB B) (fun c _ _ ↦ ltB B c) (fun x _ ↦ ltB B x)
    (fun _ args rets ↦ ListK.allK args (ltB B) && ListK.allK rets (ltB B))
    (fun c _ args ↦ ltB B c && ListK.allK args (ltB B))
    (fun x _ args rets ↦ ltB B x && ListK.allK args (ltB B) && ListK.allK rets (ltB B)) (fun vs ↦ ListK.allK vs (ltB B))

theorem ngStmtB_eq (B : ℕ) (s : Stmt) : ngStmtB B s = (ownVars s).all (ltB B) := by
  cases s with
  | atom a => cases a <;> simp [ngStmtB, ngAtomB, ownVars, atomUses, atomTmps, ListK.allK_eq, Bool.and_assoc]
  | _ => simp [ngStmtB, ownVars, ListK.allK_eq, Bool.and_assoc]

/-- **The function names no value from `B` on**: fewer than `B` parameters, and every value and temporary each
statement of its body names, below `B`: one walk of the statements by the recursor (`ngBB_spec`). -/
noncomputable def ngBB (B : ℕ) (fn : Fn) : Bool :=
  Nat.blt fn.params.length B && stmtsAll (ngStmtB B) fn.body

/-- **The function names no ghost value** (`ngBB` at `GB`). -/
noncomputable abbrev ngB (fn : Fn) : Bool := ngBB GB fn

theorem calls_uses {es : List Ev} {i : ℕ} {c : Call} (h : (calls es)[i]? = some c) :
    ∃ e ∈ es, ∀ v ∈ c.args ++ c.rets, v ∈ e.uses := by
  have hm : c ∈ calls es := List.mem_of_getElem? h
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hm
  refine ⟨e, he, fun v hv ↦ ?_⟩
  cases e with
  | call f a r =>
    simp only [Ev.call?, Option.some.injEq] at hc
    subst hc
    simpa [Ev.uses] using hv
  | skip f a =>
    simp only [Ev.call?, Option.some.injEq] at hc
    subst hc
    simpa [Ev.uses] using hv
  | atom _ => simp [Ev.call?] at hc
  | inK _ => simp [Ev.call?] at hc

theorem usesList_mem {v : V} : ∀ {l : List Stmt}, v ∈ Stmt.usesList l → ∃ t ∈ l, v ∈ Stmt.uses t
  | [], h => by simp [Stmt.usesList] at h
  | s :: l, h => by
    rw [Stmt.usesList, List.mem_append] at h
    rcases h with h | h
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨t, ht, h⟩ := usesList_mem h
      exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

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

/-- **What `ngBB B` says**: fewer than `B` parameters, every value and temporary of the body, and every value of each
of its statements, below `B`. -/
theorem ngBB_spec {B : ℕ} {fn : Fn} (h : ngBB B fn = true) :
    (fn.params.length < B ∧ ∀ v ∈ Stmt.usesList fn.body ++ Stmt.tmpsList fn.body, v.idx < B) ∧
      ∀ s ∈ stmtsOf fn.body, ∀ v ∈ Stmt.uses s, v.idx < B := by
  simp only [ngBB, ngStmtB_eq, ltB, Bool.and_eq_true, Nat.blt_eq, stmtsAll_eq, List.all_eq_true] at h
  obtain ⟨hp, hs⟩ := h
  refine ⟨⟨hp, fun v hv ↦ ?_⟩, fun s hs' v hv ↦ ?_⟩
  · obtain ⟨t, ht, hvt⟩ := ownVars_ofList (List.mem_append.mp hv)
    exact hs t ht v hvt
  · obtain ⟨t, ht, hvt⟩ := ownVars_of (s := s) (Or.inl hv)
    simp only [stmtsOf, List.mem_cons, List.append_nil] at ht
    rcases ht with rfl | ht
    · exact hs t hs' v hvt
    · exact hs t (sub_stmtsOf hs' ht) v hvt

theorem ngB_spec {fn : Fn} (h : ngB fn = true) :
    (fn.params.length < GB ∧ ∀ v ∈ Stmt.usesList fn.body ++ Stmt.tmpsList fn.body, v.idx < GB) ∧
      ∀ s ∈ stmtsOf fn.body, ∀ v ∈ Stmt.uses s, v.idx < GB :=
  ngBB_spec h

/-- **An honest valuation changed only from `B` on**, the function naming no value from `B` on: its path, cells and
jumps the same. -/
theorem honB_agree {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ σ' : Val} {B : ℕ} (h : HonB img Cf fp σ)
    (hng : ngBB B Cf.fn = true) (hag : ∀ v : V, v.idx < B → σ' v = σ v) : HonB img Cf fp σ' := by
  obtain ⟨⟨hnp, hu⟩, hs⟩ := ngBB_spec hng
  have hU : ∀ v ∈ Stmt.usesList Cf.fn.body, σ' v = σ v := fun v hv ↦
    hag v (hu v (List.mem_append_left _ hv))
  have hT : ∀ v ∈ Stmt.tmpsList Cf.fn.body, σ' v = σ v := fun v hv ↦
    hag v (hu v (List.mem_append_right _ hv))
  have hW : walk σ' Cf.fn.body = walk σ Cf.fn.body := walk_congr _ hU
  have hin : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → (∀ e ∈ es, ∀ v ∈ e.uses, v ∈ Stmt.usesList Cf.fn.body) ∧
      (es.flatMap Ev.tmps).Sublist (Stmt.tmpsList Cf.fn.body) ∧ ∀ v ∈ vs, v ∈ Stmt.usesList Cf.fn.body := by
    intro es vs hw
    have := walk_within (σ := σ) Cf.fn.body
    rw [hw] at this
    exact this
  have hev : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, ∀ v ∈ e.uses ++ e.tmps, σ' v = σ v := by
    intro es vs hw e he v hv
    obtain ⟨h1, h2, -⟩ := hin hw
    rcases List.mem_append.mp hv with hv | hv
    · exact hU v (h1 e he v hv)
    · exact hT v (h2.subset (List.mem_flatMap.mpr ⟨e, he, hv⟩))
  have hcl : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → ∀ {i : ℕ} {c : Call}, (calls es)[i]? = some c →
      ∀ v ∈ c.args ++ c.rets, σ' v = σ v := by
    intro es vs hw i c hc v hv
    obtain ⟨e, he, hu'⟩ := calls_uses hc
    exact hev hw e he v (List.mem_append_left _ (hu' v hv))
  have hms : ∀ x arms, Stmt.match_ x arms ∈ stmtsOf Cf.fn.body → σ' x = σ x := fun x arms hm ↦
    hag _ (hs _ hm x (by simp [Stmt.uses]))
  have hds : ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ stmtsOf Cf.fn.body → σ' x = σ x :=
    fun x fs args rets hm ↦ hag _ (hs _ hm x (by simp [Stmt.uses]))
  have hrw : ∀ {es vs}, walk (σ') Cf.fn.body = .ret es vs → walk σ Cf.fn.body = .ret es vs := fun hw ↦ by
    rw [← hW]; exact hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.main⟩
  · obtain ⟨es, vs, rd, hw, hh⟩ := h.path
    exact ⟨es, vs, rd, by rw [hW]; exact hw, fun e he ↦ (holds_congr (hev hw e he)).mpr (hh e he)⟩
  · intro es vs hw a p ha hp
    have hw' := hrw hw
    have hpu : p ∈ (Ev.atom a).uses := by
      cases a with
      | load d p' off =>
        simp only [ptrOf, Option.some.injEq] at hp
        subst hp
        simp [Ev.uses, atomUses]
      | hint hn =>
        simp only [ptrOf, Option.map_eq_some_iff] at hp
        obtain ⟨⟨p', off, len⟩, hh, rfl⟩ := hp
        simpa [Ev.uses, atomUses] using hintHeap_uses hh
      | _ => simp [ptrOf] at hp
    rw [hev hw' _ ha p (List.mem_append_left _ hpu)]
    exact h.ptr es vs hw' a p ha hp
  · intro hn es vs hw p r rs ha
    have hw' := hrw hw
    rw [hev hw' _ ha p (List.mem_append_left _ (by simp [Ev.uses, atomUses]))]
    exact h.fa hn es vs hw' p r rs ha
  · intro k hk
    rw [hag _ (show (V.n k).idx < B by show k < B; omega)]
    exact h.par k hk
  · intro es vs hw v hv
    have hw' := hrw hw
    rw [hU v ((hin hw').2.2 v hv)]
    exact h.rets es vs hw' v hv
  · intro es vs hw k hk
    have hw' := hrw hw
    rw [hU _ ((hin hw').2.2 _ (List.getElem_mem hk))]
    exact h.retc es vs hw' k hk
  · intro es vs hw i c q s hc htk hs'
    have hw' := hrw hw
    obtain ⟨kfp, h1, h2, h3, h4, h5⟩ := h.kid es vs hw' i c q s hc htk hs'
    refine ⟨kfp, h1, h2, h3, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hcl hw' hc _ (List.mem_append_left _ (List.getElem_mem hk))]; exact h4 k hk
    · rw [hcl hw' hc _ (List.mem_append_right _ (List.getElem_mem hk))]; exact h5 k hk
  · intro es vs hw
    exact h.tgt es vs (hrw hw)
  · obtain ⟨hz, hnz, hself, hpc, hcond, harm, hsel, hdsel⟩ := h.jc
    refine ⟨hz, hnz, hself, hpc, fun es vs hw c hc ↦ ?_, fun x arms hm od a ha hax k t hk ht ↦ ?_,
      fun x arms rest pre es vs hin hb hp ↦ ?_, fun es vs hw x fs args rets hm ↦ ?_⟩
    · have hw' := hrw hw
      rw [hev hw' _ hc c (by simp [Ev.uses])]
      exact hcond es vs hw' c hc
    · rw [hms x arms hm] at hk
      exact harm x arms hm od a ha hax k t hk ht
    · obtain ⟨zs, ss, hz, hc, rfl⟩ := hin
      rw [← Zip.pos_head hc] at hp
      have hpos : walk (σ') zs.pos = walk σ zs.pos := walk_congr _ fun v hv ↦ by
        obtain ⟨t, ht, hv⟩ := usesList_mem hv
        exact hag _ (hs t (zok_stmts hz ht) v hv)
      have hm : Stmt.match_ x arms ∈ stmtsOf Cf.fn.body :=
        zok_stmts hz (by rw [Zip.pos, hc]; exact List.mem_append_left _ List.mem_cons_self)
      rw [hms x arms hm]
      exact hsel x arms _ pre es vs ⟨zs, ss, hz, hc, rfl⟩ (hrw hb) (by rw [← Zip.pos_head hc, ← hpos]; exact hp)
    · rw [hds x fs args rets hm]
      exact hdsel es vs (hrw hw) x fs args rets hm
  · intro es vs hw e he
    have hw' := hrw hw
    exact (holds_congr (hev hw' e he)).mpr (h.holds es vs hw' e he)
  · intro es vs hw i c hc hl off oc od q hoff hoc hod hq hf hnx
    have hw' := hrw hw
    obtain ⟨S, hS0, hS, h1, h2, h3, h4⟩ := h.tail es vs hw' i c hc hl off oc od q hoff hoc hod hq hf hnx
    refine ⟨S, hS0, hS, h1, h2, h3, fun k hk ↦ ?_⟩
    rw [hcl hw' hc _ (List.mem_append_left _ (List.getElem_mem hk))]
    exact h4 k hk


/-- **An honest valuation with ghost words**: its path, cells and jumps the same. -/
theorem honB_setG {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ : Val} {gw : List E} (h : HonB img Cf fp σ)
    (hng : ngB Cf.fn = true) : HonB img Cf fp (setG σ gw) :=
  honB_agree h hng fun _ hv ↦ setG_eq hv
end

end LeanVM.Guest.CoreMode
