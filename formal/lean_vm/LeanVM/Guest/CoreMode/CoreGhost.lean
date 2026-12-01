/-
  LeanVM.Guest.CoreMode.CoreGhost

  Ghost words: a valuation's ghost values set (`setG`), and a function naming no ghost value
  (`ngB`), so that setting them changes none of its path's values.
-/

module

public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Guest.CoreMode.HeapBase
public import LeanVM.Core.Memory.Retemp

/-!
# Ghost words on the core route

A heap signature's ghost slot `j` is the value `V.n (GB + j)` of the function's own pass, a value its
body never names (`ngB`). So the valuation of an honest instance can be given any ghost words `gw`
(`setG σ gw`): its path and its events are the same, and only its residuals (which may name ghosts) are
to be shown at the new valuation.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (stmtsOf)

@[expose] public section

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

theorem setG_ghost0 (σ : Val) (w : E) : setG σ [w] (V.n GB) = w := by
  have h := ownG_setG (G := ({ ghosts := 1 } : HSig)) (σ := σ) (gw := [w]) rfl
  simpa [ownG, vw] using h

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

/-- **The function names no ghost value**: fewer than `GB` parameters, every value and temporary of its
body, and every value of each of its statements, below `GB`. -/
def ngB (fn : Fn) : Bool :=
  Nat.blt fn.params.length GB && (Stmt.usesList fn.body ++ Stmt.tmpsList fn.body).all (fun v ↦ Nat.blt v.idx GB) &&
    (stmtsOf fn.body).all fun s ↦ (Stmt.uses s).all fun v ↦ Nat.blt v.idx GB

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

/-- **An honest valuation with ghost words**: its path, cells and jumps the same. -/
theorem honB_setG {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ : Val} {gw : List E} (h : HonB img Cf fp σ)
    (hng : ngB Cf.fn = true) : HonB img Cf fp (setG σ gw) := by
  simp only [ngB, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hng
  obtain ⟨⟨hnp, hu⟩, hs⟩ := hng
  have hU : ∀ v ∈ Stmt.usesList Cf.fn.body, setG σ gw v = σ v := fun v hv ↦
    setG_eq (hu v (List.mem_append_left _ hv))
  have hT : ∀ v ∈ Stmt.tmpsList Cf.fn.body, setG σ gw v = σ v := fun v hv ↦
    setG_eq (hu v (List.mem_append_right _ hv))
  have hW : walk (setG σ gw) Cf.fn.body = walk σ Cf.fn.body := walk_congr _ hU
  have hin : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → (∀ e ∈ es, ∀ v ∈ e.uses, v ∈ Stmt.usesList Cf.fn.body) ∧
      (es.flatMap Ev.tmps).Sublist (Stmt.tmpsList Cf.fn.body) ∧ ∀ v ∈ vs, v ∈ Stmt.usesList Cf.fn.body := by
    intro es vs hw
    have := walk_within (σ := σ) Cf.fn.body
    rw [hw] at this
    exact this
  have hev : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, ∀ v ∈ e.uses ++ e.tmps, setG σ gw v = σ v := by
    intro es vs hw e he v hv
    obtain ⟨h1, h2, -⟩ := hin hw
    rcases List.mem_append.mp hv with hv | hv
    · exact hU v (h1 e he v hv)
    · exact hT v (h2.subset (List.mem_flatMap.mpr ⟨e, he, hv⟩))
  have hcl : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → ∀ {i : ℕ} {c : Call}, (calls es)[i]? = some c →
      ∀ v ∈ c.args ++ c.rets, setG σ gw v = σ v := by
    intro es vs hw i c hc v hv
    obtain ⟨e, he, hu'⟩ := calls_uses hc
    exact hev hw e he v (List.mem_append_left _ (hu' v hv))
  have hms : ∀ x arms, Stmt.match_ x arms ∈ stmtsOf Cf.fn.body → setG σ gw x = σ x := fun x arms hm ↦
    setG_eq (hs _ hm x (by simp [Stmt.uses]))
  have hds : ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ stmtsOf Cf.fn.body → setG σ gw x = σ x :=
    fun x fs args rets hm ↦ setG_eq (hs _ hm x (by simp [Stmt.uses]))
  have hrw : ∀ {es vs}, walk (setG σ gw) Cf.fn.body = .ret es vs → walk σ Cf.fn.body = .ret es vs := fun hw ↦ by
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
    rw [setG_eq (show (V.n k).idx < GB by show k < GB; omega)]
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
      have hpos : walk (setG σ gw) zs.pos = walk σ zs.pos := walk_congr _ fun v hv ↦ by
        obtain ⟨t, ht, hv⟩ := usesList_mem hv
        exact setG_eq (hs t (zok_stmts hz ht) v hv)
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

end

end LeanVM.Guest.CoreMode
