/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Lemmas

  **What closure 1's parts share**: the Model's prefix of weights (`wsOf`) at its ends and its step, the stop
  inequalities that turn a callee's `¬ Room` at the cuts' bound into the closure's (`closure1P`), and a scoped
  callee's top on return (`hi_scoped`: entered at `hi ≤ τ_c`, it returns at `hi' ≤ τ_c`, with or without room).

  ## Main results

  * `wsOf_succ`, `wsOf_length`, `basis_of_wsOf`, `basis_none_of`
  * `stackWeightP_le`, `room_of_ring`, `room_of_above`, `room_of_placed`, `room_of_buf`
  * `hi_scoped`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Parts

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

/-! ## The Model's weights -/

/-- **One claim more**: claim `k`'s weight appended. -/
theorem wsOf_succ {cs : List (Model.StackWeightRust × E)} {pt ws : List E} {k : Nat} (hk : k < cs.length) {v : E}
    (h : wsOf cs pt k = some ws) (hv : cs[k].1.evaluate pt = some v) : wsOf cs pt (k + 1) = some (ws ++ [v]) := by
  unfold wsOf at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mapM_append, h]
  simp [hv]

/-- `wsOf` keeps the length of the prefix. -/
theorem wsOf_length {cs : List (Model.StackWeightRust × E)} {pt ws : List E} {k : Nat} (hk : k ≤ cs.length)
    (h : wsOf cs pt k = some ws) : ws.length = k := by
  unfold wsOf at h
  have key : ∀ (l : List (Model.StackWeightRust × E)) (ws : List E),
      l.mapM (fun c ↦ c.1.evaluate pt) = some ws → ws.length = l.length := by
    intro l
    induction l with
    | nil => intro ws h; simp at h; simp [← h]
    | cons c l ih =>
      intro ws h
      rw [List.mapM_cons] at h
      cases hv : c.1.evaluate pt <;> cases hl : l.mapM (fun c ↦ c.1.evaluate pt) <;> simp [hv, hl] at h
      subst h
      simp [ih _ hl]
  rw [key _ _ h, List.length_take]; omega

/-- **Every claim's weight**: `basisRust` is `dot` of `scales` and the weights. -/
theorem basis_of_wsOf {cs : List (Model.StackWeightRust × E)} {scales pt ws : List E}
    (h : wsOf cs pt cs.length = some ws) : basisRust cs scales pt = Model.dotRust scales ws := by
  unfold wsOf at h; rw [List.take_length] at h; simp [basisRust, h]

/-- **A failing claim fails `basisRust`.** -/
theorem basis_none_of {cs : List (Model.StackWeightRust × E)} {scales pt ws : List E} {k : Nat}
    (hk : k < cs.length) (h : wsOf cs pt k = some ws) (hv : cs[k].1.evaluate pt = none) :
    basisRust cs scales pt = none := by
  have : cs.mapM (fun c ↦ c.1.evaluate pt) = none := by
    rw [← List.take_append_drop (k + 1) cs, List.mapM_append, List.take_add_one, List.getElem?_eq_getElem hk,
      Option.toList_some, List.mapM_append]
    unfold wsOf at h; rw [h]; simp [hv]
  simp [basisRust, this]

/-! ## The stops -/

/-- A claim's peak is at most the claims' sum. -/
theorem stackWeightP_le {cs : List (Model.StackWeightRust × E)} {k : Nat} (hk : k < cs.length) (n : Nat) :
    stackWeightP n cs[k].1 ≤ (cs.map fun c => stackWeightP n c.1).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))

/-- **The weights' buffer's failure** at the entry's bound is the closure's. -/
theorem room_of_buf {ae : AllocEnv} {τ n : Nat} {cs : List (Model.StackWeightRust × E)}
    (h : ¬ Room ae τ (wδ cs.length)) : ¬ Room ae τ (closure1P n cs) := by
  unfold Room closure1P wδ at *; omega

/-- **A ring claim's no-room** at the cuts' bound is the closure's. -/
theorem room_of_ring {ae : AllocEnv} {τ n : Nat} {cs : List (Model.StackWeightRust × E)} {k : Nat}
    (hk : k < cs.length) {w : Model.RingWeightRust} (hw : cs[k].1 = .ring w)
    (h : ¬ Room ae (τ + wδ cs.length) (ringEvalP w)) : ¬ Room ae τ (closure1P n cs) := by
  have := stackWeightP_le hk n
  have e : stackWeightP n cs[k].1 = ringEvalP w := by rw [hw]; rfl
  unfold Room closure1P wδ at *; omega

/-- **A placed claim's `eq_above` no-room** at the cuts' bound is the closure's. -/
theorem room_of_above {ae : AllocEnv} {τ n : Nat} {cs : List (Model.StackWeightRust × E)} {k : Nat}
    (hk : k < cs.length) {pl : Model.PlacementRust} {w : Model.RingWeightRust} (hw : cs[k].1 = .placedRing pl w)
    (h : ¬ Room ae (τ + wδ cs.length) (eqAboveP (n - pl.variableCount))) : ¬ Room ae τ (closure1P n cs) := by
  have := stackWeightP_le hk n
  have e : stackWeightP n cs[k].1 = eqAboveP (n - pl.variableCount) + ringEvalP w := by rw [hw]; rfl
  unfold Room closure1P wδ at *; omega

/-- **A placed claim's evaluation no-room** at the cuts' bound is the closure's. -/
theorem room_of_placed {ae : AllocEnv} {τ n : Nat} {cs : List (Model.StackWeightRust × E)} {k : Nat}
    (hk : k < cs.length) {pl : Model.PlacementRust} {w : Model.RingWeightRust} (hw : cs[k].1 = .placedRing pl w)
    (h : ¬ Room ae (τ + wδ cs.length) (ringEvalP w)) : ¬ Room ae τ (closure1P n cs) := by
  have := stackWeightP_le hk n
  have e : stackWeightP n cs[k].1 = eqAboveP (n - pl.variableCount) + ringEvalP w := by rw [hw]; rfl
  unfold Room closure1P wδ at *; omega

/-! ## A scoped callee's top -/

/-- **A scoped callee entered at `hi ≤ τc` returns at `hi' ≤ τc`**, with or without room: `PostRel.hi_le` where
`τc ≤ top`, else the heap's top (`Canon.hi_le_top`). -/
theorem hi_scoped {ae : AllocEnv} {h h' : LHeap} {live live' : List Hole} {τc : Nat} (hbt : ae.bottom ≤ ae.top)
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τc) (hg' : GhostOk ae h' live') (hr : PostRel live [] τc 0 live') :
    h'.list.hi ≤ τc := by
  by_cases hroom : τc + 0 ≤ ae.top
  · have hb : ae.bottom ≤ τc := by
      have := GhostOk.bottom_le_hi hg hbt
      rw [hg.1] at this; omega
    exact hr.hi_le hg hτ hg' hroom hb
  · have := hg'.2.2.1.hi_le_top
    rw [hg'.2.1] at this
    omega

end Rv64mc.ProofF.Whir.Closure1
