module

public import X86.Cfg.PoolRelWkCtr
public import X86.Cfg.PoolRelWords

/-!
# Claims: the claimed outputs taken from `shared`

* `claim_shared`: past `publish`, the outputs of a range from `counter` on are `shared` (no held range meets them:
  the held ranges are done or pending, below `counter`, `CtxOk.disj`).
* `ghost_take`: the ghost after a thread takes bytes `A` of `shared` outputs, each in a range it now holds.
* `words_ctr`: the words after the `lock xadd` on `counter`.
* `hold_wclaim`: the held ranges after a worker's claim.
* `site_wClaim` (directive 76): `claim b` to `task` of the claimed range, or to `fin` past `n`; its run continuing to
  the task's entry or to `lock decl running` (94).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem getW64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

theorem mem_set_of_ne {l : List Wk} {k : Nat} {w' a : Wk} (ha : a ∈ l) (hne : ∀ i (h : i < l.length), l[i] = a →
    i ≠ k) : a ∈ l.set k w' := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
  have hik := hne i hi he
  rw [List.mem_iff_getElem?]
  exact ⟨i, by rw [getElem?_set_ne' (Ne.symm hik).symm]; exact List.getElem?_eq_some_iff.mpr ⟨hi, he⟩⟩

/-- The pending ranges after a worker without a task gets one (or none). -/
theorem pend_set {ps : PS} {k : Nat} {w w' : Wk} (hw : ps.ws[k]? = some w) (htk : w.ph.task? = none)
    {r : Nat × Nat} (hr : r ∈ Pool.pend ps) : r ∈ Pool.pend { ps with ws := ps.ws.set k w' } := by
  unfold Pool.pend at *
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · refine List.mem_append_right _ ?_
    obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hr
    refine List.mem_filterMap.mpr ⟨a, mem_set_of_ne ha fun i hi he hik ↦ ?_, hfa⟩
    subst hik
    rw [List.getElem?_eq_getElem hi, he] at hw
    cases hw
    rw [htk] at hfa
    cases hfa

theorem pend_new {ps : PS} {k : Nat} {w w' : Wk} (hw : ps.ws[k]? = some w) {r : Nat × Nat}
    (ht : w'.ph.task? = some r) : r ∈ Pool.pend { ps with ws := ps.ws.set k w' } := by
  unfold Pool.pend
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨w', ?_, ht⟩)
  exact List.mem_iff_getElem?.mpr ⟨k, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1⟩

variable [Host]

/-- **The outputs from `counter` on are `shared`** past `publish`. -/
theorem claim_shared {c : Ctx} (hc : CtxOk c) {ps : PS} {a : Aux} {σ : CState} {g : Ghost}
    (hinv : Inv c.F.n c.T ps) (h : GhostOk c ps a σ g) (hho : HoldOk c ps a) (hpo : ps.d.post = true) {e : Nat}
    (hlt : ps.counter < e) (he : e ≤ c.F.n) {p : BitVec 64} (ho : c.F.out ps.counter e c.m0 p)
    (hm : (σ.mem.get? p).isSome) : g.own p = .shared := by
  rcases (h.out p (hc.sub _ _ p hlt he ho) hm).1 hpo with hs | ⟨j, r, hr, hor, -⟩
  · exact hs
  · have h1 := ((hinv.cover hpo).1 r (hho.sub j r hr))
    exact absurd ho (hc.disj r.1 r.2 ps.counter e p h1.1 (Nat.le_trans h1.2 (Nat.min_le_left _ _)) hlt he hor)

/-- **The ghost after a thread takes `shared` bytes `A`**, each an output of a range it holds after; the held ranges
only grow, a new one's mapped outputs all in `A`. -/
theorem ghost_take {c : Ctx} (hc : CtxOk c) {ps ps' : PS} {a a' : Aux} {σ σ' : CState} {g : Ghost} {j : Nat}
    {A : BitVec 64 → Prop} (h : GhostOk c ps a σ g) (hpo : ps.d.post = true) (hpo' : ps'.d.post = true)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome) (hws : a'.ws = a.ws)
    (hsh : ∀ p, A p → g.own p = .shared) (hA0 : ∀ p, A p → c.F.out 0 c.F.n c.m0 p)
    (hAm : ∀ p, A p → (σ.mem.get? p).isSome)
    (hAo : ∀ p, A p → ∃ r ∈ a'.hold j, c.F.out r.1 r.2 c.m0 p)
    (hsup : ∀ j' r, r ∈ a.hold j' → r ∈ a'.hold j')
    (hnew : ∀ j' r, r ∈ a'.hold j' → r ∉ a.hold j' → j' = j ∧ ∀ p, c.F.out r.1 r.2 c.m0 p →
      (σ.mem.get? p).isSome → A p) :
    GhostOk c ps' a' σ' (moveG g j A (.thread j)) := by
  have hnA : ∀ p, g.own p ≠ .shared → ¬ A p := fun p hn hA ↦ hn (hsh p hA)
  have hkeep : ∀ p, g.own p ≠ .shared → (moveG g j A (.thread j)).own p = g.own p := fun p hn ↦
    moveG_own_not (hnA p hn)
  refine
    { pool := fun p hp ↦ ?_
      num := fun p hp ↦ by rw [hkeep p (fun e ↦ by rw [h.num p hp] at e; cases e)]; exact h.num p hp
      ro := fun p hp ↦ by
        rw [hkeep p (by rw [h.ro p hp, DPh.locked_of_post hpo]; exact fun e ↦ by cases e), h.ro p hp,
          DPh.locked_of_post hpo, DPh.locked_of_post hpo']
      out := fun p ho hs ↦ ⟨fun _ ↦ ?_, fun hn ↦ by rw [hpo'] at hn; cases hn⟩
      held := fun j' r p hr ho hs ↦ ?_
      wk := fun d hd p hp ↦ by
        rw [hkeep p (fun e ↦ by rw [h.wk d (hws ▸ hd) p hp] at e; cases e)]; exact h.wk d (hws ▸ hd) p hp
      disp := fun p hp ↦ by rw [hkeep p (fun e ↦ by rw [h.disp p hp] at e; cases e)]; exact h.disp p hp
      free := fun p hn ↦ ?_
      dirty := fun j' hj' ↦ ?_
      cls := fun p hs ↦ ⟨by
          by_cases hA : A p
          · rw [moveG_own_of hA]; exact fun e ↦ by cases e
          · rw [moveG_own_not hA]; exact (h.cls p ((hdom p).symm ▸ hs)).1,
        fun _ _ _ e ↦ by rw [DPh.locked_of_post hpo'] at e; cases e⟩ }
  · exact (moveG_own_not fun hA ↦ (hc.poolApart p hp).1 (.inr (hA0 p hA))).trans (h.pool p hp)
  · have hs0 := (hdom p).symm ▸ hs
    by_cases hA : A p
    · rw [moveG_own_of hA]
      obtain ⟨r, hr, hor⟩ := hAo p hA
      exact .inr ⟨j, r, hr, hor, rfl⟩
    · rw [moveG_own_not hA]
      rcases (h.out p ho hs0).1 hpo with hs1 | ⟨j', r, hr, hor, he⟩
      · exact .inl hs1
      · exact .inr ⟨j', r, hsup j' r hr, hor, he⟩
  · have hs0 := (hdom p).symm ▸ hs
    by_cases hr0 : r ∈ a.hold j'
    · have he := h.held j' r p hr0 ho hs0
      rw [hkeep p (fun e ↦ by rw [he] at e; cases e)]
      exact he
    · obtain ⟨rfl, hA⟩ := hnew j' r hr hr0
      exact moveG_own_of (hA p ho hs0)
  · have hn0 : σ.mem.get? p = none := by
      have := hdom p
      rw [hn] at this
      cases h' : σ.mem.get? p with
      | none => rfl
      | some v => rw [h'] at this; cases this
    have hA : ¬ A p := fun hA ↦ by have := hAm p hA; rw [hn0] at this; cases this
    rw [moveG_own_not hA]
    exact h.free p hn0
  · by_cases e : j' = j
    · simp [moveG, e] at hj'
    · have : g.dirty j' = true := by simpa [moveG, e] using hj'
      have := (h.dirty j' this).2.1
      rw [this] at hpo
      cases hpo

end

end X86.Conc.Rel
