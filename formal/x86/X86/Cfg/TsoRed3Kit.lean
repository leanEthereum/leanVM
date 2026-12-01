module

public import X86.Cfg.TsoRed3Sim

/-!
# The reduction's kit: threads up to their carried memory, a replayed step's memory, a disciplined replay

* `Thread.eq_of_norm`: threads with equal `norm` differ only in the memory they carry, which no view, `accOf`,
  `written`, `entryOf` or `CState.after` reads (all `rfl` after the rewrite).
* `RStep.mem`: a replayed step's memory is the old one with its entry stored (`KrakenKeeps`, `KrakenStores`).
* `Replay.ok`: outside the goal every replayed step is disciplined: its entry is its thread's or an atomic store to
  its own and shared bytes.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- A thread carrying memory `d`. -/
def Thread.withDmem (t : Thread) (d : DataMem) : Thread := { t with cpu := { t.cpu with dmem := d } }

theorem Thread.eq_of_norm {t t' : Thread} (h : t.norm = t'.norm) : t = t'.withDmem t.cpu.dmem := by
  obtain ⟨⟨r, z, s, df, d⟩, pc, st, sp⟩ := t
  obtain ⟨⟨r', z', s', df', d'⟩, pc', st', sp'⟩ := t'
  simp only [Thread.norm, Thread.mk.injEq, MachineData.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, rfl, rfl, rfl⟩ := h
  rfl

/-- Equal threads up to carried memory, from equal normalized thread maps. -/
theorem normThreads_some {ts ts' : Nat → Option Thread} (h : normThreads ts = normThreads ts') {j : Nat}
    {t : Thread} (ht : ts j = some t) : ∃ t', ts' j = some t' ∧ t = t'.withDmem t.cpu.dmem := by
  have h' := congrFun h j
  simp only [normThreads, ht, Option.map_some] at h'
  cases ht' : ts' j with
  | none => rw [ht'] at h'; cases h'
  | some t' =>
    rw [ht', Option.map_some, Option.some.injEq] at h'
    exact ⟨t', rfl, Thread.eq_of_norm h'⟩

variable [Host]

/-- A byte not written keeps its value. -/
theorem eq_of_written_false {t : Thread} {V D : DataMem} {p : BitVec 64} (h : written t V D p = false) :
    D[p]? = V[p]? := by
  simp only [written, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h
  exact h.2

/-- **A replayed step stores its entry**: its memory is the old one with the entry's bytes. -/
theorem RStep.mem (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {i : Nat} {e : Entry}
    {x x' : CState × Ghost} (h : RStep O i e x x') : x'.1.mem = x.1.mem ∪ e.bytes := by
  obtain ⟨t, s0, _, _, _, _, ho, rfl, rfl⟩ := h
  have hk : Kept (restrictTo x.1.mem (accOf x.2 i t)) s0.data.dmem := (ho.2 _ (hK _ _ ho.1)).1
  have hw := (ho.2 _ (hS t _ _ ho.1).1).2
  apply ExtHashMap.ext_getElem?
  intro p
  show (restrictTo x.1.mem (fun p ↦ ¬ accOf x.2 i t p) ∪ s0.data.dmem)[p]? = _
  rw [ExtHashMap.getElem?_union, ExtHashMap.getElem?_union]
  simp only [entryOf, ExtHashMap.getElem?_filter']
  by_cases ha : accOf x.2 i t p
  · rw [getElem?_restrictTo_of_not (A := fun p ↦ ¬ accOf x.2 i t p) (fun h ↦ h ha), Option.or_none]
    cases hwp : written t (restrictTo x.1.mem (accOf x.2 i t)) s0.data.dmem p
    · rw [eq_of_written_false hwp, getElem?_restrictTo_of ha]
      cases x.1.mem[p]? <;> simp
    · cases hd : s0.data.dmem[p]? with
      | some v => rfl
      | none =>
        have hm := hk p (ExtHashMap.mem_iff_isSome_getElem?.mp (hw p hwp))
        change (s0.data.dmem[p]?).isSome = true at hm
        rw [hd] at hm
        cases hm
  · rw [getElem?_restrictTo_of (A := fun p ↦ ¬ accOf x.2 i t p) ha]
    cases hd : s0.data.dmem[p]? with
    | none => simp
    | some v =>
      have hwp : written t (restrictTo x.1.mem (accOf x.2 i t)) s0.data.dmem p = true := by
        simp only [written, hd, getElem?_restrictTo_of_not ha, ne_eq, reduceCtorEq, not_false_eq_true,
          decide_true, Bool.or_true]
      have := hw p hwp
      rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_restrictTo_of_not ha] at this
      cases this

/-- A disciplined entry: its thread's, or an atomic store to its thread's and shared bytes. -/
def OkEntry (g : Ghost) (i : Nat) (e : Entry) : Prop :=
  OwnedEntry g i e ∨ (e.atomic ∧ ∀ p, p ∈ e.bytes → g.own p = .thread i ∨ g.own p = .shared)

omit [Host] in
theorem OkEntry.bytes {g : Ghost} {i : Nat} {e : Entry} (h : OkEntry g i e) {p : BitVec 64} (hp : p ∈ e.bytes) :
    g.own p = .thread i ∨ g.own p = .shared := by
  rcases h with h | h
  · exact .inl (h p hp)
  · exact h.2 p hp

/-- **A replay outside `Q` from a derivation's state is disciplined.** -/
theorem Replay.ok {O : Oracle} {Q : CState × Ghost → Prop} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : Replay O x l y) (hq : ∀ l1 l2 z, l = l1 ++ l2 → Replay O x l1 z → Replay O z l2 y → ¬ Q z)
    (he : Eventually (dstep3 O) Q x) : ∀ i e, (i, e) ∈ l → OkEntry x.2 i e := by
  induction h with
  | nil => intro _ _ h; cases h
  | cons x x1 y i e l hs hr ih =>
    have hq0 := hq [] _ x rfl (.nil _) (.cons _ _ _ _ _ _ hs hr)
    obtain ⟨mid, ht, hm⟩ : ∃ mid, dstep3 O x mid ∧ ∀ m, mid m → Eventually (dstep3 O) Q m := by
      cases he with
      | done _ h => exact absurd h hq0
      | step _ mid ht hm => exact ⟨mid, ht, hm⟩
    have hown : x1.2.own = x.2.own := hs.own
    intro i' e' hm'
    rcases List.mem_cons.mp hm' with heq | hm'
    · cases heq
      obtain ⟨t, s0, ht0, hst, hx, hl, ho, rfl, -⟩ := hs
      have hok := (ho.2 _ (((ht.2 i ⟨t, ht0, hst⟩).1 t ht0 hst).2.2 hx hl)).1
      rcases hok with h1 | ⟨_, h2, h3⟩
      · exact .inl h1
      · exact .inr ⟨h2, h3⟩
    · have := ih (fun l1 l2 z he' h1 h2 ↦ hq ((i, e) :: l1) l2 z (by rw [he']; rfl) (.cons _ _ _ _ _ _ hs h1) h2)
        (hm x1 (rstep_succ3 hq0 hs |>.2 mid ht)) i' e' hm'
      unfold OkEntry OwnedEntry at this ⊢
      rw [hown] at this
      exact this

end

end X86.Conc
