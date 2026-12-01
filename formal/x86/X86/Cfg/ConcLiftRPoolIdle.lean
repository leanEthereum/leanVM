module

public import X86.Cfg.ConcLiftRPool2

/-!
# The lift, tasks allocating: a pool call with no task in progress

With no task in progress the real state is the two-phase one (memory, registry, threads up to carried memory) and
the real ghost gives the same bytes to each thread (`RelR.idle_*`). So a pool call local at every state the caller
does not see (`Unseen3`, `athreadStepR`'s second arm) has the real call's outcomes, each moved as a two-phase outcome,
and is local on the real machine (`poolExtR0`); the real ghost after it is the two-phase one.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

theorem RelR.idle_mem (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hid : ∀ j, pf j = none) (p : BitVec 64) :
    σr.mem[p]? = x.1.1.mem[p]? := by
  rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
  exact hrel.out p (fun j q hq ↦ by rw [hid j] at hq; cases hq) fun j q hq ↦ by rw [hid j] at hq; cases hq

theorem RelR.idle_live (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hid : ∀ j, pf j = none) :
    σr.live = x.1.1.live := funext fun r ↦ by
  rcases hrel.live r with e | ⟨j, q, hq, -⟩
  · exact e
  · rw [hid j] at hq; cases hq

theorem RelR.idle_own (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hid : ∀ j, pf j = none) (p : BitVec 64)
    (j : Nat) : gr.own p = .thread j ↔ x.1.2.own p = .thread j := by
  rcases hrel.own p with e | ⟨-, hnt, hf | ⟨j', q, hq, -⟩⟩
  · rw [e]
  · rw [hf]; exact ⟨fun h ↦ Owner.noConfusion h, fun h ↦ absurd h (hnt j)⟩
  · rw [hid j'] at hq; cases hq

/-- With no task in progress, the real state is one the caller does not see. -/
theorem RelR.idle_unseen (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hid : ∀ j, pf j = none) (k : Nat) :
    Unseen3 x.1.2 k x.1.1 σr :=
  ⟨hrel.idle_live hid, hrel.thr k (hid k), fun j _ ↦ .inl (hrel.thr j (hid j)), fun p ↦ .inl (hrel.idle_mem hid p)⟩

omit [Host] in
/-- Locality depends on the ghost only through which thread owns each byte. -/
theorem localCall3_congr {O : Oracle} {a : Int64} {σ : CState} {g g' : Ghost} {k : Nat}
    (h : ∀ p j, g'.own p = .thread j ↔ g.own p = .thread j) (hl : LocalCall3 O a σ g k) : LocalCall3 O a σ g' k :=
  fun σ2 hu ↦ hl σ2 ⟨hu.1, hu.2.1, hu.2.2.1, fun p ↦ (hu.2.2.2 p).imp_right fun ⟨⟨j, hj, ho⟩, hm⟩ ↦
    ⟨⟨j, hj, (h p j).mp ho⟩, hm⟩⟩

/-- **A pool thread's external call with no task in progress**: `dexec`'s external arm and the call's locality on
the real machine, from the two-phase machine's arm and its locality at every state the caller does not see. -/
theorem poolExtR0 {O : Oracle} (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) (hid : ∀ j, pf j = none) {k : Nat}
    {a : Int64} {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → ¬ U p) {P : DState → Prop}
    {Q : CState × Ghost → Prop}
    (hQ : ∀ x', P x' → ∀ σr' gr', RelR stack ext errno F m0 R0 x' σr' gr' pf N → Q (σr', gr'))
    (hloc : ∀ σ2, Unseen3 x.1.2 k x.1.1 σ2 → LocalCall3 O a σ2 x.1.2 k)
    (hex : ∀ σ', O.call a k x.1.1 σ' →
      (∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread k ∨ x.1.1.mem[p]? = none) ∧
      ∃ g', ownFrame x.1.1 x.1.2 g' k ∧ PoolStepA F m0 U x.2 x.1 (σ', g') ∧ P ((σ', g'), x.2)) :
    ((∃ σr', O.call a k σr σr') ∧ ∀ σr', O.call a k σr σr' →
      (∀ p, σr'.mem[p]? ≠ σr.mem[p]? → gr.own p = .thread k ∨ σr.mem[p]? = none) ∧
      ∃ g', ownFrame σr gr g' k ∧ Q (σr', g')) ∧ LocalCall3 O a σr gr k := by
  have G : ∀ (d : DataMem) (p : BitVec 64), d.get? p = d[p]? := fun _ _ ↦ ExtHashMap.get?_eq_getElem?
  have hm := hrel.idle_mem hid
  have hgo := hrel.idle_own hid
  have hU3 := hrel.idle_unseen hid k
  have hl0 := hloc x.1.1 (unseen3_refl _ _ _)
  refine ⟨⟨(hl0 σr hU3).1, fun σr' hc ↦ ?_⟩, localCall3_congr (fun p j ↦ hgo p j) (hloc σr hU3)⟩
  obtain ⟨σ', hc', hsm⟩ := (hl0 σr hU3).2 σr' hc
  obtain ⟨hchg, g', hof, hPS, hP⟩ := hex σ' hc'
  have hm' : ∀ p, σr'.mem[p]? = σ'.mem[p]? := fun p ↦ (hsm.2.2 p).1 (hm p)
  have hxn : ∀ p, x.1.1.mem[p]? = none → ∀ j, x.1.2.own p ≠ .thread j := fun p hx j ho ↦
    hrel.ufree p j (by rw [G, hm p, hx]) ((hgo p j).mpr ho)
  refine ⟨fun p hne ↦ ?_, g', ⟨fun p hne ↦ ?_, hof.2.1, fun j hjk ↦ ?_⟩, hQ _ hP σr' g' ?_⟩
  · rw [hm' p, hm p] at hne
    rw [hm p]
    exact (hchg p hne).imp_left fun h ↦ (hgo p k).mpr h
  · have hnt : ∀ k', g'.own p = .thread k' ∧ x.1.1.threads k' = none → σr.threads k' = none :=
      fun k' h ↦ hrel.none_thr h.2
    by_cases hg : gr.own p = x.1.2.own p
    · rw [hg] at hne ⊢
      obtain ⟨h1, h2⟩ := hof.1 p hne
      exact ⟨h1.imp_right fun ⟨hf, hn⟩ ↦ ⟨hf, by rw [hm p]; exact hn⟩,
        h2.imp_right (Or.imp_right fun ⟨k', h1, h2⟩ ↦ ⟨k', h1, hnt k' ⟨h1, h2⟩⟩)⟩
    · rcases hrel.own p with e | ⟨hx, hnx, hf | ⟨j', q, hq, -⟩⟩
      · exact absurd e hg
      · refine ⟨.inr ⟨hf, by rw [hm p, ← G]; exact hx⟩, ?_⟩
        by_cases hg' : g'.own p = x.1.2.own p
        · rw [hg']
          cases ho : x.1.2.own p with
          | thread j => exact absurd ho (hnx j)
          | shared => exact .inl (.inr (.inl rfl))
          | ro => exact .inl (.inr (.inr rfl))
          | free => exact .inr (.inl rfl)
        · exact (hof.1 p hg').2.imp_right (Or.imp_right fun ⟨k', h1, h2⟩ ↦ ⟨k', h1, hnt k' ⟨h1, h2⟩⟩)
      · rw [hid j'] at hq; cases hq
  · show g'.dirty j = gr.dirty j
    rw [hof.2.2 j hjk, hrel.dirty]
  · have hnone : ∀ j q, pf j ≠ some q := fun j q h ↦ by rw [hid j] at h; cases h
    have hk : pf k = none := hid k
    refine hrel.poolR hk (fun j _ ↦ (hsm.2.1 j).1 (hrel.thr j (hid j))) (fun j q hq ↦ absurd hq (hnone j q))
      (fun p _ _ ↦ by rw [G, G]; exact hm' p) (fun j q p hq ↦ absurd hq (hnone j q))
      ⟨?_, hPS.2.2.1⟩ (fun p ↦ .inl rfl) (fun j p hjk ho ↦ hof.own_of p hjk ((hgo p j).mp ho)) rfl
      (fun j hjk ↦ hof.2.2 j hjk) hPS.2.1 (fun p hr _ ↦ hPS.1 p fun h ↦ hU p hr h.1) (fun p k' hn ho ↦ ?_)
      (fun j q p k' hq ↦ absurd hq (hnone j q)) (fun r h1 h2 ↦ ?_)
    · rw [hsm.1, hPS.2.2.1, hrel.idle_live hid]
    · rw [G, hm'] at hn
      obtain ⟨hx, hxo⟩ := hPS.2.2.2 p k' (by rw [G]; exact hn) ho
      exact hxn p (by rw [← G]; exact hx) k' hxo
    · rw [hPS.1 r fun h ↦ ?_]
      · exact (hrel.entry r h1 h2).1
      · rcases h1 with h1 | h1
        · exact hU r h1 h.1
        · exact h.2 h1

end

end

end X86.Conc
