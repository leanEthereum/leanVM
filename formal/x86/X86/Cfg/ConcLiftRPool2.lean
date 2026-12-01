module

public import X86.Cfg.ConcLiftRPool

/-!
# The lifting theorem for allocating families: the pool's steps on the real machine

`dexec`'s three arms for a thread with no task in progress, on the real machine from the two-phase machine's:
`poolLockedR`, `poolUnlockedR` (instructions, by `RelR.instrR`), `poolExtR` (external calls, by `LocalCallR`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

/-- A thread the two-phase machine does not have, the real one does not have. -/
theorem RelR.none_thr (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (h : x.1.1.threads k = none) :
    σr.threads k = none := by
  cases hk : pf k with
  | none => exact normT_eq_none (hrel.thr k hk) h
  | some q =>
    obtain ⟨_, _, hp⟩ := hrel.pend k q hk
    rw [hp.hta] at h; cases h

/-- A byte of a pool thread's view is one the ghosts agree on. -/
theorem RelR.own_view (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} {ta : Thread} {p : BitVec 64}
    (h : ((restrictTo x.1.1.mem (accOf x.1.2 k ta)).get? p).isSome) : gr.own p = x.1.2.own p := by
  refine hrel.own_eq ?_
  by_cases ha : accOf x.1.2 k ta p
  · rw [rget_of ha] at h; exact h
  · rw [rget_not ha] at h; cases h

/-- **A locked pool instruction**: `dexec`'s locked arm on the real machine from the two-phase machine's. -/
theorem poolLockedR (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} (hk : pf k = none) {ta : Thread}
    {d : DataMem} {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → ¬ U p) {P : DState → Prop}
    {Q : CState × Ghost → Prop}
    (hQ : ∀ x', P x' → ∀ σr' gr', RelR stack ext errno F m0 R0 x' σr' gr' pf N → Q (σr', gr'))
    (h : step1 Host.exe (ta.view (restrictTo x.1.1.mem (accOf x.1.2 k ta))) fun s' ↦
      (∀ p, s'.data.dmem[p]? ≠ (restrictTo x.1.1.mem (accOf x.1.2 k ta))[p]? →
        x.1.2.own p = .thread k ∨ x.1.2.own p = .shared) ∧
      ∃ g', LockedGhost x.1.2 g' k ∧
        PoolStepA F m0 U x.2 x.1 (x.1.1.after k ta
          ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩, g') ∧
        P ((x.1.1.after k ta ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩,
          g'), x.2)) :
    step1 Host.exe ((ta.withDmem d).view (restrictTo σr.mem (accOf gr k (ta.withDmem d)))) fun s' ↦
      (∀ p, s'.data.dmem[p]? ≠ (restrictTo σr.mem (accOf gr k (ta.withDmem d)))[p]? →
        gr.own p = .thread k ∨ gr.own p = .shared) ∧
      ∃ g', LockedGhost gr g' k ∧
        Q (σr.after k (ta.withDmem d)
          ⟨{ s'.data with dmem := liftView σr.mem (accOf gr k (ta.withDmem d)) s'.data.dmem }, s'.pc⟩, g') := by
  rw [hrel.restrict_acc hk (ta.withDmem d)]
  refine step1_imp (krakenSameDom _ _ h) ?_
  rintro s' ⟨hdom0, hw, g', hLG, hPS, hP⟩
  have hdom : ∀ p, p ∈ s'.data.dmem ↔ p ∈ restrictTo x.1.1.mem (accOf x.1.2 k ta) := hdom0
  have hchg : ∀ p, s'.data.dmem[p]? ≠ (restrictTo x.1.1.mem (accOf x.1.2 k ta))[p]? →
      ((restrictTo x.1.1.mem (accOf x.1.2 k ta)).get? p).isSome := fun p hne ↦ by
    rw [ExtHashMap.get?_eq_getElem?]
    cases hv : (restrictTo x.1.1.mem (accOf x.1.2 k ta))[p]? with
    | some _ => rfl
    | none =>
      exfalso
      rw [hv] at hne
      cases hs : s'.data.dmem[p]? with
      | none => exact hne hs
      | some v =>
        have := (hdom p).mp (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hs]; rfl))
        rw [ExtHashMap.mem_iff_isSome_getElem?, hv] at this; cases this
  have hxn : ∀ p, x.1.1.mem.get? p = none →
      (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none := fun p h ↦ liftView_none hdom h
  refine ⟨fun p hne ↦ ?_, realG x gr g' fun p ↦ (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none,
    ⟨fun p hne ↦ ?_, hLG.2.1, fun j hjk ↦ ?_⟩,
    hQ _ hP _ _ (hrel.instrR (d := d) hk hU hdom hPS (fun j p hjk ↦ (hLG.own_iff p hjk).mpr)
      fun j hjk ↦ hLG.2.2 j hjk)⟩
  · rw [hrel.own_view (hchg p hne)]; exact hw p hne
  · by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧
        (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none
    · rw [realG_of hK] at hne; exact absurd rfl hne
    · rw [realG_not hK] at hne ⊢
      have he : gr.own p = x.1.2.own p := by
        rcases hrel.own p with e | ⟨hx, -⟩
        · exact e
        · exact Classical.byContradiction fun h ↦ hK ⟨⟨hx, h⟩, hxn p hx⟩
      rw [he] at hne ⊢
      exact hLG.1 p hne
  · show g'.dirty j = gr.dirty j
    rw [hLG.2.2 j hjk, hrel.dirty]

/-- **An unlocked pool instruction**: `dexec`'s unlocked arm on the real machine from the two-phase machine's. -/
theorem poolUnlockedR (hS : KrakenStores) (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat}
    (hk : pf k = none)
    {ta : Thread} {d : DataMem} {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → ¬ U p) {P : DState → Prop}
    {Q : CState × Ghost → Prop}
    (hQ : ∀ x', P x' → ∀ σr' gr', RelR stack ext errno F m0 R0 x' σr' gr' pf N → Q (σr', gr'))
    (h : step1 Host.exe (ta.view (restrictTo x.1.1.mem (accOf x.1.2 k ta))) fun s' ↦
      UnlockedOk x.1.2 k ta (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem) ∧
        PoolStepA F m0 U x.2 x.1 (x.1.1.after k ta
          ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩,
          { x.1.2 with dirty := (dexec.setDirty x.1.2 k ta
            (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem)) }) ∧
        P ((x.1.1.after k ta ⟨{ s'.data with dmem := liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem }, s'.pc⟩,
          { x.1.2 with dirty := (dexec.setDirty x.1.2 k ta
            (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem)) }), x.2)) :
    step1 Host.exe ((ta.withDmem d).view (restrictTo σr.mem (accOf gr k (ta.withDmem d)))) fun s' ↦
      UnlockedOk gr k (ta.withDmem d)
        (entryOf (ta.withDmem d) (restrictTo σr.mem (accOf gr k (ta.withDmem d))) s'.data.dmem) ∧
      Q (σr.after k (ta.withDmem d)
          ⟨{ s'.data with dmem := liftView σr.mem (accOf gr k (ta.withDmem d)) s'.data.dmem }, s'.pc⟩,
        { gr with dirty := (dexec.setDirty gr k (ta.withDmem d)
          (entryOf (ta.withDmem d) (restrictTo σr.mem (accOf gr k (ta.withDmem d))) s'.data.dmem)) }) := by
  rw [hrel.restrict_acc hk (ta.withDmem d)]
  refine step1_imp (krakenSameDom _ _ (hS ta _ _ h).1) ?_
  rintro s' ⟨hdom0, ⟨hw, hPS, hP⟩, hwr⟩
  have hdom : ∀ p, p ∈ s'.data.dmem ↔ p ∈ restrictTo x.1.1.mem (accOf x.1.2 k ta) := hdom0
  have hin : ∀ p, p ∈ (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem).bytes →
      gr.own p = x.1.2.own p := by
    intro p hp
    refine hrel.own_view (k := k) (ta := ta) ?_
    rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?]
    exact hwr p (written_of_mem_entry hp)
  have hxn : ∀ p, x.1.1.mem.get? p = none →
      (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none := fun p h ↦ liftView_none hdom h
  have hG : ({ gr with dirty := (dexec.setDirty gr k (ta.withDmem d)
      (entryOf (ta.withDmem d) (restrictTo x.1.1.mem (accOf x.1.2 k (ta.withDmem d))) s'.data.dmem)) } : Ghost) =
      realG x gr { x.1.2 with dirty := (dexec.setDirty x.1.2 k ta
        (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem)) }
        (fun p ↦ (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none) := by
    have hown : ∀ p, gr.own p = (realG x gr { x.1.2 with dirty := (dexec.setDirty x.1.2 k ta
        (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem)) }
        (fun p ↦ (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none)).own p := fun p ↦ by
      by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧
          (liftView x.1.1.mem (accOf x.1.2 k ta) s'.data.dmem).get? p = none
      · rw [realG_of hK]
      · rw [realG_not hK]
        rcases hrel.own p with e | ⟨hx, -⟩
        · exact e
        · exact Classical.byContradiction fun h ↦ hK ⟨⟨hx, h⟩, hxn p hx⟩
    have hsh : (∃ p, p ∈ (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem).bytes ∧
        gr.own p = .shared) = (∃ p, p ∈ (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem).bytes ∧
        x.1.2.own p = .shared) :=
      propext ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, (hin p hp) ▸ h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, (hin p hp).symm ▸ h⟩⟩
    have hdir : dexec.setDirty gr k (ta.withDmem d)
        (entryOf (ta.withDmem d) (restrictTo x.1.1.mem (accOf x.1.2 k (ta.withDmem d))) s'.data.dmem) =
        dexec.setDirty x.1.2 k ta (entryOf ta (restrictTo x.1.1.mem (accOf x.1.2 k ta)) s'.data.dmem) := by
      funext j
      unfold dexec.setDirty
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, hrel.dirty]
        congr 1
        exact decide_eq_decide.mpr (Iff.of_eq hsh)
      · simp only [hj, ↓reduceIte, hrel.dirty]
    cases gr with
    | mk o dg =>
    show (⟨o, _⟩ : Ghost) = ⟨_, _⟩
    rw [hdir]
    congr 1
    funext p
    exact hown p
  refine ⟨?_, ?_⟩
  · rcases hw with hw | ⟨hm, ha, hb⟩
    · exact .inl fun p hp ↦ by rw [hin p hp]; exact hw p hp
    · exact .inr ⟨hm, ha, fun p hp ↦ by rw [hin p hp]; exact hb p hp⟩
  · rw [hG]
    exact hQ _ hP _ _ (hrel.instrR (d := d) hk hU hdom hPS (fun _ _ _ h ↦ h) fun j hjk ↦ by
      simp [dexec.setDirty, hjk])

/-- **A pool thread's external call**: `dexec`'s external arm and the call's locality on the real machine, from the
two-phase machine's arm and its locality over tasks' allocations (`LocalCallR`). -/
theorem poolExtR {O : Oracle} (hKR : KeepsRunning O) (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat}
    (hk : pf k = none) {a : Int64} {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → ¬ U p) {P : DState → Prop}
    {Q : CState × Ghost → Prop}
    (hQ : ∀ x', P x' → ∀ σr' gr', RelR stack ext errno F m0 R0 x' σr' gr' pf N → Q (σr', gr'))
    (hloc : LocalCallR O a x.1.1 x.1.2 k)
    (hex : ∀ σ', O.call a k x.1.1 σ' →
      (∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread k ∨ x.1.1.mem[p]? = none) ∧
      ∃ g', ownFrame x.1.1 x.1.2 g' k ∧ PoolStepA F m0 U x.2 x.1 (σ', g') ∧ P ((σ', g'), x.2)) :
    ((∃ σr', O.call a k σr σr') ∧ ∀ σr', O.call a k σr σr' →
      (∀ p, σr'.mem[p]? ≠ σr.mem[p]? → gr.own p = .thread k ∨ σr.mem[p]? = none) ∧
      ∃ g', ownFrame σr gr g' k ∧ Q (σr', g')) ∧ LocalCall3 O a σr gr k := by
  have hU' := hrel.unseen hk
  refine ⟨⟨(hloc σr hU').1, fun σr' hc ↦ ?_⟩, localCall3_of_R hKR hloc hU' fun σ3 h3 ↦ hrel.unseen3 hk h3⟩
  obtain ⟨σ', hc', hsm⟩ := (hloc σr hU').2.1 σr' hc
  obtain ⟨hchg, g', hof, hPS, hP⟩ := hex σ' hc'
  have G : ∀ (d : DataMem) (p : BitVec 64), d.get? p = d[p]? := fun _ _ ↦ ExtHashMap.get?_eq_getElem?
  have hout : ∀ p, (∀ j q, pf j = some q → ¬ heldR F m0 q p) → (∀ j q, pf j = some q → ¬ errno (runFs q) p) →
      σr.mem[p]? = x.1.1.mem[p]? := fun p hno hne ↦ by
    rw [← G, ← G]; exact hrel.out p hno hne
  have hmapN : ∀ p : BitVec 64, σr.mem[p]? = none → x.1.1.mem[p]? = none := fun p h ↦ by
    cases hx : x.1.1.mem[p]? with
    | none => rfl
    | some v =>
      have := hrel.mapped (p := p) (by rw [G, hx]; rfl); rw [G, h] at this; cases this
  have hfree : ∀ p, x.1.1.mem.get? p = none → gr.own p ≠ x.1.2.own p → (σ'.mem.get? p).isSome →
      σr.mem[p]? = none ∧ gr.own p = .free := by
    intro p hx hg hs
    have he : σr.mem[p]? = x.1.1.mem[p]? := Classical.byContradiction fun hne ↦ by
      have := ((hsm.2.2 p).2 hne).2; rw [G, this, ← G, hx] at hs; cases hs
    have hσ : σr.mem[p]? = none := by rw [he, ← G, hx]
    refine ⟨hσ, ?_⟩
    rcases hrel.own p with e | ⟨_, _, h3 | ⟨j, q, hq, hj⟩⟩
    · exact absurd e hg
    · exact h3
    · exact absurd hj (hrel.ufree p j (by rw [G]; exact hσ))
  obtain ⟨hown, hownr⟩ := hrel.ghost_after (σa' := σ') (g' := g') hPS.2.2.2 (fun j p hjk ↦ hof.own_of p hjk)
    (fun p hx hg hs ↦ (hfree p hx hg hs).2)
  refine ⟨fun p hne ↦ ?_, realG x gr g' (fun p ↦ σ'.mem.get? p = none), ⟨fun p hne ↦ ?_, hof.2.1, fun j hjk ↦ ?_⟩,
    hQ _ hP σr' _ (hrel.poolR hk (fun j hj ↦ (hsm.2.1 j).1 (hrel.thr j hj)) (fun j q hq ↦ ?_) (fun p hno hne ↦ ?_)
      (fun j q p hq hp ↦ ?_) ⟨?_, hPS.2.2.1⟩ hown hownr rfl (fun j hjk ↦ hof.2.2 j hjk) hPS.2.1
      (fun p hr _ ↦ hPS.1 p fun h ↦ hU p hr h.1) (fun p k' hn ↦ ?_) (fun j q p k' hq hf ↦ ?_)
      (fun r h1 h2 ↦ ?_))⟩
  · by_cases he : σr.mem[p]? = x.1.1.mem[p]?
    · rw [(hsm.2.2 p).1 he, he] at hne
      cases hx : x.1.1.mem[p]? with
      | none => exact .inr (he.trans hx)
      | some v =>
        rcases hchg p hne with h | h
        · left; rw [hrel.own_eq (by rw [G, hx]; rfl)]; exact h
        · rw [hx] at h; cases h
    · exact absurd ((hsm.2.2 p).2 he).1 hne
  · by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ σ'.mem.get? p = none
    · rw [realG_of hK] at hne; exact absurd rfl hne
    · rw [realG_not hK] at hne ⊢
      by_cases hg : gr.own p = x.1.2.own p
      · rw [hg] at hne ⊢
        obtain ⟨h1, h2⟩ := hof.1 p hne
        refine ⟨h1.imp id fun ⟨hf, hn⟩ ↦ ⟨hf, ?_⟩,
          h2.imp_right (Or.imp_right fun ⟨k', h1, h2⟩ ↦ ⟨k', h1, hrel.none_thr h2⟩)⟩
        cases hs : σr.mem[p]? with
        | none => rfl
        | some v =>
          exfalso
          have hne' : σr.mem[p]? ≠ x.1.1.mem[p]? := by rw [hs, hn]; simp
          have : ∃ j q, pf j = some q ∧ heldR F m0 q p := Classical.byContradiction fun h ↦
            hne' (hout p (fun j q hq h' ↦ h ⟨j, q, hq, h'⟩) fun j q hq he ↦ by
              have := (hrel.errB j q hq p he).2.2.1; rw [G, hn] at this; cases this)
          obtain ⟨j, q, hq, hh⟩ := this
          rw [← hg, hrel.held_own hq hh] at hf; cases hf
      · rcases hrel.own p with e | ⟨hx, hnt, _⟩
        · exact absurd e hg
        · have hs : (σ'.mem.get? p).isSome := by
            cases h' : σ'.mem.get? p with
            | none => exact absurd ⟨⟨hx, hg⟩, h'⟩ hK
            | some _ => rfl
          obtain ⟨hσ, hfr⟩ := hfree p hx hg hs
          rw [hfr]
          refine ⟨.inr ⟨rfl, hσ⟩, ?_⟩
          by_cases hg' : g'.own p = x.1.2.own p
          · rw [hg']
            cases ho : x.1.2.own p with
            | thread j => exact absurd ho (hnt j)
            | shared => exact .inl (.inr (.inl rfl))
            | ro => exact .inl (.inr (.inr rfl))
            | free => exact .inr (.inl rfl)
          · exact (hof.1 p hg').2.imp_right (Or.imp_right fun ⟨k', h1, h2⟩ ↦ ⟨k', h1, hrel.none_thr h2⟩)
  · show g'.dirty j = gr.dirty j
    rw [hof.2.2 j hjk, hrel.dirty]
  · obtain ⟨ta, tr, hp⟩ := hrel.pend j q hq
    have hjk := busy_ne hk hq
    exact ⟨by rw [hp.htr]; exact hKR a k σr σr' hc j hjk tr hp.htr hp.status_eq,
      by rw [hp.hta]; exact hKR a k x.1.1 σ' hc' j hjk ta hp.hta hp.run⟩
  · rw [G, G]; exact (hsm.2.2 p).1 (hout p hno hne)
  · by_cases he : σr.mem[p]? = x.1.1.mem[p]?
    · have hsame : σ'.mem[p]? = x.1.1.mem[p]? := Classical.byContradiction fun hn ↦ by
        obtain ⟨_, _, hpp⟩ := hrel.pend j q hq
        rcases hchg p hn with h | h
        · rcases hp with (hp | hp) | hp
          · rw [← hrel.own_eq (hpp.priv p hp).2.1, hrel.held_own hq (.inl hp)] at h
            exact busy_ne hk hq (Owner.thread.inj h)
          · have h3 := hp.2
            rw [← (hpp.fresh p hp).1, G, he, ← G, (hpp.fresh p hp).2.1] at h3; cases h3
          · rw [← hrel.own_eq (hrel.errB j q hq p hp).2.2.1, hrel.err_own hq hp] at h
            exact busy_ne hk hq (Owner.thread.inj h)
        · rcases hp with (hp | hp) | hp
          · have := (hpp.priv p hp).2.1; rw [G, h] at this; cases this
          · have := hp.2; rw [← (hpp.fresh p hp).1, G, he, h] at this; cases this
          · have := (hrel.errB j q hq p hp).2.2.1; rw [G, h] at this; cases this
      rw [G, G, G, G]
      exact ⟨((hsm.2.2 p).1 he).trans (hsame.trans he.symm), hsame⟩
    · rw [G, G, G, G]; exact (hsm.2.2 p).2 he
  · funext r
    by_cases hl : σr.live r = x.1.1.live r
    · rw [(hsm.1 r).1 hl, hPS.2.2.1, hl]
    · exact ((hsm.1 r).2 hl).1
  · rw [G] at hn
    by_cases he : σr.mem[p]? = x.1.1.mem[p]?
    · have hs' : σ'.mem[p]? = none := by rw [← (hsm.2.2 p).1 he]; exact hn
      by_cases hK : (x.1.1.mem.get? p = none ∧ gr.own p ≠ x.1.2.own p) ∧ σ'.mem.get? p = none
      · rw [realG_of hK]; exact hrel.ufree p k' (by rw [G, he, ← G]; exact hK.1.1)
      · rw [realG_not hK]
        intro hg
        obtain ⟨hx, hg'⟩ := hPS.2.2.2 p k' (by rw [G]; exact hs') hg
        have hge : gr.own p = x.1.2.own p := Classical.byContradiction fun h ↦ hK ⟨⟨hx, h⟩, by rw [G]; exact hs'⟩
        exact hrel.ufree p k' (by rw [G, he, ← G]; exact hx) (hge.trans hg')
    · rw [((hsm.2.2 p).2 he).1] at hn
      exact absurd (by rw [hn, hmapN p hn]) he
  · obtain ⟨_, _, hpa⟩ := hrel.pend j q hq
    have hx := (hpa.fresh p hf).2.1
    have hne : σr.mem[p]? ≠ x.1.1.mem[p]? := fun h ↦ by
      have h2 := hf.2
      rw [← (hpa.fresh p hf).1, G, h, ← G, hx] at h2; cases h2
    intro hg
    exact hrel.fown j q p k' hq hf (hPS.2.2.2 p k' (by rw [G, ((hsm.2.2 p).2 hne).2, ← G]; exact hx) hg).2
  · rw [hPS.1 r fun h ↦ ?_]
    · exact (hrel.entry r h1 h2).1
    · rcases h1 with h1 | h1
      · exact hU r h1 h.1
      · exact h.2 h1

end

end

end X86.Conc
