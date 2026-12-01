module

public import X86.Cfg.PoolRelDLoad

/-!
# A futex wake keeps the relation

A wake changes other threads' run states, so `RelP.site` does not apply to it. A wake site is `RelP.site` for the
caller (the woken threads still blocked), then one of these, memory and ghost untouched:

* `RelP.wakePub`: the wake on `published`: each blocked worker runs, at `dec` (`wakeW`); its site is `blocked`'s.
* `RelP.wakeRun`: the wake on `running` with the dispatcher blocked: it runs, at `checkR` (178), its run continued from
  `blockedR`'s site (`run_trans`) by the segment the caller gives.
* `RelP.wakeNone`: a wake no thread waits for.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-! ## `wakeW` -/

theorem wakeW_cur (w : Wk) : (wakeW w).cur = w.cur := by
  unfold wakeW; split <;> rfl

theorem wakeW_of {w : Wk} (h : w.ph = .blocked) : wakeW w = { w with ph := .dec } := by
  simp [wakeW, h]

theorem wakeW_not {w : Wk} (h : w.ph ≠ .blocked) : wakeW w = w := by
  simp [wakeW, h]

theorem wakeW_eq {β : Type} {p : WPh → β} (hp : p .dec = p .blocked) (w : Wk) : p (wakeW w).ph = p w.ph := by
  by_cases h : w.ph = .blocked
  · rw [wakeW_of h, h]; exact hp
  · rw [wakeW_not h]

theorem wakeW_task {w : Wk} {s e : Nat} (h : (wakeW w).ph = .task s e) : w.ph = .task s e := by
  by_cases hb : w.ph = .blocked
  · rw [wakeW_of hb] at h; cases h
  · rwa [wakeW_not hb] at h

theorem wakeW_claim {w : Wk} {b : Nat} (h : (wakeW w).ph = .claim b) : w.ph = .claim b := by
  by_cases hb : w.ph = .blocked
  · rw [wakeW_of hb] at h; cases h
  · rwa [wakeW_not hb] at h

theorem countP_wakeW {l : List Wk} {p : Wk → Bool} (hp : ∀ w, p (wakeW w) = p w) :
    (l.map wakeW).countP p = l.countP p := by
  rw [List.countP_map]
  exact List.countP_congr fun w _ ↦ by simp [hp w]

theorem seenOf_wakeW (pub : Nat) (w : Wk) : seenOf pub (wakeW w) = seenOf pub w := by
  simp [seenOf, wakeW_cur]

theorem wakeStatus_run (a : BitVec 64) : wakeStatus a .run = .run := rfl

theorem wakeStatus_self (a : BitVec 64) : wakeStatus a (.futexWait a) = .run := by
  simp [wakeStatus]

theorem wakeStatus_ne {a b : BitVec 64} (h : b ≠ a) : wakeStatus a (.futexWait b) = .futexWait b := by
  simp [wakeStatus, h]

/-- The thread record after a wake: only its run state. -/
theorem wakeThreads_some {a : BitVec 64} {ts : Nat → Option Thread} {j : Nat} {t : Thread} (h : ts j = some t) :
    wakeThreads a ts j = some { t with status := wakeStatus a t.status } := by
  simp [wakeThreads, h]

theorem spurSum_wake (a : BitVec 64) (σ : CState) (l : List Nat) :
    spurSum { σ with threads := wakeThreads a σ.threads } l = spurSum σ l := by
  unfold spurSum
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [wakeThreads]
  cases σ.threads k <;> rfl

variable [Host]

/-- A thread's pending run reads no run state. -/
theorem runOk_status {e : Env} {σ : CState} {g : Ghost} {busy : Nat → Bool} {f : Nat → Option Run} {j : Nat}
    {t : Thread} {goal : MachineState → Prop} {W : BitVec 64 → Prop} {fr : MachineState → Prop} (st : Status)
    (ts : Nat → Option Thread) (h : RunOk e σ g busy f j t goal W fr) :
    RunOk e { σ with threads := ts } g busy f j { t with status := st } goal W fr := h

/-- The ghost's clauses read the dispatcher's control point and the memory only. -/
theorem GhostOk.congr {c : Ctx} {ps ps' : PS} {a : Aux} {σ σ' : CState} {g : Ghost} (h : GhostOk c ps a σ g)
    (hd : ps'.d = ps.d) (hm : σ'.mem = σ.mem) : GhostOk c ps' a σ' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, by rw [hd]; exact h3, by rw [hd, hm]; exact h4, by rw [hm]; exact h5, h6, h7, by rw [hm]; exact h8,
    by rw [hd]; exact h9, by rw [hd, hm]; exact h10⟩

omit [Host] in
/-- The join reads the ranges done, the memory and the registry only. -/
theorem JoinOk.congr {c : Ctx} {ps ps' : PS} {a a' : Aux} {σ σ' : CState} (h : JoinOk c ps a σ)
    (hd : ps'.done = ps.done) (hr : a'.runs = a.runs) (hm : σ'.mem = σ.mem) (hl : σ'.live = σ.live) :
    JoinOk c ps' a' σ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by rw [hd, hm, hr]; exact h1, by rw [hd, hr]; exact h2, by rw [hd, hr]; exact h3, by rw [hm]; exact h4,
    by rw [hl]; exact h5⟩

/-! ## Runs compose -/

/-- **Runs compose**: a run to the site `G1`, continued from each state there to `G2`, is a run to `G2`. -/
theorem run_trans {e : Env} {s : MachineState} {G1 G2 : MachineState → Prop} {W : BitVec 64 → Prop}
    {fr : MachineState → Prop} (h : Eventually (lstep e) Run.at ⟨s, G1, W, fr⟩)
    (h2 : ∀ s', G1 s' → Eventually (lstep e) Run.at ⟨s', G2, W, fr⟩) :
    Eventually (lstep e) Run.at ⟨s, G2, W, fr⟩ := by
  generalize hr : (⟨s, G1, W, fr⟩ : Run) = r at h
  induction h generalizing s with
  | done r hq => subst hr; exact h2 s hq
  | step r M hs _ ih =>
    subst hr
    obtain ⟨hp, hl, hst⟩ := hs
    refine .step _ (fun b ↦ ∃ s', b = ⟨s', G2, W, fr⟩ ∧ M ⟨s', G1, W, fr⟩)
      ⟨hp, hl, Conc.step1_imp hst fun s' ⟨h1, h2', h3⟩ ↦ ⟨h1, h2', s', rfl, h3⟩⟩ ?_
    rintro b ⟨s', rfl, hM⟩
    exact ih _ hM rfl

omit [Host] in
/-- The dispatcher's frame stays in its local memory along a step that keeps the domain. -/
theorem dMap_dom {c : Ctx} {s s' : MachineState} (hd : ∀ p, p ∈ s'.data.dmem ↔ p ∈ s.data.dmem) (h : dMap c s) :
    dMap c s' := fun i hi ↦ by
  have := h i hi
  rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at this ⊢
  exact (hd _).2 this

/-- **Runs compose, the dispatcher's frame carried**: as `run_trans`, the continuation given the frame mapped. -/
theorem run_transD {c : Ctx} {s : MachineState} {G1 G2 : MachineState → Prop} {W : BitVec 64 → Prop}
    {fr : MachineState → Prop} (h : Eventually (lstep c.toEnv) Run.at ⟨s, G1, W, fr⟩) (hm : dMap c s)
    (h2 : ∀ s', dMap c s' → G1 s' → Eventually (lstep c.toEnv) Run.at ⟨s', G2, W, fr⟩) :
    Eventually (lstep c.toEnv) Run.at ⟨s, G2, W, fr⟩ := by
  generalize hr : (⟨s, G1, W, fr⟩ : Run) = r at h
  induction h generalizing s with
  | done r hq => subst hr; exact h2 s hm hq
  | step r M hs _ ih =>
    subst hr
    obtain ⟨hp, hl, hst⟩ := hs
    refine .step _ (fun b ↦ ∃ s', b = ⟨s', G2, W, fr⟩ ∧ M ⟨s', G1, W, fr⟩ ∧ dMap c s')
      ⟨hp, hl, Conc.step1_imp (krakenSameDom _ _ hst) fun s' ⟨hd, h1, h2', h3⟩ ↦ ⟨h1, h2', s', rfl, h3,
        dMap_dom hd hm⟩⟩ ?_
    rintro b ⟨s', rfl, hM, hm'⟩
    exact ih _ hM hm' rfl

theorem poolA_52_60 : poolA 52 ≠ poolA 60 := by
  rw [poolA_eq, poolA_eq]
  intro h
  have h1 := congrArg BitVec.toNat h
  have h2 := (Labels.label poolL).toBitVec.isLt
  have h3 : (Int64.toBitVec 52).toNat = 52 := rfl
  have h4 : (Int64.toBitVec 60).toNat = 60 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h3, h4] at h1
  omega

/-! ## The wakes -/

/-- **The wake on `published`**: every blocked worker runs, at `dec`. -/
theorem RelP.wakePub {c : Ctx} {σ : CState} {g : Ghost} {b : Nat → Bool} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c ((σ, g), b) ps a f) :
    RelP c (({ σ with threads := wakeThreads (poolA 52) σ.threads }, g), b) { ps with ws := ps.ws.map wakeW } a f := by
  have hget : ∀ k, (ps.ws.map wakeW)[k]? = (ps.ws[k]?).map wakeW := fun k ↦ List.getElem?_map ..
  have hsl : ({ ps with ws := ps.ws.map wakeW } : PS).sleeping = ps.sleeping :=
    countP_wakeW fun w ↦ wakeW_eq (p := WPh.sleep) rfl w
  have hrn : ({ ps with ws := ps.ws.map wakeW } : PS).running = ps.running :=
    countP_wakeW fun w ↦ by simp [Wk.owes, wakeW_cur, wakeW_eq (p := WPh.work) rfl w]
  have hcl : claimers { ps with ws := ps.ws.map wakeW } = claimers ps := by
    unfold claimers
    rw [countP_wakeW fun w ↦ wakeW_eq (p := wClaim) rfl w]
  have hpend : Pool.pend { ps with ws := ps.ws.map wakeW } = Pool.pend ps := by
    unfold Pool.pend
    rw [List.filterMap_map]
    congr 2
    funext w
    exact wakeW_eq (p := WPh.task?) rfl w
  have hw := h.words
  have hd := h.hold
  refine
    { words := { hw with sleeping := by rw [hsl]; exact hw.sleeping, running := by rw [hrn]; exact hw.running }
      len := by simp [h.len], nodup := h.nodup, disp := ?_, wk := ?_, none := ?_
      budget := by rw [spurSum_wake]; exact h.budget
      busyD := h.busyD, busyW := ?_, ghost := h.ghost.congr rfl rfl
      hold := { hd with sub := fun j r hr ↦ by rw [hpend]; exact hd.sub j r hr, wk := ?_, task := ?_ }
      join := h.join.congr rfl rfl rfl rfl, claimB := ?_, ctrLt := h.ctrLt, ctr := by rw [hcl]; exact h.ctr
      mapped := h.mapped
      frame := h.frame, apartW := h.apartW, newW := h.newW, wOut := h.wOut, outKeep := h.outKeep, wStk := h.wStk
      wOwn := fun k d w' hdk hw' hwk p ho ↦ by
        rw [hget] at hw'
        obtain ⟨w, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw'
        exact h.wOwn k d w hdk hw0 (by rwa [wakeW_eq (p := WPh.work) rfl w] at hwk) p ho
      ownT := h.ownT }
  · obtain ⟨t, ht, hs, hr⟩ := h.disp
    refine ⟨_, wakeThreads_some ht, ?_, runOk_status _ _ hr⟩
    rw [hs]
    unfold dStatus
    split
    · exact wakeStatus_ne (Ne.symm poolA_52_60)
    · rfl
  · intro k d w' hdk hw'
    rw [hget] at hw'
    obtain ⟨w, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw'
    obtain ⟨t, ht, hs, hr⟩ := h.wk k d w hdk hw0
    refine ⟨_, wakeThreads_some ht, ?_, ?_⟩
    · rw [hs]
      unfold wStatus
      by_cases hb : w.ph = .blocked
      · rw [wakeW_of hb, hb]
        simp [wakeStatus]
      · rw [wakeW_not hb]
        simp [hb, wakeStatus]
    · rw [seenOf_wakeW]
      by_cases hb : w.ph = .blocked
      · rw [wakeW_of hb]
        rw [hb] at hr
        exact runOk_status _ _ hr
      · rw [wakeW_not hb]
        exact runOk_status _ _ hr
  · intro j h0 hn
    obtain ⟨h1, h2, h3⟩ := h.none j h0 hn
    have h1' : σ.threads j = Option.none := h1
    exact ⟨by simp only [wakeThreads, h1', Option.map_none], h2, h3⟩
  · intro k d w' hdk hw' hbt
    rw [hget] at hw'
    obtain ⟨w, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw'
    obtain ⟨s, e, hse⟩ := h.busyW k d w hdk hw0 hbt
    exact ⟨s, e, by rw [wakeW_not (by rw [hse]; exact fun e ↦ by cases e)]; exact hse⟩
  · intro k d w' hdk hw' hne
    rw [hget] at hw'
    obtain ⟨w, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw'
    rw [wakeW_eq (p := WPh.work) rfl w]
    exact hd.wk k d w hdk hw0 hne
  · intro k d w' s e hdk hw' hph
    rw [hget] at hw'
    obtain ⟨w, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw'
    exact hd.task k d w s e hdk hw0 (wakeW_task hph)
  · intro bb hb
    refine h.claimB bb ?_
    rcases hb with hb | ⟨w', hw', hph⟩
    · exact .inl hb
    · obtain ⟨w, hw0, rfl⟩ := List.mem_map.1 hw'
      exact .inr ⟨w, hw0, wakeW_claim hph⟩

/-- **No thread waits on `running`** unless the dispatcher is at `blockedR`. -/
theorem RelP.noWait60 {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    (hd : ps.d ≠ .blockedR) : wakeThreads (poolA 60) x.1.1.threads = x.1.1.threads := by
  funext j
  cases ht : x.1.1.threads j with
  | none => simp [wakeThreads, ht]
  | some u =>
    rw [wakeThreads_some ht]
    suffices hs : u.status = .run ∨ u.status = .futexWait (poolA 52) by
      have hw : wakeStatus (poolA 60) u.status = u.status := by
        rcases hs with hs | hs
        · rw [hs]; rfl
        · rw [hs, wakeStatus_ne poolA_52_60]
      rw [hw]
    by_cases hj : j = c.i0
    · subst hj
      obtain ⟨t, ht', hs, -⟩ := h.disp
      rw [ht] at ht'
      cases ht'
      exact .inl (hs.trans (dStatus_run hd))
    · by_cases hw : ∃ d ∈ a.ws, d.tid = j
      · obtain ⟨d, hdm, rfl⟩ := hw
        obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hdm
        have hk' : k < ps.ws.length := h.len ▸ hk
        obtain ⟨t, ht', hs, -⟩ := h.wk k d ps.ws[k] (by rw [List.getElem?_eq_getElem hk, hdk])
          (List.getElem?_eq_getElem hk')
        rw [ht] at ht'
        cases ht'
        rw [hs]
        unfold wStatus
        split
        · exact .inr rfl
        · exact .inl rfl
      · rw [(h.none j hj fun d hd e ↦ hw ⟨d, hd, e⟩).1] at ht
        cases ht

/-- **The wake on `running`, the dispatcher blocked**: it runs, at `checkR`, its run continued by `hseg`. -/
theorem RelP.wakeRun {c : Ctx} (hc : CtxOk c) {σ : CState} {g : Ghost} {b : Nat → Bool} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (h : RelP c ((σ, g), b) ps a f) (hd : ps.d = .blockedR)
    (hseg : ∀ s, dMap c s → dGoal c .blockedR a.qd s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .checkR 178, dW c, fun _ ↦ True⟩) :
    ∃ f', RelP c (({ σ with threads := wakeThreads (poolA 60) σ.threads }, g), b) { ps with d := .checkR }
      { a with qd := 178 } f' := by
  obtain ⟨t, ht, hs, hr1, -⟩ := h.disp
  have hb : b c.i0 = false := by
    cases e : b c.i0
    · rfl
    · rcases h.busyD e with ⟨s, e', he⟩ | ⟨he, -⟩ <;> rw [hd] at he <;> cases he
  obtain ⟨⟨s0, g0, W0, fr0⟩, hr0, hs0, hg0, hW0, hf0, -, hev0⟩ := hr1 hb
  simp only at hs0 hg0 hW0 hf0
  subst hs0 hg0 hW0 hf0
  rw [hd] at hev0
  have hnp : ps.d ≠ .publish := by rw [hd]; exact fun e ↦ by cases e
  have hw := h.words
  have hc0 := hw.counter
  have hr0' := hw.running
  have hj : ∀ q, ps.jobCur = true ∨ ((.checkR : DPh) = .publish ∧ q < 178) →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ by
    rcases e with e | e
    · exact .inl e
    · cases e.1
  simp only [hnp, false_and, ite_false] at hc0 hr0'
  have hpend : Pool.pend { ps with d := .checkR } = Pool.pend ps := by
    unfold Pool.pend
    rw [hd]
    rfl
  have hcw : wordIs σ.mem 32 8 (if DPh.checkR = .publish ∧ 94 < 178 then 0 else ps.counter) := by
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    exact hc0
  have hrw : wordIs σ.mem 60 4 (if DPh.checkR = .publish ∧ 96 < 178 then c.T - 1 else ps.running) := by
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    exact hr0'
  have hhd := h.hold
  have hpo : ps.d.post = true := by rw [hd]; rfl
  have hne : ∀ d ∈ a.ws, d.tid ≠ c.i0 := fun d hd' ↦ h.wk_ne hd'
  refine ⟨upd f c.i0 (some ⟨locOf σ g c.i0 t, dGoal c .checkR 178, dW c, fun _ ↦ True⟩),
    { words := { hw with counter := hcw, running := hrw
                         fn := fun e ↦ hw.fn (hj _ e), data := fun e ↦ hw.data (hj _ e), n := fun e ↦ hw.n (hj _ e)
                         thr := fun e ↦ hw.thr (hj _ e) }
      len := h.len, nodup := h.nodup, disp := ?_, wk := ?_, none := ?_
      budget := by rw [spurSum_wake]; exact h.budget
      busyD := fun e ↦ absurd (hb.symm.trans e) (by decide), busyW := h.busyW
      ghost := ghost_same h.ghost rfl (fun _ ↦ rfl) (by rw [hd]; rfl) (by rw [hd]; rfl) rfl rfl
        fun j hj' ↦ absurd (h.ghost.dirty j hj').2.1 hnp
      hold := { sub := fun j r hr ↦ by rw [hpend]; exact hhd.sub j r hr
                pre := fun hp ↦ absurd hp (by simp [DPh.post])
                wk := hhd.wk, task := hhd.task, dtask := fun s e he ↦ (by cases he), other := hhd.other }
      join := h.join.congr rfl rfl rfl rfl
      claimB := fun bb hbb ↦ by
        rcases hbb with hbb | hbb
        · cases hbb
        · exact h.claimB bb (.inr hbb)
      ctrLt := h.ctrLt
      ctr := fun _ ↦ by
        have : claimers { ps with d := .checkR } = claimers ps := by unfold claimers; rw [hd]; rfl
        rw [this]
        exact h.ctr hpo
      mapped := h.mapped, frame := h.frame, apartW := h.apartW, newW := h.newW, wOut := h.wOut
      outKeep := h.outKeep, wStk := h.wStk, wOwn := h.wOwn, ownT := h.ownT }⟩
  · refine ⟨_, wakeThreads_some ht, ?_, ?_, fun e ↦ absurd (hb.symm.trans e) (by decide)⟩
    · rw [hs, hd]
      exact wakeStatus_self _
    · intro _
      exact ⟨_, upd_self .., rfl, rfl, rfl, rfl, trivial, run_transD hev0 (h.dMapL hc t) hseg⟩
  · intro k d w hdk hwk
    obtain ⟨t1, ht1, hs1, hr⟩ := h.wk k d w hdk hwk
    have hdi := hne d (List.mem_of_getElem? hdk)
    refine ⟨_, wakeThreads_some ht1, ?_, runOk_status _ _ (runOk_other hdi (fun _ _ ↦ rfl) (fun _ ↦ Iff.rfl) hr)⟩
    rw [hs1]
    unfold wStatus
    split
    · exact wakeStatus_ne poolA_52_60
    · rfl
  · intro j h0 hn
    obtain ⟨h1, h2, h3⟩ := h.none j h0 hn
    have h1' : σ.threads j = Option.none := h1
    exact ⟨by simp only [wakeThreads, h1', Option.map_none], by rw [upd_ne _ _ h0]; exact h2, h3⟩

end

end X86.Conc.Rel
