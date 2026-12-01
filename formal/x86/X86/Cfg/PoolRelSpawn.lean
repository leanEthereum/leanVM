module

public import X86.Cfg.PoolRelDAttr
public import X86.Cfg.PoolCreate

/-!
# A new worker keeps the relation

`RelP.spawn`: `pthread_create` returned in the spawn loop (`spawn (k + 1)` to `spawn k`): the dispatcher wrote only
its own bytes (`dW`), a new thread `kn` runs at `start` with a fresh stack and TLS block (`NewThread`), the ghost gives
it those bytes (`newG`). The relation holds with the worker appended (`⟨.boot, true⟩`, its budget added), the
dispatcher's run given, the new worker at its site at once. Before publication nothing is done, held or busy, so the
join and the held ranges are trivial; the new bytes were not data memory, hence none of the entry's bytes.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem inRange_nw {A p : BitVec 64} {n : Nat} (hw : A.toNat + n ≤ 2 ^ 64) (h : InRange A n p) :
    A.toNat ≤ p.toNat ∧ p.toNat < A.toNat + n := by
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have := p.isLt
  have := A.isLt
  omega

/-- A new thread's stack and TLS block are apart. -/
theorem new_apart {stk : Nat} {img : List UInt8} {σ σ' : CState} {t u : Thread} (hn : NewThread stk img σ σ' t u)
    {p : BitVec 64} (hs : InRange (rspOf u.cpu - BitVec.ofNat 64 stk) (stk + 8) p) :
    ¬ InRange (u.fs - BitVec.ofNat 64 img.length) img.length p := by
  intro ht
  have h1 := hn.stackNw
  have h2 := hn.tlsNw
  have e1 : (rspOf u.cpu - BitVec.ofNat 64 stk).toNat = (rspOf u.cpu).toNat - stk := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (u.fs - BitVec.ofNat 64 img.length).toNat = u.fs.toNat - img.length := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := u.fs.isLt; omega
  have a1 := inRange_nw (by rw [e1]; omega) hs
  have a2 := inRange_nw (by rw [e2]; have := u.fs.isLt; omega) ht
  have := hn.apart
  unfold Apart at this
  omega

theorem countP_snoc {l : List Wk} {w : Wk} {p : Wk → Bool} (hp : p w = false) : (l ++ [w]).countP p = l.countP p := by
  simp [List.countP_append, hp]

variable [Host]

theorem GhostOk.mapped_of {c : Ctx} {ps : PS} {a : Aux} {σ : CState} {g : Ghost} (h : GhostOk c ps a σ g)
    {p : BitVec 64} (hp : g.own p ≠ .free) : (σ.mem.get? p).isSome := by
  cases e : σ.mem.get? p
  · exact absurd (h.free p e) hp
  · rfl

/-- **`pthread_create` returned**: the relation with the new worker appended. -/
theorem RelP.spawn {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} (hph : ps.d = .spawn (k + 1))
    {t t' u : Thread} {kn : Nat} (ht : x.1.1.threads c.i0 = some t) (hbj : x.2 c.i0 = false)
    (hkn : x.1.1.threads kn = Option.none) {σ' : CState}
    (hthr : σ'.threads = setThread (setThread x.1.1.threads c.i0 t') kn u) (hlive : σ'.live = x.1.1.live)
    (hspur : t'.spur = t.spur) (hnew : NewThread c.stk c.img x.1.1 σ' t u)
    (hmem : ∀ p, σ'.mem.get? p ≠ x.1.1.mem.get? p → ¬ newBytes c.stk c.img u p → dW c p)
    (hdom : ∀ p, ¬ newBytes c.stk c.img u p → (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hst' : t'.status = .run) (hpc : u.pc = lab startL)
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf σ' (newG c.stk c.img x.1.2 c.i0 kn u) c.i0 t', dGoal c (.spawn k) 67, dW c, fun _ ↦ True⟩) :
    ∃ f', RelP c ((σ', newG c.stk c.img x.1.2 c.i0 kn u), x.2)
      { ps with ws := ps.ws ++ [⟨.boot, true⟩], d := .spawn k, budget := ps.budget + u.spur }
      { a with ws := a.ws ++ [⟨kn, rspOf u.cpu, u.fs⟩], qd := 67 } f' := by
  let g := x.1.2
  let g' := newG c.stk c.img g c.i0 kn u
  let dn : WkD := ⟨kn, rspOf u.cpu, u.fs⟩
  have hgN : ∀ p, newBytes c.stk c.img u p → g'.own p = .thread kn := fun p hp ↦ by simp [g', newG, hp]
  have hgO : ∀ p, ¬ newBytes c.stk c.img u p → g'.own p = g.own p := fun p hp ↦ by simp [g', newG, hp]
  -- the new bytes
  have hNU : ∀ p, newBytes c.stk c.img u p → x.1.1.mem.get? p = Option.none := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?]
    rcases hp with hp | hp
    · exact (hnew.stack p hp).1
    · exact hnew.tlsFresh p hp
  have hNM : ∀ p, newBytes c.stk c.img u p → (σ'.mem.get? p).isSome := fun p hp ↦ by
    rcases hp with hp | hp
    · rw [ExtHashMap.get?_eq_getElem?]; exact (hnew.stack p hp).2
    · obtain ⟨i, hi, rfl⟩ := inRange_ex hp
      rw [hnew.tls i hi]; rfl
  have hmapN : ∀ p, (x.1.1.mem.get? p).isSome → ¬ newBytes c.stk c.img u p := fun p hm hn ↦ by
    rw [hNU p hn] at hm; cases hm
  have hkeep : ∀ p, (x.1.1.mem.get? p).isSome → g'.own p = g.own p := fun p hm ↦ by
    exact hgO p (hmapN p hm)
  have hfree : ∀ p, newBytes c.stk c.img u p → g.own p = .free := fun p hp ↦ h.ghost.free p (hNU p hp)
  have hsame : ∀ p, (x.1.1.mem.get? p).isSome → ¬ dW c p → σ'.mem.get? p = x.1.1.mem.get? p := fun p hm hw ↦
    Classical.byContradiction fun hne ↦ hw (hmem p hne (hmapN p hm))
  have hdWo : ∀ p, dW c p → g.own p = .thread c.i0 := fun p hp ↦ h.ghost.disp p (dW_dRegion hp)
  have hdWm : ∀ p, dW c p → (x.1.1.mem.get? p).isSome := fun p hp ↦
    h.ghost.mapped_of (by rw [hdWo p hp]; exact fun e ↦ by cases e)
  have hdom' : ∀ p, (x.1.1.mem.get? p).isSome → (σ'.mem.get? p).isSome := fun p hm ↦ (hdom p (hmapN p hm)).trans hm
  -- threads
  have hti : ∀ j, j ≠ c.i0 → j ≠ kn → σ'.threads j = x.1.1.threads j := fun j h1 h2 ↦ by
    rw [hthr]; simp [setThread, h1, h2]
  have hkni : kn ≠ c.i0 := fun e ↦ by rw [e, ht] at hkn; cases hkn
  have hknw : ∀ d ∈ a.ws, d.tid ≠ kn := fun d hd e ↦ by
    obtain ⟨k', hk', hdk⟩ := List.getElem_of_mem hd
    obtain ⟨t0, ht0, -⟩ := h.wk k' d (ps.ws[k']'(h.len ▸ hk')) (by rw [List.getElem?_eq_getElem hk', hdk])
      (List.getElem?_eq_getElem (h.len ▸ hk'))
    rw [e, hkn] at ht0; cases ht0
  have hσi : σ'.threads c.i0 = some t' := by rw [hthr]; simp [setThread, Ne.symm hkni]
  have hσk : σ'.threads kn = some u := by rw [hthr]; simp [setThread]
  -- the protocol before publication
  have hpo : ps.d.post = false := by rw [hph]; rfl
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  have hdone : ps.done = [] := hinv.pre hpo (by rw [hph]; exact fun e ↦ by cases e)
  have hnil : ∀ j, a.hold j = [] := h.hold.pre hpo
  have hwok : ∀ w ∈ ps.ws, w.ph.work = false := fun w hw ↦ by
    have := (hinv.wok w hw).cls
    rw [hpo] at this
    rcases this with ⟨-, hi | ⟨e, -⟩⟩ | ⟨e, -⟩
    · exact WPh.work_false_of_idle hi
    · cases e
    · cases e
  -- the runs
  let rD : Run := ⟨locOf σ' g' c.i0 t', dGoal c (.spawn k) 67, dW c, fun _ ↦ True⟩
  let rW : Run := ⟨locOf σ' g' kn u, wGoal c dn (seenOf a.pub ⟨.boot, true⟩) .boot (a.qw a.ws.length), wW c.toEnv dn,
    wFr c.toEnv dn⟩
  have hwAt : wGoal c dn (seenOf a.pub ⟨.boot, true⟩) .boot (a.qw a.ws.length) (locOf σ' g' kn u) :=
    ⟨hpc, rfl, rfl, hnew.df, by simp [seenOf, h.words.unpub (hinv.spawn _ hph).1]⟩
  have hwFr : wFr c.toEnv dn (locOf σ' g' kn u) := ⟨rfl, 0, .inl ⟨hpc, rfl⟩, (BitVec.sub_zero (rspOf u.cpu)).symm⟩
  -- other threads' bytes and owners
  have hownK : ∀ j, j ≠ kn → ∀ p, (g'.own p = .thread j ↔ g.own p = .thread j) := fun j hj p ↦ by
    by_cases hn : newBytes c.stk c.img u p
    · rw [hgN p hn, hfree p hn]
      exact ⟨fun e ↦ absurd (Owner.thread.inj e).symm hj, fun e ↦ by cases e⟩
    · rw [hgO p hn]
  have hmemO : ∀ j, j ≠ c.i0 → ∀ p, g.own p = .thread j → σ'.mem[p]? = x.1.1.mem[p]? := fun j hj p hp ↦ by
    have hm := h.ghost.mapped_of (by rw [hp]; exact fun e ↦ by cases e)
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    exact hsame p hm fun hw ↦ hj (Owner.thread.inj ((hdWo p hw).symm.trans hp)).symm
  -- the words
  have hw0 := h.words.congr (m' := σ'.mem) fun p hp ↦ by
    have hm : (x.1.1.mem.get? p).isSome := h.ghost.mapped_of (by
      rcases hp with hp | hp
      · rw [h.ghost.pool p hp]; exact fun e ↦ by cases e
      · rw [h.ghost.num p hp]; exact fun e ↦ by cases e)
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    refine hsame p hm fun hw ↦ ?_
    have := hdWo p hw
    rcases hp with hp | hp
    · rw [h.ghost.pool p hp] at this; cases this
    · rw [h.ghost.num p hp] at this; cases this
  have hj : ∀ q, ps.jobCur = true ∨ ((DPh.spawn k) = .publish ∧ q < 67) →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ by
    rcases e with e | e
    · exact .inl e
    · cases e.1
  have hc0 := hw0.counter
  have hr0 := hw0.running
  simp only [hnp, false_and, ite_false] at hc0 hr0
  have hcw : wordIs σ'.mem 32 8 (if DPh.spawn k = .publish ∧ 94 < 67 then 0 else ps.counter) := by
    simp only [reduceCtorEq, false_and, ↓reduceIte]; exact hc0
  have hrw : wordIs σ'.mem 60 4 (if DPh.spawn k = .publish ∧ 96 < 67 then c.T - 1 else
      (ps.ws ++ [(⟨.boot, true⟩ : Wk)]).countP Wk.owes) := by
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    rw [countP_snoc rfl]; exact hr0
  have hsw : wordIs σ'.mem 56 4 ((ps.ws ++ [(⟨.boot, true⟩ : Wk)]).countP fun w ↦ w.ph.sleep) := by
    rw [countP_snoc rfl]; exact hw0.sleeping
  -- the new list's entries
  have hgetA : ∀ k', k' < a.ws.length → (a.ws ++ [dn])[k']? = a.ws[k']? := fun k' hk ↦
    List.getElem?_append_left hk
  have hgetP : ∀ k', k' < a.ws.length → (ps.ws ++ [(⟨.boot, true⟩ : Wk)])[k']? = ps.ws[k']? := fun k' hk ↦
    List.getElem?_append_left (h.len ▸ hk)
  have hlast : ∀ k', ¬ k' < a.ws.length → ∀ d, (a.ws ++ [dn])[k']? = some d → k' = a.ws.length ∧ d = dn := by
    intro k' hk d hd
    have hlt := (List.getElem?_eq_some_iff.1 hd).1
    simp only [List.length_append, List.length_singleton] at hlt
    have e : k' = a.ws.length := by omega
    subst e
    rw [List.getElem?_append_right (le_refl _)] at hd
    simp at hd
    exact ⟨rfl, hd.symm⟩
  have hlastP : (ps.ws ++ [(⟨.boot, true⟩ : Wk)])[a.ws.length]? = some ⟨.boot, true⟩ := by
    rw [List.getElem?_append_right (Nat.le_of_eq h.len.symm), h.len, Nat.sub_self]; rfl
  have hinW : ∀ d ∈ a.ws ++ [dn], d ∈ a.ws ∨ d = dn := fun d hd ↦ by
    rcases List.mem_append.1 hd with hd | hd
    · exact .inl hd
    · exact .inr (List.mem_singleton.1 hd)
  have hregN : ∀ p, wRegion c.toEnv dn p ↔ newBytes c.stk c.img u p := fun _ ↦ Iff.rfl
  have hm0N : ∀ p, newBytes c.stk c.img u p → c.m0.dmem.get? p = Option.none := fun p hp ↦ by
    cases e : c.m0.dmem.get? p
    · rfl
    · have := h.mapped p (by rw [e]; rfl)
      exact absurd this (by rw [hNU p hp]; exact Bool.false_ne_true)
  have hW : Words c { ps with ws := ps.ws ++ [(⟨.boot, true⟩ : Wk)], d := .spawn k, budget := ps.budget + u.spur }
      { a with ws := a.ws ++ [dn], qd := 67 } σ'.mem :=
    { hw0 with
      sleeping := hsw
      counter := hcw
      running := hrw
      fn := fun e ↦ hw0.fn (hj _ e)
      data := fun e ↦ hw0.data (hj _ e)
      n := fun e ↦ hw0.n (hj _ e)
      thr := fun e ↦ hw0.thr (hj _ e) }
  have hL : c.i0 :: (a.ws ++ [dn]).map WkD.tid = (c.i0 :: a.ws.map WkD.tid) ++ [kn] := by simp [dn]
  refine ⟨upd (upd f c.i0 (some rD)) kn (some rW), ?_⟩
  refine
    { words := hW
      len := by simp [h.len], nodup := ?_, disp := ?_, wk := ?_, none := ?_, budget := ?_
      busyD := fun e ↦ absurd (hbj.symm.trans e) (by decide), busyW := ?_, ghost := ?_, hold := ?_, join := ?_
      claimB := ?_, ctrLt := h.ctrLt, ctr := fun e ↦ absurd e (by simp [DPh.post]), mapped := ?_, frame := ?_
      apartW := fun _ _ r hr ↦ by rw [hdone] at hr; cases hr
      newW := ?_, wOut := ?_, outKeep := ?_, wStk := ?_
      wOwn := fun k' d' w' hd' hw' hwk p ho ↦ by
        have hd2 : (a.ws ++ [dn])[k']? = some d' := hd'
        have hw2 : (ps.ws ++ [⟨.boot, true⟩])[k']? = some w' := hw'
        rcases Nat.lt_or_ge k' a.ws.length with hlt | hge
        · rw [List.getElem?_append_left hlt] at hd2
          rw [List.getElem?_append_left (h.len ▸ hlt)] at hw2
          exact h.wOwn k' d' w' hd2 hw2 hwk p ((hownK _ (hknw d' (List.mem_of_getElem? hd2)) p).mp ho)
        · rw [List.getElem?_append_right hge] at hd2
          obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hd2)
          by_cases hn : newBytes c.stk c.img u p
          · exact (hregN p).mpr hn
          · rw [hgO p hn] at ho
            rcases h.ownT p kn ho with e | ⟨d, hd, e⟩
            · exact absurd e hkni
            · exact absurd e (hknw d hd)
      ownT := fun p j ho ↦ by
        by_cases hj : j = kn
        · exact .inr ⟨dn, List.mem_append_right _ (List.mem_singleton_self _), hj.symm⟩
        · rcases h.ownT p j ((hownK j hj p).mp ho) with e | ⟨d, hd, e⟩
          · exact .inl e
          · exact .inr ⟨d, List.mem_append_left _ hd, e⟩ }
  · -- nodup
    rw [hL, List.nodup_append]
    refine ⟨h.nodup, by simp, fun j hj j' hj' e ↦ ?_⟩
    rw [List.mem_singleton] at hj'
    subst hj' e
    rcases List.mem_cons.1 hj with e | hj
    · exact hkni e
    · obtain ⟨d, hd, e⟩ := List.mem_map.1 hj
      exact hknw d hd e
  · -- the dispatcher
    obtain ⟨t0, ht0, hs0, -⟩ := h.disp
    refine ⟨t', hσi, by rw [hst', dStatus_run (fun e ↦ by cases e)], fun _ ↦ ⟨rD, ?_, rfl, rfl, rfl, rfl,
      trivial, hev⟩, fun e ↦ absurd (hbj.symm.trans e) (by decide)⟩
    simp [upd, hkni.symm]
  · -- the workers
    intro k' d w hdk hwk
    by_cases hk : k' < a.ws.length
    · rw [hgetA k' hk] at hdk
      rw [hgetP k' hk] at hwk
      have hdm := List.mem_of_getElem? hdk
      obtain ⟨t0, ht0, hs0, hr0⟩ := h.wk k' d w hdk hwk
      have hdi := h.wk_ne hdm
      have hdk' := hknw d hdm
      refine ⟨t0, (hti _ hdi hdk').trans ht0, hs0, ?_⟩
      have r1 := runOk_other (σ' := σ') (g' := g') (r' := rD) hdi (hmemO _ hdi) (hownK _ hdk') hr0
      exact runOk_other (σ := σ') (g := g') (r' := rW) hdk' (fun _ _ ↦ rfl) (fun _ ↦ Iff.rfl) r1
    · obtain ⟨rfl, rfl⟩ := hlast k' hk d hdk
      rw [hlastP] at hwk
      cases hwk
      refine ⟨u, hσk, hnew.run, fun _ ↦ ⟨rW, upd_self .., rfl, rfl, rfl, rfl, hwFr, .done _ hwAt⟩,
        fun e ↦ ?_⟩
      have := (h.none kn hkni hknw).2.2
      rw [this] at e; cases e
  · -- no other thread
    intro j h0 hn
    have hjk : j ≠ kn := fun e ↦ hn dn (List.mem_append_right _ (List.mem_singleton_self _)) e.symm
    have hn' : ∀ d ∈ a.ws, d.tid ≠ j := fun d hd ↦ hn d (List.mem_append_left _ hd)
    obtain ⟨h1, h2, h3⟩ := h.none j h0 hn'
    exact ⟨(hti j h0 hjk).trans h1, by simp [upd, h0, hjk, h2], h3⟩
  · -- the budget
    show ps.budget + u.spur = spurSum σ' (c.i0 :: (a.ws ++ [dn]).map WkD.tid)
    rw [h.budget, hL]
    unfold spurSum
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hσk]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [hσi, ht]; simp [hspur]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hj
      rw [hti _ (h.wk_ne hd) (hknw d hd)]
  · -- not busy
    intro k' d w hdk hwk hb
    by_cases hk : k' < a.ws.length
    · rw [hgetA k' hk] at hdk
      rw [hgetP k' hk] at hwk
      exact h.busyW k' d w hdk hwk hb
    · obtain ⟨rfl, rfl⟩ := hlast k' hk d hdk
      have := (h.none kn hkni hknw).2.2
      rw [this] at hb; cases hb
  · -- the ghost
    have hgh := h.ghost
    refine
      { pool := fun p hp ↦ by rw [hkeep p (hgh.mapped_of (by rw [hgh.pool p hp]; exact fun e ↦ by cases e))];
                              exact hgh.pool p hp
        num := fun p hp ↦ by rw [hkeep p (hgh.mapped_of (by rw [hgh.num p hp]; exact fun e ↦ by cases e))];
                             exact hgh.num p hp
        ro := fun p hp ↦ by rw [hkeep p (h.mapped p hp.2.1), hgh.ro p hp, hph]; rfl
        out := fun p ho _ ↦ ⟨fun e ↦ absurd e (by simp [DPh.post]), fun _ ↦ by
          have hm := h.mapped p (hc.outMapped p ho)
          rw [hkeep p hm]
          exact (hgh.out p ho hm).2 hpo⟩
        held := fun j r p hr ↦ by rw [hnil j] at hr; cases hr
        wk := fun d hd p hp ↦ by
          rcases hinW d hd with hd | rfl
          · have := hgh.wk d hd p hp
            rw [hkeep p (hgh.mapped_of (by rw [this]; exact fun e ↦ by cases e)), this]
          · exact hgN p hp
        disp := fun p hp ↦ by
          have := hgh.disp p hp
          rw [hkeep p (hgh.mapped_of (by rw [this]; exact fun e ↦ by cases e)), this]
        free := fun p hp ↦ by
          have hn : ¬ newBytes c.stk c.img u p := fun hn ↦ by have := hNM p hn; rw [hp] at this; cases this
          have h0 : x.1.1.mem.get? p = Option.none := by
            have := hdom p hn
            rw [hp] at this
            cases e : x.1.1.mem.get? p
            · rfl
            · rw [e] at this; cases this
          rw [hgO p hn]
          exact hgh.free p h0
        dirty := fun j hj ↦ by
          by_cases e : j = c.i0
          · simp [newG, e] at hj
          · have : g.dirty j = true := by simpa [g', newG, e] using hj
            exact absurd (hgh.dirty j this).2.1 hnp
        cls := fun p hp ↦ by
          by_cases hn : newBytes c.stk c.img u p
          · rw [hgN p hn]; exact ⟨fun e ↦ (by cases e), fun _ _ _ e ↦ by cases e⟩
          · have hm : (x.1.1.mem.get? p).isSome := (hdom p hn) ▸ hp
            rw [hgO p hn]; exact ⟨(hgh.cls p hm).1, fun _ _ _ e ↦ by cases e⟩ }
  · -- nothing held
    exact
      { sub := fun j r hr ↦ by rw [hnil j] at hr; cases hr
        pre := fun _ ↦ hnil
        wk := fun _ d _ _ _ hne ↦ absurd (hnil d.tid) hne
        task := fun k' d w s e hdk hwk hph' ↦ by
          by_cases hk : k' < a.ws.length
          · rw [hgetA k' hk] at hdk
            rw [hgetP k' hk] at hwk
            have := h.hold.task k' d w s e hdk hwk hph'
            rw [hnil] at this; cases this
          · obtain ⟨rfl, rfl⟩ := hlast k' hk d hdk
            rw [hlastP] at hwk
            cases hwk
            cases hph'
        dtask := fun s e he ↦ by cases he
        other := fun j _ _ ↦ hnil j }
  · -- the join: nothing done
    exact
      { run := fun r hr ↦ by simp only [hdone] at hr; cases hr
        fresh := fun r hr ↦ by simp only [hdone] at hr; cases hr
        apart := fun r hr ↦ by simp only [hdone] at hr; cases hr
        ro := fun p hp ↦ by
          have hm := h.mapped p (hc.roMapped p hp)
          rw [← h.join.ro p hp]
          exact hsame p hm fun hw ↦ (h.wOut p (.inl hw)).1 hp
        live := fun q hq ↦ h.join.live q (by rw [← hlive]; exact hq) }
  · -- claims
    intro b hb
    rcases hb with hb | ⟨w, hw, hph'⟩
    · cases hb
    · rcases List.mem_append.1 hw with hw | hw
      · exact h.claimB b (.inr ⟨w, hw, hph'⟩)
      · rw [List.mem_singleton] at hw; subst hw; cases hph'
  · -- mapped
    exact fun p hm ↦ hdom' p (h.mapped p hm)
  · -- the frame
    intro p hm ho hw hu
    have hm' := h.mapped p hm
    have hu' : ¬ usesOf c.toEnv c.m0.regs.fsBase.toBitVec a.ws p := fun hu0 ↦ hu (by
      rcases hu0 with h1 | h1 | h1 | ⟨d, hd, hr⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr ⟨d, List.mem_append_left _ hd, hr⟩)))
    rw [← h.frame p hm ho hw hu']
    refine hsame p hm' fun hw' ↦ ?_
    rcases hw' with h1 | h1 | h1
    · exact hw h1
    · exact hu (.inr (.inl h1))
    · exact hu (.inr (.inr (.inl h1)))
  · -- new workers
    intro d hd
    rcases hinW d hd with hd | rfl
    · exact h.newW d hd
    · exact .inr fun p hp ↦ hm0N p hp
  · -- local writes are no input or output
    rintro p (hw | ⟨d, hd, hw⟩)
    · exact h.wOut p (.inl hw)
    · rcases hinW d hd with hd | rfl
      · exact h.wOut p (.inr ⟨d, hd, hw⟩)
      · have h0 := hm0N p hw
        refine ⟨fun hr ↦ ?_, fun ho ↦ ?_⟩
        · have := hc.roMapped p hr; rw [h0] at this; cases this
        · have := hc.outMapped p ho; rw [h0] at this; cases this
  · -- outputs kept
    intro p ho hnd
    have hm := h.mapped p (hc.outMapped p ho)
    rw [← h.outKeep p ho (by rw [hdone]; exact fun _ hr ↦ by cases hr)]
    exact hsame p hm fun hw ↦ (h.wOut p (.inl hw)).2 ho
  · -- the new worker's stack
    intro d hd
    rcases hinW d hd with hd | rfl
    · exact h.wStk d hd
    · exact ⟨hnew.align, hnew.stackNw.1, hnew.stackNw.2, fun p hp ↦ new_apart hnew hp⟩

end

end X86.Conc.Rel
