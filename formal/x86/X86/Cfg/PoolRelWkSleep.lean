module

public import X86.Cfg.PoolRelWords
public import X86.Cfg.PoolRelWk

/-!
# A worker going to sleep and waking: `lock incl/decl sleeping`

`wk_sleeping`: a worker's action whose only shared effect is `sleeping`'s new value `y` (the count of the workers in
the protocol's sleep after it), nothing moved: the step's frame and the relation after it, the rank lower.
`site_wInc` (directive 25, `inc` to `wait`) and `site_wDec` (33, `dec` to `check`) apply it to `SitesW.w_sleepInc`
and `w_sleepDec`, each with its next segment's run a hypothesis.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Sym

@[expose] public section

/-- A worker list that is not empty is shorter than `NUM_THREADS`. -/
theorem ws_lt {n T : Nat} {s : PS} (h : Inv n T s) (hne : s.ws ≠ []) : s.ws.length < T := by
  cases hs : s.started
  · cases hl : s.d.locked
    · exact absurd (h.fresh hs hl) hne
    · cases hd : s.d with
      | spawn k => have := (h.spawn k hd).2; omega
      | setStarted => have := (h.setSt hd).2; omega
      | publish => have := h.stPost (.inl hd); rw [hs] at this; cases this
      | _ =>
        first
        | (rw [hd] at hl; exact absurd hl (by decide))
        | (have := h.stPost (.inr (by rw [hd]; rfl)); rw [hs] at this; cases this)
  · have := h.started hs
    omega

variable [Host]

/-- **The words** after a store of `sleeping`'s new value by a worker's action that keeps `running`. -/
theorem words_sleep {c : Ctx} {ps : PS} {a : Aux} {m : DataMem} {Q : Nat → Nat} (h : Words c ps a m) {k : Nat}
    {w w' : Wk} (hw : ps.ws[k]? = some w) (ho : w'.owes = w.owes)
    (hnum : ∀ q, InRange numThreadsAddr 8 q → ¬ poolB q) {y : BitVec 32}
    (hy : y.toNat = ({ ps with ws := ps.ws.set k w' } : PS).sleeping) :
    Words c { ps with ws := ps.ws.set k w' } { a with qw := Q } (Mem.storeInt m (poolA 56) 4 y.toInt) := by
  have hrn : ({ ps with ws := ps.ws.set k w' } : PS).running = ps.running := countP_set hw ho
  exact
    { lock := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.lock
      pub := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := by unfold wordIs; rw [loadInt_store32, hy]
      started := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.panic
      counter := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.counter
      running := by
        rw [hrn]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.running
      fn := fun hc ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.fn hc)
      data := fun hc ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.data hc)
      n := fun hc ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.n hc)
      thr := fun hc ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.thr hc)
      num := by
        rw [loadInt_agree (by decide) fun q hq ↦ Classical.byContradiction fun hne ↦
          hnum q hq (poolB_store (o := 56) (n := 4) (by decide) (by decide) hne)]
        exact h.num
      unpub := h.unpub }

/-- **A worker's action storing `sleeping`**: the step's frame, and the relation after it with the rank lower. -/
theorem wk_sleeping {c : Ctx} (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk}
    (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) {t : Thread} (ht : x.1.1.threads d.tid = some t)
    (hbj : x.2 d.tid = false) (hn : wNext c.F.n ps w w' ps) (hwk : w.ph.work = false) (hwk' : w'.ph.work = false)
    (hcur : w'.cur = w.cur) (hst : t.status = .run) (hst' : wStatus w'.ph = .run) {y : BitVec 32}
    (hy : y.toNat = ({ ps with ws := ps.ws.set k w' } : PS).sleeping) {s1 : MachineState}
    (hm : s1.data.dmem = Mem.storeInt x.1.1.mem (poolA 56) 4 y.toInt) {q' : Nat}
    (hfrs : wFr c.toEnv d (locOf x.1.1 x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc }))
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf x.1.1 x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc },
        wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    PoolStepA c.F c.m0 U x.2 x.1 (x.1.1.after d.tid t s1, moveG x.1.2 d.tid (fun _ ↦ False) .shared) ∧
      ∃ m' f', I c ((x.1.1.after d.tid t s1, moveG x.1.2 d.tid (fun _ ↦ False) .shared), x.2) m' f' ∧
        ltM m' (μ c.F.n c.T ps, m2) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hcl : wClaim w'.ph = false := wClaim_of_work hwk'
  have hcl0 : wClaim w.ph = false := wClaim_of_work hwk
  have howes : w'.owes = w.owes := by simp [Wk.owes, hcur, hwk, hwk']
  have hl : Mem.loadInt x.1.1.mem (poolA 56) 4 = some (ps.sleeping : Int) := h.words.sleeping
  have hσm : (x.1.1.after d.tid t s1).mem = Mem.storeInt x.1.1.mem (poolA 56) 4 y.toInt := hm
  have hdom : ∀ p, ((x.1.1.after d.tid t s1).mem.get? p).isSome = (x.1.1.mem.get? p).isSome := fun p ↦ by
    rw [hσm]; exact dom_store hl p
  have hchg : ∀ p, (x.1.1.after d.tid t s1).mem[p]? ≠ x.1.1.mem[p]? → poolB p := fun p hp ↦
    poolB_store (o := 56) (n := 4) (by decide) (by decide) (by rw [hσm] at hp; exact hp)
  have hown := moveG_none_own x.1.2 d.tid .shared
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  have hghost : GhostOk c { ps with ws := ps.ws.set k w' } a' (x.1.1.after d.tid t s1)
      (moveG x.1.2 d.tid (fun _ ↦ False) .shared) := by
    refine ghost_same h.ghost hown hdom rfl rfl rfl rfl fun j hj ↦ h.ghost.dirty j ?_
    by_cases e : j = d.tid
    · simp [moveG, e] at hj
    · simpa [moveG, e] using hj
  have hloc : locOf (x.1.1.after d.tid t s1) (moveG x.1.2 d.tid (fun _ ↦ False) .shared) d.tid
      { t with cpu := s1.data, pc := s1.pc } = locOf x.1.1 x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc } :=
    locOf_congr _ (fun p hp ↦ Classical.byContradiction fun hne' ↦ by
      have := h.ghost.pool p (hchg p hne')
      rw [hp] at this
      cases this) (fun p ↦ by rw [hown])
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv hghost id) rfl
        hghost.free, ?_⟩
  refine I_act hinv (act_wk hw hn) (h.site (a' := a') (ps' := { ps with ws := ps.ws.set k w' })
    (σ' := x.1.1.after d.tid t s1) (g' := moveG x.1.2 d.tid (fun _ ↦ False) .shared)
    (t' := { t with cpu := s1.data, pc := s1.pc }) hc hinv ht hbj (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl
    (fun p hp ↦ .inl (hchg p hp)) hdom (fun p _ _ ↦ by rw [hown]) rfl (List.length_set ..) rfl rfl rfl
    (fun _ ↦ ⟨rfl, rfl⟩) ?_ (by
      rw [hσm]
      refine words_sleep h.words hw howes (fun q hq hb ↦ ?_) hy
      have := h.ghost.pool q hb
      rw [h.ghost.num q hq] at this
      cases this) hghost
    (hold_wk h.hold hw hd hwk hwk' rfl rfl) ?_ h.ctrLt ?_
    (r' := ⟨_, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) rfl
    (by have := hfrs; rw [← hloc] at this; exact this) (by have := hev; rw [← hloc] at this; exact this)
    (fun he ↦ absurd he hne) ?_
    (h.wOwnSet hd hw fun _ ↦ ⟨hwk, fun p ho ↦ by rw [hown] at ho; exact ho⟩))
  · intro k' d' w'' hd' hdj hw''
    have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
    rw [getElem?_set_ne' hk] at hw''
    exact ⟨w'', hw'', rfl, rfl, by simp [a', hk]⟩
  · intro b hb
    refine h.claimB b ?_
    rcases hb with hb | ⟨w0, hw0, hph⟩
    · exact .inl hb
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact .inr ⟨w0, hw0, hph⟩
      · rw [hph] at hcl
        cases hcl
  · intro hp
    have : claimers { ps with ws := ps.ws.set k w' } = claimers ps := by
      unfold claimers
      rw [countP_set hw (p := fun w ↦ wClaim w.ph) (by simp [hcl, hcl0])]
    rw [this]
    exact h.ctr hp
  · intro k' d' w'' hd' hdj hw''
    have hk := h.idx_unique hd hd' hdj
    subst hk
    rw [hd] at hd'
    cases hd'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
    cases hw''
    refine ⟨by rw [hst]; exact hst'.symm, ?_, rfl, rfl⟩
    simp [a', seenOf, hcur]

/-- **`lock incl sleeping`** (directive 25): `inc` to `wait`, its run continuing to the futex call (32). -/
theorem site_wInc {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) (hph : w.ph = .inc) {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hseg : ∀ s, wMap d s → wFr c.toEnv d s → s.pc = wA c.toEnv 26 → WBase d (seenOf a.pub w) 0 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w) .wait 32, wW c.toEnv d, wFr c.toEnv d⟩)
    {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB⟩ := hg
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 25)) := .inr (.inl ⟨25, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 25) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hwm : w ∈ ps.ws := List.mem_of_getElem? hw
  have hlt : ps.ws.length < c.T := ws_lt hinv (List.ne_nil_of_mem hwm)
  have hT := hc.T32
  have hsl : ({ ps with ws := ps.ws.set k ⟨.wait, w.cur⟩ } : PS).sleeping = ps.sleeping + 1 :=
    countP_set_on hw (by rw [hph]; rfl) rfl
  have hsle : ({ ps with ws := ps.ws.set k ⟨.wait, w.cur⟩ } : PS).sleeping ≤ ps.ws.length := by
    have := List.countP_le_length (p := fun w : Wk ↦ w.ph.sleep) (l := ps.ws.set k ⟨.wait, w.cur⟩)
    rw [List.length_set] at this
    exact this
  refine w_sleepInc he.pw (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide)))
    h.words.sleeping fun fl _ ↦ ?_
  refine wk_sleeping hc hU hinv h hd hw ht hbj (w' := ⟨.wait, w.cur⟩) (by simp [wNext, hph]) (by rw [hph]; rfl)
    rfl rfl (by rw [hst]; rfl) rfl ?_ rfl
    ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨26, by decide, rfl, rfl⟩)))), hB.rsp⟩
    (hseg _ (h.wMapL he hc (List.mem_of_getElem? hd) _)
      ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨26, by decide, rfl, rfl⟩)))), hB.rsp⟩ rfl
      ⟨hB.rsp, hB.fs, hB.df, hB.inTask, hB.r15, hB.rbx⟩)
  rw [hsl, BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
  omega

/-- **`lock decl sleeping`** (directive 33): `dec` to `check`, its run continuing to the load at 35. -/
theorem site_wDec {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) (hph : w.ph = .dec) {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 34 → WBase d (seenOf a.pub w) 0 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w) .check 35, wW c.toEnv d, wFr c.toEnv d⟩)
    {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB⟩ := hg
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 33)) := .inr (.inl ⟨33, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 33) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hwm : w ∈ ps.ws := List.mem_of_getElem? hw
  have hlt : ps.ws.length < c.T := ws_lt hinv (List.ne_nil_of_mem hwm)
  have hT := hc.T32
  have hsl : ({ ps with ws := ps.ws.set k ⟨.check, w.cur⟩ } : PS).sleeping + 1 = ps.sleeping :=
    countP_set_off hw (by rw [hph]; rfl) rfl
  have hsle : ps.sleeping ≤ ps.ws.length := List.countP_le_length
  refine w_sleepDec he.pw (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide)))
    h.words.sleeping fun fl _ ↦ ?_
  refine wk_sleeping hc hU hinv h hd hw ht hbj (w' := ⟨.check, w.cur⟩) (by simp [wNext, hph]) (by rw [hph]; rfl)
    rfl rfl (by rw [hst]; rfl) rfl ?_ rfl
    ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨34, by decide, rfl, rfl⟩)))), hB.rsp⟩
    (hseg _ ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨34, by decide, rfl, rfl⟩)))), hB.rsp⟩ rfl
      ⟨hB.rsp, hB.fs, hB.df, hB.inTask, hB.r15, hB.rbx⟩)
  rw [BitVec.toNat_sub, BitVec.ofInt_natCast, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
  omega

end

end X86.Conc.Rel
