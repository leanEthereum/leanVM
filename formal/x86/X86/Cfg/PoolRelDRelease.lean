module

public import X86.Cfg.PoolRelDLock

/-!
# The dispatcher's release

`site_dPanic` (directive 182, `xchg` of the panic slot, null stored back): a stuttering site of `release`, nothing
moved. `ghost_release`, `hold_release`: past the drain every output is the dispatcher's or `shared`, the workers hold
nothing. `site_dUnlock` (184, `xchg` of the lock with 0): `release` to `done`, the `shared` outputs taken by the
dispatcher, every held range dropped; its run continues from 185 to the return (`done`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

/-- At `release` the workers hold no range. -/
theorem hold_release {c : Ctx} {ps : PS} {a : Aux} (hinv : Inv c.F.n c.T ps) (h : HoldOk c ps a)
    (hph : ps.d = .release) (hlen : a.ws.length = ps.ws.length) {j : Nat} (hj : j ≠ c.i0) : a.hold j = [] := by
  by_cases hw : ∃ (k : Nat) (d : WkD), a.ws[k]? = some d ∧ d.tid = j
  · obtain ⟨k, d, hd, rfl⟩ := hw
    have hk : k < ps.ws.length := hlen ▸ (List.getElem?_eq_some_iff.mp hd).1
    obtain ⟨w, hw⟩ : ∃ w, ps.ws[k]? = some w := ⟨_, List.getElem?_eq_getElem hk⟩
    refine Classical.byContradiction fun hne ↦ ?_
    have hwk := h.wk k d w hd hw hne
    have h0 : ps.running = 0 := hinv.rel hph
    have : 0 < ps.running := List.countP_pos_iff.mpr ⟨w, List.mem_of_getElem? hw, by simp [Wk.owes, hwk]⟩
    omega
  · refine h.other j hj fun d hd e ↦ hw ?_
    obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
    exact ⟨k, d, by rw [List.getElem?_eq_getElem hk, hdk], e⟩

theorem dcode182 : code.drop 182 =
    .instr (.regular .W64 .W64 (.xchg (.mem (ripAdd poolL 40)) (.low .rbx .W64))) :: code.drop 183 := code182


variable [Host]

/-- **The words after the panic slot's store of null.** -/
theorem words_panic {c : Ctx} {ps : PS} {a a' : Aux} {m : DataMem} {g : Ghost} (h : Words c ps a m)
    (hnp : ps.d ≠ .publish) (hpub : a'.pub = a.pub) (hpool : ∀ p, poolB p → g.own p = .shared)
    (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro) {y : BitVec 64} (hy : y.toNat = 0) :
    Words c ps a' (Mem.storeInt m (poolA 40) 8 y.toInt) := by
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hnq' : ∀ q, ¬ (ps.d = .publish ∧ q < a'.qd) := fun q e ↦ hnp e.1
  have hj : ∀ q, ps.jobCur = true ∨ (ps.d = .publish ∧ q < a'.qd) → ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl e; exact absurd e (hnq' q)
  have hc0 := h.counter
  have hr0 := h.running
  simp only [hnq, ite_false] at hc0 hr0
  exact
    { lock := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.lock
      pub := hpub ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.sleeping
      started := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := by unfold wordIs; rw [loadInt_store64, hy]
      counter := by
        simp only [hnq', ite_false]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hc0
      running := by
        simp only [hnq', ite_false]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hr0
      fn := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.fn (hj _ e))
      data := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.data (hj _ e))
      n := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.n (hj _ e))
      thr := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.thr (hj _ e))
      num := num_store (by decide) hpool hnum (by decide) h.num
      unpub := fun e ↦ by rw [hpub]; exact h.unpub e }

/-- **`release`'s `xchg` of the panic slot** (directive 182, null stored back), a stuttering site. -/
theorem site_dPanic {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .release) (hq : a.qd = 182) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 183 → DBase c 0 1 s → rq s .rbx = 0#64 →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .release 184, dW c, fun _ ↦ True⟩) :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧
      ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph, hq] at hg
  obtain ⟨hB, hg⟩ := hg
  obtain ⟨hpc, hrbx⟩ : t.pc = Host.addrOf (c.kd + 182) ∧ rq (locOf x.1.1 x.1.2 c.i0 t) .rbx = 0#64 := by
    rcases hg with ⟨-, h1, h2⟩ | ⟨e, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd e (by decide)
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 182)) := .inl ⟨182, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hnp : ps.d ≠ .publish := by rw [hph]; decide
  refine d_panic he.pd (he.noExt _ hpool) ht hpc (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide)))
    h.words.panic (A := fun _ ↦ False) (fun _ h ↦ h.elim) ?_
  have hrbx' : (t.cpu.regs.get (.low .rbx .W64)).toNat = 0 := by
    rw [getW64]
    have : t.cpu.regs.get64 .rbx = 0#64 := hrbx
    rw [this]
    rfl
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 40) 8
      (t.cpu.regs.get (.low .rbx .W64)).toInt).get? p).isSome = (x.1.1.mem.get? p).isSome := dom_store h.words.panic
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 40) 8
      (t.cpu.regs.get (.low .rbx .W64)).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 40) (n := 8) (by decide) (by decide) hp
  have hown := moveG_none_own x.1.2 c.i0 (.thread c.i0)
  have hgh : GhostOk c ps { a with qd := 184 } (x.1.1.after c.i0 t ⟨({ t.cpu with
      dmem := Mem.storeInt x.1.1.mem (poolA 40) 8 (t.cpu.regs.get (.low .rbx .W64)).toInt } : MachineData).setReg
        (.low .rbx .W64) (BitVec.ofInt _ ((0 : Nat) : Int)), Host.addrOf (c.kd + 182 + 1)⟩)
      (moveG x.1.2 c.i0 (fun _ ↦ False) (.thread c.i0)) :=
    ghost_same h.ghost hown hdom rfl rfl rfl rfl fun j hj ↦ by
      by_cases e : j = c.i0
      · simp [moveG, e] at hj
      · have : x.1.2.dirty j = true := by simpa [moveG, e] using hj
        exact absurd (h.ghost.dirty j this).2.1 hnp
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv hgh id) rfl hgh.free, ?_⟩
  refine I_stut hinv (h.dstep hc hinv ht hbj (a' := { a with qd := 184 }) rfl rfl rfl
    (fun p hp ↦ .inl (hchg p hp)) hdom (fun p _ _ ↦ by rw [hown]) rfl rfl rfl rfl rfl rfl rfl
    (words_panic (a' := { a with qd := 184 }) h.words hnp rfl h.ghost.pool h.ghost.num hrbx') hgh
    ⟨h.hold.sub, h.hold.pre, h.hold.wk, h.hold.task, h.hold.dtask, h.hold.other⟩ h.claimB h.ctrLt h.ctr
    (by rw [hst, hph]) ?_) ?_
  · rw [hph, locOf_congr _ (fun p hp ↦ by
      have : ¬ poolB p := fun hb ↦ by rw [h.ghost.pool p hb] at hp; cases hp
      first
        | exact get_store_pool (by decide) (by decide) this
        | (rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
           exact get_store_pool (by decide) (by decide) this)) (fun p ↦ by rw [hown])]
    exact hseg _ (h.dMapL hc _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩
      ((get64_set64_self _ .rbx _).trans rfl)
  · unfold stut
    have hb : x.2 c.i0 = false := hbj
    simp only [hb, hph, hq]
    refine Nat.add_lt_add_right ?_ _
    decide

omit [Host] in
theorem movable_thread {i k : Nat} {o : Owner} (h : Movable i o) (he : o = .thread k) : k = i := by
  rcases h with h | h | h <;> rw [h] at he <;> cases he; rfl

/-- **The ghost at `done`**: every movable byte of data memory off the pool's words, `NUM_THREADS` and the workers'
bytes (`A`: the `shared` outputs, the inputs, the bytes given back) taken by the dispatcher, no range held. -/
theorem ghost_release {c : Ctx} (hc : CtxOk c) {ps ps' : PS} {a a' : Aux} {σ σ' : CState} {g : Ghost}
    {A : BitVec 64 → Prop} (hinv : Inv c.F.n c.T ps) (h : GhostOk c ps a σ g) (hho : HoldOk c ps a)
    (hlen : a.ws.length = ps.ws.length) (hph : ps.d = .release) (hpo' : ps'.d.post = false)
    (hl' : ps'.d.locked = false) (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome) (hws : a'.ws = a.ws)
    (hA : ∀ p, A p ↔ (σ.mem.get? p).isSome ∧ ¬ poolB p ∧ ¬ InRange numThreadsAddr 8 p ∧
      (∀ d ∈ a.ws, ¬ wRegion c.toEnv d p) ∧ Movable c.i0 (g.own p))
    (hhold : ∀ j, a'.hold j = []) (hmap : ∀ p, movIn c p → (σ.mem.get? p).isSome)
    (hth : ∀ p j, g.own p = .thread j → j = c.i0 ∨ ∃ d ∈ a.ws, wRegion c.toEnv d p) :
    GhostOk c ps' a' σ' (moveG g c.i0 A (.thread c.i0)) := by
  have hpo : ps.d.post = true := by rw [hph]; rfl
  have hl : ps.d.locked = true := by rw [hph]; rfl
  have hs : ∀ p, (σ'.mem.get? p).isSome → (σ.mem.get? p).isSome := fun p hp ↦ hdom p ▸ hp
  have hwA : ∀ p, (∃ d ∈ a.ws, wRegion c.toEnv d p) → ¬ A p := fun p ⟨d, hd, hw⟩ hp ↦ ((hA p).mp hp).2.2.2.1 d hd hw
  have hnw : ∀ p, g.own p = .shared ∨ g.own p = .ro → ∀ d ∈ a.ws, ¬ wRegion c.toEnv d p := fun p ho d hd hw ↦ by
    rcases ho with ho | ho <;> rw [h.wk d hd p hw] at ho <;> cases ho
  have hi0 : ∀ p, g.own p = .thread c.i0 → (moveG g c.i0 A (.thread c.i0)).own p = .thread c.i0 := fun p ho ↦ by
    by_cases hA' : A p
    · exact moveG_own_of hA'
    · rw [moveG_own_not hA']; exact ho
  refine
    { pool := fun p hp ↦ by
        rw [moveG_own_not fun hp' ↦ ((hA p).mp hp').2.1 hp]; exact h.pool p hp
      num := fun p hp ↦ by rw [moveG_own_not fun hp' ↦ ((hA p).mp hp').2.2.1 hp]; exact h.num p hp
      ro := fun p hp ↦ by
        have ho : g.own p = .ro := by rw [h.ro p hp, hl]; rfl
        have hA' : A p := (hA p).mpr ⟨hmap p hp, fun hb ↦ (by rw [h.pool p hb] at ho; cases ho), hp.2.2,
          hnw p (.inr ho), .inr (.inr ho)⟩
        rw [moveG_own_of hA', hl']; rfl
      out := fun p ho hs' ↦ ⟨fun hp ↦ (by rw [hpo'] at hp; cases hp), fun _ ↦ ?_⟩
      held := fun j r p hr ↦ by rw [hhold] at hr; cases hr
      wk := fun d hd p hp ↦ by
        rw [hws] at hd
        rw [moveG_own_not (hwA p ⟨d, hd, hp⟩)]; exact h.wk d hd p hp
      disp := fun p hp ↦ hi0 p (h.disp p hp)
      free := fun p hn ↦ ?_
      dirty := fun j hj ↦ ?_
      cls := fun p hp ↦ ⟨?_, fun hb hn hw _ ↦ ?_⟩ }
  · have hs0 := hs p hs'
    rcases (h.out p ho hs0).1 hpo with hs1 | ⟨j, r, hr, -, he⟩
    · exact moveG_own_of ((hA p).mpr ⟨hs0, fun hb ↦ (hc.poolApart p hb).1 (.inr ho),
        fun hn ↦ (hc.numApart p hn).2 ho, hnw p (.inl hs1), .inr (.inl hs1)⟩)
    · by_cases hj : j = c.i0
      · subst hj; exact hi0 p he
      · rw [hold_release hinv hho hph hlen hj] at hr
        cases hr
  · have hn0 : σ.mem.get? p = none := Option.not_isSome_iff_eq_none.mp (by rw [← hdom p, hn]; simp)
    rw [moveG_own_not fun hp ↦ by have := ((hA p).mp hp).1; rw [hn0] at this; cases this]
    exact h.free p hn0
  · by_cases e : j = c.i0
    · simp [moveG, e] at hj
    · have : g.dirty j = true := by simpa [moveG, e] using hj
      have := (h.dirty j this).2.1
      rw [hph] at this
      cases this
  · exact moveG_nfree (fun e ↦ by cases e) (h.cls p (hs p hp)).1
  · rw [hws] at hw
    have hs0 := hs p hp
    by_cases hm : Movable c.i0 (g.own p)
    · exact moveG_own_of ((hA p).mpr ⟨hs0, hb, hn, hw, hm⟩)
    · exfalso
      have hnf := (h.cls p hs0).1
      cases ho : g.own p with
      | free => exact hnf ho
      | shared => exact hm (.inr (.inl ho))
      | ro => exact hm (.inr (.inr ho))
      | thread j =>
        rcases hth p j ho with rfl | ⟨d, hd, hwd⟩
        · exact hm (.inl ho)
        · exact hw d hd hwd

/-- **The dispatcher's unlock** (directive 184, `xchg` of the lock with 0): `release` to `done`. -/
theorem site_dUnlock {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .release) (hq : a.qd = 184) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 185 → DBase c 0 1 s → rq s .rax = 1#64 → rq s .rbx = 0#64 →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done 0, dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph, hq] at hg
  obtain ⟨hB, hg⟩ := hg
  obtain ⟨hpc, hrax, hrbx⟩ : t.pc = Host.addrOf (c.kd + 184) ∧ rq (locOf x.1.1 x.1.2 c.i0 t) .rax = 0#64 ∧
      rq (locOf x.1.1 x.1.2 c.i0 t) .rbx = 0#64 := by
    rcases hg with ⟨e, -⟩ | ⟨-, h1, h2, h3⟩
    · exact absurd e (by decide)
    · exact ⟨h1, h2, h3⟩
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 184)) := .inl ⟨184, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hnp : ps.d ≠ .publish := by rw [hph]; decide
  have hl1 : ps.lock = 1 := by rw [hinv.lock, hph]; rfl
  have hlw : wordIs x.1.1.mem 48 4 1 := hl1 ▸ h.words.lock
  let A : BitVec 64 → Prop := fun p ↦ (x.1.1.mem.get? p).isSome ∧ ¬ poolB p ∧ ¬ InRange numThreadsAddr 8 p ∧
    (∀ d ∈ a.ws, ¬ wRegion c.toEnv d p) ∧ Movable c.i0 (x.1.2.own p)
  refine dexec_xchg ht hpc (at_ he.pd code184) (he.noExt _ hpool) (addrIs_pool 48)
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hlw
    ⟨moveG x.1.2 c.i0 A (.thread c.i0), lockedGhost_move (fun q hq ↦ hq.2.2.2.2) (.inl rfl), ?_⟩
  have hrax' : (t.cpu.regs.get (.low .rax .W32)).toNat = 0 := by
    rw [X86.Sym.get_low]
    have : t.cpu.regs.get64 .rax = 0#64 := hrax
    rw [this]
    rfl
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rax .W32)).toInt).get? p).isSome = (x.1.1.mem.get? p).isSome := dom_store hlw
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rax .W32)).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 48) (n := 4) (by decide) (by decide) hp
  have hi0 : ∀ p, x.1.2.own p = .thread c.i0 → (moveG x.1.2 c.i0 A (.thread c.i0)).own p = .thread c.i0 :=
    fun p ho ↦ by by_cases hA : A p <;> simp [moveG, hA, ho]
  have hrel0 : ps.running = 0 := hinv.rel hph
  have hnotask : ∀ k (w : Wk), ps.ws[k]? = some w → w.ph.work = false := fun k w hw ↦ by
    cases hwk : w.ph.work
    · rfl
    · have : 0 < ps.running := List.countP_pos_iff.mpr ⟨w, List.mem_of_getElem? hw, by simp [Wk.owes, hwk]⟩
      omega
  have hwk : ∀ d ∈ a.ws, ∃ (k : Nat) (w : Wk), a.ws[k]? = some d ∧ ps.ws[k]? = some w ∧ w.ph.work = false := fun d
      hd ↦ by
    obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
    have hk' : k < ps.ws.length := h.len ▸ hk
    exact ⟨k, _, by rw [List.getElem?_eq_getElem hk, hdk], List.getElem?_eq_getElem hk',
      hnotask k _ (List.getElem?_eq_getElem hk')⟩
  have hnb : ∀ j, x.2 j = true → False := fun j hj ↦ by
    by_cases hj0 : j = c.i0
    · subst hj0
      rcases h.busyD hj with ⟨s, e, he⟩ | ⟨he, -⟩ <;> rw [hph] at he <;> cases he
    · by_cases hw : ∃ d ∈ a.ws, d.tid = j
      · obtain ⟨d, hd, rfl⟩ := hw
        obtain ⟨k, w, hdk, hwk', hwork⟩ := hwk d hd
        obtain ⟨s, e, hph'⟩ := h.busyW k d w hdk hwk' hj
        rw [hph'] at hwork
        cases hwork
      · rw [(h.none j hj0 fun d hd e ↦ hw ⟨d, hd, e⟩).2.2] at hj
        cases hj
  have hgh := ghost_release (ps' := { ps with lock := 0, d := .done })
    (a' := { a with qd := 0, hold := fun _ ↦ [] }) (σ' := x.1.1.after c.i0 t ⟨({ t.cpu with
      dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rax .W32)).toInt } :
        MachineData).setReg (.low .rax .W32) (BitVec.ofInt _ ((1 : Nat) : Int)), Host.addrOf (c.kd + 184 + 1)⟩)
    hc hinv h.ghost h.hold h.len hph rfl rfl hdom rfl (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) (fun p hp ↦ h.mapped p hp.2.1)
    fun p j ho ↦ (h.ownT p j ho).imp_right fun ⟨d, hd, hdj⟩ ↦ by
      obtain ⟨k, w, hdk, hwk', hwork⟩ := hwk d hd
      exact ⟨d, hd, h.wOwn k d w hdk hwk' hwork p (by rw [hdj]; exact ho)⟩
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp)))
    (hgh.roB fun j hj ↦ (hnb j hj).elim) rfl hgh.free, ?_⟩
  refine I_act hinv (i := .disp) (ps' := { ps with lock := 0, d := .done })
    (by show dNext _ _ _ _; unfold dNext; rw [hph])
    (h.dstep hc hinv ht hbj (a' := { a with qd := 0, hold := fun _ ↦ [] }) rfl rfl rfl
      (fun p hp ↦ .inl (hchg p hp)) hdom
      (fun p k hk ↦ moveG_thread (fun q hq e ↦ hk (movable_thread hq.2.2.2.2 e)) (fun e ↦ hk (by cases e; rfl)) p)
      rfl rfl rfl rfl rfl rfl rfl ?_ hgh
      { sub := fun j r hr ↦ by cases hr
        pre := fun _ _ ↦ rfl
        wk := fun _ _ _ _ _ hne ↦ absurd rfl hne
        task := fun k d w s e _ hw hph' ↦ by
          have := hnotask k w hw
          rw [hph'] at this
          cases this
        dtask := fun s e hs ↦ by cases hs
        other := fun _ _ _ ↦ rfl }
      (fun b hb ↦ by
        rcases hb with hb | hb
        · cases hb
        · exact h.claimB b (.inr hb))
      h.ctrLt (fun hp ↦ by cases hp) (by rw [hst, hph]; rfl) ?_)
  · exact words_lock (ps' := { ps with lock := 0, d := .done }) (a' := { a with qd := 0, hold := fun _ ↦ [] })
      h.words hnp (fun q _ e ↦ by cases e.1) rfl rfl rfl rfl rfl rfl h.ghost.pool h.ghost.num hrax'
  · have hB' := hB.keep (s' := locOf (x.1.1.after c.i0 t ⟨({ t.cpu with
        dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rax .W32)).toInt } :
          MachineData).setReg (.low .rax .W32) (BitVec.ofInt _ ((1 : Nat) : Int)), Host.addrOf (c.kd + 184 + 1)⟩)
        (moveG x.1.2 c.i0 A (.thread c.i0)) c.i0 { t with
          cpu := ({ t.cpu with
            dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rax .W32)).toInt } :
              MachineData).setReg (.low .rax .W32) (BitVec.ofInt _ ((1 : Nat) : Int))
          pc := Host.addrOf (c.kd + 184 + 1) }) hc (get64_set64_ne (r := .rax) (r' := .rsp) _ _ (by decide)) rfl rfl
      fun p hp ↦ by
      have ho : x.1.2.own p = .thread c.i0 := h.ghost.disp p (by
        rcases hp with hp | hp
        · exact .inl hp
        · exact .inr (.inl hp))
      refine locOf_get_eq ho (hi0 p ho) ?_
      exact get_store_pool (by decide) (by decide) fun hb ↦ by rw [h.ghost.pool p hb] at ho; cases ho
    exact hseg _ (h.dMapD hc (fun p _ ↦ dom_store h.words.lock p)
      (fun p _ ho ↦ by by_cases hA : A p <;> simp [moveG, hA, ho]) _) rfl hB'
      ((get64_set64_self _ .rax _).trans (zext_ofInt (n := 1) (by decide)))
      ((get64_set64_ne (r := .rax) (r' := .rbx) _ _ (by decide)).trans hrbx)

end

end X86.Conc.Rel
