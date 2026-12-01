module

public import X86.Cfg.PoolRelWake
public import X86.Cfg.PoolRelDEnd
public import X86.Cfg.PoolExt
public import X86.Cfg.PoolOracleTotal

/-!
# The pool's external sites: the kit

The pool calls `syscall` (futex wait and wake) and the `pthread_*` functions through `poolOracleR` (`binPoolExt`),
joined with the allocator's oracle.

* `athread_ext`: a call that is local (`LocalCallR`), has an outcome and writes only the caller's bytes gives the
  two-phase step, the caller made clean (the ghost's owners kept).
* `wscr_in`, `wk_scr`, `d_scr`: a worker's or the dispatcher's call scratch (its stack window with the return address,
  its `errno`) lies in its own bytes and write set, and misses `IN_TASK` (and the dispatcher's saved slots).
* `retOf_loc`: the return address read from the machine is the local state's.
* `wk_ret`, `d_ret`: a worker's or the dispatcher's frame (`WBase`, `DBase`) after the call returned.
* `RelP.callW`, `RelP.callD`: the relation after a call of a worker or the dispatcher that writes only its scratch,
  the caller's control point and spurious-wake-up budget moved.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-! ## Scratch arithmetic -/

theorem wscr_in {r : BitVec 64} {S K o : Nat} (hK : S + o + 8 ≤ K) (hr : K ≤ r.toNat) {p : BitVec 64}
    (h : InRange (r - BitVec.ofNat 64 o - BitVec.ofNat 64 S) (S + 8) p) :
    InRange (r - BitVec.ofNat 64 K) (K + 8) p := by
  unfold InRange at *
  have hlt : K < 2 ^ 64 := Nat.lt_of_le_of_lt hr r.isLt
  have e : p - (r - BitVec.ofNat 64 K) =
      (p - (r - BitVec.ofNat 64 o - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (K - o - S) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem scr_win {r : BitVec 64} {S : Nat} {p : BitVec 64} (h : InRange (r - BitVec.ofNat 64 S) S p) :
    InRange (r - BitVec.ofNat 64 S) (S + 8) p := h.mono (Nat.le_add_right _ _)

variable [Host]

/-! ## The step -/

/-- **An external site**: the call local, with an outcome, each outcome writing only the caller's bytes and giving
the frame and `P` with the caller made clean. -/
theorem athread_ext {O1 O2 : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
    {U : BitVec 64 → Prop} {x : DState}
    {j : Nat} {P : DState → Prop} {t : Thread} (ht : x.1.1.threads j = some t) (hbj : x.2 j = false)
    (hfn : t.pc ≠ F.fn) (hx : O1.isExt t.pc) (hloc : LocalCallR O1 t.pc x.1.1 x.1.2 j)
    (hex : ∃ σ', O1.call t.pc j x.1.1 σ')
    (hw : ∀ σ', O1.call t.pc j x.1.1 σ' → (∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread j) ∧
      PoolStepA F m0 U x.2 x.1 (σ', moveG x.1.2 j (fun _ ↦ False) .shared) ∧
      P ((σ', moveG x.1.2 j (fun _ ↦ False) .shared), x.2)) :
    athreadStepR (O1.join O2) errno F m0 U x j P := by
  have e : ∀ σa σb, (O1.join O2).call t.pc j σa σb ↔ O1.call t.pc j σa σb := fun _ _ ↦
    ⟨fun hc ↦ hc.1 hx, fun hc ↦ ⟨fun _ ↦ hc, fun hn ↦ absurd hx hn⟩⟩
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ hf ↦ absurd hf hfn,
    fun _ _ ↦ ⟨fun _ ↦ .inl (localCallR_join hx hloc), ?_⟩⟩
  refine dexec_ext_clean ht (.inl hx) (hex.imp fun _ hc ↦ (e _ _).2 hc) fun σ' hc ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hw σ' ((e _ _).1 hc)
  exact ⟨fun p hp ↦ .inl (h1 p hp), h2, h3⟩

/-! ## The scratch -/

/-- **A worker's call scratch** (RSP 80 below its initial one): its own bytes, missing `IN_TASK`. -/
theorem wk_scr {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (h : RelP c x ps a f) {d : WkD} (hdm : d ∈ a.ws) {t : Thread}
    (hrsp : rspOf t.cpu = d.sp - BitVec.ofNat 64 (72 + 8)) (hfs : t.fs = d.fs) {p : BitVec 64}
    (hp : InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p) :
    wRegion c.toEnv d p ∧ p ≠ inTaskOf d.fs := by
  obtain ⟨-, hstk, -, hap⟩ := h.wStk d hdm
  have hK := hc.ostkW
  rcases hp with hp | hp
  · rw [hrsp] at hp
    have hin := wscr_in (o := 72 + 8) (by omega) hstk hp
    exact ⟨.inl hin, fun e ↦ hap p hin (e ▸ he.itIn d.fs)⟩
  · rw [hfs] at hp
    exact ⟨.inr (he.errIn _ _ hp), he.errIT _ _ hp⟩

/-- **The dispatcher's call scratch** (RSP 144 below the entry's): its own bytes, missing `IN_TASK` and every slot
at most 128 below the entry's RSP. -/
theorem d_scr {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {t : Thread}
    (hrsp : rspOf t.cpu = dFrame c - BitVec.ofNat 64 8) (hfs : t.fs = c.m0.regs.fsBase.toBitVec) {p : BitVec 64}
    (hp : InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p) :
    dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, o ≤ 128 → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := by
  have hK := hc.ostkD
  obtain ⟨hD0, -, -⟩ := hc.dstk
  rcases hp with hp | hp
  · rw [hrsp] at hp
    have hin := dwin_in (S := c.ostack) (by omega) hD0 hp
    refine ⟨.inl hin, fun e ↦ hc.winIT (e ▸ hin.mono (Nat.le_add_right _ _)), fun o j ho hj e ↦ ?_⟩
    exact dwin_slot (S := c.ostack) (by omega) hD0 ho hj (e ▸ hp)
  · rw [hfs] at hp
    refine ⟨.inr (.inr hp), he.errIT _ _ hp, fun o j ho hj e ↦ ?_⟩
    obtain ⟨hD0, -, -⟩ := hc.dstk
    exact hc.winErr p hp (e ▸ inWin (by have := hc.D; omega) hj)

/-! ## Budget-blind parts and the memory -/

theorem Words.bud {c : Ctx} {ps : PS} {a : Aux} {m : DataMem} (h : Words c ps a m) (b : Nat) :
    Words c { ps with budget := b } a m :=
  ⟨h.lock, h.pub, h.sleeping, h.started, h.panic, h.counter, h.running, h.fn, h.data, h.n, h.thr, h.num, h.unpub⟩

omit [Host] in
theorem HoldOk.bud {c : Ctx} {ps : PS} {a : Aux} (h : HoldOk c ps a) (b : Nat) : HoldOk c { ps with budget := b } a :=
  ⟨h.sub, h.pre, h.wk, h.task, h.dtask, h.other⟩

/-- The words read only the pool's bytes and `NUM_THREADS`. -/
theorem Words.congr {c : Ctx} {ps : PS} {a : Aux} {m m' : DataMem} (h : Words c ps a m)
    (hm : ∀ p, poolB p ∨ InRange numThreadsAddr 8 p → m'[p]? = m[p]?) : Words c ps a m' := by
  have hw : ∀ {off : Int64} {n v : Nat}, n ≤ 8 → off.toBitVec.toNat + n ≤ 65 → wordIs m off n v →
      wordIs m' off n v := fun hn ho hv ↦ wordIs_congr hn (fun q hq ↦ hm q (.inl (poolB_of hq ho))) hv
  exact
    { lock := hw (by decide) (by decide) h.lock, pub := hw (by decide) (by decide) h.pub
      sleeping := hw (by decide) (by decide) h.sleeping, started := hw (by decide) (by decide) h.started
      panic := hw (by decide) (by decide) h.panic, counter := hw (by decide) (by decide) h.counter
      running := hw (by decide) (by decide) h.running, fn := fun e ↦ hw (by decide) (by decide) (h.fn e)
      data := fun e ↦ hw (by decide) (by decide) (h.data e), n := fun e ↦ hw (by decide) (by decide) (h.n e)
      thr := fun e ↦ hw (by decide) (by decide) (h.thr e)
      num := by rw [loadInt_agree (by decide) fun q hq ↦ hm q (.inr hq)]; exact h.num
      unpub := h.unpub }

/-! ## After the return -/

omit [Host] in
/-- The return address the machine reads is the local state's, its slot the thread's own. -/
theorem retOf_loc {σ : CState} {g : Ghost} {j : Nat} {t : Thread}
    (ho : ∀ k, k < 8 → g.own (rspOf t.cpu + BitVec.ofNat 64 k) = .thread j) :
    retOf (tdata t σ.mem) = retOf (locOf σ g j t).data := by
  have e : Mem.loadInt (locOf σ g j t).data.dmem (rspOf t.cpu) 8 = Mem.loadInt σ.mem (rspOf t.cpu) 8 :=
    loadInt_congr' fun k hk ↦ by
      show (restrictTo σ.mem (ownOf g j)).get? _ = _
      rw [rget_of (ho k hk)]
  show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf t.cpu) 8).getD 0)) =
    Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (locOf σ g j t).data.dmem (rspOf t.cpu) 8).getD 0))
  rw [e]

omit [Host] in
theorem sub_add8 (r : BitVec 64) (o : Nat) :
    r - BitVec.ofNat 64 (o + 8) + 8#64 = r - BitVec.ofNat 64 o := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- A return's facts on the caller's registers. -/
theorem ret_cpu {σ : CState} {t t0 t' : Thread} {st : Status} (hcpu : t0.cpu = t.cpu) (hr : RetThread σ t0 t' st) :
    t'.pc = retOf (tdata t σ.mem) ∧ t'.fs = t.fs ∧ t'.status = st ∧ rspOf t'.cpu = rspOf t.cpu + 8#64 ∧
      (∀ r, calleeSaved r = true → t'.cpu.regs.get64 r = t.cpu.regs.get64 r) ∧ t'.cpu.df = t.cpu.df ∧
      t'.spur = t0.spur := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  unfold tdata at h1
  unfold Thread.fs at h2
  rw [hcpu] at h1 h2 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **A worker after its call returned**: at the return address, its frame `WBase` at depth 0. -/
theorem wk_ret {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (h : RelP c x ps a f) {d : WkD} (hdm : d ∈ a.ws) {seen : Nat} {t t0 t' : Thread}
    (hB : WBase d seen 8 (locOf x.1.1 x.1.2 d.tid t)) {σ' : CState} {g' : Ghost} {st : Status}
    (hcpu : t0.cpu = t.cpu) (hr : RetThread x.1.1 t0 t' st) (hown : g'.own = x.1.2.own)
    (hm : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → rScratch c.errno c.ostack t p) :
    (locOf σ' g' d.tid t').pc = retOf (locOf x.1.1 x.1.2 d.tid t).data ∧
      WBase d seen 0 (locOf σ' g' d.tid t') := by
  obtain ⟨hpc, hfs, -, hrsp, hsv, hdf, -⟩ := ret_cpu hcpu hr
  have hrsp0 : rspOf t.cpu = d.sp - BitVec.ofNat 64 (72 + 8) := hB.rsp
  have hfs0 : t.fs = d.fs := hB.fs
  have hscr := fun p hp ↦ wk_scr he hc h hdm hrsp0 hfs0 (p := p) hp
  have hmine : ∀ p, wRegion c.toEnv d p → x.1.2.own p = .thread d.tid := h.ghost.wk d hdm
  refine ⟨hpc.trans (retOf_loc fun k hk ↦ hmine _ (hscr _ (.inl ?_)).1), ?_⟩
  · exact slot_in hk
  refine ⟨?_, hfs.trans hfs0, hdf.trans hB.df, ?_, (hsv .r15 rfl).trans hB.r15, (hsv .rbx rfl).trans hB.rbx⟩
  · show rspOf t'.cpu = _
    rw [hrsp, hrsp0, sub_add8]
  · have hit : x.1.2.own (inTaskOf d.fs) = .thread d.tid := hmine _ (.inr (he.itIn d.fs))
    have hkeep : σ'.mem.get? (inTaskOf d.fs) = x.1.1.mem.get? (inTaskOf d.fs) := by
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      refine Classical.byContradiction fun hne ↦ (hscr _ ?_).2 rfl
      rcases hm _ hne with hp | hp
      · exact .inl (scr_win hp)
      · exact .inr hp
    have e := locOf_get_eq (t := t) (t' := t') hit (by rw [hown]; exact hit) hkeep
    have hi := hB.inTask
    unfold inTaskIs at hi ⊢
    have hf' : (locOf σ' g' d.tid t').data.regs.fsBase.toBitVec = d.fs := hfs.trans hfs0
    have hf0 : (locOf x.1.1 x.1.2 d.tid t).data.regs.fsBase.toBitVec = d.fs := hfs0
    rw [hf'] at ⊢
    rw [hf0] at hi
    rw [e]
    exact hi

/-! ## The relation after a worker's call -/

/-- The ghost after a clean call: owners kept, the caller clean. -/
theorem ghost_clean {c : Ctx} {ps ps' : PS} {a a' : Aux} {σ σ' : CState} {g : Ghost} {j : Nat}
    (h : GhostOk c ps a σ g) (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome)
    (hpost : ps'.d.post = ps.d.post) (hlock : ps'.d.locked = ps.d.locked) (hhold : a'.hold = a.hold)
    (hws : a'.ws = a.ws) (hdirty : ∀ k, k ≠ j → g.dirty k = true → k = c.i0 ∧ ps'.d = .publish ∧ a'.qd ≠ 34) :
    GhostOk c ps' a' σ' (moveG g j (fun _ ↦ False) .shared) :=
  ghost_same h (moveG_none_own g j .shared) hdom hpost hlock hhold hws fun k hk ↦ by
    by_cases e : k = j
    · simp [moveG, e] at hk
    · exact hdirty k e (by simpa [moveG, e] using hk)

/-- A memory written only at a thread's own bytes keeps the words. -/
theorem words_own {c : Ctx} {ps : PS} {a : Aux} {σ σ' : CState} {g : Ghost} {j : Nat}
    (hpool : ∀ p, poolB p → g.own p = .shared) (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro)
    (hw : Words c ps a σ.mem) (hm : ∀ p, σ'.mem[p]? ≠ σ.mem[p]? → g.own p = .thread j) : Words c ps a σ'.mem :=
  hw.congr fun p hp ↦ Classical.byContradiction fun hne ↦ by
    have := hm p hne
    rcases hp with hp | hp
    · rw [hpool p hp] at this; cases this
    · rw [hnum p hp] at this; cases this

/-- **A worker's call that writes only its own bytes keeps the relation**: its control point `w'`, its position
`q'`, the budget `bud` (spurious wake-ups), its new run given. -/
theorem RelP.callW {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) {t t' : Thread} (ht : x.1.1.threads d.tid = some t) (hbj : x.2 d.tid = false)
    (hwk : w.ph.work = false) (hwk' : w'.ph.work = false) (hs : w'.ph.sleep = w.ph.sleep) (hcur : w'.cur = w.cur)
    {bud : Nat} (hbud : bud + t.spur = ps.budget + t'.spur) {σ' : CState}
    (hthr : σ'.threads = setThread x.1.1.threads d.tid t') (hlive : σ'.live = x.1.1.live)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → wRegion c.toEnv d p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome) (hst' : t'.status = wStatus w'.ph) {q' : Nat}
    (hfrs : wFr c.toEnv d (locOf σ' (moveG x.1.2 d.tid (fun _ ↦ False) .shared) d.tid t'))
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf σ' (moveG x.1.2 d.tid (fun _ ↦ False) .shared) d.tid t', wGoal c d (seenOf a.pub w) w'.ph q',
        wW c.toEnv d, wFr c.toEnv d⟩) :
    ∃ f', RelP c ((σ', moveG x.1.2 d.tid (fun _ ↦ False) .shared), x.2)
      { ps with ws := ps.ws.set k w', budget := bud } { a with qw := fun k' ↦ if k' = k then q' else a.qw k' } f' := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hcl : wClaim w'.ph = false := wClaim_of_work hwk'
  have hcl0 : wClaim w.ph = false := wClaim_of_work hwk
  have howes : w'.owes = w.owes := by simp [Wk.owes, hcur, hwk, hwk']
  have hown := moveG_none_own x.1.2 d.tid .shared
  have hmine : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread d.tid := fun p hp ↦
    h.ghost.wk d hdm p (hmem p hp)
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  refine ⟨_, h.siteS (a' := a') (ps' := { ps with ws := ps.ws.set k w', budget := bud }) (σ' := σ')
    (g' := moveG x.1.2 d.tid (fun _ ↦ False) .shared) (t' := t') hc hinv ht hbj (.inr ⟨d, hdm, rfl, rfl⟩) hthr hlive
    (fun p hp ↦ .inr ⟨hmine p hp, hmem p hp⟩) hdom (fun p _ _ ↦ by rw [hown]) rfl (List.length_set ..) rfl rfl
    hbud (fun _ ↦ ⟨rfl, rfl⟩) ?_
    ((words_own h.ghost.pool h.ghost.num (words_wk (a' := a') h.words hw hs howes rfl rfl) hmine).bud bud)
    (ghost_clean (a' := a') h.ghost hdom rfl rfl rfl rfl fun j _ hj ↦ h.ghost.dirty j hj)
    ((hold_wk (a' := a') h.hold hw hd hwk hwk' rfl rfl).bud bud) ?_ h.ctrLt ?_
    (r' := ⟨_, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) rfl hfrs hev
    (fun he ↦ absurd he hne) ?_
    (h.wOwnSet hd hw fun _ ↦ ⟨hwk, fun p ho ↦ by rw [hown] at ho; exact ho⟩)⟩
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
    have : claimers { ps with ws := ps.ws.set k w', budget := bud } = claimers ps := by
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
    refine ⟨hst', ?_, rfl, rfl⟩
    simp [a', seenOf, hcur]

/-- A byte a thread owns is data memory. -/
theorem mapped_own {c : Ctx} {ps : PS} {a : Aux} {σ : CState} {g : Ghost} (h : GhostOk c ps a σ g) {p : BitVec 64}
    {j : Nat} (ho : g.own p = .thread j) : (σ.mem.get? p).isSome := by
  cases e : σ.mem.get? p
  · have := h.free p e
    rw [ho] at this
    cases this
  · rfl

omit [Host] in
/-- The memory clause of a call writing `fp` only. -/
theorem writesIn_dom {fp : BitVec 64 → Prop} {σ σ' : CState} (hw : WritesIn fp σ σ') (p : BitVec 64) :
    (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome := by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  by_cases hp : fp p
  · exact Bool.eq_iff_iff.2 (hw.2.2 p hp)
  · rw [hw.2.1 p hp]

/-- **A worker's call returned, the relation**: its frame after the return, its run continued by `hseg` from the
return address (directive `q`), its control point `w'`, the budget `bud`. -/
theorem wk_callRel {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk}
    (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) {t t0 t' : Thread} (ht : x.1.1.threads d.tid = some t)
    (hbj : x.2 d.tid = false) (hB : WBase d (seenOf a.pub w) 8 (locOf x.1.1 x.1.2 d.tid t)) (hcpu : t0.cpu = t.cpu)
    (hwk : w.ph.work = false) (hwk' : w'.ph.work = false) (hs : w'.ph.sleep = w.ph.sleep) (hcur : w'.cur = w.cur)
    {bud : Nat} (hbud : bud + t.spur = ps.budget + t'.spur) {σ' : CState} {st : Status}
    (hr : RetThread x.1.1 t0 t' st) (hst' : t'.status = wStatus w'.ph)
    (hthr : σ'.threads = setThread x.1.1.threads d.tid t') (hlive : σ'.live = x.1.1.live)
    (hm : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → rScratch c.errno c.ostack t p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome) {q q' : Nat} (hq : 9 ≤ q ∧ q < 105)
    (hret : retOf (locOf x.1.1 x.1.2 d.tid t).data = wA c.toEnv q)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv q → WBase d (seenOf a.pub w) 0 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) :
    (∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → wRegion c.toEnv d p) ∧
      ∃ f', RelP c ((σ', moveG x.1.2 d.tid (fun _ ↦ False) .shared), x.2)
        { ps with ws := ps.ws.set k w', budget := bud }
        { a with qw := fun k' ↦ if k' = k then q' else a.qw k' } f' := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hscr := fun p hp ↦ wk_scr he hc h hdm (t := t) hB.rsp hB.fs (p := p) hp
  have hreg : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → wRegion c.toEnv d p := fun p hp ↦ by
    rcases hm p hp with hp | hp
    · exact (hscr p (.inl (scr_win hp))).1
    · exact (hscr p (.inr hp)).1
  obtain ⟨hpc', hB'⟩ := wk_ret he hc h hdm hB hcpu hr (moveG_none_own x.1.2 d.tid .shared) hm
  have hpc : (locOf σ' (moveG x.1.2 d.tid (fun _ ↦ False) .shared) d.tid t').pc = wA c.toEnv q := hpc'.trans hret
  have hfr : wFr c.toEnv d (locOf σ' (moveG x.1.2 d.tid (fun _ ↦ False) .shared) d.tid t') :=
    ⟨hB'.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨q, hq.2, hpc,
      by simp only [wDepthQ, show q ≠ 0 by omega, show ¬ q ≤ 8 by omega, ite_false]⟩)))), hB'.rsp⟩
  exact ⟨hreg, h.callW hc hinv hd hw ht hbj hwk hwk' hs hcur hbud hthr hlive hreg hdom hst' hfr
    (hseg _ hfr hpc hB')⟩

/-- **A worker's call returned, relation and measure**: `wk_callRel`, then the protocol's action `hact`. -/
theorem wk_callI {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hU : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) {t t0 t' : Thread} (ht : x.1.1.threads d.tid = some t) (hbj : x.2 d.tid = false)
    (hB : WBase d (seenOf a.pub w) 8 (locOf x.1.1 x.1.2 d.tid t)) (hcpu : t0.cpu = t.cpu)
    (hwk : w.ph.work = false) (hwk' : w'.ph.work = false) (hs : w'.ph.sleep = w.ph.sleep) (hcur : w'.cur = w.cur)
    {bud : Nat} (hbud : bud + t.spur = ps.budget + t'.spur)
    (hact : Act c.F.n c.T ps (.wk k) { ps with ws := ps.ws.set k w', budget := bud }) {σ' : CState} {st : Status}
    (hr : RetThread x.1.1 t0 t' st) (hst' : t'.status = wStatus w'.ph)
    (hthr : σ'.threads = setThread x.1.1.threads d.tid t') (hlive : σ'.live = x.1.1.live)
    (hm : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → rScratch c.errno c.ostack t p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome) {q q' : Nat} (hq : 9 ≤ q ∧ q < 105)
    (hret : retOf (locOf x.1.1 x.1.2 d.tid t).data = wA c.toEnv q)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv q → WBase d (seenOf a.pub w) 0 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩)
    {m2 : Nat} :
    PoolStepA c.F c.m0 U x.2 x.1 (σ', moveG x.1.2 d.tid (fun _ ↦ False) .shared) ∧
      ∃ m' f', I c ((σ', moveG x.1.2 d.tid (fun _ ↦ False) .shared), x.2) m' f' ∧
        ltM m' (μ c.F.n c.T ps, m2) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  obtain ⟨hreg, f', h'⟩ := wk_callRel he hc hinv h hd hw ht hbj hB hcpu hwk hwk' hs hcur hbud hr hst' hthr hlive hm
    hdom hq hret hseg
  refine ⟨poolStepA_site (fun p hp ↦ hU p (.inr ⟨d, hdm, hreg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp)⟩)) (h.roB hinv h'.ghost id) hlive
        h'.ghost.free,
    I_act hinv hact h'⟩

end

end X86.Conc.Rel
