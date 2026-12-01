module

public import X86.Pilot.T0IdleSleep

/-!
# An idle worker's futex calls

`idle_wait` (directive 32, the wait on `published`): `published` is the worker's `seen`, so the worker blocks
(`blocked`), or returns at once spending one unit of its spurious-wake-up budget (`dec`). `idle_wake` (directive 101,
the wake on `running`): no thread waits on `running` between dispatches, so only the caller moves, to its spin. Both
calls are local (`localCallR_futex`, lifted by `localCall3_of_R`). `idle_callRet`: the common end after the call's
return.
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel
  X86.Pilot.T0Around

@[expose] public section

section
variable [Host]

omit [Host] in
theorem unseenR_refl (g : Ghost) (i : Nat) (σ : CState) : UnseenR g i σ σ :=
  ⟨fun _ ↦ .inl rfl, rfl, fun _ _ ↦ .inl rfl, fun _ ↦ .inl rfl⟩

omit [Host] in
theorem unseenR_of3 {g : Ghost} {i : Nat} {σ σ2 : CState} (h : Unseen3 g i σ σ2) : UnseenR g i σ σ2 :=
  ⟨fun q ↦ .inl (congrFun h.1 q), h.2.1, h.2.2.1, fun p ↦ (h.2.2.2 p).elim
    (fun e ↦ .inl (by rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact e))
    fun ⟨hj, _⟩ ↦ .inr (.inl hj)⟩

/-- **A worker's call scratch** (RSP 80 below its initial one): its bytes, not its `IN_TASK`. -/
theorem idle_scr {O : Oracle} {e : Env} (he : EnvOk e O) (hostk : e.ostack + 88 ≤ e.stk) {σ : CState}
    {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} (hI : IdleP e σ ws wk pub qw) {d : WkD}
    (hdm : d ∈ ws) {t : Thread} (hrsp : rspOf t.cpu = d.sp - BitVec.ofNat 64 (72 + 8)) (hfs : t.fs = d.fs)
    {p : BitVec 64} (hp : InRange (rspOf t.cpu - BitVec.ofNat 64 e.ostack) (e.ostack + 8) p ∨ e.errno t.fs p) :
    wRegion e d p ∧ p ≠ inTaskOf d.fs := by
  obtain ⟨-, hstk, -, hap⟩ := hI.wstk d hdm
  rcases hp with hp | hp
  · rw [hrsp] at hp
    have hin := wscr_in (o := 72 + 8) (by omega) hstk hp
    exact ⟨.inl hin, fun e ↦ hap p hin (e ▸ he.itIn d.fs)⟩
  · rw [hfs] at hp
    exact ⟨.inr (he.errIn _ _ hp), he.errIT _ _ hp⟩

/-- **A worker after its call returned**: at the return address, `WBase` at depth 0. -/
theorem idle_ret {O : Oracle} {e : Env} (he : EnvOk e O) (hostk : e.ostack + 88 ≤ e.stk) {σ σ' : CState}
    {g g' : Ghost} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} (hI : IdleP e σ ws wk pub qw)
    (hO : EntryOwn e σ g ws) {d : WkD} (hdm : d ∈ ws) {seen : Nat} {t t0 t' : Thread} {st : Status}
    (hB : WBase d seen 8 (locOf σ g d.tid t)) (hcpu : t0.cpu = t.cpu) (hr : RetThread σ t0 t' st)
    (hown : ∀ p, g'.own p = g.own p) (hm : ∀ p, σ'.mem[p]? ≠ σ.mem[p]? → rScratch e.errno e.ostack t p) :
    (locOf σ' g' d.tid t').pc = retOf (locOf σ g d.tid t).data ∧ WBase d seen 0 (locOf σ' g' d.tid t') := by
  obtain ⟨hpc, hfs, -, hrsp, hsv, hdf, -⟩ := ret_cpu hcpu hr
  have hrsp0 : rspOf t.cpu = d.sp - BitVec.ofNat 64 (72 + 8) := hB.rsp
  have hfs0 : t.fs = d.fs := hB.fs
  have hscr := fun p hp ↦ idle_scr he hostk hI hdm hrsp0 hfs0 (p := p) hp
  have hmine : ∀ p, wRegion e d p → g.own p = .thread d.tid := fun p hp ↦ (own_iff hI hO hdm p).mpr hp
  refine ⟨hpc.trans (retOf_loc fun k hk ↦ hmine _ (hscr _ (.inl (slot_in hk))).1), ?_⟩
  refine ⟨?_, hfs.trans hfs0, hdf.trans hB.df, ?_, (hsv .r15 rfl).trans hB.r15, (hsv .rbx rfl).trans hB.rbx⟩
  · show rspOf t'.cpu = _
    rw [hrsp, hrsp0, sub_add8]
  · have hit : g.own (inTaskOf d.fs) = .thread d.tid := hmine _ (.inr (he.itIn d.fs))
    have hkeep : σ'.mem.get? (inTaskOf d.fs) = σ.mem.get? (inTaskOf d.fs) := by
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      refine Classical.byContradiction fun hne ↦ (hscr _ ?_).2 rfl
      rcases hm _ hne with hp | hp
      · exact .inl (scr_win hp)
      · exact .inr hp
    have e := locOf_get_eq (t := t) (t' := t') hit (by rw [hown]; exact hit) hkeep
    have hi := hB.inTask
    unfold inTaskIs at hi ⊢
    have hf' : (locOf σ' g' d.tid t').data.regs.fsBase.toBitVec = d.fs := hfs.trans hfs0
    have hf0 : (locOf σ g d.tid t).data.regs.fsBase.toBitVec = d.fs := hfs0
    rw [hf']
    rw [hf0] at hi
    rw [e]
    exact hi

end

section
variable [Host] [AllocModel]

/-- **The end of a futex call**: the worker back at directive `q` at depth 0, its run from the return to the site of
`w'` (`hseg`), its rank lower. -/
theorem idle_callRet {O : Oracle} {e : Env} (he : EnvOk e O) (hostk : e.ostack + 88 ≤ e.stk) (hf : WDepthFun e)
    {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ σ' : CState} {g : Ghost}
    (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f)
    {k : Nat} {d : WkD} {w w' : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) {t t0 t' : Thread}
    (ht : σ.threads d.tid = some t) (hB : WBase d (seenOf pub w) 8 (locOf σ g d.tid t)) (hcpu : t0.cpu = t.cpu)
    {st : Status} (hr : RetThread σ t0 t' st) (hthr : σ'.threads = setThread σ.threads d.tid t')
    (hlive : σ'.live = σ.live) (hm : ∀ p, σ'.mem[p]? ≠ σ.mem[p]? → rScratch e.errno e.ostack t p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome) (hsl : w'.ph.sleep = w.ph.sleep)
    (hcur : w'.cur = true) (hidle : w'.ph.idle = true) (hspin : ∀ b, w'.ph = .spin b → 1 ≤ b)
    (hst : t'.status = wStatus w'.ph) (c : Ctx) (hc : c.toEnv = e) {q q' : Nat} (hq : 9 ≤ q ∧ q < 105)
    (hret : retOf (locOf σ g d.tid t).data = wA c.toEnv q) (hseen : seenOf pub w' = seenOf pub w)
    (hseg : ∀ s, wFr e d s → s.pc = wA c.toEnv q → WBase d (seenOf pub w) 0 s →
      Eventually (lstep e) Run.at ⟨s, wGoal c d (seenOf pub w) w'.ph q', wW e d, wFr e d⟩)
    (hlt : 5 * t'.spur + phRank w'.ph < 5 * t.spur + phRank w.ph) (M : Nat → Run → Prop) :
    Goal0 e fs N V s (measOf σ ws wk) f M (σ', moveG g d.tid (fun _ ↦ False) .shared) := by
  subst hc
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  have hown : ∀ p, (moveG g d.tid (fun _ ↦ False) .shared).own p = g.own p := fun p ↦ by simp [moveG]
  obtain ⟨hpc', hB'⟩ := idle_ret he hostk hI hO hdm hB hcpu hr hown hm
  have hpc : (locOf σ' (moveG g d.tid (fun _ ↦ False) .shared) d.tid t').pc = wA c.toEnv q := hpc'.trans hret
  have hfr : wFr c.toEnv d (locOf σ' (moveG g d.tid (fun _ ↦ False) .shared) d.tid t') :=
    ⟨hB'.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨q, hq.2, hpc,
      by simp only [wDepthQ, show q ≠ 0 by omega, show ¬ q ≤ 8 by omega, ite_false]⟩)))), hB'.rsp⟩
  have hscr := fun p hp ↦ idle_scr he hostk hI hdm (t := t) hB.rsp hB.fs (p := p) hp
  have hreg : ∀ p, σ'.mem.get? p ≠ σ.mem.get? p → wRegion c.toEnv d p := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at hp
    rcases hm p hp with hp | hp
    · exact (hscr p (.inl (scr_win hp))).1
    · exact (hscr p (.inr hp)).1
  have hreg' : ownOf (moveG g d.tid (fun _ ↦ False) .shared) d.tid = wRegion c.toEnv d :=
    funext fun p ↦ propext (by unfold ownOf; rw [hown]; exact own_iff hI hO hdm p)
  have hloc : t'.view (restrictTo σ'.mem (wRegion c.toEnv d)) =
      locOf σ' (moveG g d.tid (fun _ ↦ False) .shared) d.tid t' := by
    unfold locOf; rw [hreg']
  have hslw : wordIs σ'.mem 56 4 ((wk.set k w').countP fun w ↦ w.ph.sleep) := by
    rw [countP_set hw hsl]
    refine wordIs_congr (by decide) (fun p hp ↦ ?_) hI.sleeping
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    exact Classical.byContradiction fun hne ↦ (hI.wapart d hdm p (hreg p hne)).1 (poolB_of hp (by decide))
  obtain ⟨h1, h2⟩ := idle_move hf hR hI hO hRu hd hw hthr hlive (fun p hp ↦ .inl (hreg p hp)) hdom hown
    (moveG_dirty hO.2.2) hslw hcur hidle hspin hst (q' := q')
    (r' := ⟨locOf σ' (moveG g d.tid (fun _ ↦ False) .shared) d.tid t', _, _, _⟩)
    ⟨t', by rw [hthr]; simp [setThread], hloc.symm, ⟨c, rfl, rfl⟩, rfl, rfl, hfr,
      by rw [hseen]; exact hseg _ hfr hpc hB'⟩
  exact ⟨_, _, ⟨h1, h2⟩, .inl (meas_lt (idle_tids hI) hd hw ht hthr hlt)⟩

/-- The pool's oracle for the environment `e`, then `O2`. -/
abbrev poolOE (e : Env) (O2 : Oracle) : Oracle := (poolOracleR e.stk e.img e.errno e.ostack binPoolExt).join O2

/-- **A worker's futex call on a pool word**: its outcomes from `hw`, the call local. -/
theorem idle_futex {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hKR : KeepsRunning (poolOE e O2))
    (hostk : e.ostack + 88 ≤ e.stk) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
        {σ : CState}
    {g : Ghost} (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) {d : WkD} (hdm : d ∈ ws) {t : Thread}
    (ht : σ.threads d.tid = some t) {seen : Nat} (hB : WBase d seen 8 (locOf σ g d.tid t))
    (hpc : t.pc = lab "syscall") {off : Int64} (hrsi : reg t.cpu .rsi = poolA off)
    (hoff : off.toBitVec.toNat + 4 ≤ 65) (hex1 : ∃ σ', (poolOracle e.stk e.img (fun t p ↦
      InRange (rspOf t.cpu - BitVec.ofNat 64 e.ostack) e.ostack p ∨ e.errno t.fs p) binPoolExt).call t.pc d.tid σ σ')
    {P : CState × Ghost → Prop}
    (hw : ∀ σ', (poolOracleR e.stk e.img e.errno e.ostack binPoolExt).call t.pc d.tid σ σ' →
      P (σ', moveG g d.tid (fun _ ↦ False) .shared)) :
    dexec3 (poolOE e O2) σ g d.tid P := by
  have hf1 : binPoolExt t.pc = some .syscall := by rw [hpc]; exact binPoolExt_syscall
  have hx1 : (poolOracleR e.stk e.img e.errno e.ostack binPoolExt).isExt t.pc := by simp [poolOracleR, hf1]
  have hscr := fun p hp ↦ idle_scr he hostk hI hdm (t := t) hB.rsp hB.fs (p := p) hp
  have hown : ∀ p, (InRange (rspOf t.cpu - BitVec.ofNat 64 e.ostack) (e.ostack + 8) p ∨ e.errno t.fs p) →
      g.own p = .thread d.tid := fun p hp ↦ (own_iff hI hO hdm p).mpr (hscr p hp).1
  have hpm : ∀ p, poolB p → (σ.mem.get? p).isSome := by
    obtain ⟨-, -, -, -, -, -, hI0⟩ := hR
    exact hI0.mt.poolMapped
  have hword : ∀ p, InRange (reg t.cpu .rsi) 4 p → (∀ j, j ≠ d.tid → g.own p ≠ .thread j) ∧
      (σ.mem.get? p).isSome := fun p hp ↦ by
    rw [hrsi] at hp
    have hb := poolB_of hp hoff
    exact ⟨fun j _ e ↦ (by rw [pool_shared hR hO p hb] at e; cases e), hpm p hb⟩
  have hex : ∃ σ', (poolOracleR e.stk e.img e.errno e.ostack binPoolExt).call t.pc d.tid σ σ' := by
    obtain ⟨σ0, h0⟩ := hex1
    exact ⟨σ0, h0, t, ht, fun i hi ↦ hI.wmap d hdm _ (hscr _ (.inl (inRange_of_lt hi))).1,
      fun p hp ↦ hI.wmap d hdm _ (hscr p (.inr hp)).1⟩
  have hloc := localCallR_futex hf1 ht hown hword hex
  refine ⟨dexec_ext_clean ht (.inl hx1) (hex.imp fun _ hc ↦ ⟨fun _ ↦ hc, fun hn ↦ absurd hx1 hn⟩)
    fun σ' hcJ ↦ ⟨fun p hp ↦ .inl ?_, hw σ' (hcJ.1 hx1)⟩, fun t1 ht1 _ _ ↦ ?_⟩
  · rcases futex_frame hf1 ht (hcJ.1 hx1) p hp with hp | hp
    · exact hown p (.inl (scr_win hp))
    · exact hown p (.inr hp)
  · rw [ht] at ht1
    cases ht1
    exact localCall3_of_R hKR (localCallR_join hx1 hloc) (unseenR_refl _ _ _) fun σ3 h ↦ unseenR_of3 h

/-- **The futex wait on `published`** (directive 32): blocked, or back at once spending a spurious wake-up. -/
theorem idle_wait {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hKR : KeepsRunning (poolOE e O2))
    (hostk : e.ostack + 88 ≤ e.stk) (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop}
    {s : MachineState} {σ : CState} {g : Ghost} (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk}
    {pub : Nat} {qw : Nat → Nat} {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws)
    (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD} {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    (hph : w.ph = .wait) {r : Run} (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 (poolOE e O2) σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨⟨hpc, hret⟩, hB, hrdi, hrsi, hrdx, hrcx, hr8⟩ := hg
  obtain ⟨hcur, -, -, -⟩ := hI.wks k d w hd hw
  have hf1 : binPoolExt t.pc = some .syscall := by
    have : t.pc = Labels.label "syscall" := hpc
    rw [this]; exact binPoolExt_syscall
  have hrsi' : reg t.cpu .rsi = poolA 52 := hrsi
  have hv : futexWord σ.mem (reg t.cpu .rsi) = some ((pub % 2 ^ 32 : Nat) : Int) := by
    rw [hrsi']; exact hI.pubW
  refine idle_futex he hKR hostk hR hI hO hdm ht hB hpc hrsi' (by decide)
    (futexWait_total hf1 ht hrdi hrdx (hr8 rfl) hv) fun σ' hcall ↦ ?_
  have hm := futex_frame hf1 ht hcall
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hcall
  rw [hf1] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, hwr, hcase⟩ := heff
  obtain ⟨-, -, v, hv', t', hthr, hblk, -⟩ :=
    hcase.resolve_right fun hwk ↦ futexWait_ne_wake (hrdx.symm.trans hwk.1)
  have hseen := seenOf_lt pub w
  have heq : v = futexVal t := by
    rw [hv] at hv'
    cases hv'
    unfold futexVal
    have e : reg t.cpu .rcx = BitVec.ofNat 64 (seenOf pub w) := hrcx
    rw [e, BitVec.toNat_ofNat]
    simp only [seenOf, hcur, ite_true] at hseen ⊢
    congr 1
    omega
  have hseen' : ∀ ph : WPh, seenOf pub ⟨ph, w.cur⟩ = seenOf pub w := fun _ ↦ rfl
  rcases hblk heq with ⟨hr', -⟩ | ⟨hsp, hr', -⟩
  · exact idle_callRet he hostk hf hR hI hO hRu hd hw (w' := ⟨.blocked, w.cur⟩) (q' := 33) ht hB rfl hr' hthr
      hwr.1 hm (writesIn_dom hwr) (by rw [hph]; rfl) hcur rfl (fun b hb ↦ by cases hb)
      (by rw [hr'.2.2.1, hrsi']; simp [wStatus]) c hc ⟨by decide, by decide⟩ hret (hseen' _)
      (fun s _ hpc hB0 ↦ .done _ ⟨hpc, hB0⟩) (by rw [hr'.2.2.2.2.2.2, hph]; simp [phRank]) M
  · exact idle_callRet he hostk hf hR hI hO hRu hd hw (w' := ⟨.dec, w.cur⟩) (q' := 33)
      (t0 := { t with spur := t.spur - 1 }) ht hB rfl hr' hthr
      hwr.1 hm (writesIn_dom hwr) (by rw [hph]; rfl) hcur rfl (fun b hb ↦ by cases hb)
      (by rw [hr'.2.2.1]; rfl) c hc ⟨by decide, by decide⟩ hret (hseen' _)
      (fun s _ hpc hB0 ↦ .done _ ⟨hpc, hB0⟩) (by rw [hr'.2.2.2.2.2.2, hph]; simp only [phRank]; omega) M

omit [AllocModel] in
/-- No thread waits on `running` between dispatches. -/
theorem wake60_idle {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) : wakeThreads (poolA 60) σ.threads = σ.threads := by
  funext j
  unfold wakeThreads
  cases hj : σ.threads j with
  | none => rfl
  | some u =>
    suffices h : wakeStatus (poolA 60) u.status = u.status by simp only [Option.map_some, h]
    by_cases hx : ∃ d ∈ ws, d.tid = j
    · obtain ⟨d, hd, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      obtain ⟨-, -, -, u', hu', hus, -⟩ :=
        hI.wks k _ (wk[k]'(hI.len ▸ hk)) (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem _)
      rw [hj] at hu'
      cases hu'
      rw [hus]
      unfold wStatus
      split
      · simp [wakeStatus, poolA_52_60]
      · rfl
    · by_cases h0 : j = e.i0
      · obtain ⟨u', hu', hrun, -⟩ := hI.main
        rw [← h0, hj] at hu'
        cases hu'
        rw [hrun]
        rfl
      · rw [hI.none j h0 fun d hd he ↦ hx ⟨d, hd, he⟩] at hj
        cases hj

/-- **The futex wake on `running`** (directive 101): only the caller moves, to its spin. -/
theorem idle_wake {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hKR : KeepsRunning (poolOE e O2))
    (hstk : 80 ≤ e.stk) (hostk : e.ostack + 88 ≤ e.stk) (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem}
    {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost} (hR : Rel0 e fs N V s (σ, g))
    {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} {f : Nat → Option Run}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD}
    {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) (hph : w.ph = .wakeR) {r : Run}
    (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 (poolOE e O2) σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨⟨hpc, hret⟩, hB, hrdi, hrsi, hrdx, hrcx, -⟩ := hg
  obtain ⟨hcur, -, -, -⟩ := hI.wks k d w hd hw
  have hf1 : binPoolExt t.pc = some .syscall := by
    have : t.pc = Labels.label "syscall" := hpc
    rw [this]; exact binPoolExt_syscall
  have hrsi' : reg t.cpu .rsi = poolA 60 := hrsi
  refine idle_futex he hKR hostk hR hI hO hdm ht hB hpc hrsi' (by decide)
    (futexWake_total hf1 ht hrdi hrdx hrcx) fun σ' hcall ↦ ?_
  have hm := futex_frame hf1 ht hcall
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hcall
  rw [hf1] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, hwr, hcase⟩ := heff
  obtain ⟨-, -, t', hthr, hr'⟩ := hcase.resolve_left fun hwt ↦ futexWait_ne_wake (hwt.1.symm.trans hrdx)
  rw [hrsi', wake60_idle hI] at hthr
  subst hc
  exact idle_callRet he hostk hf hR hI hO hRu hd hw (w' := ⟨.spin spinLimit, w.cur⟩) (q' := 16) ht hB rfl hr'
    hthr hwr.1 hm (writesIn_dom hwr) (by rw [hph]; rfl) hcur rfl (fun b hb ↦ by cases hb; decide)
    (by rw [hr'.2.2.1]; rfl) c rfl ⟨by decide, by decide⟩ hret rfl
    (fun s hfr hpc hB0 ↦ seg_wWake hstk he.pw d pub w s hfr hpc hB0)
    (by rw [hr'.2.2.2.2.2.2, hph]; simp only [phRank]; omega) M

end

end

end X86.Pilot.T0Idle
