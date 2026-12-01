module

public import X86.Cfg.PoolRunKit
public import X86.Cfg.PoolRelDAttr
public import X86.Cfg.PoolRelWLocal
public import X86.Cfg.PoolRelWkClaim2
public import X86.Cfg.PoolRelWkEnd2
public import X86.Cfg.PoolRelWkFin2
public import X86.Cfg.PoolRelWkFutex
public import X86.Cfg.PoolRelWkObs
public import X86.Cfg.PoolRelWkTask

/-!
# The pool's composition: a worker's step

`wk_at`: a worker at its site, not busy, takes its site lemma's step, the segment after it from `PoolSegs`;
`wk_busy`: inside a task, its end. Both land in `I` below the measure.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- A worker's call slot in its local memory. -/
theorem wMap.call {d : WkD} {s : MachineState} (h : wMap d s) : Mapped s.data.dmem (d.sp - 80#64) 8 :=
  fun i hi ↦ h.1 i (by omega)

/-- A worker's pushes in its local memory. -/
theorem wMap.boot {d : WkD} {s : MachineState} (h : wMap d s) : Mapped s.data.dmem (d.sp - 72#64) 72 := fun i hi ↦ by
  have e : d.sp - 72#64 + BitVec.ofNat 64 i = d.sp - 80#64 + BitVec.ofNat 64 (i + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact h.1 (i + 8) (by omega)

/-- A worker's call slot misses its `IN_TASK` byte. -/
theorem RelP.wNoIT {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (h : RelP c x ps a f) {d : WkD} (hd : d ∈ a.ws) :
    ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs) := fun hin ↦ by
  obtain ⟨-, hstk, -, hap⟩ := h.wStk d hd
  obtain ⟨i, hi, e⟩ := inRange_ex hin
  have hk : 80 ≤ c.stk := by have := hc.stk; omega
  exact hap _ (by rw [e]; exact (inWin2' hstk hk (by omega : i < 80)).mono (Nat.le_add_right _ _)) (he.itIn d.fs)

/-- A worker's call slot and pushes do not wrap. -/
theorem RelP.wNW {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {d : WkD} (hd : d ∈ a.ws) : NoWrap (d.sp - 80#64) 8 ∧ NoWrap (d.sp - 72#64) 72 := by
  obtain ⟨-, hstk, hsp8, -⟩ := h.wStk d hd
  have hk : 88 ≤ c.stk := by have := hc.stk; omega
  unfold NoWrap
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- **A worker exists only with a thread count**: it was spawned, so `T` counts it. -/
theorem _root_.X86.Conc.Pool.Inv.tpos {n T : Nat} {ps : PS} (h : Inv n T ps) {w : Wk} (hw : w ∈ ps.ws) : 0 < T := by
  cases hst : ps.started
  · cases hl : ps.d.locked
    · rw [h.fresh hst hl] at hw
      cases hw
    · cases hd : ps.d
      all_goals first
        | (have := (h.spawn _ hd).2; omega)
        | (have := (h.setSt hd).2; omega)
        | (have := h.stPost (.inl hd); rw [hst] at this; cases this)
        | (have := h.stPost (.inr (by rw [hd]; rfl)); rw [hst] at this; cases this)
        | (rw [hd] at hl; simp [DPh.locked, DPh.post] at hl)
  · have := h.started hst
    omega

/-- **A worker at its site.** -/
theorem wk_at {O2 : Oracle} {c : Ctx} (hs : PoolSegs c)
    (he : EnvOk c.toEnv ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hc : CtxOk c)
    (hX : ExtTraps ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hok : ProgStoresOk)
    {U : BitVec 64 → Prop} (hUp : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hUw : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w)
    (hb : x.2 d.tid = false) {r : Run} (hr : f d.tid = some r) (hat : r.at) :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x d.tid
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  have hUW : ∀ p, wW c.toEnv d p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p :=
    fun p hp ↦ hUw p (.inr ⟨d, List.mem_of_getElem? hd, hp⟩)
  have hmem : w ∈ ps.ws := List.mem_of_getElem? hw
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hg : wGoal c d (seenOf a.pub w) w.ph (a.qw k) r.s := by
    obtain ⟨t, -, -, h1, -⟩ := h.wk k d w hd hw
    obtain ⟨r', hr', -, hgl, -⟩ := h1 hb
    rw [hr] at hr'; cases hr'
    have : r.goal r.s := hat
    rwa [hgl] at this
  cases hph : w.ph with
  | boot =>
    refine site_wBoot he hX hok hc hinv h hd hw hph hUW hr hat fun s hm hg' ↦ ?_
    have h0 : seenOf a.pub w = 0 := hg'.2.2.2.2
    rw [h0] at hg' ⊢
    exact hs.wBoot d (a.qw k) s hg' hm.boot (h.wNW hc hdm).2 hm.2
  | spin b => exact site_wSpin he hc hinv h hd hw hph hr hat (hs.wSpin d a.pub w b ((hinv.wok w hmem).spin b hph))
  | check => exact site_wCheck he hc hinv h hd hw hph hr hat (hs.wCheck d a.pub w)
  | inc =>
    exact site_wInc he hc hUp hinv h hd hw hph hr hat fun s hm h1 h2 h3 ↦
      hs.wInc d a.pub w s h1 h2 h3 hm.call (h.wNW hc hdm).1
        (h.wNoIT he hc hdm)
  | wait => exact site_wWait he hc hUw hinv h hd hw hph hr hat
  | blocked =>
    intro t ht hrun
    obtain ⟨t', ht', hst, -⟩ := h.wk k d w hd hw
    rw [ht] at ht'; cases ht'
    rw [hst, hph] at hrun
    simp [wStatus] at hrun
  | dec => exact site_wDec he hc hUp hinv h hd hw hph hr hat (hs.wDec d a.pub w)
  | pickup => exact site_wPickup he hc hinv h hd hw hph hr hat
  | observe =>
    rw [hph] at hg
    obtain ⟨-, ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩⟩ := hg
    · exact site_wCtr he hc hinv h hd hw hph hq (.inr rfl) hr hat
        (hs.wCtr (hinv.tpos hmem) d a.pub w 55 ps.counter (.inr rfl) h.ctrLt)
    · exact site_wCtr he hc hinv h hd hw hph hq (.inl rfl) hr hat
        (hs.wCtr (hinv.tpos hmem) d a.pub w 43 ps.counter (.inl rfl) h.ctrLt)
    · exact site_wObs42 he hc hinv h hd hw hph hq hr hat
    · exact site_wObs41 he hc hinv h hd hw hph hq hr hat
    · exact site_wObs40 he hc hinv h hd hw hph hq hr hat
    · exact site_wObs39 he hc hinv h hd hw hph hq hr hat
  | claim b =>
    exact site_wClaim he hc hUp hinv h hd hw hph hr hat fun s hm h1 h2 h3 h4 h5 h6 h7 h8 ↦
      hs.wClaim d a.pub w ps.counter b s h1 h2 h3 h4 h5 h6 h7 h8 hm.call (h.wNW hc hdm).1
        (h.wNoIT he hc hdm)
  | task s e => exact site_wTaskStart hc he.errIn hinv h hd hw hph hr hat
  | fin =>
    exact site_wFin he hc hUp hinv h hd hw hph hr hat fun s hm h1 h2 h3 h4 ↦
      hs.wFin d a.pub w ps.running s h1 h2 h3 h4 hm.call (h.wNW hc hdm).1
        (h.wNoIT he hc hdm)
  | wakeR =>
    exact site_wWake he hc hUw hinv h hd hw hph hr hat (hs.wWake d a.pub w) fun _ s hm hg' ↦
      hs.dWait s hg'.1 hg'.2 hm

/-- **A worker inside a task**: its end. -/
theorem wk_busy {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop} {x : DState}
    {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat}
    {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hb : x.2 d.tid = true) :
    athreadStepR O c.errno c.F c.m0 U x d.tid
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨s, e, hph⟩ := h.busyW k d w hd hw hb
  exact site_wTaskEnd he hc hinv h hd hw hph hb

end

end X86.Conc.Rel
