module

public import X86.Cfg.PoolRelWkFin
public import X86.Cfg.PoolRelWkSleep

/-!
# A worker's `fin`, the site lemma

`site_wFin` (directive 94, `lock decl running`): `fin` to `wakeR` when the worker was the last one owing the job
(`running` 1), else to `spin`; the outputs of the ranges it holds given back to `shared`; its run continuing from 95
(ZF set iff it was the last) to the futex call (101) or to the spin's load (16).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem dec32 {r : Nat} (h1 : 1 ≤ r) (h2 : r < 2 ^ 32) : (BitVec.ofInt 32 (r : Int) - 1).toNat = r - 1 := by
  rw [BitVec.toNat_sub, BitVec.ofInt_natCast, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem zf32 {r : Nat} (h1 : 1 ≤ r) (h2 : r < 2 ^ 32) :
    (BitVec.ofInt 32 (r : Int) - 1 == BitVec.zero 32) = decide (r ≤ 1) := by
  have hd := dec32 h1 h2
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro e
    rw [e] at hd
    have : (BitVec.zero 32).toNat = 0 := rfl
    omega
  · intro hr
    apply BitVec.eq_of_toNat_eq
    rw [hd]
    show r - 1 = 0
    omega

variable [Host]

/-- **`IN_TASK` read through a thread's local state** survives a step keeping the byte its own with its value. -/
theorem inTaskIs_keep {σ σ' : CState} {g g' : Ghost} {j : Nat} {t t' : Thread} {v : UInt8}
    (h : inTaskIs (locOf σ g j t) v) (hfs : t'.cpu.regs.fsBase = t.cpu.regs.fsBase)
    (ho : g.own (inTaskOf t.cpu.regs.fsBase.toBitVec) = .thread j →
      g'.own (inTaskOf t.cpu.regs.fsBase.toBitVec) = .thread j)
    (hm : g.own (inTaskOf t.cpu.regs.fsBase.toBitVec) = .thread j →
      σ'.mem.get? (inTaskOf t.cpu.regs.fsBase.toBitVec) = σ.mem.get? (inTaskOf t.cpu.regs.fsBase.toBitVec)) :
    inTaskIs (locOf σ' g' j t') v := by
  unfold inTaskIs at *
  have e1 : (locOf σ' g' j t').data.regs.fsBase = t'.cpu.regs.fsBase := rfl
  have e2 : (locOf σ g j t).data.regs.fsBase = t.cpu.regs.fsBase := rfl
  rw [e1, hfs]
  rw [e2] at h
  exact locOf_get_keep h ho hm

/-- **The worker's `fin`** (directive 94). -/
theorem site_wFin {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk}
    (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .fin) {r : Run} (hr : f d.tid = some r)
    (hat : r.at)
    (hseg : ∀ s, wMap d s → wFr c.toEnv d s → s.pc = wA c.toEnv 95 → WBase d (seenOf a.pub w) 0 s →
      s.data.status.zf = decide (ps.running ≤ 1) →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w)
        (if ps.running ≤ 1 then .wakeR else .spin spinLimit) (if ps.running ≤ 1 then 101 else 16), wW c.toEnv d,
        wFr c.toEnv d⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hWo : ∀ d ∈ a.ws, ∀ p, wRegion c.toEnv d p → ¬ c.F.out 0 c.F.n c.m0 p := fun d hd p hp ↦
    (h.wOut p (.inr ⟨d, hd, hp⟩)).2
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 94)) := .inr (.inl ⟨94, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 94) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, hcur⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hnp : ¬ (ps.d = .publish ∧ 96 < a.qd) := fun ⟨e, _⟩ ↦ by rw [e] at hpo; cases hpo
  have hrunw : wordIs x.1.1.mem 60 4 ps.running := by
    have := h.words.running
    simp only [hnp, ite_false] at this
    exact this
  have hwm : w ∈ ps.ws := List.mem_of_getElem? hw
  have hlt : ps.ws.length < c.T := ws_lt hinv (List.ne_nil_of_mem hwm)
  have hT := hc.T32
  have hrn : ({ ps with ws := ps.ws.set k ⟨if ps.running ≤ 1 then .wakeR else .spin spinLimit, w.cur⟩ } : PS).running
      + 1 = ps.running :=
    countP_set_off hw (by simp [Wk.owes, hph, WPh.work]) (by simp [Wk.owes, hcur]; split <;> rfl)
  have hrle : ps.running ≤ ps.ws.length := List.countP_le_length
  -- the given-back bytes
  let A : BitVec 64 → Prop := fun p ↦ (∃ r ∈ a.hold d.tid, c.F.out r.1 r.2 c.m0 p) ∧ (x.1.1.mem.get? p).isSome
  have hA0 : ∀ p, A p → c.F.out 0 c.F.n c.m0 p := fun p ⟨⟨r, hr, ho⟩, _⟩ ↦ by
    have h1 := (hinv.cover hpo).1 r (h.hold.sub _ r hr)
    exact hc.sub _ _ p h1.1 (Nat.le_trans h1.2 (Nat.min_le_right _ _)) ho
  refine w_fin he.pw (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hrunw
    (A := A) (fun q ⟨⟨r, hr, ho⟩, hm⟩ ↦ h.ghost.held _ r q hr ho hm) fun fl hfl ↦ ?_
  have hσm : ∀ p, ¬ poolB p → (Mem.storeInt x.1.1.mem (poolA 60) 4
      (BitVec.ofInt 32 (ps.running : Int) - 1).toInt).get? p = x.1.1.mem.get? p :=
    fun p hp ↦ get_store_pool (by decide) (by decide) hp
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 60) 4
      (BitVec.ofInt 32 (ps.running : Int) - 1).toInt).get? p).isSome = (x.1.1.mem.get? p).isSome := dom_store hrunw
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 60) 4
      (BitVec.ofInt 32 (ps.running : Int) - 1).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 60) (n := 4) (by decide) (by decide) hp
  let a' : Aux := { a with
    qw := fun k' ↦ if k' = k then (if ps.running ≤ 1 then 101 else 16) else a.qw k'
    hold := fun j ↦ if j = d.tid then [] else a.hold j }
  have hghost := ghost_give (ps' := { ps with ws := ps.ws.set k ⟨if ps.running ≤ 1 then .wakeR else
      .spin spinLimit, w.cur⟩ }) (a' := a') (σ' := x.1.1.after d.tid t ⟨{ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 60) 4 (BitVec.ofInt 32 (ps.running : Int) - 1).toInt },
        Host.addrOf (c.kw + 94 + 1)⟩) h.ghost hpo hpo hne hdom rfl (fun _ ↦ Iff.rfl) hA0 hWo rfl
  have hhold := hold_give (ps' := { ps with ws := ps.ws.set k ⟨if ps.running ≤ 1 then .wakeR else
      .spin spinLimit, w.cur⟩ }) (a' := a') h.hold hw hd (fun k' d' hd' he ↦ h.idx_unique hd hd' he) hne hpo
    (by rw [hph]; rfl) (by dsimp only; split <;> rfl) rfl rfl rfl rfl rfl
  have hwords : Words c { ps with ws := ps.ws.set k ⟨if ps.running ≤ 1 then .wakeR else .spin spinLimit, w.cur⟩ }
      a' (Mem.storeInt x.1.1.mem (poolA 60) 4 (BitVec.ofInt 32 (ps.running : Int) - 1).toInt) := by
    refine words_run h.words hpo ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.ghost.pool h.ghost.num ?_
    any_goals rfl
    · exact countP_set hw (p := fun w ↦ w.ph.sleep) (by rw [hph]; dsimp only; split <;> rfl)
    · rw [dec32 (by omega) (by omega)]
      omega
  have hITw : wRegion c.toEnv d (inTaskOf d.fs) := .inr (he.itIn d.fs)
  have hITA : ¬ A (inTaskOf d.fs) := fun hA ↦ hWo d hdm _ hITw (hA0 _ hA)
  have hITo : x.1.2.own (inTaskOf d.fs) = .thread d.tid := h.ghost.wk d hdm _ hITw
  have hITp : ¬ poolB (inTaskOf d.fs) := fun hb ↦ by rw [h.ghost.pool _ hb] at hITo; cases hITo
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) hghost.ro rfl hghost.free, ?_⟩
  refine I_act hinv (act_wk hw (s' := ps) (by unfold wNext; rw [hph]; exact ⟨rfl, rfl⟩))
    (h.site (a' := a') (g' := moveG x.1.2 d.tid A .shared) (σ' := x.1.1.after d.tid t ⟨{ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 60) 4 (BitVec.ofInt 32 (ps.running : Int) - 1).toInt },
        Host.addrOf (c.kw + 94 + 1)⟩)
      (t' := { t with
        cpu := { t.cpu with
          status := fl
          dmem := Mem.storeInt x.1.1.mem (poolA 60) 4 (BitVec.ofInt 32 (ps.running : Int) - 1).toInt }
        pc := Host.addrOf (c.kw + 94 + 1) })
      (ps' := { ps with ws := ps.ws.set k ⟨if ps.running ≤ 1 then .wakeR else .spin spinLimit, w.cur⟩ }) hc
      hinv ht hbj (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl (fun p hp ↦ .inl (hchg p hp)) hdom
      (fun p k' hk' ↦ moveG_thread (fun q hq e ↦ by
        rw [h.ghost.held _ _ q hq.1.choose_spec.1 hq.1.choose_spec.2 hq.2] at e; cases e; exact hk' rfl)
        (fun e ↦ by cases e) p) rfl (List.length_set ..) rfl rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_ hwords hghost hhold ?_
      h.ctrLt ?_
      (r' := ⟨_, wGoal c d (seenOf a.pub w) (if ps.running ≤ 1 then .wakeR else .spin spinLimit)
        (if ps.running ≤ 1 then 101 else 16), wW c.toEnv d, wFr c.toEnv d⟩) rfl ?_ (hseg _
        (hghost.wMap he hc hdm (h.wStk d hdm).2.1 _) ?_ rfl ?_ ?_)
      (fun he ↦ absurd he hne) ?_)
  · intro k' d' w'' hd' hdj hw''
    have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
    rw [getElem?_set_ne' hk] at hw''
    exact ⟨w'', hw'', rfl, rfl, by simp [a', hk]⟩
  · intro b' hb'
    rcases hb' with hb' | ⟨w0, hw0, hph0⟩
    · exact h.claimB b' (.inl hb')
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact h.claimB b' (.inr ⟨w0, hw0, hph0⟩)
      · revert hph0
        dsimp only
        split <;> intro e <;> cases e
  · intro hp
    have : claimers { ps with ws := ps.ws.set k ⟨if ps.running ≤ 1 then .wakeR else .spin spinLimit, w.cur⟩ } =
        claimers ps := by
      unfold claimers
      rw [countP_set hw (p := fun w ↦ wClaim w.ph) (by rw [hph]; dsimp only; split <;> rfl)]
    rw [this]
    exact h.ctr hp
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨95, by decide, rfl, rfl⟩)))), hB.rsp⟩
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨95, by decide, rfl, rfl⟩)))), hB.rsp⟩
  · refine ⟨hB.rsp, hB.fs, hB.df, ?_, hB.r15, hB.rbx⟩
    have hfs : t.cpu.regs.fsBase.toBitVec = d.fs := hB.fs
    refine inTaskIs_keep hB.inTask rfl (fun ho ↦ ?_) (fun _ ↦ ?_)
    · rw [hfs] at ho ⊢; rw [moveG_own_not hITA]; exact ho
    · rw [hfs]; exact hσm _ hITp
  · exact hfl.trans (zf32 (by omega) (by omega))
  · intro k' d' w'' hd' hdj hw''
    have hk := h.idx_unique hd hd' hdj
    subst hk
    rw [hd] at hd'
    cases hd'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
    cases hw''
    refine ⟨by rw [hst]; dsimp only; split <;> rfl, by simp [a', seenOf], rfl, rfl⟩

end

end X86.Conc.Rel
