module

public import X86.Cfg.PoolRelWkPick

/-!
# A worker's load of `counter`: to its claim or its `fin`

`batch r f`: the drain's batch for `r` tasks left and `f = 4T` (directives 59..74 of `worker_main`, b15..b18): one
when `f > r`, else `r / f` capped at 4096. `hold_wk3`, `wk_quiet3`: `wk_quiet2` for an action inside the drain that
may make the worker a claimer. `site_wCtr` (directive 43, the pickup's load, `rbp = T`; 55, the drain's, `rbp = 4T`):
`observe` to `fin` when `n <= counter`, else to `claim (batch (n - counter) (4T))`, its run continuing to the `lock
xadd` (76) or to `lock decl running` (94).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

/-- **The drain's batch** for `r` tasks left and `f = 4T`. -/
def batch (r f : Nat) : Nat := if f > r then 1 else min (r / f) 4096

theorem batch_pos {r f : Nat} (hf : 0 < f) : 1 ≤ batch r f := by
  unfold batch
  split
  · exact Nat.le_refl 1
  · have : 1 ≤ r / f := (Nat.le_div_iff_mul_le hf).2 (by omega)
    omega

theorem batch_le (r f : Nat) : batch r f ≤ 4096 := by
  unfold batch
  split <;> omega

theorem code43 : code.drop 43 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (ripAdd poolL 32))))) ::
      code.drop 44 := by rfl

theorem code55 : code.drop 55 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (ripAdd poolL 32))))) ::
      code.drop 56 := by rfl

/-- At most one claimer per thread. -/
theorem claimers_le (ps : PS) : claimers ps ≤ 1 + ps.ws.length := by
  unfold claimers
  have := List.countP_le_length (p := fun w : Wk ↦ wClaim w.ph) (l := ps.ws)
  split <;> omega

/-- **The held ranges** after a worker's action that keeps it in its drain (or enters it) with no task pending. -/
theorem hold_wk3 {c : Ctx} {ps : PS} {a a' : Aux} (h : HoldOk c ps a) {k : Nat} {w w' : Wk} {d : WkD}
    (hw : ps.ws[k]? = some w) (hd : a.ws[k]? = some d) (hww : w.ph.work = true → w'.ph.work = true)
    (htk0 : w.ph.task? = none) (htk : w'.ph.task? = none) (hhold : a'.hold = a.hold) (hws : a'.ws = a.ws) :
    HoldOk c { ps with ws := ps.ws.set k w' } a' := by
  have ht : w'.ph.task? = w.ph.task? := by rw [htk0, htk]
  have hpend : Pool.pend { ps with ws := ps.ws.set k w' } = Pool.pend ps := by
    unfold Pool.pend
    exact congrArg _ (filterMap_set hw ht)
  refine
    { sub := fun j r hr ↦ by rw [hpend]; exact h.sub j r (hhold ▸ hr)
      pre := fun hp j ↦ by rw [hhold]; exact h.pre hp j
      wk := fun k' d' w'' hd' hw'' hne ↦ ?_
      task := fun k' d' w'' s e hd' hw'' hph ↦ ?_
      dtask := fun s e hs ↦ by rw [hhold]; exact h.dtask s e hs
      other := fun j hj hn ↦ by rw [hhold]; exact h.other j hj (hws ▸ hn) }
  · rw [hws] at hd'
    rw [hhold] at hne
    by_cases hk : k' = k
    · subst hk
      rw [hd] at hd'
      cases hd'
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
      cases hw''
      exact hww (h.wk _ d w hd hw hne)
    · rw [getElem?_set_ne' hk] at hw''
      exact h.wk k' d' w'' hd' hw'' hne
  · rw [hws] at hd'
    rw [hhold]
    by_cases hk : k' = k
    · subst hk
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
      cases hw''
      rw [hph] at htk
      cases htk
    · rw [getElem?_set_ne' hk] at hw''
      exact h.task k' d' w'' s e hd' hw'' hph

variable [Host]

/-- **A worker's quiet action inside its drain**: `wk_quiet2` where `w'` may be a claimer, given the claim's bound
and `counter`'s. -/
theorem wk_quiet3 {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) {t : Thread} (ht : x.1.1.threads d.tid = some t) (hbj : x.2 d.tid = false)
    (hn : wNext c.F.n ps w w' ps) (hww : w.ph.work = true → w'.ph.work = true) (htk0 : w.ph.task? = none)
    (htk : w'.ph.task? = none) (hclB : ∀ b, w'.ph = .claim b → b ≤ 4096)
    (hctr : ps.d.post = true → ps.counter + 4096 * claimers { ps with ws := ps.ws.set k w' } ≤ c.F.n + 4096 * c.T)
    (hs : w'.ph.sleep = w.ph.sleep) (howes : w'.owes = w.owes) (hst : t.status = .run)
    (hst' : wStatus w'.ph = .run) {s1 : MachineState} (hm : s1.data.dmem = x.1.1.mem) {q' : Nat}
    (hfrs : wFr c.toEnv d (locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc }))
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc },
        wGoal c d (seenOf a.pub w') w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    ∃ m' f', I c ((x.1.1.after d.tid t s1, x.1.2), x.2) m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hσm : (x.1.1.after d.tid t s1).mem = x.1.1.mem := hm
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  refine I_act hinv (act_wk hw hn) (h.site (a' := a') (ps' := { ps with ws := ps.ws.set k w' })
    (σ' := x.1.1.after d.tid t s1) (g' := x.1.2) (t' := { t with cpu := s1.data, pc := s1.pc }) hc hinv ht hbj
    (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl
    (fun p hp ↦ absurd (by rw [hσm]) hp) (fun p ↦ by rw [hσm]) (fun _ _ _ ↦ Iff.rfl) rfl (List.length_set ..) rfl
    rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_ (by rw [hσm]; exact words_wk h.words hw hs howes rfl rfl)
    (ghost_same h.ghost rfl (fun p ↦ by rw [hσm]) rfl rfl rfl rfl h.ghost.dirty)
    (hold_wk3 h.hold hw hd hww htk0 htk rfl rfl) ?_ h.ctrLt hctr
    (r' := ⟨_, wGoal c d (seenOf a.pub w') w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) rfl hfrs hev
    (fun he ↦ absurd he hne) ?_
    (h.wOwnSet hd hw fun h' ↦ ⟨Bool.eq_false_iff.mpr fun e ↦ (by rw [hww e] at h'; cases h'), fun _ ↦ id⟩))
  · intro k' d' w'' hd' hdj hw''
    have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
    rw [getElem?_set_ne' hk] at hw''
    exact ⟨w'', hw'', rfl, rfl, by simp [a', hk]⟩
  · intro b hb
    rcases hb with hb | ⟨w0, hw0, hph⟩
    · exact h.claimB b (.inl hb)
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact h.claimB b (.inr ⟨w0, hw0, hph⟩)
      · exact hclB b hph
  · intro k' d' w'' hd' hdj hw''
    have hk := h.idx_unique hd hd' hdj
    subst hk
    rw [hd] at hd'
    cases hd'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
    cases hw''
    exact ⟨by rw [hst]; exact hst'.symm, by simp [a'], rfl, rfl⟩

/-- **A load of `counter`** in the drain (directive 43, `rbp = T`, or 55, `rbp = 4T`): `observe` to `fin` when
`n <= counter`, else to `claim` of the batch; the run continues from the next directive to the `lock xadd` (76) or to
`lock decl running` (94). -/
theorem site_wCtr {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .observe)
    {q : Nat} (hq : a.qw k = q) (hq' : q = 43 ∨ q = 55) {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv (q + 1) → WBase d (seenOf a.pub w) 0 s →
      wDrain c (q = 55) s → rq s .rax = BitVec.ofNat 64 ps.counter →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w)
        (if c.F.n ≤ ps.counter then .fin else .claim (batch (c.F.n - ps.counter) (4 * c.T)))
        (if c.F.n ≤ ps.counter then 94 else 76), wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph, hq] at hg
  rw [hph] at hst
  obtain ⟨hB, hg⟩ := hg
  obtain ⟨hpc, hdr⟩ : t.pc = Host.addrOf (c.kw + q) ∧ wDrain c (q = 55) (locOf x.1.1 x.1.2 d.tid t) := by
    rcases hq' with rfl | rfl <;>
      rcases hg with h0 | h0 | h0 | h0 | h0 | h0 <;>
        first | exact absurd h0.1 (by decide) | exact ⟨h0.2.1, by simpa using h0.2.2⟩
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + q)) :=
    .inr (.inl ⟨q, by rcases hq' with rfl | rfl <;> decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, hcur⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hnp : ¬ (ps.d = .publish ∧ 94 < a.qd) := fun ⟨e, _⟩ ↦ by rw [e] at hpo; cases hpo
  have hctrw : wordIs x.1.1.mem 32 8 ps.counter := by
    have := h.words.counter
    simp only [hnp, ite_false] at this
    exact this
  have hcode : code.drop q =
      .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (ripAdd poolL 32))))) ::
        code.drop (q + 1) := by
    rcases hq' with rfl | rfl
    · exact code43
    · exact code55
  refine w_load he.pw hcode (he.noExt _ hpool) ht hpc hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hctrw ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id)
      h.ghost.free, ?_⟩
  have hstarted := hinv.started (hinv.stPost (.inr hpo))
  have hwl : k < ps.ws.length := (List.getElem?_eq_some_iff.mp hw).1
  have hT : 1 ≤ c.T := by omega
  have hfr : wFr c.toEnv d (locOf (x.1.1.after d.tid t ⟨({ t.cpu with dmem := x.1.1.mem } : MachineData).setReg
      (.low .rax .W64) (BitVec.ofInt _ (ps.counter : Int)), Host.addrOf (c.kw + q + 1)⟩) x.1.2 d.tid
      { t with cpu := (({ t.cpu with dmem := x.1.1.mem } : MachineData).setReg (.low .rax .W64)
          (BitVec.ofInt _ (ps.counter : Int))), pc := Host.addrOf (c.kw + q + 1) }) :=
    ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨q + 1, by rcases hq' with rfl | rfl <;> decide, rfl,
      by rcases hq' with rfl | rfl <;> decide⟩)))), (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  have hseg' := hseg _ hfr rfl ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩
    ⟨(get64_set64_ne _ _ (by decide)).trans hdr.1, (get64_set64_ne _ _ (by decide)).trans hdr.2.1,
      (get64_set64_ne _ _ (by decide)).trans hdr.2.2.1, (get64_set64_ne _ _ (by decide)).trans hdr.2.2.2⟩
    ((get64_set64_self t.cpu.regs .rax _).trans (by rw [BitVec.ofInt_natCast]))
  have hclT : claimers ps ≤ c.T := by have := claimers_le ps; omega
  by_cases hle : c.F.n ≤ ps.counter
  · simp only [hle, ite_true] at hseg'
    refine wk_quiet3 hc hinv h hd hw ht hbj (w' := ⟨.fin, w.cur⟩) (q' := 94)
      (by simp [wNext, hph, hle]) (fun _ ↦ rfl) (by rw [hph]; rfl) rfl (fun b hb ↦ by cases hb) ?_
      (by rw [hph]; rfl) (by simp [Wk.owes, hph, WPh.work]) (by rw [hst]; rfl) rfl rfl hfr hseg'
    intro hp
    have : claimers { ps with ws := ps.ws.set k ⟨.fin, w.cur⟩ } = claimers ps := by
      unfold claimers
      rw [countP_set hw (p := fun w ↦ wClaim w.ph) (by simp [hph, wClaim])]
    rw [this]
    exact h.ctr hp
  · simp only [hle, ite_false] at hseg'
    have hlt : ps.counter < c.F.n := by omega
    refine wk_quiet3 hc hinv h hd hw ht hbj (w' := ⟨.claim (batch (c.F.n - ps.counter) (4 * c.T)), w.cur⟩)
      (q' := 76) (by unfold wNext; rw [hph]; exact ⟨.inr ⟨hlt, _, batch_pos (by omega), rfl⟩, rfl⟩)
      (fun _ ↦ rfl) (by rw [hph]; rfl) rfl (fun b hb ↦ by cases hb; exact batch_le _ _) ?_ (by rw [hph]; rfl)
      (by simp [Wk.owes, hph, WPh.work]) (by rw [hst]; rfl) rfl rfl hfr hseg'
    intro _
    have hc1 : claimers { ps with ws := ps.ws.set k ⟨.claim (batch (c.F.n - ps.counter) (4 * c.T)), w.cur⟩ } ≤
        c.T := by
      have := claimers_le { ps with ws := ps.ws.set k ⟨.claim (batch (c.F.n - ps.counter) (4 * c.T)), w.cur⟩ }
      simp only [List.length_set] at this
      omega
    have : 4096 * claimers { ps with ws := ps.ws.set k ⟨.claim (batch (c.F.n - ps.counter) (4 * c.T)), w.cur⟩ }
        ≤ 4096 * c.T := Nat.mul_le_mul_left _ hc1
    omega

end

end X86.Conc.Rel
