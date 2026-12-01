module

public import X86.Cfg.PoolRelCtx

/-!
# A site step keeps the relation (the transport)

`RelP.site`: thread `j` (the dispatcher or a worker, not busy) replaced by `t'`, the memory changed only at the pool's
words and at bytes `j` owns among those its local steps may write, no byte mapped or unmapped, no other thread's bytes
moved; the protocol state `ps'` and the extra state `a'` keep the workers, the ranges done and their runs, every other
thread's control point and position (a worker's `seen` too). Given what depends on the action (the words, the ghost, the
held ranges, the claim counts, `j`'s new control point, its run), the relation holds with `j`'s run replaced.

The other threads' runs carry over (`runOk_other`: their bytes keep values and owners); the join, the frame and the
local writes' apartness from `RelP`'s, the pool's words being no output (`CtxOk.poolApart`) and the ranges done within
`0..n` (`done_lt`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- A range done lies within `0..n`. -/
theorem done_lt {n T : Nat} {s : PS} (h : Inv n T s) {r : Nat × Nat} (hr : r ∈ s.done) :
    r.1 < r.2 ∧ r.2 ≤ n := by
  by_cases hp : s.d.post = true
  · have h1 := (h.cover hp).1 r (List.mem_append_left _ hr)
    exact ⟨h1.1, Nat.le_trans h1.2 (Nat.min_le_right _ _)⟩
  · by_cases hd : s.d = .done
    · exact (h.fin hd).1 r hr
    · rw [h.pre (by simpa using hp) hd] at hr
      cases hr

variable [Host]

/-- **Another thread's pending run carries over** a step that keeps its bytes' values and owners. -/
theorem runOk_other {e : Env} {σ σ' : CState} {g g' : Ghost} {busy : Nat → Bool} {f : Nat → Option Run} {j k : Nat}
    {r' : Run} {tk : Thread} {goal : MachineState → Prop} {W : BitVec 64 → Prop} {fr : MachineState → Prop}
    (hk : k ≠ j) (hm : ∀ p, g.own p = .thread k → σ'.mem[p]? = σ.mem[p]?)
    (ho : ∀ p, g'.own p = .thread k ↔ g.own p = .thread k) (h : RunOk e σ g busy f k tk goal W fr) :
    RunOk e σ' g' busy (upd f j (some r')) k tk goal W fr := by
  obtain ⟨h1, h2⟩ := h
  have hl : locOf σ' g' k tk = locOf σ g k tk := locOf_congr tk hm ho
  have hu : upd f j (some r') k = f k := by simp [upd, hk]
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨r0, hr0, hs, hgl, hw, hf0, hfs0, hev0⟩ := h1 hb
    exact ⟨r0, hu ▸ hr0, hl ▸ hs, hgl, hw, hf0, hfs0, hev0⟩
  · obtain ⟨hn, hgl⟩ := h2 hb
    exact ⟨hu ▸ hn, hl ▸ hgl⟩

/-- **The stepping thread's new run.** -/
theorem runOk_self {e : Env} {σ' : CState} {g' : Ghost} {busy : Nat → Bool} {f : Nat → Option Run} {j : Nat}
    {r' : Run} {t' : Thread} {goal : MachineState → Prop} {W : BitVec 64 → Prop} {fr : MachineState → Prop}
    (hbj : busy j = false) (hr' : r'.s = locOf σ' g' j t') (hg : r'.goal = goal) (hW : r'.W = W) (hf : r'.fr = fr)
    (hfrs : r'.fr r'.s) (hev : Eventually (lstep e) Run.at r') :
    RunOk e σ' g' busy (upd f j (some r')) j t' goal W fr :=
  ⟨fun _ ↦ ⟨r', by simp [upd], hr', hg, hW, hf, hf ▸ hfrs, hev⟩, fun hb ↦ absurd (hbj.symm.trans hb) (by decide)⟩

omit [Host] in
/-- A sum over a list without repeats, one term changed. -/
theorem sum_map_set {l : List Nat} (hl : l.Nodup) {j : Nat} (hj : j ∈ l) {g g' : Nat → Nat}
    (hg : ∀ k, k ≠ j → g' k = g k) : (l.map g').sum + g j = (l.map g).sum + g' j := by
  induction l with
  | nil => cases hj
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = j
    · subst hk
      have : l.map g' = l.map g := List.map_congr_left fun k' hk' ↦ hg k' fun e ↦ hl.1 (e ▸ hk')
      rw [this]
      omega
    · have := ih hl.2 ((List.mem_cons.1 hj).resolve_left (Ne.symm hk))
      rw [hg k hk]
      omega

/-- **A site step keeps the relation**, the stepping thread's spurious-wake-up budget moved with the protocol's. -/
theorem RelP.siteS {c : Ctx} (hc : CtxOk c) {x : DState} {ps ps' : PS} {a a' : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {j : Nat} {t t' : Thread} (ht : x.1.1.threads j = some t)
    (hbj : x.2 j = false) {Wj : BitVec 64 → Prop}
    (hWj : (j = c.i0 ∧ Wj = dW c) ∨ ∃ d ∈ a.ws, d.tid = j ∧ Wj = wW c.toEnv d) {σ' : CState} {g' : Ghost}
    (hthr : σ'.threads = setThread x.1.1.threads j t') (hlive : σ'.live = x.1.1.live)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → poolB p ∨ (x.1.2.own p = .thread j ∧ Wj p))
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hown : ∀ p k, k ≠ j → (g'.own p = .thread k ↔ x.1.2.own p = .thread k))
    (hws : a'.ws = a.ws) (hlen : ps'.ws.length = ps.ws.length) (hdone : ps'.done = ps.done)
    (hruns : a'.runs = a.runs) (hbud : ps'.budget + t.spur = ps.budget + t'.spur)
    (hD : j ≠ c.i0 → ps'.d = ps.d ∧ a'.qd = a.qd)
    (hW : ∀ k d w', a.ws[k]? = some d → d.tid ≠ j → ps'.ws[k]? = some w' →
      ∃ w, ps.ws[k]? = some w ∧ w'.ph = w.ph ∧ seenOf a'.pub w' = seenOf a.pub w ∧ a'.qw k = a.qw k)
    (words : Words c ps' a' σ'.mem) (ghost : GhostOk c ps' a' σ' g') (hold : HoldOk c ps' a')
    (claimB : ∀ b, (ps'.d = .claim b ∨ ∃ w ∈ ps'.ws, w.ph = .claim b) → b ≤ 4096) (ctrLt : ps'.counter < 2 ^ 64)
    (ctr : ps'.d.post = true → ps'.counter + 4096 * claimers ps' ≤ c.F.n + 4096 * c.T)
    {r' : Run} (hr' : r'.s = locOf σ' g' j t') (hfrs : r'.fr r'.s) (hev : Eventually (lstep c.toEnv) Run.at r')
    (hjD : j = c.i0 → t'.status = dStatus ps'.d ∧ r'.goal = dGoal c ps'.d a'.qd ∧ r'.W = dW c ∧
      r'.fr = fun _ ↦ True)
    (hjW : ∀ k d w', a.ws[k]? = some d → d.tid = j → ps'.ws[k]? = some w' → t'.status = wStatus w'.ph ∧
      r'.goal = wGoal c d (seenOf a'.pub w') w'.ph (a'.qw k) ∧ r'.W = wW c.toEnv d ∧ r'.fr = wFr c.toEnv d)
    (hjO : ∀ (k : Nat) (d : WkD) (w' : Wk), a.ws[k]? = some d → d.tid = j → ps'.ws[k]? = some w' → w'.ph.work = false →
      ∀ p, g'.own p = .thread j → wRegion c.toEnv d p) :
    RelP c ((σ', g'), x.2) ps' a' (upd f j (some r')) := by
  have hmk : ∀ k, k ≠ j → ∀ p, x.1.2.own p = .thread k → σ'.mem[p]? = x.1.1.mem[p]? := by
    intro k hk p hp
    refine Classical.byContradiction fun hne ↦ ?_
    rcases hmem p hne with hb | ⟨ho, -⟩
    · rw [h.ghost.pool p hb] at hp
      cases hp
    · rw [ho] at hp
      cases hp
      exact hk rfl
  have hthr' : ∀ k, k ≠ j → σ'.threads k = x.1.1.threads k := fun k hk ↦ by
    rw [hthr]; simp [setThread, hk]
  have hthrj : σ'.threads j = some t' := by rw [hthr]; simp [setThread]
  have hWj' : ∀ p, Wj p → dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p := by
    rcases hWj with ⟨-, rfl⟩ | ⟨d, hd, -, rfl⟩
    · exact fun p hp ↦ .inl hp
    · exact fun p hp ↦ .inr ⟨d, hd, hp⟩
  have hjne : ∀ k, k ≠ c.i0 → (∀ d ∈ a.ws, d.tid ≠ k) → k ≠ j := by
    intro k h0 hd e
    subst e
    rcases hWj with ⟨e, -⟩ | ⟨d, hd', e, -⟩
    · exact h0 e
    · exact hd d hd' e
  have hne' : ∀ p, σ'.mem.get? p ≠ x.1.1.mem.get? p → σ'.mem[p]? ≠ x.1.1.mem[p]? := fun p hne ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hne
  refine
    { words := words, len := by rw [hws, hlen]; exact h.len, nodup := by rw [hws]; exact h.nodup, disp := ?_,
      wk := ?_, none := ?_, budget := ?_, busyD := ?_, busyW := ?_, ghost := ghost, hold := hold, join := ?_,
      claimB := claimB, ctrLt := ctrLt, ctr := ctr, mapped := fun p hm ↦ (hdom p).trans (h.mapped p hm),
      frame := ?_, apartW := by rw [hws, hdone, hruns]; exact h.apartW, newW := by rw [hws]; exact h.newW,
      wOut := by rw [hws]; exact h.wOut, outKeep := ?_, wStk := by rw [hws]; exact h.wStk
      wOwn := fun k d w' hd hw' hwk p ho ↦ by
        rw [hws] at hd
        by_cases hdj : d.tid = j
        · exact hjO k d w' hd hdj hw' hwk p (by rw [← hdj]; exact ho)
        · obtain ⟨w, hw0, hph, -, -⟩ := hW k d w' hd hdj hw'
          exact h.wOwn k d w hd hw0 (by rw [← hph]; exact hwk) p ((hown p d.tid hdj).mp ho)
      ownT := fun p k ho ↦ by
        rw [hws]
        by_cases hk : k = j
        · subst hk
          rcases hWj with ⟨e, -⟩ | ⟨d, hd, e, -⟩
          · exact .inl e
          · exact .inr ⟨d, hd, e⟩
        · exact h.ownT p k ((hown p k hk).mp ho) }
  · obtain ⟨t0, ht0, hs0, hr0⟩ := h.disp
    by_cases hj : j = c.i0
    · subst hj
      obtain ⟨hst, hg, hWw, hf⟩ := hjD rfl
      exact ⟨t', hthrj, hst, runOk_self hbj hr' hg hWw hf hfrs hev⟩
    · obtain ⟨hd, hq⟩ := hD hj
      refine ⟨t0, (hthr' _ (Ne.symm hj)).trans ht0, by rw [hd]; exact hs0, ?_⟩
      rw [hd, hq]
      exact runOk_other (Ne.symm hj) (hmk _ (Ne.symm hj)) (fun p ↦ hown p _ (Ne.symm hj)) hr0
  · intro k d w' hd hw'
    rw [hws] at hd
    by_cases hdj : d.tid = j
    · obtain ⟨hst, hg, hWw, hf⟩ := hjW k d w' hd hdj hw'
      rw [hdj]
      exact ⟨t', hthrj, hst, runOk_self hbj hr' hg hWw hf hfrs hev⟩
    · obtain ⟨w, hw, hph, hseen, hq⟩ := hW k d w' hd hdj hw'
      obtain ⟨t0, ht0, hs0, hr0⟩ := h.wk k d w hd hw
      refine ⟨t0, (hthr' _ hdj).trans ht0, by rw [hph]; exact hs0, ?_⟩
      rw [hph, hseen, hq]
      exact runOk_other hdj (hmk _ hdj) (fun p ↦ hown p _ hdj) hr0
  · intro k h0 hd
    rw [hws] at hd
    obtain ⟨h1, h2, h3⟩ := h.none k h0 hd
    have hk := hjne k h0 hd
    exact ⟨(hthr' k hk).trans h1, by simp [upd, hk, h2], h3⟩
  · have hjL : j ∈ c.i0 :: a.ws.map WkD.tid := by
      rcases hWj with ⟨e, -⟩ | ⟨d, hd, e, -⟩
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, hd, e⟩)
    have e := sum_map_set h.nodup hjL (g := fun k ↦ ((x.1.1.threads k).map Thread.spur).getD 0)
      (g' := fun k ↦ ((σ'.threads k).map Thread.spur).getD 0) fun k hk ↦ by simp only [hthr' k hk]
    simp only [hthrj, ht, Option.map_some, Option.getD_some] at e
    have hb := h.budget
    show ps'.budget = spurSum σ' (c.i0 :: a'.ws.map WkD.tid)
    rw [hws]
    unfold spurSum at hb ⊢
    omega
  · intro hb
    by_cases hj : j = c.i0
    · subst hj
      rw [hbj] at hb
      cases hb
    · rw [(hD hj).1]
      exact h.busyD hb
  · intro k d w' hd hw' hb
    rw [hws] at hd
    by_cases hdj : d.tid = j
    · rw [hdj, hbj] at hb
      cases hb
    · obtain ⟨w, hw, hph, -⟩ := hW k d w' hd hdj hw'
      rw [hph]
      exact h.busyW k d w hd hw hb
  · have hj := h.join
    refine { run := ?_, fresh := ?_, apart := ?_, ro := ?_, live := fun q hq ↦ hj.live q (hlive ▸ hq) }
    · intro rr hrr
      rw [hdone] at hrr
      rw [hruns]
      obtain ⟨h1, h2, h3⟩ := hj.run rr hrr
      refine ⟨h1, h2, fun p hp ↦ ?_⟩
      rw [← h3 p hp]
      refine Classical.byContradiction fun hne ↦ ?_
      rcases hmem p (hne' p hne) with hb | ⟨-, hw⟩
      · obtain ⟨hpa, hpm⟩ := hc.poolApart p hb
        rcases hp with ho | ⟨hn, hs⟩
        · obtain ⟨hlt, hle⟩ := done_lt hinv hrr
          exact hpa (.inr (hc.sub _ _ p hlt hle ho))
        · rw [hj.fresh rr hrr p hn hs] at hpm
          cases hpm
      · exact h.apartW p (hWj' p hw) rr hrr hp
    · rw [hdone, hruns]
      exact hj.fresh
    · rw [hdone, hruns]
      exact hj.apart
    · intro p hp
      rw [← hj.ro p hp]
      refine Classical.byContradiction fun hne ↦ ?_
      have hm0 := hc.roMapped p hp
      rcases hmem p (hne' p hne) with hb | ⟨ho, -⟩
      · exact (hc.poolApart p hb).1 (.inl hp)
      · rw [h.ghost.ro p hp hm0] at ho
        cases ho
  · intro p hm ho hw hu
    rw [hws] at hu
    rw [← h.frame p hm ho hw hu]
    refine Classical.byContradiction fun hne ↦ ?_
    rcases hmem p (hne' p hne) with hb | ⟨-, hW'⟩
    · exact hu (.inl hb)
    · rcases hWj' p hW' with (hd | hd | hd) | ⟨d, hd, hwd⟩
      · exact hw hd
      · exact hu (.inr (.inl hd))
      · exact hu (.inr (.inr (.inl hd)))
      · exact hu (.inr (.inr (.inr ⟨d, hd, hwd⟩)))
  · intro p ho hnd
    rw [hdone] at hnd
    rw [← h.outKeep p ho hnd]
    refine Classical.byContradiction fun hne ↦ ?_
    rcases hmem p (hne' p hne) with hb | ⟨-, hW'⟩
    · exact (hc.poolApart p hb).1 (.inr ho)
    · exact (h.wOut p (hWj' p hW')).2 ho

/-- **A site step keeps the relation.** -/
theorem RelP.site {c : Ctx} (hc : CtxOk c) {x : DState} {ps ps' : PS} {a a' : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {j : Nat} {t t' : Thread} (ht : x.1.1.threads j = some t)
    (hbj : x.2 j = false) {Wj : BitVec 64 → Prop}
    (hWj : (j = c.i0 ∧ Wj = dW c) ∨ ∃ d ∈ a.ws, d.tid = j ∧ Wj = wW c.toEnv d) {σ' : CState} {g' : Ghost}
    (hthr : σ'.threads = setThread x.1.1.threads j t') (hlive : σ'.live = x.1.1.live) (hspur : t'.spur = t.spur)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → poolB p ∨ (x.1.2.own p = .thread j ∧ Wj p))
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hown : ∀ p k, k ≠ j → (g'.own p = .thread k ↔ x.1.2.own p = .thread k))
    (hws : a'.ws = a.ws) (hlen : ps'.ws.length = ps.ws.length) (hdone : ps'.done = ps.done)
    (hruns : a'.runs = a.runs) (hbud : ps'.budget = ps.budget) (hD : j ≠ c.i0 → ps'.d = ps.d ∧ a'.qd = a.qd)
    (hW : ∀ k d w', a.ws[k]? = some d → d.tid ≠ j → ps'.ws[k]? = some w' →
      ∃ w, ps.ws[k]? = some w ∧ w'.ph = w.ph ∧ seenOf a'.pub w' = seenOf a.pub w ∧ a'.qw k = a.qw k)
    (words : Words c ps' a' σ'.mem) (ghost : GhostOk c ps' a' σ' g') (hold : HoldOk c ps' a')
    (claimB : ∀ b, (ps'.d = .claim b ∨ ∃ w ∈ ps'.ws, w.ph = .claim b) → b ≤ 4096) (ctrLt : ps'.counter < 2 ^ 64)
    (ctr : ps'.d.post = true → ps'.counter + 4096 * claimers ps' ≤ c.F.n + 4096 * c.T)
    {r' : Run} (hr' : r'.s = locOf σ' g' j t') (hfrs : r'.fr r'.s) (hev : Eventually (lstep c.toEnv) Run.at r')
    (hjD : j = c.i0 → t'.status = dStatus ps'.d ∧ r'.goal = dGoal c ps'.d a'.qd ∧ r'.W = dW c ∧
      r'.fr = fun _ ↦ True)
    (hjW : ∀ k d w', a.ws[k]? = some d → d.tid = j → ps'.ws[k]? = some w' → t'.status = wStatus w'.ph ∧
      r'.goal = wGoal c d (seenOf a'.pub w') w'.ph (a'.qw k) ∧ r'.W = wW c.toEnv d ∧ r'.fr = wFr c.toEnv d)
    (hjO : ∀ (k : Nat) (d : WkD) (w' : Wk), a.ws[k]? = some d → d.tid = j → ps'.ws[k]? = some w' → w'.ph.work = false →
      ∀ p, g'.own p = .thread j → wRegion c.toEnv d p) :
    RelP c ((σ', g'), x.2) ps' a' (upd f j (some r')) :=
  h.siteS hc hinv ht hbj hWj hthr hlive hmem hdom hown hws hlen hdone hruns (by rw [hbud, hspur]) hD hW words ghost
    hold claimB ctrLt ctr hr' hfrs hev hjD hjW hjO

end

end X86.Conc.Rel
