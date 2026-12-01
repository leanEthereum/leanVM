module

public import X86.Cfg.PoolRelWkTask

/-!
# The dispatcher's sites: the kit

* `RelP.dstep`: `RelP.site` for the dispatcher, the workers and `published` untouched.
* `RelP.dquiet`: the dispatcher's step that writes nothing (a load, a stuttering site), its control point `d'` and
  position `q'` new, outside `publish` and without a task, the claim bound and `counter`'s given.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **A dispatcher's site step keeps the relation**: the workers, their positions and `published` kept. -/
theorem RelP.dstep {c : Ctx} (hc : CtxOk c) {x : DState} {ps ps' : PS} {a a' : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t t' : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hbj : x.2 c.i0 = false) {σ' : CState} {g' : Ghost}
    (hthr : σ'.threads = setThread x.1.1.threads c.i0 t') (hlive : σ'.live = x.1.1.live) (hspur : t'.spur = t.spur)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → poolB p ∨ (x.1.2.own p = .thread c.i0 ∧ dW c p))
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hown : ∀ p k, k ≠ c.i0 → (g'.own p = .thread k ↔ x.1.2.own p = .thread k))
    (hws : a'.ws = a.ws) (hpws : ps'.ws = ps.ws) (hdone : ps'.done = ps.done) (hruns : a'.runs = a.runs)
    (hbud : ps'.budget = ps.budget) (hpub : a'.pub = a.pub) (hqw : a'.qw = a.qw)
    (words : Words c ps' a' σ'.mem) (ghost : GhostOk c ps' a' σ' g') (hold : HoldOk c ps' a')
    (claimB : ∀ b, (ps'.d = .claim b ∨ ∃ w ∈ ps'.ws, w.ph = .claim b) → b ≤ 4096) (ctrLt : ps'.counter < 2 ^ 64)
    (ctr : ps'.d.post = true → ps'.counter + 4096 * claimers ps' ≤ c.F.n + 4096 * c.T)
    (hst : t'.status = dStatus ps'.d)
    (hev : Eventually (lstep c.toEnv) Run.at ⟨locOf σ' g' c.i0 t', dGoal c ps'.d a'.qd, dW c, fun _ ↦ True⟩) :
    RelP c ((σ', g'), x.2) ps' a' (upd f c.i0 (some ⟨locOf σ' g' c.i0 t', dGoal c ps'.d a'.qd, dW c,
      fun _ ↦ True⟩)) :=
  h.site hc hinv ht hbj (.inl ⟨rfl, rfl⟩) hthr hlive hspur hmem hdom hown hws (by rw [hpws]) hdone hruns hbud
    (fun hne ↦ absurd rfl hne)
    (fun k d w' hd _ hw' ↦ ⟨w', by rw [← hpws]; exact hw', rfl, by rw [hpub], by rw [hqw]⟩) words ghost hold claimB
    ctrLt ctr rfl trivial hev (fun _ ↦ ⟨hst, rfl, rfl, rfl⟩)
    (fun k d _ hd hdj _ ↦ absurd hdj (h.wk_ne (List.mem_of_getElem? hd))) h.wOwnD

/-- **A dispatcher's step writing nothing**, from a control point without a task outside `publish` to `d'` (also
without a task, outside `publish`, as far past `publish` as it). -/
theorem RelP.dquiet {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hbj : x.2 c.i0 = false) {d' : DPh} {q' : Nat} (hpost : d'.post = ps.d.post) (hlock : d'.locked = ps.d.locked)
    (hnp : ps.d ≠ .publish)
    (hnp' : d' ≠ .publish) (hdtk : ps.d.task? = Option.none) (htk : d'.task? = Option.none)
    (hclB : ∀ b, d' = .claim b → b ≤ 4096)
    (hctr : d'.post = true → ps.counter + 4096 * claimers { ps with d := d' } ≤ c.F.n + 4096 * c.T)
    (hst : t.status = dStatus d') {s1 : MachineState} (hm : s1.data.dmem = x.1.1.mem)
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after c.i0 t s1) x.1.2 c.i0 { t with cpu := s1.data, pc := s1.pc }, dGoal c d' q', dW c,
        fun _ ↦ True⟩) :
    RelP c ((x.1.1.after c.i0 t s1, x.1.2), x.2) { ps with d := d' } { a with qd := q' }
      (upd f c.i0 (some ⟨locOf (x.1.1.after c.i0 t s1) x.1.2 c.i0 { t with cpu := s1.data, pc := s1.pc },
        dGoal c d' q', dW c, fun _ ↦ True⟩)) := by
  have hσm : (x.1.1.after c.i0 t s1).mem = x.1.1.mem := hm
  have hw := h.words
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hnq' : ∀ q, ¬ (d' = .publish ∧ q < q') := fun q e ↦ hnp' e.1
  have hj : ∀ q, ps.jobCur = true ∨ (d' = .publish ∧ q < q') → ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl e; exact absurd e.1 hnp'
  have hc0 := hw.counter
  have hr0 := hw.running
  simp only [hnq, ite_false] at hc0 hr0
  have hpend : Pool.pend { ps with d := d' } = Pool.pend ps := by
    unfold Pool.pend
    simp only [htk, hdtk]
  have hhd := h.hold
  refine h.dstep hc hinv ht hbj (t' := { t with cpu := s1.data, pc := s1.pc }) rfl rfl rfl
    (fun p hp ↦ absurd (by rw [hσm]) hp) (fun p ↦ by rw [hσm]) (fun _ _ _ ↦ Iff.rfl) rfl rfl rfl rfl rfl rfl rfl
    (by
      rw [hσm]
      exact
        { hw with
          counter := by simp only [hnq', ite_false]; exact hc0
          running := by simp only [hnq', ite_false]; exact hr0
          fn := fun e ↦ hw.fn (hj _ e), data := fun e ↦ hw.data (hj _ e), n := fun e ↦ hw.n (hj _ e)
          thr := fun e ↦ hw.thr (hj _ e) })
    (ghost_same h.ghost rfl (fun p ↦ by rw [hσm]) hpost hlock rfl rfl fun j hj' ↦
      absurd (h.ghost.dirty j hj').2.1 hnp)
    { sub := fun j r hr ↦ by rw [hpend]; exact hhd.sub j r hr
      pre := fun hp ↦ hhd.pre (hpost ▸ hp)
      wk := hhd.wk, task := hhd.task
      dtask := fun s e hs ↦ by
        have hs' : d' = .task s e := hs
        rw [hs'] at htk
        cases htk
      other := hhd.other } ?_ h.ctrLt hctr hst hev
  intro b hb
  rcases hb with hb | hb
  · exact hclB b hb
  · exact h.claimB b (.inr hb)

end

end X86.Conc.Rel
