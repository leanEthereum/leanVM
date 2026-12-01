module

public import X86.Cfg.ConcLiftRStep
public import X86.Cfg.ConcLiftRErrno

/-!
# The lifting theorem for allocating families: a task's allocator call

`allocR`: a busy thread at an allocator entry. Its requirements (`ReqR`) put the call's footprint among the bytes the
task holds and its freed block among its fresh ones, so the real call has an outcome (Abort, or for `free`
`allocOracleD_total`, a freed entry being the real registry's), is local (`localCall3_allocOracleA`) and writes only the
thread's bytes or bytes that were not data memory. An outcome is Abort or a `callR` outcome of the run
(`callR_of_call`), so the run goes on. The real ghost gives the thread the bytes that became data memory and frees the
ones that stopped being so; the two-phase machine and its ghost stand still.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

/-- A byte in a busy thread's run that is another thread's under the real ghost is not in its view. -/
theorem RelR.run_not_own (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelR stack ext errno F m0 R0 x σr gr pf N)
    {j : Nat} {q : PendRun} {ta tr : Thread} (hj : pf j = some q) (hp : PendA stack ext F m0 R0 x.1.1 σr gr j q ta tr)
    {k : Nat}
    (hjk : j ≠ k) {p : BitVec 64} (hm : (q.2.1.data.dmem.get? p).isSome) : gr.own p ≠ .thread k := by
  intro ho
  have ha := (hrel.view hTD hd hj hp p hm).2
  unfold accOf at ha
  rw [ho] at ha
  rcases ha with h | h | ⟨h, -⟩
  · exact hjk (Owner.thread.inj h).symm
  · cases h
  · cases h

/-- **A task's allocator call**, on the disciplined machine. -/
theorem allocR {O : Oracle} (hAI : AllocInA O stack ext errno) (hTD : TileDisjoint F) (hd : F.dpre m0)
    (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} {q : PendRun} {tr : Thread}
    (hk : pf k = some q) (htr : σr.threads k = some tr) {f : AllocFn} (hf : ext q.2.1.pc = some f)
    {mid : PendRun → Prop}
    (hreq : ReqR stack q.2.2 f q.2.1.data (taskW F m0 q.1) (fun p ↦ q.1.dmem.get? p = none))
    (hall : ∀ y, callR stack ext q.2 y → SameOutside q.2.1.data.dmem y.1.data.dmem (taskW F m0 q.1) ∧ mid (q.1, y)) :
    O.isExt tr.pc ∧ LocalCall3 O tr.pc σr gr k ∧ (∃ σr', O.call tr.pc k σr σr') ∧
    ∀ σr', O.call tr.pc k σr σr' →
      (∀ p, σr'.mem[p]? ≠ σr.mem[p]? → gr.own p = .thread k ∨ σr.mem[p]? = none) ∧ (Aborted σr' ∨
      ∃ g', ownFrame σr gr g' k ∧ ∃ y, mid y ∧
        (Eventually (pstepR stack ext F m0) (pQR F) y →
          RelR stack ext errno F m0 R0 x σr' g' (upd pf k (some y)) N)) := by
  have hZ : HasAlloc ext := ⟨_, by rw [hf]; rfl⟩
  obtain ⟨ta, tr', hp⟩ := hrel.pend k q hk
  obtain rfl : tr = tr' := by have := hp.htr; rw [htr] at this; exact Option.some.inj this
  have ha : ext tr.pc = some f := by rw [hp.rpc]; exact hf
  obtain ⟨hext, hiff⟩ := hAI tr.pc (by rw [ha]; rfl)
  have hregs : q.2.1.data.regs = tr.cpu.regs := by have e := congrArg MachineData.regs hp.rcpu; exact e.symm
  have hreg : ∀ r, reg q.2.1.data r = reg tr.cpu r := fun r ↦ by simp only [reg, hregs]
  have hvw := hrel.view hTD hd hk hp
  -- the freed block is fresh
  have hblk : ∀ n p, σr.live (reg tr.cpu .rdi) = some n → InRange (reg tr.cpu .rdi) n p →
      (f = .free ∨ f = .realloc) → freshR q p := by
    intro n p hl hin hfr
    rcases hfr with rfl | rfl
    · obtain ⟨_, n', hL, _, hb⟩ := hreq
      rw [hreg] at hL hb
      have e := hp.rreal _ _ hL; rw [hl] at e; cases e
      exact hb p hin
    · obtain ⟨_, _, n', hL, _, hb⟩ := hreq
      rw [hreg] at hL hb
      have e := hp.rreal _ _ hL; rw [hl] at e; cases e
      exact hb p hin
  have hfp : ∀ p, allocFp stack σr.live f (tdata tr σr.mem) p → heldR F m0 q p := by
    intro p hp'
    rcases hp' with hp' | hp'
    · obtain ⟨hw, hm⟩ := hreq.1 p (by rw [show rspOf q.2.1.data = rspOf tr.cpu from hreg .rsp]; exact hp')
      exact held_of_taskW hw hm
    · cases f with
      | malloc | calloc => exact hp'.elim
      | posixMemalign =>
        obtain ⟨hw, hm⟩ := hreq.2.2 p (by rw [hreg]; exact hp')
        exact held_of_taskW hw hm
      | free => obtain ⟨n, hl, hin⟩ := hp'; exact .inr (hblk n p hl hin (.inl rfl))
      | realloc => obtain ⟨n, hl, hin⟩ := hp'; exact .inr (hblk n p hl hin (.inr rfl))
  have hown : ∀ p, allocFp stack σr.live f (tdata tr σr.mem) p → gr.own p = .thread k :=
    fun p h ↦ hrel.held_own hk (hfp p h)
  have hex : ∃ σr', (allocOracleD stack ext).call tr.pc k σr σr' := by
    refine allocOracleD_total stack ext ha htr fun hff ↦ ?_
    subst hff
    obtain ⟨_, n, hL, -⟩ := hreq
    rw [hreg] at hL
    exact ⟨n, hp.rreal _ _ hL⟩
  have hmr : ∀ p, (q.2.1.data.dmem.get? p).isSome → (σr.mem.get? p).isSome := fun p hm ↦ by
    rw [(hvw p hm).1]; exact hm
  have hneed : AllocNeeds stack f σr tr := by
    refine ⟨fun j hj ↦ hmr _ (hreq.1 _ ?_).2, fun hpm j hj ↦ ?_⟩
    · rw [show rspOf q.2.1.data = rspOf tr.cpu from hreg .rsp]; exact inRange_of_lt hj
    · subst hpm
      exact hmr _ (hreq.2.2 _ (by rw [hreg]; exact inRange_of_lt hj)).2
  have hloc := localCall3_allocOracleA ha htr hneed
    (fun hpm p hp ↦ hown p (by subst hpm; exact .inr hp)) (fun p hp ↦ hown p (.inl hp))
    (localCall3_allocOracleD stack ext ha htr hown hex)
  have hexA := allocOracleA_total stack ext ha htr hneed fun _ ↦ hex
  have hfs : tr.fs = runFs q := by
    unfold Thread.fs runFs; rw [← hrel.vfs k q hk, hregs]
  have herr : ∀ p, errno tr.fs p → gr.own p = .thread k ∧ (σr.mem[p]?).isSome := fun p he ↦ by
    rw [hfs] at he
    obtain ⟨e1, e2, -⟩ := hrel.errB k q hk p he
    exact ⟨e1, by rw [← ExtHashMap.get?_eq_getElem?]; exact e2⟩
  have hlocE := localCall3_errnoW (errno := errno) (localCall3_guard hloc) htr herr
  have hexE : ∃ σr', (((allocOracleA stack ext).guard AllocGuard).errnoW errno).call tr.pc k σr σr' := by
    obtain ⟨σ1, h1⟩ := allocOracleA_guard_total hexA.choose_spec
    exact ⟨σ1, errnoW_of h1 htr fun p hp ↦ (herr p hp).2⟩
  refine ⟨hext, fun σ2 hu ↦ ?_, hexE.imp fun _ h ↦ (hiff _ _ _).mpr h, fun σE hcE ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hlocE σ2 hu
    exact ⟨h1.imp fun _ h ↦ (hiff _ _ _).mpr h,
      fun σ2' hc2 ↦ (h2 σ2' ((hiff _ _ _).mp hc2)).imp fun _ h ↦ ⟨(hiff _ _ _).mpr h.1, h.2⟩⟩
  obtain ⟨t0, σr', ht0, -, ⟨⟨-, hc1⟩, -⟩, hthE, hWl, hWo, hWd⟩ := (hiff _ _ _).mp hcE
  rw [htr] at ht0; cases ht0
  have hEe : ∀ p, σE.mem[p]? ≠ σr'.mem[p]? → errno tr.fs p := fun p hne ↦
    Classical.byContradiction fun h ↦ hne (hWo p h)
  suffices hold : σr' = abortAt σr k tr ∨
      (∀ p, σr'.mem[p]? ≠ σr.mem[p]? → gr.own p = .thread k ∨ σr.mem[p]? = none) ∧
      ∃ g', ownFrame σr gr g' k ∧ ∃ y : PendRun, y.1 = q.1 ∧ mid y ∧
        (Eventually (pstepR stack ext F m0) (pQR F) y →
          RelR stack ext errno F m0 R0 x σr' g' (upd pf k (some y)) N) by
    rcases hold with rfl | ⟨hwr, g', hof, y, hy1, hy, hR⟩
    · refine ⟨fun p hne ↦ .inl (herr p (hEe p hne)).1, .inl ⟨k, { tr with status := .aborted }, ?_, rfl⟩⟩
      rw [hthE]; simp [abortAt, setThread]
    refine ⟨fun p hne ↦ ?_, .inr ⟨g', hof, y, hy, fun hev ↦ (hR hev).mem_congr hthE hWl (fun p ↦ ?_) fun p hne ↦ ?_⟩⟩
    · by_cases he : errno tr.fs p
      · exact .inl (herr p he).1
      · exact hwr p (by rw [← hWo p he]; exact hne)
    · rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      by_cases he : errno tr.fs p
      · exact hWd p he
      · rw [hWo p he]
    · rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at hne
      refine ⟨k, y, upd_self _ _ _, ?_⟩
      have := hEe p hne
      rw [hfs] at this; unfold runFs at this ⊢; rw [hy1]; exact this
  rcases hc1 with ⟨hcD, hok⟩ | ⟨f1, t1, -, -, ht1, rfl⟩
  rotate_left
  · rw [htr] at ht1; cases ht1; exact .inl rfl
  refine .inr ?_
  obtain ⟨t', L', hth', hcall, hrm, hgone⟩ := callR_of_call ha htr hcD (fun t' ht' ↦ hok f t' ha ht') hp.rpc.symm
    hp.rcpu (fun p hm ↦ (hvw p hm).1) hreq hp.rreal hp.rdom
  obtain ⟨⟨f', t0, t'', hf', ht0, hth, hret, -, hfr, -⟩, hkd, hfsk⟩ := hcD
  rw [ha] at hf'; cases hf'
  rw [htr] at ht0; cases ht0
  have ht'' : t' = t'' := by rw [hth] at hth'; simpa [setThread] using hth'.symm
  subst ht''
  -- the outcome's bytes
  let V : BitVec 64 → Prop := fun p ↦ (q.2.1.data.dmem.get? p).isSome
  let mv' : DataMem := restrictTo σr'.mem fun p ↦ V p ∨ σr.mem[p]? = none
  let y : RState := (⟨tdata t' mv', t'.pc⟩, L')
  obtain ⟨hSO, hmid⟩ := hall y hcall
  have hsr : ∀ p, V p → σr.mem[p]? = q.2.1.data.dmem[p]? := fun p hp' ↦ by
    have := (hvw p hp').1; rwa [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at this
  have hmv : ∀ p, V p ∨ σr.mem[p]? = none → mv'.get? p = σr'.mem.get? p := fun p h ↦ by
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact getElem?_restrictTo_of h
  have hmvn : ∀ p, ¬ (V p ∨ σr.mem[p]? = none) → mv'.get? p = none := fun p h ↦ by
    rw [ExtHashMap.get?_eq_getElem?]; exact getElem?_restrictTo_of_not h
  have hkeep : ∀ p, ¬ heldR F m0 q p → (σr.mem[p]?).isSome → σr'.mem[p]? = σr.mem[p]? :=
    fun p hn hs ↦ hfr p (fun h ↦ hn (hfp p h)) hs
  have hunm : ∀ p, (σr.mem[p]?).isSome → σr'.mem[p]? = none → freshR q p := by
    intro p hs hn
    have h := (hkd f tr ha htr p hs hn).1
    cases f with
    | malloc | calloc | posixMemalign => exact h.elim
    | free => obtain ⟨n, hl, hin⟩ := h; exact hblk n p hl hin (.inl rfl)
    | realloc => obtain ⟨n, hl, hin⟩ := h; exact hblk n p hl hin (.inr rfl)
  have hmapX : ∀ p, σr.mem.get? p = none → x.1.1.mem.get? p = none := fun p h ↦ by
    cases hx : x.1.1.mem.get? p with
    | none => rfl
    | some v => have := hrel.mapped (p := p) (by rw [hx]; rfl); rw [h] at this; cases this
  have hsome : ∀ p, (σr.mem[p]?).isSome ↔ (σr.mem.get? p).isSome := fun p ↦ by
    rw [ExtHashMap.get?_eq_getElem?]
  -- the ghost
  let g' : Ghost := ⟨fun p ↦ if σr.mem[p]? = none ∧ (σr'.mem[p]?).isSome then .thread k
    else if (σr.mem[p]?).isSome ∧ σr'.mem[p]? = none then .free else gr.own p, gr.dirty⟩
  have hg1 : ∀ p, σr.mem[p]? = none → (σr'.mem[p]?).isSome → g'.own p = .thread k := fun p h1 h2 ↦ by
    simp only [g', h1, h2, and_self, ↓reduceIte]
  have hg2 : ∀ p, (σr.mem[p]?).isSome → σr'.mem[p]? = none → g'.own p = .free := fun p h1 h2 ↦ by
    simp only [g', h1, h2, and_self, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false]
  have hg3 : ∀ p, (σr.mem[p]?).isSome → (σr'.mem[p]?).isSome → g'.own p = gr.own p := fun p h1 h2 ↦ by
    have e1 : ¬ (σr.mem[p]? = none ∧ (σr'.mem[p]?).isSome) := fun h ↦ by rw [h.1] at h1; cases h1
    have e2 : ¬ ((σr.mem[p]?).isSome ∧ σr'.mem[p]? = none) := fun h ↦ by rw [h.2] at h2; cases h2
    simp only [g', e1, e2, ↓reduceIte]
  have hg4 : ∀ p, σr.mem[p]? = none → σr'.mem[p]? = none → g'.own p = gr.own p := fun p h1 h2 ↦ by
    have e1 : ¬ (σr.mem[p]? = none ∧ (σr'.mem[p]?).isSome) := fun h ↦ by rw [h2] at h; cases h.2
    have e2 : ¬ ((σr.mem[p]?).isSome ∧ σr'.mem[p]? = none) := fun h ↦ by rw [h1] at h; cases h.1
    simp only [g', e1, e2, ↓reduceIte]
  have hgcase : ∀ p, (g'.own p = gr.own p) ∨ (σr.mem[p]? = none ∧ (σr'.mem[p]?).isSome ∧ g'.own p = .thread k) ∨
      ((σr.mem[p]?).isSome ∧ σr'.mem[p]? = none ∧ g'.own p = .free) := by
    intro p
    cases h1 : σr.mem[p]? with
    | none =>
      cases h2 : σr'.mem[p]? with
      | none => exact .inl (hg4 p h1 h2)
      | some v => exact .inr (.inl ⟨rfl, rfl, hg1 p h1 (by rw [h2]; rfl)⟩)
    | some v =>
      cases h2 : σr'.mem[p]? with
      | none => exact .inr (.inr ⟨rfl, rfl, hg2 p (by rw [h1]; rfl) h2⟩)
      | some w => exact .inl (hg3 p (by rw [h1]; rfl) (by rw [h2]; rfl))
  have hclean : gr.dirty k = false := by rw [hrel.dirty]; exact hrel.clean k q hk
  refine ⟨fun p hne ↦ ?_, g', ⟨fun p hne ↦ ?_, hclean, fun _ _ ↦ rfl⟩, (q.1, y), rfl, hmid, fun hev ↦ ?_⟩
  · by_cases hfp' : allocFp stack σr.live f (tdata tr σr.mem) p
    · exact .inl (hown p hfp')
    · cases hs : σr.mem[p]? with
      | none => exact .inr rfl
      | some v => exact absurd (hfr p hfp' (by rw [hs]; rfl)) hne
  · rcases hgcase p with e | ⟨h1, -, e⟩ | ⟨h1, h2, e⟩
    · exact absurd e hne
    · rw [e]
      refine ⟨?_, .inl (.inl rfl)⟩
      cases ho : gr.own p with
      | thread j => exact absurd ho (hrel.ufree p j (by rw [ExtHashMap.get?_eq_getElem?]; exact h1))
      | shared => exact .inl (.inr (.inl rfl))
      | ro => exact .inl (.inr (.inr rfl))
      | free => exact .inr ⟨rfl, h1⟩
    · rw [e, hrel.held_own hk (.inr (hunm p h1 h2))]
      exact ⟨.inl (.inl rfl), .inr (.inl rfl)⟩
  -- the relation after the call
  let q' : PendRun := (q.1, y)
  have hfr' : ∀ p, freshR q' p ↔ q.1.dmem.get? p = none ∧ (mv'.get? p).isSome := fun _ ↦ Iff.rfl
  have hheldk : ∀ p, heldR F m0 q' p → (σr'.mem[p]?).isSome ∧ (V p ∨ σr.mem[p]? = none) := by
    intro p h
    have hm : (mv'.get? p).isSome := by
      rcases h with h | h
      · have := hp.dom p h.2
        rw [hmv p (.inl this)]
        cases hs' : σr'.mem.get? p with
        | some _ => rfl
        | none =>
          have hs : (σr.mem[p]?).isSome := by rw [hsr p this, ← ExtHashMap.get?_eq_getElem?]; exact this
          have := (hunm p hs (by rw [← ExtHashMap.get?_eq_getElem?]; exact hs')).1
          have h2 : (q.1.dmem.get? p).isSome := h.2
          rw [this] at h2; cases h2
      · exact h.2
    by_cases hc : V p ∨ σr.mem[p]? = none
    · rw [hmv p hc, ExtHashMap.get?_eq_getElem?] at hm; exact ⟨hm, hc⟩
    · rw [hmvn p hc] at hm; cases hm
  have hthr' : ∀ j, j ≠ k → σr'.threads j = σr.threads j := fun j hjk ↦ by rw [hth]; simp [setThread, hjk]
  have hother : ∀ j a, j ≠ k → pf j = some a → ∀ p, heldR F m0 a p → σr'.mem[p]? = σr.mem[p]? ∧
      (σr.mem[p]?).isSome := by
    intro j a hjk ha p h
    obtain ⟨_, _, hpa⟩ := hrel.pend j a ha
    have hs : (σr.mem[p]?).isSome := by
      rcases h with h | h
      · rw [← ExtHashMap.get?_eq_getElem?, (hpa.priv p h).1]; exact hpa.dom p h.2
      · rw [← ExtHashMap.get?_eq_getElem?, (hpa.fresh p h).1]; exact h.2
    exact ⟨hkeep p (hrel.held_disj hjk ha hk p h) hs, hs⟩
  have hgone' : ∀ r, L' r ≠ q.2.2 r → L' r = none → r = reg tr.cpu .rdi ∧ (f = .free ∨ f = .realloc) :=
    fun r hne hn ↦ hgone r hne (by obtain ⟨n, hn'⟩ := hrm.gone r hne hn; rw [hn']; simp)
  have hinpl : ∀ r m, L' r ≠ q.2.2 r → q.2.2 r = some m → 0 < m → freshR q r := by
    intro r m hne hm hpos
    obtain ⟨hr1, hr2⟩ := hgone r hne (by rw [hm]; simp)
    have hl := hp.rreal _ _ hm
    rw [hr1] at hl ⊢
    exact hblk m _ hl (inRange_self_pos hpos) hr2
  have hchg : ∀ r, σr'.live r ≠ σr.live r → (σr.mem[r]? = none) ∨ (r = reg tr.cpu .rdi ∧ freshR q r) := by
    intro r hr
    have hne := hrm.chg r hr
    by_cases hL : q.2.2 r = none
    · obtain ⟨n, hn'⟩ : ∃ n, L' r = some n := by
        cases h : L' r with
        | none => exact absurd (by rw [h, hL]) hne
        | some n => exact ⟨n, rfl⟩
      exact .inl ((hrm.new0 hne hn' hL).2.1 r (inRange_self_pos (hrm.new0 hne hn' hL).1)).1
    · obtain ⟨hr1, hr2⟩ := hgone r hne hL
      obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp hL
      have hl := hp.rreal _ _ hn'
      rw [hr1] at hl hn' ⊢
      have hpos : 0 < n := by
        rcases hr2 with rfl | rfl
        · obtain ⟨_, n'', hL, h0, -⟩ := hreq; rw [hreg] at hL; rw [hL] at hn'; cases hn'; exact h0
        · obtain ⟨_, _, n'', hL, h0, -⟩ := hreq; rw [hreg] at hL; rw [hL] at hn'; cases hn'; exact h0
      exact .inr ⟨rfl, hblk n _ hl (inRange_self_pos hpos) hr2⟩
  have G : ∀ (d : DataMem) p, d.get? p = d[p]? := fun _ _ ↦ ExtHashMap.get?_eq_getElem?
  have hfreed : ∀ p, (σr.mem[p]?).isSome → σr'.mem[p]? = none → ∃ n, q.2.2 (reg tr.cpu .rdi) = some n ∧
      InRange (reg tr.cpu .rdi) n p ∧ 0 < n ∧ freshR q (reg tr.cpu .rdi) ∧
      σr'.live (reg tr.cpu .rdi) ≠ σr.live (reg tr.cpu .rdi) := by
    intro p hs hn
    obtain ⟨h, hd'⟩ := hkd f tr ha htr p hs hn
    have key : ∀ n, σr.live (reg tr.cpu .rdi) = some n → InRange (reg tr.cpu .rdi) n p →
        (f = .free ∨ f = .realloc) → ∃ n, q.2.2 (reg tr.cpu .rdi) = some n ∧
        InRange (reg tr.cpu .rdi) n p ∧ 0 < n ∧ freshR q (reg tr.cpu .rdi) ∧
        σr'.live (reg tr.cpu .rdi) ≠ σr.live (reg tr.cpu .rdi) := by
      intro n hl hin hfr0
      have hL : q.2.2 (reg tr.cpu .rdi) = some n := by
        rcases hfr0 with rfl | rfl
        · obtain ⟨_, n', hL, -⟩ := hreq; rw [hreg] at hL
          have e := hp.rreal _ _ hL; rw [hl] at e; cases e; exact hL
        · obtain ⟨_, _, n', hL, -⟩ := hreq; rw [hreg] at hL
          have e := hp.rreal _ _ hL; rw [hl] at e; cases e; exact hL
      have hpos : 0 < n := inRange_pos hin
      exact ⟨n, hL, hin, hpos, hblk n _ hl (inRange_self_pos hpos) hfr0, hd'⟩
    cases f with
    | malloc | calloc | posixMemalign => exact h.elim
    | free => obtain ⟨n, hl, hin⟩ := h; exact key n hl hin (.inl rfl)
    | realloc => obtain ⟨n, hl, hin⟩ := h; exact key n hl hin (.inr rfl)
  have hσV : ∀ p, V p → (σr.mem[p]?).isSome := fun p hv ↦ by rw [hsr p hv, ← G]; exact hv
  have hσ'V : ∀ p, (q.1.dmem.get? p).isSome → (σr'.mem[p]?).isSome := fun p hm ↦ by
    have hv : V p := hp.dom p hm
    cases hn : σr'.mem[p]? with
    | some _ => rfl
    | none => have := (hunm p (hσV p hv) hn).1; rw [this] at hm; cases hm
  have hregS : ∀ r, q.1.dmem.get? r = none → regStart F m0 R0 q.1 r = none := fun r h ↦ by
    have hr : r ∉ q.1.dmem := by rw [ExtHashMap.mem_iff_isSome_getElem?, ← G, h]; simp
    simp [regStart, regIn, hr]
  -- thread `k`'s task after the call
  have hst : ta.status = t'.status := by rw [hp.run, hret.1]
  have hsp : ta.spur = t'.spur := by
    have e : ta.spur = tr.spur := by have := congrArg Thread.spur hp.same; exact this
    rw [e, (hfsk tr t' htr (by rw [hth]; simp [setThread])).2]
  have hpk : PendA stack ext F m0 R0 x.1.1 σr' g' k q' ta t' := by
    refine ⟨hp.hta, hp.run, hp.pc, hp.cpu, hp.lt, hp.le, hp.view, hth', thread_upd_eq hst hsp t'.cpu t'.pc, rfl,
      rfl, hev, fun p hm ↦ ?_, fun p hpr hm ↦ ?_, fun p hpd ↦ ?_, fun p hf ↦ ?_, fun r hr ↦ ?_, fun r n hr ↦ ?_,
      fun r n p hr hx hpr hin ↦ ?_, fun r hr ↦ ?_⟩
    · show (mv'.get? p).isSome
      rw [hmv p (.inl (hp.dom p hm)), G]; exact hσ'V p hm
    · show mv'.get? p = q.1.dmem.get? p
      have hv : V p := hp.dom p hm
      rw [hmv p (.inl hv), ← hp.keep p hpr hm, G, G, hkeep p (fun h ↦ ?_) (hσV p hv), hsr p hv]
      rcases h with h | h
      · exact hpr h.1
      · rw [h.1] at hm; cases hm
    · have hv : V p := hp.dom p hpd.2
      refine ⟨(hmv p (.inl hv)).symm, (hp.priv p hpd).2.1, ?_⟩
      rw [hg3 p (hσV p hv) (hσ'V p hpd.2)]; exact (hp.priv p hpd).2.2
    · obtain ⟨hs', hc⟩ := hheldk p (.inr hf)
      refine ⟨(hmv p hc).symm, ?_, ?_⟩
      · by_cases hv : V p
        · exact (hp.fresh p ⟨hf.1, hv⟩).2.1
        · exact hmapX p (by rw [G]; exact hc.resolve_left hv)
      · cases hs : σr.mem[p]? with
        | none => exact hg1 p hs hs'
        | some v =>
          have hv : V p := hc.resolve_right (by rw [hs]; simp)
          rw [hg3 p (by rw [hs]; rfl) hs']; exact (hp.fresh p ⟨hf.1, hv⟩).2.2
    · show (mv'.get? r).isSome
      by_cases hL : L' r = q.2.2 r
      · have hv : V r := hp.rdom r (by rw [← hL]; exact hr)
        rw [hmv r (.inl hv), G]
        cases hn : σr'.mem[r]? with
        | some _ => rfl
        | none =>
          exfalso
          obtain ⟨n, hLn, hin, _, hfrd, hlv⟩ := hfreed r (hσV r hv) hn
          by_cases hrr : r = reg tr.cpu .rdi
          · subst hrr; exact hrm.chg _ hlv hL
          · have := hp.rns _ n r hLn (hp.fresh _ hfrd).2.1 hrr hin
            rw [← hL] at this; exact hr this
      · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hr
        obtain ⟨hpos, hb, _⟩ := hrm.new r n hL hn
        have h1 := (hb r (inRange_self_pos hpos)).1
        by_cases hq0 : q.2.2 r = none
        · obtain ⟨h0, -⟩ := (hrm.new0 hL hn hq0).2.1 r (inRange_self_pos hpos)
          rw [hmv r (.inr h0), G]; exact h1
        · rw [hmv r (.inl (hp.rdom r hq0)), G]; exact h1
    · by_cases hL : L' r = q.2.2 r
      · have hl := hp.rreal r n (by rw [← hL]; exact hr)
        refine Classical.byContradiction fun hne ↦ hrm.chg r (fun e ↦ hne (by rw [e]; exact hl)) hL
      · rw [← hr]; exact (hrm.mirror r hL).1.symm
    · by_cases hL : L' r = q.2.2 r
      · have hp0 := hp.rns r n p (by rw [← hL]; exact hr) hx hpr hin
        show L' p = none
        by_cases hLp : L' p = q.2.2 p
        · rw [hLp]; exact hp0
        · refine Classical.byContradiction fun hne ↦ ?_
          obtain ⟨n', hn'⟩ := Option.ne_none_iff_exists'.mp hne
          exact (hrm.new0 hLp hn' hp0).2.2 r n (hp.rreal r n (by rw [← hL]; exact hr)) hin
      · show L' p = none
        by_cases hLp : L' p = q.2.2 p
        · rw [hLp]
          by_cases hin' : InRange r (sizeAt q.2.2 r) p
          · obtain ⟨m, hm⟩ : ∃ m, q.2.2 r = some m := by
              cases h : q.2.2 r with
              | none => simp [sizeAt, h, InRange] at hin'
              | some m => exact ⟨m, rfl⟩
            rw [show sizeAt q.2.2 r = m by simp [sizeAt, hm]] at hin'
            have hfk := hinpl r m hL hm (inRange_pos hin')
            exact hp.rns r m p hm (hp.fresh r hfk).2.1 hpr hin'
          refine Classical.byContradiction fun hne ↦ ?_
          have hv : V p := hp.rdom p hne
          have := ((hrm.new r n hL hr).2.1 p hin).2 hin'
          have h2 := hσV p hv; rw [this] at h2; cases h2
        · exact Classical.byContradiction fun hne ↦ hpr (hrm.one r p hL hLp (fun e ↦ by
            have hr' : L' r = some n := hr
            rw [e] at hr'; cases hr') hne).symm
    · by_cases hL : L' r = q.2.2 r
      · exact hp.rx r (by rw [← hL]; exact hr)
      · by_cases hn : L' r = none
        · obtain ⟨hr1, -⟩ := hgone' r hL hn
          obtain ⟨n, hn'⟩ := hrm.gone r hL hn
          refine hp.rx r fun e ↦ ?_
          have hq1 : q.1.dmem.get? r = none := by
            rw [hr1]
            obtain ⟨n2, hfr2⟩ : ∃ n2, freshR q (reg tr.cpu .rdi) := by
              have hpos : 0 < n := by
                have := hrm.gone r hL hn
                rw [hr1] at hn'
                have hl := hp.rreal _ _ hn'
                rcases (hgone' r hL hn).2 with hfe | hfe
                · subst hfe; obtain ⟨_, n'', hL'', h0, -⟩ := hreq; rw [hreg] at hL''; rw [hL''] at hn'
                  cases hn'; exact h0
                · subst hfe; obtain ⟨_, _, n'', hL'', h0, -⟩ := hreq; rw [hreg] at hL''; rw [hL''] at hn'
                  cases hn'; exact h0
              rw [hr1] at hn'
              exact ⟨0, hblk n _ (hp.rreal _ _ hn') (inRange_self_pos hpos) (hgone' r hL hn).2⟩
            exact hfr2.1
          rw [hregS r hq1, hn'] at e; cases e
        · obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp hn
          by_cases hq0 : q.2.2 r ≠ none
          · obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hq0
            have hpos : 0 < m := Nat.pos_of_ne_zero fun h ↦ hrel.nozero hZ r (by rw [← h]; exact hp.rreal r m hm)
            have hfk := hinpl r m hL hm hpos
            refine hp.rx r fun e ↦ ?_
            rw [hregS r hfk.1, hm] at e; cases e
          obtain ⟨hpos, hb, hnot⟩ := hrm.new0 hL hn' (by simpa using hq0)
          have h0 := (hb r (inRange_self_pos hpos)).1
          have hlv : σr.live r = none := by
            cases hl : σr.live r with
            | none => rfl
            | some m =>
              exfalso
              have := hnot r m hl
              cases m with
              | zero => exact hrel.nozero hZ r hl
              | succ m => exact this (inRange_self_pos (Nat.succ_pos m))
          refine ⟨?_, hmapX r (by rw [G]; exact h0)⟩
          rcases hrel.live r with e | ⟨j, a, ha', hne⟩
          · rw [← e, hlv]
          · obtain ⟨_, _, hpa⟩ := hrel.pend j a ha'
            exact (hpa.rx r hne).1
  have hnkq : ∀ p, heldR F m0 q p → (σr'.mem[p]?).isSome → heldR F m0 q' p := fun p h hs' ↦ by
    rcases h with h | h
    · exact .inl h
    · refine .inr ⟨h.1, ?_⟩
      show (mv'.get? p).isSome
      rw [hmv p (.inl h.2), G]; exact hs'
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha' ↦ ?_, fun p hno hne ↦ ?_, fun r ↦ ?_, fun p ↦ ?_,
    hrel.dirty, hrel.ro, hrel.roOwn, fun j a ha' ↦ ?_, fun p k' hn ↦ ?_, fun _ r hr ↦ ?_, fun j a p k' ha' hf' ↦ ?_,
    fun r h1 h2 ↦ ?_, fun j a ha' p hp' ↦ ?_, fun j a ha' ↦ ?_, fun j a ha' p he ↦ ?_⟩
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [hrel.bound _ hj] at hk; cases hk
    rw [upd_ne _ _ hjk]; exact hrel.bound j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self, hrel.busy, hk]; rfl
    · rw [upd_ne _ _ hjk]; exact hrel.busy j
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hj; cases hj
    rw [upd_ne _ _ hjk] at hj
    rw [hthr' j hjk]; exact hrel.thr j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha'; cases ha'; exact ⟨ta, t', hpk⟩
    · rw [upd_ne _ _ hjk] at ha'
      obtain ⟨ta', tr'', hp'⟩ := hrel.pend j a ha'
      have hvw' := hrel.view hTD hd ha' hp'
      refine ⟨ta', tr'', { hp' with
        htr := by rw [hthr' j hjk]; exact hp'.htr
        priv := fun p hpd ↦ ⟨?_, (hp'.priv p hpd).2.1, ?_⟩
        fresh := fun p hf ↦ ⟨?_, (hp'.fresh p hf).2.1, ?_⟩
        rreal := fun r n hr ↦ ?_ }⟩
      · obtain ⟨e, _⟩ := hother j a hjk ha' p (.inl hpd)
        rw [G, e, ← G]; exact (hp'.priv p hpd).1
      · obtain ⟨e, hs⟩ := hother j a hjk ha' p (.inl hpd)
        rw [hg3 p hs (by rw [e]; exact hs)]; exact (hp'.priv p hpd).2.2
      · obtain ⟨e, _⟩ := hother j a hjk ha' p (.inr hf)
        rw [G, e, ← G]; exact (hp'.fresh p hf).1
      · obtain ⟨e, hs⟩ := hother j a hjk ha' p (.inr hf)
        rw [hg3 p hs (by rw [e]; exact hs)]; exact (hp'.fresh p hf).2.2
      · have hl := hp'.rreal r n hr
        refine Classical.byContradiction fun hne ↦ ?_
        have hm : (a.2.1.data.dmem.get? r).isSome := hp'.rdom r (by rw [hr]; simp)
        rcases hchg r (fun e ↦ hne (by rw [e]; exact hl)) with h0 | ⟨rfl, hfk⟩
        · have := (hvw' r hm).1; rw [G, h0] at this
          rw [← this] at hm; cases hm
        · exact hrel.run_not_own hTD hd ha' hp' hjk hm (hp.fresh _ hfk).2.2
  · have hnk : ¬ heldR F m0 q' p := hno k q' (upd_self _ _ _)
    have hnj : ∀ j a, j ≠ k → pf j = some a → ¬ heldR F m0 a p := fun j a hjk ha h ↦
      hno j a (by rw [upd_ne _ _ hjk]; exact ha) h
    by_cases hc : σr'.mem[p]? = σr.mem[p]?
    · rw [G, hc, ← G]
      refine hrel.out p (fun j a ha h ↦ ?_) fun j a ha he ↦ ?_
      · by_cases hjk : j = k
        · rw [hjk, hk] at ha; cases ha
          rcases h with h | h
          · exact hnk (.inl h)
          · exact hnk (hnkq p (.inr h) (by rw [hc]; exact hσV p h.2))
        · exact hnj j a hjk ha h
      · by_cases hjk : j = k
        · rw [hjk, hk] at ha; cases ha; exact hne k q' (upd_self _ _ _) he
        · exact hne j a (by rw [upd_ne _ _ hjk]; exact ha) he
    · cases hs : σr.mem[p]? with
      | none =>
        exfalso
        rw [hs] at hc
        have hs' : (σr'.mem[p]?).isSome := by cases h' : σr'.mem[p]? with
          | none => exact absurd h' hc
          | some _ => rfl
        refine hnk (.inr ⟨?_, ?_⟩)
        · cases hq1 : q.1.dmem.get? p with
          | none => rfl
          | some v =>
            have := hσV p (hp.dom p (by rw [hq1]; rfl)); rw [hs] at this; cases this
        · show (mv'.get? p).isSome
          rw [hmv p (.inr hs), G]; exact hs'
      | some v =>
        have hs1 : (σr.mem[p]?).isSome := by rw [hs]; rfl
        by_cases hs' : (σr'.mem[p]?).isSome
        · have hh : heldR F m0 q p := Classical.byContradiction fun hn ↦ hc (hkeep p hn hs1)
          exact absurd (hnkq p hh hs') hnk
        · have hn' : σr'.mem[p]? = none := by simpa using hs'
          have hf := hunm p hs1 hn'
          rw [G σr'.mem p, hn', (hp.fresh p hf).2.1]
  · by_cases hc : σr'.live r = σr.live r
    · rw [hc]
      rcases hrel.live r with e | ⟨j, a, ha', hne⟩
      · exact .inl e
      · by_cases hjk : j = k
        · rw [hjk, hk] at ha'; cases ha'
          have hL : L' r = q.2.2 r := Classical.byContradiction fun hL ↦ (hrm.mirror r hL).2 hc
          refine .inr ⟨k, q', upd_self _ _ _, fun e ↦ hne ?_⟩
          rw [← hL]; exact e
        · exact .inr ⟨j, a, by rw [upd_ne _ _ hjk]; exact ha', hne⟩
    · have hL := hrm.chg r hc
      by_cases hs : L' r = regStart F m0 R0 q.1 r
      · left
        rw [← hrm.real r hc, hs]
        by_cases hn : L' r = none
        · obtain ⟨n, hn'⟩ := hrm.gone r hL hn
          rw [← hs, hn]
          exact ((hp.rx r (by rw [← hs, hn, hn']; simp)).1).symm
        · exfalso
          obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp hn
          have hst' : regStart F m0 R0 q.1 r ≠ none := by rw [← hs]; exact hn
          have hq1 : (q.1.dmem.get? r).isSome := by
            refine Classical.byContradiction fun h ↦ hst' (hregS r (by simpa using h))
          by_cases hq0 : q.2.2 r = none
          · obtain ⟨hpos, hb, _⟩ := hrm.new0 hL hn' hq0
            have h0 := (hb r (inRange_self_pos hpos)).1
            have := hσV r (hp.dom r hq1); rw [h0] at this; cases this
          · obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hq0
            have hpos : 0 < m := Nat.pos_of_ne_zero fun h ↦ hrel.nozero hZ r (by rw [← h]; exact hp.rreal r m hm)
            rw [(hinpl r m hL hm hpos).1] at hq1; cases hq1
      · exact .inr ⟨k, q', upd_self _ _ _, hs⟩
  · rcases hgcase p with e | ⟨h1, -, e⟩ | ⟨h1, h2, e⟩
    · rcases hrel.own p with e' | ⟨h1, h2, h3 | ⟨j, a, ha', hj⟩⟩
      · exact .inl (e.trans e')
      · exact .inr ⟨h1, h2, .inl (e.trans h3)⟩
      · refine .inr ⟨h1, h2, .inr ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact ⟨j, q', upd_self _ _ _, e.trans hj⟩
        · exact ⟨j, a, by rw [upd_ne _ _ hjk]; exact ha', e.trans hj⟩
    · have hx := hmapX p (by rw [G]; exact h1)
      refine .inr ⟨hx, fun k' ↦ ?_, .inr ⟨k, q', upd_self _ _ _, e⟩⟩
      rcases hrel.own p with e' | ⟨_, h2, _⟩
      · rw [← e']; exact hrel.ufree p k' (by rw [G]; exact h1)
      · exact h2 k'
    · have hf := hunm p h1 h2
      exact .inr ⟨(hp.fresh p hf).2.1, fun k' ↦ hrel.fown k q p k' hk hf, .inl e⟩
  · by_cases hjk : j = k
    · subst hjk; exact hrel.clean j q hk
    · rw [upd_ne _ _ hjk] at ha'; exact hrel.clean j a ha'
  · rw [G] at hn
    cases hs : σr.mem[p]? with
    | none => rw [hg4 p hs hn]; exact hrel.ufree p k' (by rw [G]; exact hs)
    | some v => rw [hg2 p (by rw [hs]; rfl) hn]; simp
  · by_cases hc : σr'.live r = σr.live r
    · rw [hc] at hr; exact hrel.nozero hZ r hr
    · have e := hrm.real r hc
      rw [hr] at e
      exact absurd (hrm.new r 0 (hrm.chg r hc) e).1 (by omega)
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha'; cases ha'
      by_cases hv : V p
      · exact hrel.fown j q p k' hk ⟨hf'.1, hv⟩
      · have hc := (hheldk p (.inr hf')).2
        have h1 : σr.mem[p]? = none := hc.resolve_left hv
        rcases hrel.own p with e' | ⟨_, h2, _⟩
        · rw [← e']; exact hrel.ufree p k' (by rw [G]; exact h1)
        · exact h2 k'
    · rw [upd_ne _ _ hjk] at ha'; exact hrel.fown j a p k' ha' hf'
  · obtain ⟨hx, hl⟩ := hrel.entry r h1 h2
    refine ⟨hx, Classical.byContradiction fun hne ↦ ?_⟩
    rcases hchg r (fun e ↦ hne (by rw [e]; exact hl)) with h0 | ⟨rfl, hfk⟩
    · have := hrel.mapped hx; rw [G, h0] at this; cases this
    · rw [(hp.fresh _ hfk).2.1] at hx; cases hx
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha'; cases ha'; exact hrel.vmem j q hk p hp'
    · rw [upd_ne _ _ hjk] at ha'; exact hrel.vmem j a ha' p hp'

  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha'; cases ha'
      exact (callR_fs hcall).trans (hrel.vfs j q hk)
    · rw [upd_ne _ _ hjk] at ha'; exact hrel.vfs j a ha'
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha'; cases ha'
      obtain ⟨e1, e2, e3, e4, e5⟩ := hrel.errB j q hk p he
      have hs1 : (σr.mem[p]?).isSome := by rw [← G]; exact e2
      have hs2 : (σr'.mem[p]?).isSome := by rw [hkeep p (hrel.err_not_held hk hk he) hs1]; exact hs1
      refine ⟨by rw [hg3 p hs1 hs2]; exact e1, by rw [G]; exact hs2, e3, e4, ?_⟩
      show mv'.get? p = none
      refine hmvn p fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_
      · change (q.2.1.data.dmem.get? p).isSome at h; rw [e5] at h; cases h
      · rw [h] at hs1; cases hs1
    · rw [upd_ne _ _ hjk] at ha'
      obtain ⟨e1, e2, e3, e4, e5⟩ := hrel.errB j a ha' p he
      have hs1 : (σr.mem[p]?).isSome := by rw [← G]; exact e2
      have hs2 : (σr'.mem[p]?).isSome := by rw [hkeep p (hrel.err_not_held ha' hk he) hs1]; exact hs1
      exact ⟨by rw [hg3 p hs1 hs2]; exact e1, by rw [G]; exact hs2, e3, e4, e5⟩
end

end

end X86.Conc
