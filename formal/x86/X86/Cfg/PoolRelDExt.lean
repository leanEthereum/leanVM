module

public import X86.Cfg.PoolRelWkFutex

/-!
# The dispatcher's external calls: the kit

* `DBase.keepS`: the dispatcher's frame carries over a new local state agreeing on the saved slots, the return
  address and `IN_TASK` (a call writes the window below them).
* `d_ret`: the dispatcher after its call returned: at the return address, `DBase` at depth 0, callee-saved kept.
* `RelP.dcall`: the relation after the dispatcher's call writing only its bytes (`dW`), its control point `d'`
  (no task, outside `publish`) and budget moved.
* `d_callRel`: both, the run continued by the caller's segment from the return address.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **The dispatcher's frame carries over** a new local state with RSP `o'` below the frame, `%fs` and DF kept,
agreeing on the 48 bytes below the entry's RSP, its return address and `IN_TASK`. -/
theorem DBase.keepS {c : Ctx} {o o' : Nat} {v : UInt8} {s s' : MachineState} (hB : DBase c o v s)
    (hrsp : rq s' .rsp = dFrame c - BitVec.ofNat 64 o') (hfs : s'.data.regs.fsBase = s.data.regs.fsBase)
    (hdf : s'.data.df = s.data.df)
    (hd : ∀ p, ((∃ o j, o ≤ 48 ∧ j < 8 ∧ p = rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      p = inTaskOf c.m0.regs.fsBase.toBitVec) → s'.data.dmem.get? p = s.data.dmem.get? p) : DBase c o' v s' := by
  have hld : ∀ o', o' ≤ 48 → Mem.loadInt s'.data.dmem (rspOf c.m0 - BitVec.ofNat 64 o') 8 =
      Mem.loadInt s.data.dmem (rspOf c.m0 - BitVec.ofNat 64 o') 8 := fun o' ho' ↦
    loadInt_congr' fun j hj ↦ hd _ (.inl ⟨o', j, ho', hj, rfl⟩)
  refine ⟨hrsp, fun k hk ↦ ?_, ?_, hfs.trans hB.fs, by rw [hdf]; exact hB.df, ?_⟩
  · unfold mq
    rw [hld _ (by omega)]
    exact hB.saved k hk
  · unfold mq
    have := hld 0 (by omega)
    rw [BitVec.sub_zero] at this
    rw [this]
    exact hB.ret
  · unfold inTaskIs
    have hfs' : s'.data.regs.fsBase = c.m0.regs.fsBase := hfs.trans hB.fs
    have := hB.inTask
    unfold inTaskIs at this
    rw [hB.fs] at this
    rw [hfs', hd _ (.inr rfl)]
    exact this

theorem dW_dRegion {c : Ctx} {p : BitVec 64} (h : dW c p) : dRegion c p := by
  rcases h with h | h | h
  · exact .inl (h.mono (Nat.le_add_right _ _))
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- A byte below the entry's RSP within the window, or at the return address, is the dispatcher's. -/
theorem RelP.dslot {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {o j : Nat} (ho : o ≤ c.D) (hj : j < 8) :
    x.1.2.own (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) = .thread c.i0 :=
  h.ghost.disp _ (.inl (inWin ho hj))

/-- The dispatcher's slots a call keeps: the 48 bytes below the entry's RSP (the saved registers, with the return
address at offset 0) and the spawn loop's two saved words (120 and 128 below). -/
def dSlot (o : Nat) : Prop := o ≤ 48 ∨ o = 120 ∨ o = 128

/-- **What a call keeps for the dispatcher's next site**: the callee-saved registers and the spawn loop's words. -/
def dKeep (c : Ctx) (s0 s : MachineState) : Prop :=
  (∀ r, calleeSaved r = true → rq s r = rq s0 r) ∧ ∀ o j, (o = 120 ∨ o = 128) → j < 8 →
    s.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      s0.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j)

omit [Host] in
theorem dFrame_add (c : Ctx) (k : Nat) (hk : k ≤ 136) :
    dFrame c + BitVec.ofNat 64 k = rspOf c.m0 - BitVec.ofNat 64 (136 - k) := by
  unfold dFrame
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The spawn loop's registers and words carry over. -/
theorem dSpawn_keep {c : Ctx} {k : Nat} {s0 s : MachineState} (hk : dKeep c s0 s) (h : dSpawn c k s0) :
    dSpawn c k s := by
  obtain ⟨hr, hm⟩ := hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hw : ∀ o, (o = 120 ∨ o = 128) → mq s (rspOf c.m0 - BitVec.ofNat 64 o) =
      mq s0 (rspOf c.m0 - BitVec.ofNat 64 o) := fun o ho ↦ loadInt_congr' fun j hj ↦ hm o j ho hj
  refine ⟨(hr .rbx rfl).trans h1, (hr .r12 rfl).trans h2, (hr .r13 rfl).trans h3, ?_, ?_,
    (hr .r14 rfl).trans h6, (hr .r15 rfl).trans h7⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, dFrame_add c 8 (by decide), hw _ (.inr rfl),
      ← dFrame_add c 8 (by decide)]
    exact h4
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, dFrame_add c 16 (by decide), hw _ (.inl rfl),
      ← dFrame_add c 16 (by decide)]
    exact h5

omit [Host] in
/-- The job's registers carry over. -/
theorem dJob_keep {c : Ctx} {four : Bool} {s0 s : MachineState} (hk : dKeep c s0 s) (h : dJob c four s0) :
    dJob c four s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(hk.1 .rbx rfl).trans h1, (hk.1 .r13 rfl).trans h2, (hk.1 .r14 rfl).trans h3, (hk.1 .r15 rfl).trans h4⟩

/-- **The dispatcher after its call returned** (RSP 144 below the entry's at the call): at the return address, its
frame at depth 0, its callee-saved registers kept, when the call wrote none of the saved slots, the return address
and `IN_TASK`. -/
theorem d_ret {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (h : RelP c x ps a f) {t t0 t' : Thread}
    (hB : DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t)) {σ' : CState} {g' : Ghost} {st : Status} (hcpu : t0.cpu = t.cpu)
    (hr : RetThread x.1.1 t0 t' st) (hown : g'.own = x.1.2.own)
    (hm : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) :
    (locOf σ' g' c.i0 t').pc = retOf (locOf x.1.1 x.1.2 c.i0 t).data ∧ DBase c 0 1 (locOf σ' g' c.i0 t') ∧
      dKeep c (locOf x.1.1 x.1.2 c.i0 t) (locOf σ' g' c.i0 t') := by
  obtain ⟨hpc, hfs, -, hrsp, hsv, hdf, -⟩ := ret_cpu hcpu hr
  have hrsp0 : rspOf t.cpu = dFrame c - BitVec.ofNat 64 8 := hB.rsp
  have hfs0 : t.fs = c.m0.regs.fsBase.toBitVec := by
    have := hB.fs
    unfold Thread.fs
    exact congrArg _ this
  have hscr := fun p hp ↦ d_scr he hc (t := t) hrsp0 hfs0 (p := p) hp
  have hD := hc.D
  have hkeep : ∀ o j, dSlot o → j < 8 →
      (locOf σ' g' c.i0 t').data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        (locOf x.1.1 x.1.2 c.i0 t).data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro o j ho hj
    have hown' := h.dslot (o := o) (by unfold dSlot at ho; omega) hj
    refine locOf_get_eq hown' (by rw [hown]; exact hown') ?_
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
    exact Classical.byContradiction fun hne ↦ (hm _ hne).2 o j ho hj rfl
  refine ⟨hpc.trans (retOf_loc fun k hk ↦ h.ghost.disp _ (dW_dRegion (hscr _ (.inl (slot_in hk))).1)), ?_,
    hsv, fun o j ho hj ↦ hkeep o j (.inr ho) hj⟩
  refine DBase.keepS hB ?_ (by
    show t'.cpu.regs.fsBase = t.cpu.regs.fsBase
    have := hfs
    unfold Thread.fs at this
    exact UInt64.toBitVec_inj.mp this) hdf fun p hp ↦ ?_
  · show rspOf t'.cpu = _
    rw [hrsp, hrsp0]
    exact sub_add8 _ 0
  · rcases hp with ⟨o, j, ho, hj, rfl⟩ | rfl
    · exact hkeep o j (.inl ho) hj
    · have ho : x.1.2.own (inTaskOf c.m0.regs.fsBase.toBitVec) = .thread c.i0 := h.ghost.disp _ (.inr (.inl rfl))
      refine locOf_get_eq ho (by rw [hown]; exact ho) ?_
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      exact Classical.byContradiction fun hne ↦ (hm _ hne).1 rfl

/-- **The dispatcher's call that writes only its bytes keeps the relation**: its control point `d'` (no task,
outside `publish`, as far past it as before), its position `q'`, the budget `bud`, its new run given. -/
theorem RelP.dcall {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t t' : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hbj : x.2 c.i0 = false) {d' : DPh} {q' : Nat} (hpost : d'.post = ps.d.post) (hlock : d'.locked = ps.d.locked)
    (hnp : ps.d ≠ .publish)
    (hnp' : d' ≠ .publish) (hdtk : ps.d.task? = Option.none) (htk : d'.task? = Option.none)
    (hclB : ∀ b, d' = .claim b → b ≤ 4096)
    (hctr : d'.post = true → ps.counter + 4096 * claimers { ps with d := d' } ≤ c.F.n + 4096 * c.T)
    {bud : Nat} (hbud : bud + t.spur = ps.budget + t'.spur) {σ' : CState}
    (hthr : σ'.threads = setThread x.1.1.threads c.i0 t') (hlive : σ'.live = x.1.1.live)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → dW c p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome) (hst' : t'.status = dStatus d')
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf σ' (moveG x.1.2 c.i0 (fun _ ↦ False) .shared) c.i0 t', dGoal c d' q', dW c, fun _ ↦ True⟩) :
    ∃ f', RelP c ((σ', moveG x.1.2 c.i0 (fun _ ↦ False) .shared), x.2) { ps with d := d', budget := bud }
      { a with qd := q' } f' := by
  have hmine : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread c.i0 := fun p hp ↦
    h.ghost.disp p (dW_dRegion (hmem p hp))
  have hw := words_own h.ghost.pool h.ghost.num h.words hmine (σ' := σ')
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hnq' : ∀ q, ¬ (d' = .publish ∧ q < q') := fun q e ↦ hnp' e.1
  have hj : ∀ q, ps.jobCur = true ∨ (d' = .publish ∧ q < q') → ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl e; exact absurd e.1 hnp'
  have hc0 := hw.counter
  have hr0 := hw.running
  simp only [hnq, ite_false] at hc0 hr0
  have hpend : Pool.pend { ps with d := d', budget := bud } = Pool.pend ps := by
    unfold Pool.pend
    simp only [htk, hdtk]
  have hhd := h.hold
  have hown := moveG_none_own x.1.2 c.i0 .shared
  refine ⟨_, h.siteS (ps' := { ps with d := d', budget := bud }) (a' := { a with qd := q' }) (t' := t') hc hinv ht
    hbj (.inl ⟨rfl, rfl⟩) hthr hlive (fun p hp ↦ .inr ⟨hmine p hp, hmem p hp⟩) hdom (fun p _ _ ↦ by rw [hown])
    rfl rfl rfl rfl hbud (fun hne ↦ absurd rfl hne) (fun k d w' _ _ hw' ↦ ⟨w', hw', rfl, rfl, rfl⟩)
    { hw with
      counter := by simp only [hnq', ite_false]; exact hc0
      running := by simp only [hnq', ite_false]; exact hr0
      fn := fun e ↦ hw.fn (hj _ e), data := fun e ↦ hw.data (hj _ e), n := fun e ↦ hw.n (hj _ e)
      thr := fun e ↦ hw.thr (hj _ e) }
    (ghost_clean h.ghost hdom hpost hlock rfl rfl fun j _ hj' ↦ absurd (h.ghost.dirty j hj').2.1 hnp)
    { sub := fun j r hr ↦ by rw [hpend]; exact hhd.sub j r hr
      pre := fun hp ↦ hhd.pre (hpost ▸ hp)
      wk := hhd.wk, task := hhd.task
      dtask := fun s e hs ↦ by
        have hs' : d' = .task s e := hs
        rw [hs'] at htk
        cases htk
      other := hhd.other } ?_ h.ctrLt hctr (r' := ⟨_, dGoal c d' q', dW c, fun _ ↦ True⟩) rfl trivial hev
    (fun _ ↦ ⟨hst', rfl, rfl, rfl⟩) (fun k d _ hd hdj _ ↦ absurd hdj (h.wk_ne (List.mem_of_getElem? hd))) h.wOwnD⟩
  intro b hb
  rcases hb with hb | hb
  · exact hclB b hb
  · exact h.claimB b (.inr hb)

/-- **The dispatcher's call returned, the relation**: its frame after the return, what the call kept, its run
continued by `hseg` from the return address to `d'`'s site. -/
theorem d_callRel {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t t0 t' : Thread}
    (ht : x.1.1.threads c.i0 = some t) (hbj : x.2 c.i0 = false) (hB : DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t))
    (hcpu : t0.cpu = t.cpu) {d' : DPh} {q' : Nat} (hpost : d'.post = ps.d.post) (hlock : d'.locked = ps.d.locked)
    (hnp : ps.d ≠ .publish)
    (hnp' : d' ≠ .publish) (hdtk : ps.d.task? = Option.none) (htk : d'.task? = Option.none)
    (hclB : ∀ b, d' = .claim b → b ≤ 4096)
    (hctr : d'.post = true → ps.counter + 4096 * claimers { ps with d := d' } ≤ c.F.n + 4096 * c.T)
    {bud : Nat} (hbud : bud + t.spur = ps.budget + t'.spur) {σ' : CState} {st : Status}
    (hr : RetThread x.1.1 t0 t' st) (hst' : t'.status = dStatus d')
    (hthr : σ'.threads = setThread x.1.1.threads c.i0 t') (hlive : σ'.live = x.1.1.live)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hseg : ∀ s, s = locOf σ' (moveG x.1.2 c.i0 (fun _ ↦ False) .shared) c.i0 t' → dMap c s →
      s.pc = retOf (locOf x.1.1 x.1.2 c.i0 t).data → DBase c 0 1 s →
      dKeep c (locOf x.1.1 x.1.2 c.i0 t) s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c d' q', dW c, fun _ ↦ True⟩) :
    ∃ f', RelP c ((σ', moveG x.1.2 c.i0 (fun _ ↦ False) .shared), x.2) { ps with d := d', budget := bud }
      { a with qd := q' } f' := by
  obtain ⟨hpc, hB', hk⟩ := d_ret he hc h hB hcpu hr (moveG_none_own x.1.2 c.i0 .shared) fun p hp ↦ (hmem p hp).2
  exact h.dcall hc hinv ht hbj hpost hlock hnp hnp' hdtk htk hclB hctr hbud hthr hlive (fun p hp ↦ (hmem p hp).1) hdom
      hst'
    (hseg _ rfl (h.dMapD hc (fun p _ ↦ hdom p) (fun p _ ho ↦ by rw [moveG_none_own]; exact ho) _) hpc hB' hk)

/-- **The dispatcher's call scratch** meets none of its kept bytes. -/
theorem d_scrK {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {t : Thread}
    (hrsp : rspOf t.cpu = dFrame c - BitVec.ofNat 64 8) (hfs : t.fs = c.m0.regs.fsBase.toBitVec) {p : BitVec 64}
    (hp : rScratch c.errno c.ostack t p) :
    dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := by
  have hp' : InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p := by
    rcases hp with hp | hp
    · exact .inl (scr_win hp)
    · exact .inr hp
  obtain ⟨h1, h2, h3⟩ := d_scr he hc hrsp hfs hp'
  exact ⟨h1, h2, fun o j ho hj ↦ h3 o j (by unfold dSlot at ho; omega) hj⟩

/-- **The dispatcher's call returned, relation and measure**: `d_callRel` and its frame, then the protocol's
action `hact` (`hS`: or a stuttering site, the protocol state kept, fewer stuttering sites left). -/
theorem d_callI {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t t0 t' : Thread}
    (ht : x.1.1.threads c.i0 = some t) (hbj : x.2 c.i0 = false) (hB : DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t))
    (hcpu : t0.cpu = t.cpu) {d' : DPh} {q' : Nat} (hpost : d'.post = ps.d.post) (hlock : d'.locked = ps.d.locked)
    (hnp : ps.d ≠ .publish)
    (hnp' : d' ≠ .publish) (hdtk : ps.d.task? = Option.none) (htk : d'.task? = Option.none)
    (hclB : ∀ b, d' = .claim b → b ≤ 4096)
    (hctr : d'.post = true → ps.counter + 4096 * claimers { ps with d := d' } ≤ c.F.n + 4096 * c.T)
    {bud : Nat} (hbud : bud + t.spur = ps.budget + t'.spur) {σ' : CState} {st : Status}
    (hr : RetThread x.1.1 t0 t' st) (hst' : t'.status = dStatus d')
    (hthr : σ'.threads = setThread x.1.1.threads c.i0 t') (hlive : σ'.live = x.1.1.live)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    (hseg : ∀ s, s = locOf σ' (moveG x.1.2 c.i0 (fun _ ↦ False) .shared) c.i0 t' → dMap c s →
      s.pc = retOf (locOf x.1.1 x.1.2 c.i0 t).data → DBase c 0 1 s →
      dKeep c (locOf x.1.1 x.1.2 c.i0 t) s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c d' q', dW c, fun _ ↦ True⟩) {m2 : Nat}
    (hmeas : Act c.F.n c.T ps .disp { ps with d := d', budget := bud } ∨
      ({ ps with d := d', budget := bud } = ps ∧ stut c ps { a with qd := q' } x.2 < m2)) :
    PoolStepA c.F c.m0 U x.2 x.1 (σ', moveG x.1.2 c.i0 (fun _ ↦ False) .shared) ∧
      ∃ m' f', I c ((σ', moveG x.1.2 c.i0 (fun _ ↦ False) .shared), x.2) m' f' ∧
        ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨f', h'⟩ := d_callRel he hc hinv h ht hbj hB hcpu hpost hlock hnp hnp' hdtk htk hclB hctr hbud hr hst' hthr
      hlive
    hmem hdom hseg
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hmem p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp)).1) (h.roB hinv h'.ghost fun hl ↦
        hlock.trans hl) hlive
    h'.ghost.free,
    ?_⟩
  rcases hmeas with hact | ⟨he', hs⟩
  · exact I_act hinv hact h'
  · rw [he'] at h'
    exact I_stut hinv h' hs

end

end X86.Conc.Rel
