module

public import X86.Pilot.T0Rel

/-!
# A dispatch call of thread 0's view, lifted (gap G5)

At a call of `dispatch` in thread 0's view (`Rel0`), the view host's one-family contract `T0Lift.singleC D F X` is met
by the disciplined machine: `ext_singleR` lifts the call to a run that reaches a state related to an outcome of the
call, or Abort, from `DispatchSpecMTL` (`DispatchSpecMT` whose return also keeps the live blocks).

What it takes of the family and the call:

* `Reads F K`, per family: `F`'s inputs, outputs and results read only the entry's registers and the bytes `K m`
  (the closure). For `Folded::transpose`'s family: `reads_famB`.
* `CallOk e D F K m`, per call site, from the contract's `X` at the view `m`: the tasks' contracts with their stores
  named, the task's entry, the task count, the task's stack within a worker's, an empty dispatch's outputs apart from
  its inputs, the return address outside the pool's code, and the closure, the footprint and the window data memory
  off the registry.

The transport between the view and the machine: `taskIn_congr`, `pre_move`, `tasksWS_move` (a family reading the
same at two entries that agree on its footprint has the same tasks), `post_frame` (`DispatchKit.Post` survives adding
bytes, here the registry's, that the dispatch does not change).
-/

namespace X86.Pilot.T0Bridge

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Lift
  X86.Pilot.T0Rel

@[expose] public section

/-! ## A family at two entries -/

/-- **`F` reads only the bytes `K m`** of an entry state `m`, and its registers. -/
def Reads (F : Family) (K : MachineData → BitVec 64 → Prop) : Prop :=
  ∀ (c : MachineData) (d d' : DataMem), (∀ p, K { c with dmem := d } p → d'.get? p = d.get? p) →
    SameFam F { c with dmem := d } { c with dmem := d' }

theorem sameFam_symm {F : Family} {m m' : MachineData} (h : SameFam F m m') : SameFam F m' m :=
  ⟨h.ro.symm, h.out.symm, h.post.symm⟩

theorem sameFam_trans {F : Family} {m m' m'' : MachineData} (h : SameFam F m m')
    (h' : SameFam F m' m'') : SameFam F m m'' :=
  ⟨h'.ro.trans h.ro, h'.out.trans h.out, h'.post.trans h.post⟩

section
variable {F : Family} {c : MachineData} {d d' : DataMem}

theorem taskW_congr (hF : SameFam F { c with dmem := d } { c with dmem := d' }) {s e : Nat} :
    TaskW F { c with dmem := d' } s e = TaskW F { c with dmem := d } s e := by
  funext m1 p
  unfold TaskW
  rw [hF.out]

theorem taskOut_congr (hF : SameFam F { c with dmem := d } { c with dmem := d' }) {s e : Nat} :
    TaskOut F { c with dmem := d' } s e = TaskOut F { c with dmem := d } s e := by
  funext m1 m1'
  unfold TaskOut
  rw [hF.post, taskW_congr hF]

/-- **A range's entry is the same** at two entries agreeing on its footprint, the family reading the same. -/
theorem taskIn_congr (hF : SameFam F { c with dmem := d } { c with dmem := d' }) {s e : Nat}
    (hb : ∀ p, F.ro { c with dmem := d } p ∨ F.out { c with dmem := d } s e p → d'.get? p = d.get? p) :
    TaskIn F { c with dmem := d' } s e = TaskIn F { c with dmem := d } s e := by
  funext m1
  apply propext
  constructor
  · intro h
    refine ⟨h.data, h.start, h.stop, h.stack, h.align, h.df, fun p hp ↦ ?_, fun p hw hp ↦ ?_⟩
    · exact (h.shared p (by rw [hF.ro, hF.out]; exact hp)).trans (hb p hp)
    · exact h.apart p hw (by rw [hF.ro, hF.out]; exact hp)
  · intro h
    refine ⟨h.data, h.start, h.stop, h.stack, h.align, h.df, fun p hp ↦ ?_, fun p hw hp ↦ ?_⟩
    · rw [hF.ro, hF.out] at hp
      exact (h.shared p hp).trans (hb p hp).symm
    · rw [hF.ro, hF.out] at hp
      exact h.apart p hw hp

theorem mapped_win {S : Nat} {m : MachineData} (h : StackOk m S) {d'' : DataMem}
    (hw : ∀ p, InRange (stackWin S m) (S + 8) p → d''.get? p = m.dmem.get? p) : Mapped d'' (stackWin S m) (S + 8) :=
  fun i hi ↦ by
    have := h.1
    have := h.2.1
    rw [hw _ (X86.Conc.inRange_ofNat' hi (by omega))]
    exact h.2.2 i hi

variable [XHostV]

theorem sub_bytes {D : Nat} (hP : DispatchKit.Pre D F { c with dmem := d })
    (hfp : ∀ p, F.ro { c with dmem := d } p ∨ F.out { c with dmem := d } 0 (nOf { c with dmem := d }) p →
      d'.get? p = d.get? p) {s e : Nat} (hs : s < e) (he : e ≤ nOf { c with dmem := d }) :
    ∀ p, F.ro { c with dmem := d } p ∨ F.out { c with dmem := d } s e p → d'.get? p = d.get? p :=
  fun p hp ↦ hfp p (hp.imp_right fun ho ↦ (hP.sub s e p hs he ho).1)

/-- **`Pre` at another entry** agreeing on the footprint and the window, the family reading the same. -/
theorem pre_move {D : Nat} (hP : DispatchKit.Pre D F { c with dmem := d })
    (hF : SameFam F { c with dmem := d } { c with dmem := d' })
    (hfp : ∀ p, F.ro { c with dmem := d } p ∨ F.out { c with dmem := d } 0 (nOf { c with dmem := d }) p →
      d'.get? p = d.get? p)
    (hw : ∀ p, InRange (stackWin (D + F.S) { c with dmem := d }) (D + F.S + 8) p → d'.get? p = d.get? p) :
    DispatchKit.Pre D F { c with dmem := d' } where
  stack := ⟨hP.stack.1, hP.stack.2.1, mapped_win hP.stack hw⟩
  align := hP.align
  df := hP.df
  apart p hp := by rw [hF.ro, hF.out]; exact hP.apart p hp
  sub s e p hs he ho := by
    rw [hF.out] at ho ⊢
    rw [hF.ro]
    exact hP.sub s e p hs he ho
  disj s1 e1 s2 e2 p h1 h2 h3 h4 ho := by
    rw [hF.out] at ho ⊢
    exact hP.disj s1 e1 s2 e2 p h1 h2 h3 h4 ho
  tasks s e hs he := by
    rw [taskIn_congr hF (sub_bytes hP hfp hs he), taskOut_congr hF]
    exact hP.tasks s e hs he

/-- **`TasksWS` at another entry** agreeing on the footprint, the family reading the same. -/
theorem tasksWS_move {D : Nat} (hP : DispatchKit.Pre D F { c with dmem := d })
    (hT : MTLiftS.TasksWS F { c with dmem := d })
    (hF : SameFam F { c with dmem := d } { c with dmem := d' })
    (hfp : ∀ p, F.ro { c with dmem := d } p ∨ F.out { c with dmem := d } 0 (nOf { c with dmem := d }) p →
      d'.get? p = d.get? p) : MTLiftS.TasksWS F { c with dmem := d' } := by
  intro s e hs he
  rw [taskIn_congr hF (sub_bytes hP hfp hs he), taskOut_congr hF, taskW_congr hF]
  exact hT s e hs he

end

/-- **`DispatchKit.Post` with bytes added** that the dispatch does not change: from `A` to `A'`, the entries `B`,
`B'` with `A`'s and `A'`'s registers whose memories are `A`'s and `A'`'s on `Q` (holding the footprint) and agree off
`Q`. -/
theorem post_frame {D : Nat} {F : Family} {c c' : MachineData} {dA dA' dB dB' : DataMem} {Q : BitVec 64 → Prop}
    (h : DispatchKit.Post D F { c with dmem := dA } { c' with dmem := dA' })
    (hF : SameFam F { c with dmem := dA } { c with dmem := dB })
    (hsub : ∀ s e p, s < e → e ≤ nOf { c with dmem := dA } → F.out { c with dmem := dA } s e p →
      F.out { c with dmem := dA } 0 (nOf { c with dmem := dA }) p)
    (hfp : ∀ p, F.ro { c with dmem := dA } p ∨ F.out { c with dmem := dA } 0 (nOf { c with dmem := dA }) p → Q p)
    (hq : ∀ p, Q p → dB.get? p = dA.get? p ∧ dB'.get? p = dA'.get? p) (hnq : ∀ p, ¬ Q p → dB'.get? p = dB.get? p) :
    DispatchKit.Post D F { c with dmem := dB } { c' with dmem := dB' } := by
  obtain ⟨⟨ts, hts, hr⟩, hso, hsv⟩ := h
  refine ⟨⟨ts, hts, fun r hrm ↦ ?_⟩, fun p hp ↦ ?_, hsv.1, fun p hp ↦ ?_, hsv.2.2⟩
  · obtain ⟨m1, m1', hin, hout, hm⟩ := hr r hrm
    have hse := hts.1 r hrm
    have hb : ∀ p, F.ro { c with dmem := dA } p ∨ F.out { c with dmem := dA } r.1 r.2 p → dB.get? p = dA.get? p :=
      fun p hp ↦ (hq p (hfp p (hp.imp_right fun ho ↦ hsub r.1 r.2 p hse.1 hse.2 ho))).1
    refine ⟨m1, m1', by rw [taskIn_congr hF hb]; exact hin, by rw [taskOut_congr hF]; exact hout, fun p hp ↦ ?_⟩
    rw [hF.out] at hp
    rw [← hm p hp]
    exact (hq p (hfp p (.inr (hsub r.1 r.2 p hse.1 hse.2 hp)))).2
  · by_cases hQ : Q p
    · rw [(hq p hQ).1, (hq p hQ).2]
      refine hso p fun ho ↦ hp ?_
      rw [hF.out]
      exact ho
    · exact hnq p hQ
  · by_cases hQ : Q p
    · rw [(hq p hQ).2]
      exact hsv.2.1 p (by rw [← (hq p hQ).1]; exact hp)
    · rw [hnq p hQ]
      exact hp

/-! ## The call -/

section
variable [XHostV] [AllocModel]

/-- **`DispatchSpecMT` whose return keeps the live blocks** (the families of `DispatchKit` do not allocate). -/
def DispatchSpecMTL (O : Oracle) (e : Env) (D : Nat) : Prop :=
  ∀ (F : Family) (σ : CState) (t : Thread) (fs : BitVec 64) (g : Ghost), σ.threads e.i0 = some t →
    t.status = .run → t.pc = Labels.label dispatchLabel → DispatchKit.Pre D F (dstate σ t) →
    MTEntry e D F σ t → MTInv e fs σ → IdleOwn e σ g →
    DEventually3 O (fun y ↦ (MTPost e D F σ t fs y.1 ∧ IdleOwn e y.1 y.2 ∧ y.1.live = σ.live) ∨ Aborted y.1) (σ, g)

omit [AllocModel] in
theorem DispatchSpecMTL.mt {O : Oracle} {e : Env} {D : Nat} (h : DispatchSpecMTL O e D) : DispatchSpecMT O e D :=
  fun F σ t fs g ht hr hpc hP hE hI hG ↦ eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1⟩)
    (h F σ t fs g ht hr hpc hP hE hI hG)

/-- **What a call site gives** at the view `m`, beyond `DispatchKit.Pre`: the tasks' contracts with their stores
named, the task's entry, the task count, the task's stack within a worker's, an empty dispatch's outputs apart from
its inputs, the return address outside the pool's code, the closure `K`, the footprint and the window data memory
off the registry. -/
structure CallOk (e : Env) (D : Nat) (F : Family) (K : MachineData → BitVec 64 → Prop) (m : MachineData) : Prop where
  tasks : MTLiftS.TasksWS F m
  fn : TaskEntry (callOf m)
  n : nOf m + 4096 * 2 ^ 32 < 2 ^ 64
  S : F.S + 88 ≤ poolStackBytes
  ro0 : nOf m = 0 → ∀ p, F.out m 0 0 p → ¬ F.ro m p
  ret : ¬ poolPc e (retOf m)
  clo : ∀ p, K m p → (m.dmem.get? p).isSome ∧ ¬ Alloc.Reg p
  fp : ∀ p, F.ro m p ∨ F.out m 0 (nOf m) p → (m.dmem.get? p).isSome ∧ ¬ Alloc.Reg p
  win : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ Alloc.Reg p

omit [XHostV] [AllocModel] in
theorem inRange_win {r p : BitVec 64} {S : Nat} (hr : r.toNat + 8 ≤ 2 ^ 64) (h : InRange r 8 p) :
    InRange (r - BitVec.ofNat 64 S) (S + 8) p := by
  unfold InRange at *
  bv_omega

omit [XHostV] [AllocModel] in
/-- The return address read alike in two memories agreeing on the window. -/
theorem retOf_agree {c : MachineData} {d d' : DataMem} {S : Nat} (h : StackOk { c with dmem := d } S)
    (hw : ∀ p, InRange (stackWin S { c with dmem := d }) (S + 8) p → d'.get? p = d.get? p) :
    retOf { c with dmem := d' } = retOf { c with dmem := d } := by
  have e : Mem.loadInt d' (rspOf { c with dmem := d }) 8 = Mem.loadInt d (rspOf { c with dmem := d }) 8 :=
    loadInt_agree (Nat.le_refl 8) fun p hp ↦ by
      have := hw p (inRange_win h.2.1 hp)
      rwa [get_eq, get_eq] at this
  unfold retOf
  exact congrArg (fun o ↦ Int64.ofBitVec (BitVec.ofInt 64 (o.getD 0))) e

/-- **A call of the one-family contract from thread 0's view, lifted**: from `DispatchSpecMTL`, the family reading
only its closure `K`, and the call site's `CallOk` from the contract's `X`, the run reaches a state related to an
outcome of the call, or Abort. -/
theorem ext_singleR {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMTL O e D) {F : Family}
    {K : MachineData → BitVec 64 → Prop} (hK : Reads F K) {X : MachineData → Prop}
    (hX : ∀ m, X m → CallOk e D F K m) {fs : BitVec 64} {V : BitVec 64 → Prop} {s : MachineState}
    {x : CState × Ghost} {mid : MachineState → Prop} (hR : Rel0 e fs V s x)
    (hpc : s.pc = Labels.label dispatchLabel) (hc : extCall (singleC D F X) s mid) :
    DEventually3 O (fun y ↦ (∃ s', mid s' ∧ Rel0 e fs V s' y) ∨ Aborted y.1) x := by
  obtain ⟨⟨hP, hXm⟩, -, hpost⟩ := hc
  obtain ⟨σ, g⟩ := x
  obtain ⟨t, d, ht, hrun, rfl, hvw, hI⟩ := hR
  have hC := hX _ hXm
  have h0 := hI.i0
  -- a byte of the view off the registry is in `V`, and the machine's
  have hin : ∀ p, (d.get? p).isSome → ¬ Alloc.Reg p → V p ∧ σ.mem.get? p = d.get? p := fun p hs hr ↦ by
    rw [hvw.mem p hr] at hs ⊢
    have hv : V p := Classical.byContradiction fun hv ↦ by rw [rget_not hv] at hs; cases hs
    exact ⟨hv, (rget_of hv).symm⟩
  have hinV : ∀ p, (d.get? p).isSome → ¬ Alloc.Reg p → (restrictTo σ.mem V).get? p = d.get? p :=
    fun p hs hr ↦ (hvw.mem p hr).symm
  have hwin : ∀ p, InRange (stackWin (D + F.S) (t.view d).data) (D + F.S + 8) p → (d.get? p).isSome :=
    fun p hp ↦ mapped_inR hP.stack.2.2 hp
  have hFσ : SameFam F (t.view d).data (dstate σ t) :=
    hK t.cpu d σ.mem fun p hp ↦ (hin p (hC.clo p hp).1 (hC.clo p hp).2).2
  have hFV : SameFam F (t.view d).data { t.cpu with dmem := restrictTo σ.mem V } :=
    hK t.cpu d _ fun p hp ↦ hinV p (hC.clo p hp).1 (hC.clo p hp).2
  have hfpσ := fun p hp ↦ (hin p (hC.fp p hp).1 (hC.fp p hp).2).2
  have hwσ := fun p hp ↦ (hin p (hwin p hp) (hC.win p hp)).2
  have hPσ : DispatchKit.Pre D F (dstate σ t) := pre_move hP hFσ hfpσ hwσ
  -- the footprint and the window lie in `V`
  have hfpV : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p → V p := fun p hp ↦ by
    rw [hFσ.ro, hFσ.out] at hp
    exact (hin p (hC.fp p hp).1 (hC.fp p hp).2).1
  have hwV : ∀ p, InRange (stackWin (D + F.S) (dstate σ t)) (D + F.S + 8) p → V p := fun p hp ↦
    (hin p (hwin p hp) (hC.win p hp)).1
  have hE : MTEntry e D F σ t :=
    { tasks := tasksWS_move hP hC.tasks hFσ hfpσ
      fn := hC.fn
      n := hC.n
      S := hC.S
      mapped := fun p hp ↦ (hI.v p (hfpV p hp)).1
      ro0 := fun hn p ho ↦ by
        rw [hFσ.out] at ho
        rw [hFσ.ro]
        exact hC.ro0 hn p ho
      numWin := fun p hn hw ↦ (hI.v p (hwV p hw)).2.2.1 hn
      numOut := fun p hn ho ↦ (hI.v p (hfpV p (.inr ho))).2.2.1 hn
      apart := fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact (hI.v p (hfpV p (.inl hp))).2.1
        · exact (hI.v p (hfpV p (.inr hp))).2.1
        · exact (hI.v p (hwV p hp)).2.1 }
  have hσF : SameFam F (dstate σ t) (tdata t (restrictTo σ.mem V)) := sameFam_trans (sameFam_symm hFσ) hFV
  have hVok : ∀ p, V p → (σ.mem.get? p).isSome ∧ ¬ usesFn e σ p := fun p hv ↦ ⟨(hI.v p hv).1, (hI.v p hv).2.1⟩
  have hret : retOf (dstate σ t) = retOf (t.view d).data := retOf_agree hP.stack hwσ
  refine eventually_weaken _ _ _ _ (fun y hy ↦ hy.imp_left fun ⟨hp, hG', hlive⟩ ↦ ?_)
    (hS F σ t fs g (by rw [h0]; exact ht) hrun hpc hPσ hE hI.mt hI.own)
  obtain ⟨t'', ht'', hpv⟩ := hp.view hPσ hVok hfpV hσF
  have hI' := hI.mt.post hp
  obtain ⟨t', ht', hst, hpc', hrsp, -, -, hInv, -, -, -⟩ := hp
  rw [ht'] at ht''
  obtain rfl := Option.some.inj ht''
  let d' := restrictTo y.1.mem V ∪ restrictTo d Alloc.Reg
  have hd' : ∀ p, d'.get? p = ((restrictTo d Alloc.Reg).get? p).or ((restrictTo y.1.mem V).get? p) :=
    fun _ ↦ get_union
  have hVr : ∀ p, V p → ¬ Alloc.Reg p := fun p hv ↦ (hI.v p hv).2.2.2
  have hdR : ∀ p, ¬ Alloc.Reg p → d'.get? p = (restrictTo y.1.mem V).get? p := fun p hr ↦ by
    rw [hd', rget_not hr, Option.none_or]
  have hdQ : ∀ p, Alloc.Reg p → d'.get? p = d.get? p := fun p hr ↦ by
    rw [hd', rget_of hr, rget_not fun hv ↦ hVr p hv hr]
    cases d.get? p <;> rfl
  have hPost : DispatchKit.Post D F (t.view d).data (tdata t' d') := by
    refine post_frame (Q := fun p ↦ ¬ Alloc.Reg p) hpv (sameFam_symm hFV) (fun s e p hs he ho ↦ ?_) (fun p hp ↦ ?_)
      (fun p hr ↦ ⟨hvw.mem p hr, hdR p hr⟩) fun p hr ↦ hdQ p (Classical.not_not.mp hr)
    · rw [hFV.out] at ho ⊢
      exact (hP.sub s e p hs he ho).1
    · rw [hFV.ro, hFV.out] at hp
      exact (hC.fp p hp).2
  refine ⟨⟨tdata t' d', retOf (t.view d).data⟩, hpost _ hPost ?_, t', d', by rw [← h0]; exact ht', hst, ?_,
    ⟨hdR, fun q ↦ ?_⟩, ⟨h0, hI', hG', fun p hv ↦ ⟨hInv.2.1 p (hI.v p hv).1, fun hu ↦ ?_, (hI.v p hv).2.2⟩⟩⟩
  · show rspOf t'.cpu = rspOf t.cpu + 8#64
    exact hrsp
  · rw [← hret, ← hpc']
    rfl
  · show AllocModel.live d' q = y.1.live q
    rw [AllocModel.live_congr fun i _ ↦ hdQ _ (DispatchKit.inRange_self AllocModel.base_nw ‹_›), hvw.live, hlive]
  · rcases hInv.2.2.2 p hu with h | h
    · exact (hI.v p hv).2.1 h
    · exact h (hI.v p hv).1

/-- **The call's return address at the machine** is the view's, so outside the pool's code (`DispatchSpecMTU`'s
per-call hypothesis). -/
theorem ret_machine {e : Env} {D : Nat} {F : Family} {K : MachineData → BitVec 64 → Prop} {fs : BitVec 64}
    {V : BitVec 64 → Prop} {s : MachineState} {x : CState × Ghost} (hR : Rel0 e fs V s x)
    (hP : DispatchKit.Pre D F s.data) (hC : CallOk e D F K s.data) :
    ∃ t, x.1.threads e.i0 = some t ∧ retOf (dstate x.1 t) = retOf s.data ∧ ¬ poolPc e (retOf (dstate x.1 t)) := by
  obtain ⟨t, d, ht, -, rfl, hvw, hI⟩ := hR
  have hr : retOf (dstate x.1 t) = retOf (t.view d).data := retOf_agree hP.stack fun p hp ↦ by
    have hs : (d.get? p).isSome := mapped_inR hP.stack.2.2 hp
    rw [hvw.mem p (hC.win p hp)] at hs ⊢
    have hv : V p := Classical.byContradiction fun hv ↦ by rw [rget_not hv] at hs; cases hs
    exact (rget_of hv).symm
  exact ⟨t, by rw [hI.i0]; exact ht, hr, by rw [hr]; exact hC.ret⟩

end

/-! ## `Folded::transpose`'s family -/

section

open X86.Pilot.TransposeDispatch

theorem cw_same {c : MachineData} {d d' : DataMem}
    (h : ∀ p, InRange (dataOf { c with dmem := d }) 48 p → d'.get? p = d.get? p) {o : Nat} (ho : o + 8 ≤ 48) :
    cw { c with dmem := d' } o = cw { c with dmem := d } o := by
  unfold cw
  exact word_congr fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (X86.Conc.inRange_ofNat' (by omega) (by omega))

/-- **`Folded::transpose`'s family reads its 48-byte closure.** -/
theorem reads_famB : Reads famB fun m p ↦ InRange (dataOf m) 48 p := by
  intro c d d' h
  have e0 := cw_same h (o := 0) (by decide)
  have e8 := cw_same h (o := 8) (by decide)
  have e16 := cw_same h (o := 16) (by decide)
  have e24 := cw_same h (o := 24) (by decide)
  have e32 := cw_same h (o := 32) (by decide)
  have e40 := cw_same h (o := 40) (by decide)
  refine ⟨?_, ?_, rfl⟩
  · show inp _ = inp _
    unfold inp wP hP nP srcP sLen
    rw [e0, e8, e32, e16, e24]
    rfl
  · show (fun s e p ↦ e ≤ nOf _ ∧ InRange (rowA _ s) (128 * (e - s)) p) = fun s e p ↦ _
    unfold rowA outP
    rw [e40]
    rfl

end

section
variable [XHostV] [AllocModel]

open X86.Pilot.TransposeDispatch

omit [AllocModel] in
/-- `New_call_32`'s entry is a task's. -/
theorem taskEntry_nc32 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_fc11af1c.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_fc11af1c.placed h, rfl, rfl, .inr (by decide), by decide⟩

omit [XHostV] [AllocModel] in
theorem rowA_zero (m : MachineData) : rowA m 0 = outP m := by
  unfold rowA
  exact BitVec.add_zero _

/-- **`CallOk` at a call of `Folded::transpose`'s dispatch**: from what `Transpose` knows there (`At`), the task's
function, and the call site's facts (the task count's room, the return address outside the pool, the closure, the
footprint and the window off the registry). -/
theorem callOk_transpose (h : Host.prog = X86.Code.prog) {e : Env} {D : Nat} {m : MachineData}
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_fc11af1c.offset) (hA : At m)
    (hn : nOf m + 4096 * 2 ^ 32 < 2 ^ 64) (hret : ¬ poolPc e (retOf m))
    (hreg : ∀ p, InRange (dataOf m) 48 p ∨ famB.ro m p ∨ famB.out m 0 (nOf m) p ∨
      InRange (stackWin (D + famB.S) m) (D + famB.S + 8) p → ¬ Alloc.Reg p) :
    CallOk e D famB (fun m p ↦ InRange (dataOf m) 48 p) m where
  tasks := MTLiftS.Transpose.tasksWS (MTLiftS.Transpose.newCall32WS h) hc hA
  fn := hc ▸ taskEntry_nc32 h
  n := hn
  S := by decide
  ro0 _ p ho := by
    obtain ⟨-, h2⟩ := ho
    unfold InRange at h2
    omega
  ret := hret
  clo p hp := ⟨mapped_inR hA.cMap hp, hreg p (.inl hp)⟩
  fp p hp := by
    refine ⟨?_, hreg p (.inr (hp.elim .inl fun h ↦ .inr (.inl h)))⟩
    rcases hp with (hp | hp | hp | hp | hp) | ⟨-, hp⟩
    · exact mapped_inR hA.cMap hp
    · exact mapped_inR hA.wMap hp
    · exact mapped_inR hA.hMap hp
    · exact mapped_inR hA.nMap hp
    · exact mapped_inR hA.sMap hp
    · rw [rowA_zero, Nat.sub_zero] at hp
      exact mapped_inR hA.oMap hp
  win p hp := hreg p (.inr (.inr (.inr hp)))

end

end

end X86.Pilot.T0Bridge
