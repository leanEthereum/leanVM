module

public import X86.Pilot.T0Quiet
public import X86.Pilot.T0QuietOracle

/-!
# `Quiet` at a parked coupling, proved

The invariant (`QInv`): a coupling of the TSO state from `closedOut_park`'s set whose replay ends parked, the buffers
as the reduction keeps them; no thread of it has aborted (`qinv_not_aborted`). A move of a worker, or a flush of
thread 0, is the reduction's step (`oneStepB`, with `Qd := Aborted`), so it reaches a coupling smaller in its measure or
one whose replay passes through Abort, and three facts of the move itself close the invariant (`quiet_step`):

* it aborts no thread: only an external call can, and a worker's call aborts from no TSO state since its call from
  the parked state cannot (`T0QuietOracle.AbortEverywhere`, `parked_steps`);
* it leaves thread 0 as it was (a worker's step, or an external call, `KeepsRunning`), frozen at its return, so a new
  replay end in `closedOut_park`'s set is parked (`parked_of_frozen`);
* a worker's move changes no kept byte (thread 0's flushes may): those are thread 0's or read-only
  (`parked_keep_own`), a flush writes its thread's or shared bytes (the coupling's buffers), a locked step its own or
  shared ones (`Coupled3.locked_frame`), an external call its own or unmapped ones (`Coupled3.ext_outcome`).
-/

namespace X86.Pilot.T0QuietInv

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Park X86.Pilot.T0Tso X86.Pilot.T0Frozen X86.Pilot.T0Quiet X86.Pilot.T0QuietOracle
  X86.Pilot.T0Idle

@[expose] public section

section
variable [Host]

theorem texec_imp {O : Oracle} {τ : TState} {j : Nat} {P P' : TState → Prop} (h : texec O τ j P)
    (k : ∀ τ', P τ' → P' τ') : texec O τ j P' := fun t ht hs ↦
  let ⟨a, b, c⟩ := h t ht hs
  ⟨fun hx ↦ ⟨(a hx).1, fun σ' hc ↦ k _ ((a hx).2 σ' hc)⟩, fun hx hl ↦ step1_imp (b hx hl) fun _ h ↦ k _ h,
    fun hx hl ↦ step1_imp (c hx hl) fun _ h ↦ ⟨h.1, k _ h.2⟩⟩

theorem move_imp {O : Oracle} {τ : TState} {mv : Move} {P P' : TState → Prop} (h : move O τ mv P)
    (k : ∀ τ', P τ' → P' τ') : move O τ mv P' := by
  cases mv with
  | exec j => exact texec_imp h k
  | flush i => exact tflush_imp h k

/-- A coupling's TSO state has an aborted thread only if its replay's end has. -/
theorem _root_.X86.Conc.Coupled3.not_aborted {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) (hy : ¬ Aborted y.1) : ¬ Aborted τ.c := by
  rintro ⟨j, tj, hj, hab⟩
  obtain ⟨t', ht', he⟩ := normThreads_some_at (congrFun hc.threads j) hj
  exact hy ⟨j, t', ht', by rw [he]; exact hab⟩

/-- Frozen is a property of the thread up to its carried memory. -/
theorem frozen_of_norm {i : Nat} {y z : CState × Ghost} (hy : Frozen i y)
    (h : normThreads z.1.threads i = normThreads y.1.threads i) : Frozen i z := by
  obtain ⟨t, ht, hr, hd⟩ := hy
  obtain ⟨t', ht', he⟩ := normThreads_some_at h ht
  exact ⟨t', ht', by rw [he]; exact hr, by rw [he]; exact hd⟩

end

section
variable [Host] [AllocModel]

/-- **Thread 0 parked is frozen**: running at its return, outside the program. -/
theorem parked_frozen {T : Target} {e : Env} {errno : BitVec 64 → BitVec 64 → Prop} {σ0 : CState} {t0 : Thread}
    (hpre : PreMT T errno σ0 t0) (hs : Single σ0 t0) (h0 : e.i0 = 0) (herr : e.errno = errno) (hfit : Fits T)
    {y : CState × Ghost} (hy : Parked T e σ0 t0 y) : Frozen 0 y := by
  obtain ⟨s, V, hG, hR⟩ := hy
  obtain ⟨t', ht', hpc, -⟩ := goal_sc hpre hs h0 herr hfit hG hR
  obtain ⟨t, d, ht, hrun, -⟩ := hR
  rw [ht, Option.some.injEq] at ht'
  subst ht'
  exact ⟨t, ht, hrun, by rw [hpc]; exact hpre.ret⟩

/-- **`Quiet`'s invariant**: a coupling from `closedOut_park`'s set whose replay ends parked, the buffers as the
reduction keeps them. -/
def QInv (O : Oracle) (T : Target) (e : Env) (σ0 : CState) (t0 : Thread) (τ : TState) : Prop :=
  BufRun τ ∧ ∃ x l y N, Coupled3 O τ x l y ∧ BufBelow τ N ∧ Parked T e σ0 t0 y ∧
    (DEventually3 O (QSCG T e σ0 t0) x ∨ Parked T e σ0 t0 x)

/-- No thread of a state of the invariant has aborted. -/
theorem qinv_not_aborted {O : Oracle} {T : Target} {e : Env} {σ0 : CState} {t0 : Thread} {τ : TState}
    (hI : QInv O T e σ0 t0 τ) : ¬ Aborted τ.c := by
  obtain ⟨-, x, l, y, N, hc, -, hy, -⟩ := hI
  obtain ⟨_, _, _, hR⟩ := hy
  exact hc.not_aborted (rel0_not_aborted hR)

/-- **A worker's move, or a flush of thread 0, keeps the invariant**; a worker's keeps the kept bytes. -/
theorem quiet_step {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) (hF : KrakenFrame) (hC : KrakenFrameConv)
    (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) (hA : AbortEverywhere (poolOE e O2)) {T : Target}
    {errno : BitVec 64 → BitVec 64 → Prop} {σ0 : CState} {t0 : Thread} (hpre : PreMT T errno σ0 t0)
    (hs : Single σ0 t0) (h0 : e.i0 = 0) (herr : e.errno = errno) (hfit : Fits T) {τ : TState}
    (hI : QInv (poolOE e O2) T e σ0 t0 τ) {i : Nat} {mv : Move} (hmv : (i ≠ 0 ∧ mv = .exec i) ∨ mv = .flush i)
    (hen : enabled (poolOE e O2) τ mv) :
    move (poolOE e O2) τ mv fun τ'' ↦ QInv (poolOE e O2) T e σ0 t0 τ'' ∧
      (i ≠ 0 → ∀ p, (σ0.mem[p]?).isSome ∧ ¬ InRange poolAddr 72 p → τ''.c.mem[p]? = τ.c.mem[p]?) := by
  obtain ⟨hbr, x, l, y, N, hc, hb, hy, hGx⟩ := hI
  have hG := closedOut_park he hX hKR hok hf hstk hostk hi hpre hs h0 herr hfit
  have hps := parked_steps he hX hKR hok hf hstk hostk hi hpre hs h0 herr hfit
  have hny : ¬ Aborted y.1 := by
    obtain ⟨_, _, _, hR⟩ := hy
    exact rel0_not_aborted hR
  have hnt : ¬ Aborted τ.c := hc.not_aborted hny
  obtain ⟨mid, ht, hm⟩ := hG x hGx fun h ↦ hny (Replay.aborted hc.replay h)
  have hnoQ : NoQX (poolOE e O2) (QG Aborted) τ x := fun _ _ hc' _ _ _ _ _ r2 hz ↦
    hnt (T0Park.Coupled3.aborted hc' (Replay.aborted r2 hz))
  have hokl : ∀ k en, (k, en) ∈ l → OkEntry x.2 k en := hc.replay.ok (Q := QG Aborted)
    (fun _ _ _ _ _ h3 hw ↦ hny (Replay.aborted h3 hw)) hG fun _ ↦ ⟨mid, ht, hm⟩
  have hfz : Frozen 0 y := parked_frozen hpre hs h0 herr hfit hy
  -- the kept bytes: thread 0's or read-only, data memory
  have hkx : i ≠ 0 → ∀ p, (σ0.mem[p]?).isSome ∧ ¬ InRange poolAddr 72 p →
      (x.2.own p ≠ .thread i ∧ x.2.own p ≠ .shared) ∧ p ∈ x.1.mem := by
    intro hi0 p ⟨hp, hpool⟩
    rw [← ExtHashMap.get?_eq_getElem?] at hp
    obtain ⟨hm1, ho⟩ := parked_keep_own hpre hs h0 hy hp hpool
    rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at hm1
    refine ⟨?_, (hc.replay.mem_iff hK hS p).mp hm1⟩
    rw [← hc.replay.own]
    rcases ho with h | h <;> rw [h]
    · exact ⟨fun h' ↦ hi0 (Owner.thread.inj h').symm, fun h' ↦ by cases h'⟩
    · exact ⟨fun h' ↦ (by cases h'), fun h' ↦ by cases h'⟩
  -- thread 0 runs in the TSO state
  obtain ⟨tz, hz0, hzr, hzd⟩ := hfz
  obtain ⟨tz', hz0', hze⟩ := normThreads_some hc.threads hz0
  have hzr' : tz'.status = .run := (congrArg Thread.status hze).symm.trans hzr
  -- the invariant after the reduction's step, given no abort and thread 0 kept
  have fin : ∀ τ'', BufRun τ'' ∧ Next (poolOE e O2) (QG Aborted) Aborted x y τ N mid τ'' → ¬ Aborted τ''.c →
      τ''.c.threads 0 = τ.c.threads 0 → QInv (poolOE e O2) T e σ0 t0 τ'' := by
    intro τ'' ⟨hbr', hn⟩ hna' h0'
    rcases hn with ⟨x', l', y', hc', l1, l2, z, -, -, r2, hz⟩ | ⟨x', l', y', hc', hcase⟩
    · exact absurd (T0Park.Coupled3.aborted hc' (Replay.aborted r2 hz)) hna'
    have hny' : ¬ Aborted y'.1 := fun h ↦ hna' (T0Park.Coupled3.aborted hc' h)
    rcases hcase with ⟨rfl, ⟨⟨N', hb'⟩, hsc⟩ | ⟨rfl, hb', -⟩⟩ | ⟨⟨N', hb'⟩, hx'⟩
    · obtain ⟨my, hty, hmy⟩ := hps y hy
      exact ⟨hbr', x', l', y', N', hc', hb', hmy _ (hsc.2 my hty), hGx⟩
    · exact ⟨hbr', x', l', y', N, hc', hb', hy, hGx⟩
    · have hGx' : DEventually3 (poolOE e O2) (QSCG T e σ0 t0) x' ∨ Parked T e σ0 t0 x' :=
        hx'.elim (fun htg ↦ StepsIn.transGen hG (fun _ h ↦ h) ⟨mid, ht, hm⟩ htg) (hm x')
      have hnq : NoQ (poolOE e O2) (QG Aborted) x' l' y' := fun _ _ _ _ _ r2 hz ↦ hny' (Replay.aborted r2 hz)
      have hGy' : DEventually3 (poolOE e O2) (QSCG T e σ0 t0) y' ∨ Parked T e σ0 t0 y' := by
        rcases hc'.end_desc hnq with rfl | htg
        · exact hGx'
        · exact StepsIn.transGen hG (fun _ h ↦ h)
            (hG x' hGx' fun h ↦ hny' (Replay.aborted hc'.replay h)) htg
      have hfz' : Frozen 0 y' := frozen_of_norm ⟨tz, hz0, hzr, hzd⟩
        ((congrFun hc'.threads 0).trans (((by simp only [normThreads, h0'] :
          normThreads τ''.c.threads 0 = normThreads τ.c.threads 0)).trans (congrFun hc.threads 0).symm))
      exact ⟨hbr', x', l', y', N', hc', hb', parked_of_frozen hX hGy' hfz' hny', hGx'⟩
  have h1 := (oneStepB hF hC hK hS hKR (Q := QG Aborted) (Qd := Aborted) (fun _ h ↦ h) hG x mid ht hm τ l y N
    hbr hc hb hnoQ).2 mv hen
  rcases hmv with ⟨hi0, rfl⟩ | rfl
  · -- a worker's step
    simp only [move] at h1 ⊢
    intro t htj hst
    obtain ⟨a1, b1, c1⟩ := h1 t htj hst
    obtain ⟨t1, ht1, -, hor⟩ := hen
    rw [htj] at ht1
    cases ht1
    have hth : ∀ t' : Thread, setThread τ.c.threads i t' 0 = τ.c.threads 0 := fun _ ↦ setThread_ne (Ne.symm hi0)
    have hna : ∀ t' : Thread, t'.status = t.status →
        ¬ Aborted { τ.c with threads := setThread τ.c.threads i t' } := fun t' h ↦
      not_aborted_setThread hnt rfl (by rw [h, hst]; exact fun h ↦ by cases h)
    refine ⟨fun hx ↦ ⟨(a1 hx).1, fun σ2' hcall ↦ ?_⟩, fun hx hlk ↦ ?_,
      fun hx hlk ↦ step1_imp (c1 hx hlk) fun s' ⟨hk, hp⟩ ↦ ⟨hk, fin _ hp (hna _ rfl) (hth _), fun _ _ _ ↦ rfl⟩⟩
    · -- an external call
      have hbj : τ.buf i = [] := hor.resolve_right fun h ↦ h.1 hx
      obtain ⟨-, -, -, hall⟩ := hc.ext_outcome ht hbj htj hst hx
      obtain ⟨σ', -, ⟨-, -, hmem'⟩, hfr, -⟩ := hall σ2' hcall
      have hna2 : ¬ Aborted σ2' := fun hab ↦ by
        obtain ⟨ty, hty, hte⟩ := normThreads_some_at (congrFun hc.threads i) htj
        have hyr : ty.status = .run := by rw [hte]; exact hst
        have hyp : ty.pc = t.pc := by rw [hte]; rfl
        obtain ⟨my, hdy, hmy⟩ := hps y hy
        have hd := ((hdy.2 i ⟨ty, hty, hyr⟩).1 ty hty hyr).1 (by rw [hyp]; exact hx)
        rw [hyp] at hd
        obtain ⟨σy, hσy⟩ := hd.1
        obtain ⟨u, -, hcu⟩ := hA _ _ _ _ hcall hnt hab _ _ hσy
        obtain ⟨-, g', -, hmid⟩ := hd.2 _ hcu
        obtain ⟨_, _, _, hR⟩ := hmy _ hmid
        exact rel0_not_aborted hR (aborted_abortAt y.1 i u)
      refine ⟨fin _ ((a1 hx).2 σ2' hcall) hna2
        ((hKR _ _ _ _ hcall 0 (Ne.symm hi0) tz' hz0' hzr').trans hz0'.symm), fun _ p hp ↦ ?_⟩
      show σ2'.mem[p]? = τ.c.mem[p]?
      by_cases hpx : τ.c.mem[p]? = x.1.mem[p]?
      · rw [(hmem' p).1 hpx, hpx]
        refine Classical.byContradiction fun hne ↦ ?_
        rcases hfr p hne with h | h
        · exact (hkx hi0 p hp).1.1 h
        · have := (hkx hi0 p hp).2
          rw [ExtHashMap.mem_iff_isSome_getElem?, h] at this
          cases this
      · exact ((hmem' p).2 hpx).1
    · -- a locked step
      have hbj : τ.buf i = [] := hor.resolve_right fun h ↦ by rw [hlk] at h; exact Bool.noConfusion h.2
      refine step1_imp (step1_and (b1 hx hlk) (hc.locked_frame hF hK hS ht hbj htj hst hx hlk))
        fun s' ⟨hp, hw⟩ ↦ ⟨fin _ hp (hna _ rfl) (hth _), fun _ p hk ↦ Classical.byContradiction fun hne ↦ ?_⟩
      rcases hw p hne with h | h
      · exact (hkx hi0 p hk).1.1 h
      · exact (hkx hi0 p hk).1.2 h
  · -- a flush
    simp only [move] at h1 ⊢
    obtain ⟨en, es, hbi⟩ : ∃ en es, τ.buf i = en :: es := by
      cases h : τ.buf i with
      | nil => exact absurd h hen
      | cons en es => exact ⟨en, es, rfl⟩
    have hnb : i ≠ 0 → ∀ p, (σ0.mem[p]?).isSome ∧ ¬ InRange poolAddr 72 p → p ∉ en.bytes := fun hi0 p hp hpe ↦ by
      have hen' : en ∈ τ.buf i := by rw [hbi]; exact List.mem_cons_self
      rw [hc.buf i] at hen'
      rcases List.mem_append.mp hen' with h | h
      · exact (hkx hi0 p hp).1.1 (ownedEntry_of_mem_ownedPrefix h p hpe)
      · rcases (hokl i en (mem_lagOf h)).bytes hpe with h' | h'
        · exact (hkx hi0 p hp).1.1 h'
        · exact (hkx hi0 p hp).1.2 h'
    unfold tflush at h1 ⊢
    rw [hbi] at h1 ⊢
    refine ⟨fun ha ↦ ⟨(h1.1 ha).1, fin _ (h1.1 ha).2 hnt rfl,
        fun hi0 p hp ↦ getElem?_union_of_not_mem (hnb hi0 p hp)⟩,
      fun hna ↦ ⟨fun hee ↦ ⟨fin _ ((h1.2 hna).1 hee) hnt rfl, fun _ _ _ ↦ rfl⟩, fun p b hpb ↦
        ⟨((h1.2 hna).2 p b hpb).1, fin _ ((h1.2 hna).2 p b hpb).2 hnt rfl, fun hi0 q hq ↦ getElem?_insert_ne
          fun h ↦ hnb hi0 q hq (h ▸ ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl))⟩⟩⟩

/-- **`Quiet` at a parked coupling.** -/
theorem quiet_of {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) (hF : KrakenFrame) (hC : KrakenFrameConv)
    (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) (hA : AbortEverywhere (poolOE e O2)) {T : Target}
    {errno : BitVec 64 → BitVec 64 → Prop} {σ0 : CState} {t0 : Thread} (hpre : PreMT T errno σ0 t0)
    (hs : Single σ0 t0) (h0 : e.i0 = 0) (herr : e.errno = errno) (hfit : Fits T) {τ : TState}
    (hP : ParkedT (poolOE e O2) T e σ0 t0 τ) :
    Quiet (poolOE e O2) (fun p ↦ (σ0.mem[p]?).isSome ∧ ¬ InRange poolAddr 72 p) τ := by
  obtain ⟨x, l, y, hc, -, hy, hGx, hbr, N, hb⟩ := hP
  refine ⟨QInv (poolOE e O2) T e σ0 t0, ⟨hbr, x, l, y, N, hc, hb, hy, hGx⟩, fun τ' hI ↦
    ⟨qinv_not_aborted hI, fun hen ↦ ?_, fun i hi0 mv hmv hen ↦ ?_⟩⟩
  · exact move_imp (quiet_step he hX hKR hok hf hstk hostk hi hF hC hK hS hA hpre hs h0 herr hfit hI (i := 0)
      (.inr rfl) hen) fun _ h ↦ h.1
  · have hmv' : mv = .exec i ∨ mv = .flush i := by simpa using hmv
    exact move_imp (quiet_step he hX hKR hok hf hstk hostk hi hF hC hK hS hA hpre hs h0 herr hfit hI
      (hmv'.imp_left fun h ↦ ⟨hi0, h⟩) hen) fun _ h ↦ ⟨h.1, h.2 hi0⟩

end

end

end X86.Pilot.T0QuietInv
