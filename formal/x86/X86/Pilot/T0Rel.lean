module

public import X86.Pilot.T0Lift
public import X86.Pilot.DispatchView
public import X86.Sym.FsBase
public import X86.Cfg.PoolRelLocal
public import X86.Cfg.PoolLocalCall

/-!
# Thread 0's view of the disciplined machine between dispatches

`Rel0 e fs N V s x`: thread 0 runs in `x`, and `s` is its view `d`: the machine's memory on the bytes `V` off the
allocator's registry (`ViewOf`), the registry's bytes encoding the machine's live blocks; `V` is data memory apart
from the pool's bytes, `NUM_THREADS` and the registry (`VOk`); the pool is idle with the owners between dispatches,
thread 0's `%fs` base `fs`; `NUM_THREADS`' bytes are the entry's memory `N`'s and the registry's bytes data memory in
`N` still are (`Fix0`) (`Inv0`).

`rel0_step`: thread 0's instruction step keeps `Rel0` (`lift_step`'s `h0`), given `RegFree` (gap G2, a named
hypothesis): the step does not fault on the view without the registry's bytes. `inv0_after`: the idle pool, `MTInv`
and the owners are kept by any move of thread 0 that writes only `V`, keeps the domain of memory and its `%fs` base.
`lift0G`, `lift_stepG`: `T0Lift`'s lift over runs of a guarded step (`stepG`: `stepX` with a guard at Kraken's steps,
here `RegFree`).
-/

namespace X86.Pilot.T0Rel

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Lift

@[expose] public section

section
variable [Host] [AllocModel]

/-- **Thread 0's view** `d` of `σ` on the bytes `V`: `σ`'s memory on `V` off the allocator's registry, the
registry's bytes encoding `σ`'s live blocks. -/
structure ViewOf (σ : CState) (V : BitVec 64 → Prop) (d : DataMem) : Prop where
  mem : ∀ p, ¬ Alloc.Reg p → d.get? p = (restrictTo σ.mem V).get? p
  live : ∀ q, AllocModel.live d q = σ.live q

/-- The bytes `V` of thread 0's view: data memory, apart from the pool's bytes, `NUM_THREADS` and the registry. -/
def VOk (e : Env) (σ : CState) (V : BitVec 64 → Prop) : Prop :=
  ∀ p, V p → (σ.mem.get? p).isSome ∧ ¬ usesFn e σ p ∧ ¬ InRange numThreadsAddr 8 p ∧ ¬ Alloc.Reg p

/-- **What the run keeps of the entry's memory `N`**: `NUM_THREADS`' bytes, data memory there, and the registry's
bytes that were data memory. -/
def Fix0 (N : DataMem) (σ : CState) : Prop :=
  (∀ p, InRange numThreadsAddr 8 p → σ.mem.get? p = N.get? p ∧ (N.get? p).isSome) ∧
    ∀ p, Alloc.Reg p → (N.get? p).isSome → (σ.mem.get? p).isSome

/-- **Between dispatches**: thread 0 the main thread, the idle pool with thread 0's `%fs` base `fs`, the owners
between dispatches, the bytes `V`, the entry's memory `N` kept (`Fix0`), its registry bytes not the pool's. -/
structure Inv0 (e : Env) (fs : BitVec 64) (N : DataMem) (V : BitVec 64 → Prop) (σ : CState) (g : Ghost) : Prop where
  i0 : e.i0 = 0
  mt : MTInv e fs σ
  own : IdleOwn e σ g
  v : VOk e σ V
  fix : Fix0 N σ
  reg : ∀ p, Alloc.Reg p → (N.get? p).isSome → ¬ usesFn e σ p

/-- **Thread 0's view `s` of the disciplined state `x`** on the bytes `V`. -/
def Rel0 (e : Env) (fs : BitVec 64) (N : DataMem) (V : BitVec 64 → Prop) (s : MachineState)
    (x : CState × Ghost) : Prop :=
  ∃ t d, x.1.threads 0 = some t ∧ t.status = .run ∧ s = t.view d ∧ ViewOf x.1 V d ∧ Inv0 e fs N V x.1 x.2

theorem rel0_enabled {e : Env} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
    {x : CState × Ghost}
    (h : Rel0 e fs N V s x) : Enabled x.1 0 := by
  obtain ⟨t, -, ht, hrun, -⟩ := h
  exact ⟨t, ht, hrun⟩

/-- A byte of `V` is thread 0's. -/
theorem own_of_V {e : Env} {σ : CState} {g : Ghost} {V : BitVec 64 → Prop} (hG : IdleOwn e σ g) (hV : VOk e σ V)
    {p : BitVec 64} (hp : V p) : g.own p = .thread e.i0 := by
  obtain ⟨ws, wk, pub, qw, hI, hown, -, -⟩ := hG
  obtain ⟨hm, hu, hn, -⟩ := hV p hp
  exact (hown p hm).2.2.2 (fun hb ↦ hu (.inl hb)) hn fun d hd hw ↦ hu (usesFn_of_idle hI hd hw)

/-! ## A move of thread 0 inside `V` -/

omit [AllocModel] in
theorem usesFn_after {e : Env} {σ σ' : CState} (h0 : e.i0 = 0) (hth : ∀ j, j ≠ 0 → σ'.threads j = σ.threads j)
    {t t' : Thread} (ht : σ.threads 0 = some t) (ht' : σ'.threads 0 = some t') (hfs : t'.fs = t.fs) (p : BitVec 64) :
    usesFn e σ' p ↔ usesFn e σ p := by
  unfold usesFn
  rw [h0, ht, ht']
  constructor
  · rintro (hb | ⟨u, hu, hi⟩ | ⟨j, u, o, hj, hu, hd, hw⟩)
    · exact .inl hb
    · cases hu
      exact .inr (.inl ⟨t, rfl, by rw [← hfs]; exact hi⟩)
    · exact .inr (.inr ⟨j, u, o, hj, by rw [← hth j hj]; exact hu, hd, hw⟩)
  · rintro (hb | ⟨u, hu, hi⟩ | ⟨j, u, o, hj, hu, hd, hw⟩)
    · exact .inl hb
    · cases hu
      exact .inr (.inl ⟨t', rfl, by rw [hfs]; exact hi⟩)
    · exact .inr (.inr ⟨j, u, o, hj, by rw [hth j hj]; exact hu, hd, hw⟩)

omit [Host] [AllocModel] in
theorem restrict_congr {m m' : DataMem} {W : BitVec 64 → Prop} (h : ∀ p, W p → m'[p]? = m[p]?) :
    restrictTo m' W = restrictTo m W :=
  ExtHashMap.ext_getElem? fun p ↦ by
    by_cases hp : W p
    · rw [getElem?_restrictTo_of hp, getElem?_restrictTo_of hp, h p hp]
    · rw [getElem?_restrictTo_of_not hp, getElem?_restrictTo_of_not hp]

omit [AllocModel] in
/-- **The idle pool after a move of thread 0** that keeps the pool's bytes, `NUM_THREADS`, the domain of memory,
thread 0's run state and `%fs` base, and the other threads. -/
theorem idleP_after {e : Env} {σ σ' : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) (h0 : e.i0 = 0) (hth : ∀ j, j ≠ 0 → σ'.threads j = σ.threads j) {t t' : Thread}
    (ht : σ.threads 0 = some t) (ht' : σ'.threads 0 = some t') (hst : t'.status = t.status) (hfs : t'.fs = t.fs)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome)
    (hm : ∀ p, usesFn e σ p ∨ InRange numThreadsAddr 8 p → σ'.mem.get? p = σ.mem.get? p) :
    IdleP e σ' ws wk pub qw := by
  have hmI : ∀ p, usesFn e σ p ∨ InRange numThreadsAddr 8 p → σ'.mem[p]? = σ.mem[p]? := fun p hp ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hm p hp
  have hpw : ∀ (off : Int64) (n : Nat), off.toBitVec.toNat + n ≤ 65 → ∀ q, InRange (poolA off) n q →
      σ'.mem[q]? = σ.mem[q]? := fun off n ho q hq ↦ hmI q (.inl (.inl (poolB_of hq ho)))
  have htid : ∀ d ∈ ws, d.tid ≠ 0 := fun d hd he ↦ by
    have := h.nodup
    rw [List.nodup_cons] at this
    exact this.1 (h0 ▸ he ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
  obtain ⟨T, st, hT, hl, hw, h1, h2⟩ := h.num
  obtain ⟨v, hv, hcw⟩ := h.counter
  refine
    { len := h.len, nodup := h.nodup, wstk := h.wstk, wapart := h.wapart
      lock := wordIs_congr (by decide) (hpw 48 4 (by decide)) h.lock
      pubW := wordIs_congr (by decide) (hpw 52 4 (by decide)) h.pubW
      sleeping := wordIs_congr (by decide) (hpw 56 4 (by decide)) h.sleeping
      running := wordIs_congr (by decide) (hpw 60 4 (by decide)) h.running
      panic := wordIs_congr (by decide) (hpw 40 8 (by decide)) h.panic
      counter := ⟨v, hv, wordIs_congr (by decide) (hpw 32 8 (by decide)) hcw⟩
      num := ⟨T, st, hT, by rw [loadInt_agree (by decide) fun q hq ↦ hmI q (.inr hq)]; exact hl,
        wordIs_congr (by decide) (hpw 64 1 (by decide)) hw, h1, h2⟩
      wmap := fun d hd p hp ↦ by rw [hdom]; exact h.wmap d hd p hp
      main := ?_, wks := ?_, none := ?_ }
  · obtain ⟨u, hu, hrun, hit, hws⟩ := h.main
    rw [h0, ht] at hu
    cases hu
    refine ⟨t', by rw [h0]; exact ht', hst.trans hrun, ?_, fun d hd ↦ by rw [hfs]; exact hws d hd⟩
    rw [hfs, hm _ (.inl (.inr (.inl ⟨t, by rw [h0]; exact ht, .inl rfl⟩)))]
    exact hit
  · intro k d w hd hw
    obtain ⟨hc1, hc2, hc3, u, hu, hus, c, hc, r, hrs, hr⟩ := h.wks k d w hd hw
    have hdm : d ∈ ws := List.mem_of_getElem? hd
    refine ⟨hc1, hc2, hc3, u, by rw [hth _ (htid d hdm)]; exact hu, hus, c, hc, r, ?_, hr⟩
    rw [hrs, restrict_congr fun p hp ↦ hmI p (.inl (usesFn_of_idle h hdm hp))]
  · intro j hj hd
    rw [hth j (by rw [← h0]; exact hj)]
    exact h.none j hj hd

omit [Host] [AllocModel] in
theorem none_of_dom {m m' : DataMem} {p : BitVec 64} (hdom : (m'.get? p).isSome = (m.get? p).isSome)
    (h : m'.get? p = none) : m.get? p = none := by
  rw [h] at hdom
  cases hm : m.get? p with
  | none => rfl
  | some _ => rw [hm] at hdom; cases hdom

/-- **`Fix0` after a move** keeping memory off `V` (apart from `NUM_THREADS`) and data memory. -/
theorem fix0_frame {N : DataMem} {σ σ' : CState} {V : BitVec 64 → Prop} (h : Fix0 N σ)
    (hn : ∀ p, InRange numThreadsAddr 8 p → ¬ V p)
    (hm : ∀ p, ¬ V p → σ'.mem.get? p = σ.mem.get? p)
    (hdom : ∀ p, (σ.mem.get? p).isSome → (σ'.mem.get? p).isSome) : Fix0 N σ' :=
  ⟨fun p hp ↦ by rw [hm p (hn p hp)]; exact h.1 p hp, fun p hp hN ↦ hdom p (h.2 p hp hN)⟩

/-- **`Inv0` after a move of thread 0** writing only `V`, keeping the domain of memory, its run state and `%fs`
base, and the other threads. -/
theorem inv0_after {e : Env} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {σ σ' : CState} {g : Ghost}
    (h : Inv0 e fs N V σ g) (hth : ∀ j, j ≠ 0 → σ'.threads j = σ.threads j) {t t' : Thread}
    (ht : σ.threads 0 = some t) (ht' : σ'.threads 0 = some t') (hst : t'.status = t.status) (hfs : t'.fs = t.fs)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome)
    (hm : ∀ p, ¬ V p → σ'.mem.get? p = σ.mem.get? p) : Inv0 e fs N V σ' g := by
  have hm' : ∀ p, usesFn e σ p ∨ InRange numThreadsAddr 8 p → σ'.mem.get? p = σ.mem.get? p := fun p hp ↦
    hm p fun hv ↦ hp.elim (h.v p hv).2.1 (h.v p hv).2.2.1
  have hu := usesFn_after (e := e) h.i0 hth ht ht' hfs
  obtain ⟨ws, wk, pub, qw, hI⟩ := h.mt.idle
  obtain ⟨ws', wk', pub', qw', hI', hA, hB, hC⟩ := h.own
  refine ⟨h.i0, ⟨⟨ws, wk, pub, qw, idleP_after hI h.i0 hth ht ht' hst hfs hdom hm'⟩,
    fun p hb ↦ by rw [hdom]; exact h.mt.poolMapped p hb, h.mt.poolNum, fun u hu' ↦ ?_, h.mt.statics,
    fun p hp ↦ by rw [hdom]; exact h.mt.errMapped p hp⟩,
    ⟨ws', wk', pub', qw', idleP_after hI' h.i0 hth ht ht' hst hfs hdom hm',
      fun p hp ↦ hA p (by rw [← hdom]; exact hp), fun p hp ↦ hB p (none_of_dom (hdom p) hp), hC⟩,
    fun p hp ↦ ⟨by rw [hdom]; exact (h.v p hp).1, fun hu' ↦ (h.v p hp).2.1 ((hu p).mp hu'), (h.v p hp).2.2⟩,
    fix0_frame h.fix (fun p hn hv ↦ (h.v p hv).2.2.1 hn) hm
      fun p hp ↦ by rw [hdom]; exact hp, fun p hr hN hu' ↦ h.reg p hr hN ((hu p).mp hu')⟩
  rw [h.i0, ht'] at hu'
  cases hu'
  rw [hfs]
  exact h.mt.fsEq t (by rw [h.i0]; exact ht)

/-! ## Thread 0's instruction step -/

/-- **Gap G2, as a hypothesis**: Kraken's step from `s` does not fault without the allocator registry's bytes. -/
def RegFree (s : MachineState) : Prop :=
  step1 Host.exe ⟨{ s.data with dmem := restrictTo s.data.dmem fun p ↦ ¬ Alloc.Reg p }, s.pc⟩ fun _ ↦ True

omit [Host] [AllocModel] in
theorem get_union {a b : DataMem} {p : BitVec 64} : (a ∪ b).get? p = (b.get? p).or (a.get? p) := by
  rw [get_eq, get_eq, get_eq, ExtHashMap.getElem?_union]

/-- **Thread 0's instruction step keeps `Rel0`** (`lift_step`'s `h0`), the step not faulting without the
registry's bytes. -/
theorem rel0_step (hok : ProgStoresOk) {O : Oracle} (hX : ExtTraps O) {e : Env} {fs : BitVec 64} {N : DataMem}
    {V : BitVec 64 → Prop} {s : MachineState} {x : CState × Ghost} {mid : MachineState → Prop}
    (hR : Rel0 e fs N V s x) (hreg : RegFree s) (hs : step1 Host.exe s mid) :
    dexec3 O x.1 x.2 0 fun y ↦ ∃ s', mid s' ∧ Rel0 e fs N V s' y := by
  obtain ⟨σ, g⟩ := x
  obtain ⟨t, d, ht, hrun, rfl, hvw, hI⟩ := hR
  have hVr : ∀ p, V p → ¬ Alloc.Reg p := fun p hv ↦ (hI.v p hv).2.2.2
  have hdV : restrictTo d (fun p ↦ ¬ Alloc.Reg p) = restrictTo σ.mem V := mem_ext fun p ↦ by
    by_cases hr : Alloc.Reg p
    · rw [rget_not (not_not_intro hr), rget_not fun hv ↦ hVr p hv hr]
    · rw [rget_of hr, hvw.mem p hr]
  let F := restrictTo d Alloc.Reg
  have hdis : ∀ p, ((restrictTo σ.mem V).get? p).isSome → F.get? p = none := fun p hp ↦ by
    by_cases hv : V p
    · exact rget_not (hVr p hv)
    · rw [rget_not hv] at hp; cases hp
  have hC : Combines (restrictTo σ.mem V) F d := ⟨hdis, fun p ↦ by
    by_cases hr : Alloc.Reg p
    · rw [rget_not fun hv ↦ hVr p hv hr, Option.none_or, rget_of hr]
    · rw [rget_not hr, Option.or_none, hvw.mem p hr]⟩
  have hT : step1 Host.exe (t.view (restrictTo σ.mem V)) fun _ ↦ True := by
    rw [← hdV]; exact hreg
  have hsf := X86.Sym.step1_fs Host.exe (krakenFrameConv (t.view (restrictTo σ.mem V)) F d mid hC hT hs)
  have hown : ∀ p, V p → g.own p = .thread 0 := fun p hv ↦ hI.i0 ▸ own_of_V hI.own hI.v hv
  obtain ⟨ws, wk, pub, qw, -, -, -, hdirty⟩ := hI.own
  refine dexec0_view hok ht (fun he ↦ hX _ _ he hsf) (hdirty 0) (fun p hp ↦ ?_) hsf ?_
  · have hv : V p := Classical.byContradiction fun hv ↦ by rw [rget_not hv] at hp; cases hp
    exact ⟨(rget_of hv).symm, hown p hv⟩
  intro s0 M ⟨hP, hfs0⟩ hdom hM
  have hs0n : ∀ p, ¬ V p → s0.data.dmem.get? p = none := fun p hv ↦ by
    have := hdom p
    rw [rget_not hv] at this
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some _ => rw [h0] at this; cases this.mp rfl
  have hD : ∀ p, (F ∪ s0.data.dmem).get? p = (s0.data.dmem.get? p).or (F.get? p) := fun _ ↦ get_union
  have hMV : ∀ p, V p → M.get? p = s0.data.dmem.get? p := fun p hv ↦ by
    rw [hM p, rget_of hv]
    simp only [(hI.v p hv).1, ↓reduceIte]
  have hMn : ∀ p, ¬ V p → M.get? p = σ.mem.get? p := fun p hv ↦ by
    rw [hM p, rget_not hv]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨{ s0.data with dmem := F ∪ s0.data.dmem }, s0.pc⟩,
    hP _ rfl rfl ⟨fun p hp ↦ hdis p ((hdom p).mp hp), hD⟩, { t with cpu := { s0.data with dmem := M }, pc := s0.pc },
    F ∪ s0.data.dmem, by simp [after0, setThread], hrun, rfl, ⟨fun p hr ↦ ?_, fun q ↦ ?_⟩, ?_⟩
  · rw [hD, rget_not hr, Option.or_none]
    by_cases hv : V p
    · rw [rget_of hv]
      exact (hMV p hv).symm
    · rw [rget_not hv, hs0n p hv]
  · show AllocModel.live _ q = σ.live q
    rw [AllocModel.live_congr fun i hi ↦ ?_, hvw.live]
    have hr : Alloc.Reg (AllocModel.base + BitVec.ofNat 64 i) := DispatchKit.inRange_self AllocModel.base_nw hi
    rw [hD, hs0n _ fun hv ↦ hVr _ hv hr, Option.none_or, rget_of hr]
  · refine inv0_after (t' := { t with cpu := { s0.data with dmem := M }, pc := s0.pc }) hI
      (fun j hj ↦ by simp [after0, setThread, hj]) ht (by simp [after0, setThread]) rfl ?_
      (fun p ↦ ?_) fun p hv ↦ hMn p hv
    · show s0.data.regs.fsBase.toBitVec = t.cpu.regs.fsBase.toBitVec
      rw [hfs0]
      rfl
    · show (M.get? p).isSome = (σ.mem.get? p).isSome
      by_cases hv : V p
      · rw [hMV p hv, (hI.v p hv).1, (hdom p).mpr (by rw [rget_of hv]; exact (hI.v p hv).1)]
      · rw [hMn p hv]

end

/-! ## The lift over a guarded step -/

section
variable [XHostV]

/-- `stepX` with the guard `Gd` at Kraken's steps. -/
def stepG (Gd : MachineState → Prop) (s : MachineState) (mid : MachineState → Prop) : Prop :=
  stepX s mid ∧ (XHost0.ext s.pc = none → Gd s)

/-- **`lift0` over runs of the guarded step.** -/
theorem lift0G {O : Oracle} {Gd : MachineState → Prop} {R : MachineState → CState × Ghost → Prop}
    (hstep : ∀ s x mid, R s x → stepG Gd s mid →
      DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x)
    {G : MachineState → Prop} {s : MachineState} (h : Eventually (stepG Gd) G s) :
    ∀ x, R s x → DEventually3 O (fun y ↦ (∃ s', G s' ∧ R s' y) ∨ Aborted y.1) x := by
  induction h with
  | done s hG => exact fun x hR ↦ .done x (.inl ⟨s, hG, hR⟩)
  | step s mid hs _ ih =>
    intro x hR
    refine eventually_trans _ _ _ x (hstep s x mid hR hs) fun y hy ↦ ?_
    rcases hy with ⟨s', hm, hR'⟩ | ha
    · exact ih s' hm y hR'
    · exact .done y (.inr ha)

/-- **`lift_step` for the guarded step**: `h0` may use the guard. -/
theorem lift_stepG {O : Oracle} {Gd : MachineState → Prop} {R : MachineState → CState × Ghost → Prop}
    {μ : CState × Ghost → Nat} (hen : ∀ s x, R s x → Enabled x.1 0)
    (hw : ∀ s x, R s x → ∀ i, i ≠ 0 → Enabled x.1 i → dexec3 O x.1 x.2 i fun y ↦ R s y ∧ μ y < μ x)
    (h0 : ∀ s x mid, R s x → XHost0.ext s.pc = none → Gd s → step1 Host.exe s mid →
      dexec3 O x.1 x.2 0 fun y ↦ ∃ s', mid s' ∧ R s' y)
    (hext : ∀ s x mid c, R s x → XHost0.ext s.pc = some c → extCall c s mid →
      DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x) :
    ∀ s x mid, R s x → stepG Gd s mid → DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x := by
  intro s x mid hR ⟨hs, hg⟩
  unfold stepX at hs
  cases hc : XHost0.ext s.pc with
  | some c =>
    rw [hc] at hs
    exact hext s x mid c hR hc hs
  | none =>
    rw [hc] at hs
    exact around (S := R s) (hen s) (hw s)
      (fun y hy ↦ dexec3_imp (fun _ h ↦ .inl h) (h0 s y mid hy hc (hg hc) hs)) x hR

end

end

end X86.Pilot.T0Rel
